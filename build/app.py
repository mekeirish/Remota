from collections import deque
from flask import Flask, Response, redirect, request, send_file, send_from_directory
from flask_socketio import SocketIO, emit
from pynput.keyboard import Controller as KeyboardController, Key
from pynput.mouse import Controller as MouseController, Button
from PIL import Image, ImageDraw
import ctypes
import ctypes.wintypes
import hmac
import io
import json
import mss
import os
import queue
import re
import secrets
import shutil
import socket
import subprocess
import sys
import threading
import time
import tkinter as tk
import zlib
from tkinter import messagebox

HTML_PAGE = {{HTML_PAGE}}


APP_NAME = "Remota"
LEGACY_APP_NAME = "TelecommandePC"  # ancien nom : sert à migrer la configuration
DEFAULT_PORT = 5000

MUTEX_NAME = "Global\\Remota_SingleInstance_Mutex_v1"
ERROR_ALREADY_EXISTS = 183
_mutex_handle = None

ui_queue: queue.Queue = queue.Queue()
runtime = {"mdns_stop": None, "tray": None}


# ---------------------------------------------------------------------------
# Instance unique, dossiers, configuration
# ---------------------------------------------------------------------------

def acquire_single_instance():
    """Empêche le lancement de plusieurs instances sur Windows."""
    global _mutex_handle
    if sys.platform != "win32":
        return True

    kernel32 = ctypes.windll.kernel32
    kernel32.CreateMutexW.argtypes = [ctypes.c_void_p, ctypes.c_bool, ctypes.c_wchar_p]
    kernel32.CreateMutexW.restype = ctypes.c_void_p

    handle = kernel32.CreateMutexW(None, False, MUTEX_NAME)
    last_error = kernel32.GetLastError()

    if not handle:
        return True

    if last_error == ERROR_ALREADY_EXISTS:
        kernel32.CloseHandle(handle)
        return False

    _mutex_handle = handle
    return True


def get_base_dir():
    if getattr(sys, "frozen", False) and hasattr(sys, "_MEIPASS"):
        return sys._MEIPASS
    return os.path.dirname(os.path.abspath(__file__))


def get_config_path():
    root = os.environ.get("APPDATA") or os.path.expanduser("~")
    folder = os.path.join(root, APP_NAME)
    legacy = os.path.join(root, LEGACY_APP_NAME)
    if not os.path.exists(folder) and os.path.isdir(legacy):
        # Première ouverture sous le nom Remota : on reprend l'ancienne configuration
        # (PIN, secret du relais, cloudflared, client Socket.IO) pour ne rien refaire.
        try:
            shutil.move(legacy, folder)
        except Exception:
            try:
                shutil.copytree(legacy, folder, dirs_exist_ok=True)
            except Exception:
                pass
    os.makedirs(folder, exist_ok=True)
    return os.path.join(folder, "config.json")


def load_config():
    """Charge (et crée si besoin) %APPDATA%\\Remota\\config.json."""
    path = get_config_path()
    cfg = {
        "pin": "",
        "port": DEFAULT_PORT,
        "numeric_keywords": [],
        "decimal_keywords": [],
        "tel_keywords": [],
        "remote_enabled": False,
        "relay_url": "https://remote-tunnel-relay.mmm1747lb.workers.dev",
        "relay_secret": "",
        "remote_pin": "",
    }
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            cfg.update(data)
    except Exception:
        pass

    if not re.fullmatch(r"\d{4,12}", str(cfg.get("pin", ""))):
        cfg["pin"] = "".join(secrets.choice("0123456789") for _ in range(6))
    else:
        cfg["pin"] = str(cfg["pin"])

    if not re.fullmatch(r"\d{8,12}", str(cfg.get("remote_pin", ""))):
        cfg["remote_pin"] = "".join(secrets.choice("0123456789") for _ in range(12))
    else:
        cfg["remote_pin"] = str(cfg["remote_pin"])

    if len(str(cfg.get("relay_secret", ""))) < 32:
        cfg["relay_secret"] = secrets.token_hex(24)
    cfg["relay_secret"] = str(cfg["relay_secret"])
    cfg["relay_url"] = str(cfg.get("relay_url", "")).strip().rstrip("/")
    cfg["remote_enabled"] = bool(cfg.get("remote_enabled", False))

    for key in ("numeric_keywords", "decimal_keywords", "tel_keywords"):
        if not isinstance(cfg.get(key), list):
            cfg[key] = []

    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(cfg, f, ensure_ascii=False, indent=2)
    except Exception:
        pass
    return cfg


def get_local_ip():
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.connect(("8.8.8.8", 80))
        return s.getsockname()[0]
    except Exception:
        return "127.0.0.1"
    finally:
        s.close()


def pick_port(preferred: int) -> int:
    """Premier port libre à partir de `preferred`."""
    for port in range(preferred, preferred + 30):
        s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        try:
            s.bind(("0.0.0.0", port))
            return port
        except OSError:
            continue
        finally:
            s.close()
    return preferred


config = load_config()
PIN = config["pin"]
REMOTE_PIN = config["remote_pin"]
RELAY_SECRET = config["relay_secret"]
RELAY_URL = config["relay_url"]
remote_state = {"enabled": config["remote_enabled"]}


def save_config():
    try:
        with open(get_config_path(), "w", encoding="utf-8") as f:
            json.dump(config, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


base_dir = get_base_dir()

# static_folder=None : on ne sert que index.html (jamais server.py ni autre fichier).
app = Flask(__name__, static_folder=None)
# Les origines sont vérifiées dans handle_connect (même origine en local, relais en distant).
socketio = SocketIO(app, async_mode="threading", cors_allowed_origins="*")

keyboard = KeyboardController()
mouse = MouseController()

key_queue: queue.Queue = queue.Queue()

mouse_lock = threading.Lock()
left_button_held = False

screen_lock = threading.Lock()
screen_stream_active = False
screen_zoom = 1.0
preview_cursor_scale = 1.5  # multiplicateur de la taille du pointeur dessiné dans l'aperçu
screen_follow_mouse = True
screen_inflight = False
screen_sent_at = 0.0
screen_rtt = None
screen_quality = 60
screen_width = 800
screen_force_frame = True
screen_monitor = None

prefill_enabled = True

auth_lock = threading.Lock()
failed_attempts: dict = {}

remote_sids: set = set()
remote_fail_times: deque = deque()
remote_block_until = 0.0
screen_max_quality = 70
screen_max_width = 800


# ---------------------------------------------------------------------------
# Clavier / souris
# ---------------------------------------------------------------------------

def set_left_hold(held: bool):
    global left_button_held
    with mouse_lock:
        if held and not left_button_held:
            mouse.press(Button.left)
            left_button_held = True
        elif not held and left_button_held:
            mouse.release(Button.left)
            left_button_held = False


def press_key_times(key, count: int):
    safe_count = max(0, min(int(count), 300))
    for _ in range(safe_count):
        keyboard.press(key)
        keyboard.release(key)


def press_combo(mods, key):
    for m in mods:
        keyboard.press(m)
    try:
        keyboard.press(key)
        keyboard.release(key)
    finally:
        for m in reversed(mods):
            keyboard.release(m)


def press_ctrl_combo(ch: str):
    press_combo([Key.ctrl], ch)


def press_print_screen():
    prtsc_key = getattr(Key, "print_screen", None) or getattr(Key, "sys_req", None)
    if prtsc_key is not None:
        keyboard.press(prtsc_key)
        keyboard.release(prtsc_key)


KEY_MAP = {
    "enter": Key.enter,
    "left": Key.left,
    "right": Key.right,
    "up": Key.up,
    "down": Key.down,
    "delete": Key.delete,
    "home": Key.home,
    "end": Key.end,
    "page_up": Key.page_up,
    "page_down": Key.page_down,
    "f5": Key.f5,
    "space": Key.space,
}

HOTKEYS = {
    "undo": ([Key.ctrl], "z"),
    "redo": ([Key.ctrl], "y"),
    "cut": ([Key.ctrl], "x"),
    "close_tab": ([Key.ctrl], "w"),
    "new_tab": ([Key.ctrl], "t"),
    "find": ([Key.ctrl], "f"),
    "save": ([Key.ctrl], "s"),
    "alt_tab": ([Key.alt], Key.tab),
    "desktop": ([Key.cmd], "d"),
    "start": ([], Key.cmd),
    "slide_black": ([], "b"),
    "slide_here": ([Key.shift], Key.f5),
}

MEDIA_KEYS = {
    name: getattr(Key, attr)
    for name, attr in (
        ("vol_down", "media_volume_down"),
        ("vol_up", "media_volume_up"),
        ("mute", "media_volume_mute"),
        ("play_pause", "media_play_pause"),
        ("prev", "media_previous"),
        ("next", "media_next"),
    )
    if hasattr(Key, attr)
}


def key_worker():
    while True:
        action, payload = key_queue.get()
        try:
            if action == "backspace":
                press_key_times(Key.backspace, payload)
            elif action == "left":
                press_key_times(Key.left, payload)
            elif action == "right":
                press_key_times(Key.right, payload)
            elif action == "esc":
                keyboard.press(Key.esc)
                keyboard.release(Key.esc)
            elif action == "tab":
                keyboard.press(Key.tab)
                keyboard.release(Key.tab)
            elif action == "prtsc":
                press_print_screen()
            elif action == "key":
                key, count = payload
                press_key_times(key, count)
            elif action == "combo":
                mods, key = payload
                press_combo(mods, key)
            elif action == "shortcut":
                if payload == "select_all":
                    press_ctrl_combo("a")
                elif payload == "copy":
                    press_ctrl_combo("c")
                elif payload == "paste":
                    press_ctrl_combo("v")
            elif action == "type":
                for ch in str(payload):
                    if ch == "\n":
                        keyboard.press(Key.enter)
                        keyboard.release(Key.enter)
                    else:
                        keyboard.type(ch)
        except Exception:
            pass
        finally:
            key_queue.task_done()


threading.Thread(target=key_worker, daemon=True).start()


# ---------------------------------------------------------------------------
# Presse-papier Windows (sans dépendance externe)
# ---------------------------------------------------------------------------

CF_UNICODETEXT = 13
GMEM_MOVEABLE = 0x0002
CLIPBOARD_MAX = 100000


def _clipboard_api():
    user32 = ctypes.WinDLL("user32", use_last_error=True)
    kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

    user32.OpenClipboard.argtypes = [ctypes.c_void_p]
    user32.OpenClipboard.restype = ctypes.c_int
    user32.CloseClipboard.restype = ctypes.c_int
    user32.EmptyClipboard.restype = ctypes.c_int
    user32.IsClipboardFormatAvailable.argtypes = [ctypes.c_uint]
    user32.IsClipboardFormatAvailable.restype = ctypes.c_int
    user32.GetClipboardData.argtypes = [ctypes.c_uint]
    user32.GetClipboardData.restype = ctypes.c_void_p
    user32.SetClipboardData.argtypes = [ctypes.c_uint, ctypes.c_void_p]
    user32.SetClipboardData.restype = ctypes.c_void_p

    kernel32.GlobalAlloc.argtypes = [ctypes.c_uint, ctypes.c_size_t]
    kernel32.GlobalAlloc.restype = ctypes.c_void_p
    kernel32.GlobalLock.argtypes = [ctypes.c_void_p]
    kernel32.GlobalLock.restype = ctypes.c_void_p
    kernel32.GlobalUnlock.argtypes = [ctypes.c_void_p]
    kernel32.GlobalUnlock.restype = ctypes.c_int
    kernel32.GlobalFree.argtypes = [ctypes.c_void_p]
    kernel32.GlobalFree.restype = ctypes.c_void_p
    return user32, kernel32


def _open_clipboard(user32) -> bool:
    for _ in range(10):
        if user32.OpenClipboard(None):
            return True
        time.sleep(0.03)
    return False


def get_clipboard_text() -> str:
    if sys.platform != "win32":
        return ""
    try:
        user32, kernel32 = _clipboard_api()
        if not _open_clipboard(user32):
            return ""
        try:
            if not user32.IsClipboardFormatAvailable(CF_UNICODETEXT):
                return ""
            handle = user32.GetClipboardData(CF_UNICODETEXT)
            if not handle:
                return ""
            ptr = kernel32.GlobalLock(handle)
            if not ptr:
                return ""
            try:
                text = ctypes.wstring_at(ptr)
            finally:
                kernel32.GlobalUnlock(handle)
            return text[:CLIPBOARD_MAX].replace("\r\n", "\n")
        finally:
            user32.CloseClipboard()
    except Exception:
        return ""


def set_clipboard_text(text: str) -> bool:
    if sys.platform != "win32":
        return False
    try:
        text = text.replace("\r\n", "\n").replace("\n", "\r\n")
        data = (text + "\0").encode("utf-16-le")
        user32, kernel32 = _clipboard_api()
        if not _open_clipboard(user32):
            return False
        try:
            user32.EmptyClipboard()
            hmem = kernel32.GlobalAlloc(GMEM_MOVEABLE, len(data))
            if not hmem:
                return False
            ptr = kernel32.GlobalLock(hmem)
            if not ptr:
                kernel32.GlobalFree(hmem)
                return False
            ctypes.memmove(ptr, data, len(data))
            kernel32.GlobalUnlock(hmem)
            if not user32.SetClipboardData(CF_UNICODETEXT, hmem):
                kernel32.GlobalFree(hmem)
                return False
            return True
        finally:
            user32.CloseClipboard()
    except Exception:
        return False


# ---------------------------------------------------------------------------
# Détection intelligente du champ de saisie (UI Automation)
# ---------------------------------------------------------------------------

focus_queue: queue.Queue = queue.Queue()
PREFILL_MAX = 2000


def build_hint(base: str, extras) -> "re.Pattern":
    parts = [base] if base else []
    parts += [re.escape(str(k)) for k in extras if str(k).strip()]
    return re.compile("|".join(parts), re.IGNORECASE)


NUMERIC_HINT = build_hint(
    r"num[eé]ro|number|\bnum\b|n°|quantit|quantity|\bqty\b|\bqt[eé]\b|\bage\b|\bâge\b|"
    r"postal|\bzip|siret|siren|iban|\bpin\b|otp|cvv|cvc|v[eé]rification|"
    r"montant|amount|prix|price|tarif|ann[eé]e|\byear\b|pourcentage|percent",
    config["numeric_keywords"],
)
DECIMAL_HINT = build_hint(
    r"montant|amount|prix|price|tarif|poids|weight|taille|height|largeur|longueur|\bkg\b|%|pourcentage|percent",
    config["decimal_keywords"],
)
TEL_HINT = build_hint(
    r"t[eé]l[eé]?phone|\btel\b|\bphone\b|\bgsm\b",
    config["tel_keywords"],
)
DIGITS_ONLY = re.compile(r"[\d\s.,+\-]+")


def _safe(ctrl, attr, default=""):
    try:
        value = getattr(ctrl, attr)
        return default if value is None else value
    except Exception:
        return default


def get_selected_text(ctrl, auto):
    """Texte sélectionné dans le champ, ou None si le champ ne le permet pas."""
    try:
        tp = ctrl.GetPattern(auto.PatternId.TextPattern)
        if not tp:
            return None
        ranges = tp.GetSelection()
        if not ranges:
            return ""
        return "".join(r.GetText(-1) for r in ranges)
    except Exception:
        return None


def detect_input_field(auto):
    """Retourne {"active", "kind" (text|number|decimal|tel), "password", "value"}."""
    none = {"active": False, "kind": "text", "password": False, "value": ""}

    ctrl = auto.GetFocusedControl()
    if ctrl is None:
        return none

    ctype = _safe(ctrl, "ControlType", 0)
    is_edit = ctype == auto.ControlType.EditControl
    is_spinner = ctype == auto.ControlType.SpinnerControl
    is_combo = ctype == auto.ControlType.ComboBoxControl

    vp = None
    try:
        vp = ctrl.GetPattern(auto.PatternId.ValuePattern)
    except Exception:
        vp = None

    read_only = bool(_safe(vp, "IsReadOnly", False)) if vp else False
    if read_only:
        return none
    if is_combo and vp is None:
        return none
    if not (is_edit or is_spinner or is_combo):
        return none

    value = str(_safe(vp, "Value", "")) if vp else ""
    password = bool(_safe(ctrl, "IsPassword", False))
    hint = " ".join(
        str(_safe(ctrl, a, "")) for a in ("Name", "AutomationId", "HelpText", "ClassName")
    )

    kind = "text"
    if is_spinner:
        kind = "number"
    elif TEL_HINT.search(hint):
        kind = "tel"
    elif NUMERIC_HINT.search(hint) or (value.strip() and DIGITS_ONLY.fullmatch(value.strip())):
        kind = "number"

    if kind == "number" and (DECIMAL_HINT.search(hint) or re.search(r"[.,]", value)):
        kind = "decimal"

    # Pré-remplissage : seulement si une partie du texte (pas tout) est sélectionnée
    # ou si le curseur est dans le texte. Si TOUT est sélectionné (ex. barre d'adresse
    # de l'Explorateur), taper remplace tout : le champ du téléphone reste vide.
    prefill = ""
    if value and not password and len(value) <= PREFILL_MAX:
        selected = get_selected_text(ctrl, auto)
        if selected is not None and selected != value:
            prefill = value

    return {"active": True, "kind": kind, "password": password, "value": prefill}


def focus_worker():
    try:
        import uiautomation as auto
    except Exception:
        return  # module absent : détection désactivée, le reste fonctionne

    inactive = {"active": False, "kind": "text", "password": False, "value": ""}

    with auto.UIAutomationInitializerInThread():
        while True:
            delay = focus_queue.get()
            try:
                while True:  # ne garder que la dernière demande
                    delay = focus_queue.get_nowait()
            except queue.Empty:
                pass

            result = inactive
            superseded = False
            # Plusieurs essais : l'Explorateur met un instant à passer
            # du fil d'Ariane au champ d'adresse éditable.
            for wait in (delay, 0.3, 0.5):
                time.sleep(wait)
                if not focus_queue.empty():
                    superseded = True  # un nouveau clic a eu lieu : on laisse la main
                    break
                try:
                    result = detect_input_field(auto)
                except Exception:
                    result = inactive
                if result["active"]:
                    break

            if superseded:
                continue

            raw = result.get("value", "")
            if result["active"] and raw:
                if prefill_enabled:
                    # Curseur en fin de texte sur le PC : les corrections du téléphone
                    # (diff + flèches) restent alignées avec le texte pré-rempli.
                    if "\n" in raw or "\r" in raw:
                        key_queue.put(("combo", ([Key.ctrl], Key.end)))
                    else:
                        key_queue.put(("key", (Key.end, 1)))
                    result = dict(result)
                    result["value"] = raw.replace("\r\n", "\n").replace("\r", "\n")
                else:
                    result = dict(result)
                    result["value"] = ""

            socketio.emit("input_focus", result)


def request_focus_check(delay: float = 0.2):
    focus_queue.put(delay)


threading.Thread(target=focus_worker, daemon=True).start()


# ---------------------------------------------------------------------------
# Aperçu écran
# ---------------------------------------------------------------------------

def get_primary_monitor(sct):
    return sct.monitors[1] if len(sct.monitors) > 1 else sct.monitors[0]


def get_cached_monitor():
    global screen_monitor
    if screen_monitor is None:
        with mss.mss() as sct:
            screen_monitor = dict(get_primary_monitor(sct))
    return screen_monitor


def draw_cursor(draw: ImageDraw.ImageDraw, x: float, y: float, scale: float = 1.0):
    s = max(0.8, min(scale, 8.0))
    poly = [
        (x, y),
        (x, y + 18 * s),
        (x + 4.5 * s, y + 13.5 * s),
        (x + 8 * s, y + 20 * s),
        (x + 10.5 * s, y + 18.8 * s),
        (x + 7 * s, y + 12.2 * s),
        (x + 12.5 * s, y + 12.2 * s),
    ]
    draw.polygon(poly, fill=(255, 255, 255), outline=(15, 15, 15))


def screen_worker():
    global screen_inflight, screen_sent_at, screen_force_frame, screen_monitor

    cam_cx = None
    cam_cy = None
    last_sig = None

    with mss.mss() as sct:
        monitor = get_primary_monitor(sct)
        screen_monitor = dict(monitor)
        mon_left = monitor["left"]
        mon_top = monitor["top"]
        mon_w = monitor["width"]
        mon_h = monitor["height"]

        while True:
            with screen_lock:
                active = screen_stream_active
                zoom = screen_zoom
                follow = screen_follow_mouse
                inflight = screen_inflight
                sent_at = screen_sent_at
                quality = screen_quality
                target_width = screen_width
                force = screen_force_frame
                screen_force_frame = False

            if not active:
                cam_cx = None
                cam_cy = None
                last_sig = None
                time.sleep(0.2)
                continue

            if force:
                last_sig = None

            # Contrôle de flux : on n'envoie pas d'image tant que la précédente
            # n'a pas été affichée par le téléphone (sauf timeout de sécurité).
            if inflight and (time.time() - sent_at) < 1.5:
                time.sleep(0.01)
                continue

            loop_start = time.time()
            try:
                raw = sct.grab(monitor)
                img = Image.frombytes("RGB", raw.size, raw.bgra, "raw", "BGRX")

                try:
                    mx, my = mouse.position
                except Exception:
                    mx, my = mon_left + mon_w / 2, mon_top + mon_h / 2

                rel_x = max(0.0, min(float(mx - mon_left), float(mon_w)))
                rel_y = max(0.0, min(float(my - mon_top), float(mon_h)))

                draw = ImageDraw.Draw(img)
                draw_cursor(draw, rel_x, rel_y, scale=max(1.0, zoom * 0.85) * preview_cursor_scale)

                crop_norm = (0.0, 0.0, 1.0, 1.0)
                zoom = max(1.0, min(float(zoom), 4.0))
                if zoom > 1.0:
                    crop_w = mon_w / zoom
                    crop_h = mon_h / zoom

                    target_cx = rel_x if follow else (mon_w / 2.0)
                    target_cy = rel_y if follow else (mon_h / 2.0)

                    half_w = crop_w / 2.0
                    half_h = crop_h / 2.0
                    target_cx = max(half_w, min(target_cx, mon_w - half_w))
                    target_cy = max(half_h, min(target_cy, mon_h - half_h))

                    if cam_cx is None or cam_cy is None:
                        cam_cx, cam_cy = target_cx, target_cy
                    else:
                        alpha = 0.28
                        cam_cx += (target_cx - cam_cx) * alpha
                        cam_cy += (target_cy - cam_cy) * alpha

                    left = int(round(max(0.0, min(cam_cx - half_w, mon_w - crop_w))))
                    top = int(round(max(0.0, min(cam_cy - half_h, mon_h - crop_h))))
                    right = int(round(min(float(mon_w), left + crop_w)))
                    bottom = int(round(min(float(mon_h), top + crop_h)))

                    img = img.crop((left, top, right, bottom))
                    crop_norm = (left / mon_w, top / mon_h, right / mon_w, bottom / mon_h)
                else:
                    cam_cx = None
                    cam_cy = None

                if img.width > target_width:
                    ratio = target_width / float(img.width)
                    target_height = max(1, int(img.height * ratio))
                    img = img.resize((target_width, target_height), Image.Resampling.BILINEAR)

                # Image identique à la précédente : rien à envoyer.
                sig = zlib.crc32(img.tobytes())
                if sig != last_sig:
                    last_sig = sig
                    buf = io.BytesIO()
                    img.save(buf, format="JPEG", quality=int(quality))
                    with screen_lock:
                        screen_inflight = True
                        screen_sent_at = time.time()
                    socketio.emit(
                        "screen_frame",
                        {
                            "image": buf.getvalue(),
                            "crop": [round(c, 5) for c in crop_norm],
                        },
                    )
            except Exception:
                pass

            spent = time.time() - loop_start
            time.sleep(max(0.01, 0.09 - spent))


threading.Thread(target=screen_worker, daemon=True).start()


# ---------------------------------------------------------------------------
# Web : page + authentification par PIN
# ---------------------------------------------------------------------------

@app.route("/")
def index():
    response = Response(HTML_PAGE, mimetype="text/html")
    response.headers["Cache-Control"] = "no-cache"
    return response


# --- PWA installable : manifeste, service worker, icônes, client Socket.IO local ---

SOCKETIO_CLIENT_URL = "https://cdn.socket.io/4.7.5/socket.io.min.js"

SERVICE_WORKER_JS = """
const CACHE = "remota-v1";
const SHELL = ["/", "/icon-192.png", "/icon-512.png", "/vendor/socket.io.min.js"];

self.addEventListener("install", (event) => {
  event.waitUntil(
    caches.open(CACHE)
      .then((cache) => Promise.allSettled(SHELL.map((url) => cache.add(url))))
      .then(() => self.skipWaiting())
  );
});

self.addEventListener("activate", (event) => {
  event.waitUntil(
    caches.keys()
      .then((keys) => Promise.all(keys.filter((k) => k !== CACHE).map((k) => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});

self.addEventListener("fetch", (event) => {
  const req = event.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin || url.pathname.startsWith("/socket.io/")) return;

  if (req.mode === "navigate") {
    event.respondWith(
      fetch(req)
        .then((res) => {
          const copy = res.clone();
          caches.open(CACHE).then((c) => c.put("/", copy));
          return res;
        })
        .catch(() => caches.match("/"))
    );
    return;
  }

  event.respondWith(caches.match(req).then((hit) => hit || fetch(req)));
});
"""

_icon_cache: dict = {}


def make_app_icon(size: int, maskable: bool = False) -> bytes:
    key = (size, maskable)
    if key in _icon_cache:
        return _icon_cache[key]

    bg = (10, 12, 17, 255)
    fg = (56, 189, 248, 255)
    img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    if maskable:
        d.rectangle((0, 0, size, size), fill=bg)
    else:
        d.rounded_rectangle((0, 0, size - 1, size - 1), radius=int(size * 0.19), fill=bg)

    # Dessin conçu sur 192 px : cadre (28,54)-(164,138) + point (96,162) => boîte 136 x 116
    inner = 0.56 if maskable else 0.7
    k = size * inner / 136.0
    ox = (size - 136 * k) / 2.0 - 28 * k
    oy = (size - 116 * k) / 2.0 - 54 * k
    d.rounded_rectangle(
        (28 * k + ox, 54 * k + oy, 164 * k + ox, 138 * k + oy),
        radius=max(2, int(12 * k)),
        outline=fg,
        width=max(2, int(10 * k)),
    )
    d.ellipse((88 * k + ox, 154 * k + oy, 104 * k + ox, 170 * k + oy), fill=fg)

    buf = io.BytesIO()
    img.save(buf, format="PNG")
    _icon_cache[key] = buf.getvalue()
    return _icon_cache[key]


def socketio_client_path() -> str:
    return os.path.join(os.path.dirname(get_config_path()), "socket.io.min.js")


def download_socketio_client():
    """Télécharge une fois le client Socket.IO pour que l'appli marche sans Internet."""
    path = socketio_client_path()
    try:
        if os.path.exists(path) and os.path.getsize(path) > 10000:
            return
        import urllib.request

        with urllib.request.urlopen(SOCKETIO_CLIENT_URL, timeout=10) as r:
            data = r.read()
        if len(data) > 10000 and b"Socket.IO" in data[:400]:
            tmp = path + ".tmp"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, path)
    except Exception:
        pass


@app.route("/vendor/socket.io.min.js")
def socketio_client():
    path = socketio_client_path()
    if os.path.exists(path):
        response = send_file(path, mimetype="application/javascript")
        response.headers["Cache-Control"] = "public, max-age=86400"
        return response
    return redirect(SOCKETIO_CLIENT_URL, code=302)


@app.route("/manifest.webmanifest")
def web_manifest():
    data = {
        "id": "/",
        "name": "Remota",
        "short_name": "Remota",
        "description": "Clavier, souris et aperçu écran de ton PC depuis le téléphone.",
        "lang": "fr",
        "start_url": "/",
        "scope": "/",
        "display": "standalone",
        "orientation": "portrait",
        "background_color": "#0a0c11",
        "theme_color": "#0a0c11",
        "icons": [
            {"src": "/icon-192.png", "sizes": "192x192", "type": "image/png", "purpose": "any"},
            {"src": "/icon-512.png", "sizes": "512x512", "type": "image/png", "purpose": "any"},
            {"src": "/icon-maskable-512.png", "sizes": "512x512", "type": "image/png", "purpose": "maskable"},
        ],
    }
    response = Response(json.dumps(data, ensure_ascii=False), mimetype="application/manifest+json")
    response.headers["Cache-Control"] = "no-cache"
    return response


@app.route("/sw.js")
def service_worker():
    response = Response(SERVICE_WORKER_JS, mimetype="application/javascript")
    response.headers["Cache-Control"] = "no-cache"
    response.headers["Service-Worker-Allowed"] = "/"
    return response


@app.route("/icon-<spec>.png")
def app_icon(spec):
    specs = {
        "180": (180, False),
        "192": (192, False),
        "512": (512, False),
        "maskable-512": (512, True),
    }
    if spec not in specs:
        return Response(status=404)
    size, maskable = specs[spec]
    response = Response(make_app_icon(size, maskable), mimetype="image/png")
    response.headers["Cache-Control"] = "public, max-age=86400"
    return response


LOOPBACK = ("127.0.0.1", "::1", "::ffff:127.0.0.1")


def is_tunnel_request() -> bool:
    """Requête arrivée par cloudflared (boucle locale + en-têtes Cloudflare)."""
    addr = request.remote_addr or ""
    return addr in LOOPBACK and ("Cf-Ray" in request.headers or "Cf-Connecting-Ip" in request.headers)


def tunnel_secret_ok() -> bool:
    if not remote_state["enabled"]:
        return False
    got = request.headers.get("X-Relay-Secret", "")
    return hmac.compare_digest(got.encode("utf-8"), RELAY_SECRET.encode("utf-8"))


def origin_allowed(tunnel: bool) -> bool:
    origin = request.headers.get("Origin", "")
    if not origin:
        return True
    if tunnel:
        return bool(RELAY_URL) and origin.rstrip("/") == RELAY_URL
    return origin.split("://", 1)[-1] == request.headers.get("Host", "")


@app.before_request
def guard_tunnel_requests():
    # Via le tunnel, seules les requêtes du Worker (avec le secret) sont servies.
    if is_tunnel_request() and not tunnel_secret_ok():
        return Response("Forbidden", status=403)


@socketio.on("connect")
def handle_connect(auth):
    global remote_block_until
    tunnel = is_tunnel_request()
    now = time.time()

    if tunnel:
        if not tunnel_secret_ok():
            raise ConnectionRefusedError("unauthorized")
        client = "remote:" + (request.headers.get("X-Client-IP") or "?")
        expected = REMOTE_PIN
        limit, lock = 5, 300.0
    else:
        client = request.remote_addr or "?"
        expected = PIN
        limit, lock = 5, 60.0

    if not origin_allowed(tunnel):
        raise ConnectionRefusedError("unauthorized")

    with auth_lock:
        count, blocked_until = failed_attempts.get(client, [0, 0.0])
        if blocked_until > now or (tunnel and remote_block_until > now):
            raise ConnectionRefusedError("blocked")

    pin = ""
    if isinstance(auth, dict):
        pin = str(auth.get("pin", ""))

    if hmac.compare_digest(pin.encode("utf-8"), expected.encode("utf-8")):
        with auth_lock:
            failed_attempts.pop(client, None)
        if tunnel:
            remote_sids.add(request.sid)
        return True

    with auth_lock:
        count += 1
        if count >= limit:
            failed_attempts[client] = [0, now + lock]
        else:
            failed_attempts[client] = [count, 0.0]
        if tunnel:
            # Garde-fou global contre les essais répartis sur plusieurs adresses.
            remote_fail_times.append(now)
            while remote_fail_times and remote_fail_times[0] < now - 600:
                remote_fail_times.popleft()
            if len(remote_fail_times) >= 15:
                remote_block_until = now + 600.0
                remote_fail_times.clear()
    raise ConnectionRefusedError("unauthorized")


@socketio.on("disconnect")
def handle_disconnect():
    global screen_stream_active
    remote_sids.discard(request.sid)
    with screen_lock:
        screen_stream_active = False
    set_left_hold(False)


@socketio.on("ping_check")
def handle_ping_check():
    return "pong"


@socketio.on("set_prefill")
def handle_set_prefill(data):
    global prefill_enabled
    prefill_enabled = bool(data.get("enabled", True))


# ---------------------------------------------------------------------------
# Événements écran
# ---------------------------------------------------------------------------

@socketio.on("set_screen_stream")
def handle_set_screen_stream(data):
    global screen_stream_active, screen_inflight, screen_rtt
    global screen_quality, screen_width, screen_force_frame
    global screen_max_quality, screen_max_width
    enabled = bool(data.get("enabled", False))
    remote = request.sid in remote_sids
    with screen_lock:
        screen_max_quality, screen_max_width = (55, 640) if remote else (70, 800)
        screen_stream_active = enabled
        screen_inflight = False
        screen_rtt = None
        screen_quality = min(60, screen_max_quality)
        screen_width = min(800, screen_max_width)
        screen_force_frame = True


@socketio.on("set_screen_view")
def handle_set_screen_view(data):
    global screen_zoom, screen_follow_mouse, screen_force_frame
    with screen_lock:
        if "zoom" in data:
            try:
                z = float(data["zoom"])
                screen_zoom = max(1.0, min(z, 4.0))
            except (TypeError, ValueError):
                pass
        if "follow_mouse" in data:
            screen_follow_mouse = bool(data["follow_mouse"])
        screen_force_frame = True


@socketio.on("screen_ack")
def handle_screen_ack():
    """Le téléphone a affiché l'image : on ajuste qualité/taille selon la latence."""
    global screen_inflight, screen_rtt, screen_quality, screen_width
    now = time.time()
    with screen_lock:
        rtt = now - screen_sent_at
        screen_inflight = False
        screen_rtt = rtt if screen_rtt is None else (screen_rtt * 0.6 + rtt * 0.4)
        if screen_rtt > 0.35:
            screen_quality = max(35, screen_quality - 6)
            screen_width = max(480, screen_width - 64)
        elif screen_rtt < 0.12:
            screen_quality = min(screen_max_quality, screen_quality + 2)
            screen_width = min(screen_max_width, screen_width + 32)


# ---------------------------------------------------------------------------
# Événements clavier
# ---------------------------------------------------------------------------

@socketio.on("type_text")
def handle_type_text(data):
    text = data.get("text", "")
    if text:
        key_queue.put(("type", text))


@socketio.on("backspace")
def handle_backspace():
    key_queue.put(("backspace", 1))


@socketio.on("backspace_count")
def handle_backspace_count(data):
    count = int(data.get("count", 1))
    if count > 0:
        key_queue.put(("backspace", count))


@socketio.on("sync_diff")
def handle_sync_diff(data):
    delete_count = int(data.get("delete", 0))
    insert_text = data.get("insert", "")
    move_after = int(data.get("move_after", 0))

    if move_after > 0:
        key_queue.put(("left", move_after))
    if delete_count > 0:
        key_queue.put(("backspace", delete_count))
    if insert_text:
        key_queue.put(("type", insert_text))
    if move_after > 0:
        key_queue.put(("right", move_after))


@socketio.on("shortcut")
def handle_shortcut(data):
    action = data.get("action", "")
    if action in ("select_all", "copy", "paste"):
        key_queue.put(("shortcut", action))


@socketio.on("key_press")
def handle_key_press(data):
    name = str(data.get("key", ""))
    try:
        count = max(1, min(int(data.get("count", 1)), 50))
    except (TypeError, ValueError):
        count = 1
    key = KEY_MAP.get(name)
    if key is not None:
        key_queue.put(("key", (key, count)))


@socketio.on("hotkey")
def handle_hotkey(data):
    combo = HOTKEYS.get(str(data.get("name", "")))
    if combo is not None:
        key_queue.put(("combo", combo))


@socketio.on("media")
def handle_media(data):
    key = MEDIA_KEYS.get(str(data.get("name", "")))
    if key is not None:
        key_queue.put(("key", (key, 1)))


@socketio.on("key_esc")
def handle_key_esc():
    key_queue.put(("esc", 1))


@socketio.on("key_tab")
def handle_key_tab():
    key_queue.put(("tab", 1))
    request_focus_check(0.25)


@socketio.on("key_prtsc")
def handle_key_prtsc():
    key_queue.put(("prtsc", 1))


# ---------------------------------------------------------------------------
# Presse-papier partagé
# ---------------------------------------------------------------------------

@socketio.on("clipboard_get")
def handle_clipboard_get():
    emit("clipboard_text", {"text": get_clipboard_text()})


@socketio.on("clipboard_set")
def handle_clipboard_set(data):
    text = str(data.get("text", ""))[:CLIPBOARD_MAX]
    ok = set_clipboard_text(text)
    pasted = bool(ok and data.get("paste", False))
    if pasted:
        key_queue.put(("shortcut", "paste"))
    emit("clipboard_done", {"ok": ok, "pasted": pasted})


# ---------------------------------------------------------------------------
# Événements souris
# ---------------------------------------------------------------------------

@socketio.on("mouse_move")
def handle_mouse_move(data):
    try:
        dx = int(round(max(-2000.0, min(float(data.get("dx", 0)), 2000.0))))
        dy = int(round(max(-2000.0, min(float(data.get("dy", 0)), 2000.0))))
    except (TypeError, ValueError):
        return
    if dx or dy:
        with mouse_lock:
            mouse.move(dx, dy)


@socketio.on("mouse_scroll")
def handle_mouse_scroll(data):
    dx = float(data.get("dx", 0))
    dy = float(data.get("dy", 0))
    with mouse_lock:
        mouse.scroll(dx, dy)


@socketio.on("mouse_jump")
def handle_mouse_jump(data):
    direction = data.get("direction", "")
    steps = 120 if direction == "top" else (-120 if direction == "bottom" else 0)
    if steps != 0:
        with mouse_lock:
            for _ in range(6):
                mouse.scroll(0, steps / 6.0)


@socketio.on("set_pointer")
def handle_set_pointer(data):
    """Halo autour du pointeur du PC et taille du pointeur dans l'aperçu (réglages du téléphone)."""
    global preview_cursor_scale
    try:
        size = max(40, min(int(float(data.get("size", 80))), 200))
        preview = max(1.0, min(float(data.get("preview", 1.5)), 4.0))
    except (TypeError, ValueError):
        return
    preview_cursor_scale = preview
    ui_queue.put(("halo", {"enabled": bool(data.get("halo", False)), "size": size}))


@socketio.on("mouse_move_at")
def handle_mouse_move_at(data):
    """Déplace le pointeur du PC à une position touchée sur l'aperçu, sans cliquer."""
    try:
        fx = max(0.0, min(float(data.get("x", 0.5)), 1.0))
        fy = max(0.0, min(float(data.get("y", 0.5)), 1.0))
    except (TypeError, ValueError):
        return
    mon = get_cached_monitor()
    px = int(mon["left"] + fx * (mon["width"] - 1))
    py = int(mon["top"] + fy * (mon["height"] - 1))
    with mouse_lock:
        mouse.position = (px, py)


@socketio.on("mouse_left_hold")
def handle_mouse_left_hold(data):
    hold = bool(data.get("hold", False))
    set_left_hold(hold)


@socketio.on("mouse_click")
def handle_mouse_click(data):
    button_name = data.get("button", "left")
    btn = Button.right if button_name == "right" else Button.left
    with mouse_lock:
        mouse.click(btn, 1)
    if btn == Button.left:
        request_focus_check(0.2)


@socketio.on("mouse_click_at")
def handle_mouse_click_at(data):
    """Clic à une position touchée sur l'aperçu écran (x, y entre 0 et 1)."""
    try:
        fx = max(0.0, min(float(data.get("x", 0.5)), 1.0))
        fy = max(0.0, min(float(data.get("y", 0.5)), 1.0))
    except (TypeError, ValueError):
        return
    mon = get_cached_monitor()
    px = int(mon["left"] + fx * (mon["width"] - 1))
    py = int(mon["top"] + fy * (mon["height"] - 1))
    btn = Button.right if data.get("button") == "right" else Button.left
    with mouse_lock:
        mouse.position = (px, py)
        time.sleep(0.02)
        mouse.click(btn, 1)
    if btn == Button.left:
        request_focus_check(0.2)


@socketio.on("stop_server")
def handle_stop_server():
    if request.sid in remote_sids:
        return  # l'arrêt du serveur est interdit à distance
    set_left_hold(False)
    if remote_state["enabled"]:
        clear_relay()
    stop_tunnel()
    threading.Timer(0.2, lambda: os._exit(0)).start()


# ---------------------------------------------------------------------------
# Démarrage Windows, nom .local, icône de notification
# ---------------------------------------------------------------------------

RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"


def autostart_available() -> bool:
    return sys.platform == "win32" and bool(getattr(sys, "frozen", False))


def is_autostart() -> bool:
    if not autostart_available():
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_READ) as key:
            winreg.QueryValueEx(key, APP_NAME)
            return True
    except Exception:
        return False


def set_autostart(enabled: bool) -> bool:
    if not autostart_available():
        return False
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as key:
            if enabled:
                winreg.SetValueEx(key, APP_NAME, 0, winreg.REG_SZ, f'"{sys.executable}" --minimized')
            else:
                try:
                    winreg.DeleteValue(key, APP_NAME)
                except FileNotFoundError:
                    pass
        return True
    except Exception:
        return False


def migrate_autostart():
    """Remplace l'ancienne entrée « Lancer avec Windows » par celle de Remota."""
    if not autostart_available():
        return
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_READ | winreg.KEY_SET_VALUE) as key:
            try:
                winreg.QueryValueEx(key, LEGACY_APP_NAME)
            except FileNotFoundError:
                return
            winreg.DeleteValue(key, LEGACY_APP_NAME)
        set_autostart(True)
    except Exception:
        pass


def start_mdns(ip: str, port: int):
    """Annonce http://remota.local:<port> sur le réseau (si zeroconf est installé)."""
    try:
        from zeroconf import ServiceInfo, Zeroconf

        info = ServiceInfo(
            "_http._tcp.local.",
            "Remota._http._tcp.local.",
            addresses=[socket.inet_aton(ip)],
            port=port,
            properties={},
            server="remota.local.",
        )
        zc = Zeroconf()
        zc.register_service(info)

        def stop():
            try:
                zc.unregister_service(info)
                zc.close()
            except Exception:
                pass

        runtime["mdns_stop"] = stop
        ui_queue.put(("mdns", f"http://remota.local:{port}"))
    except Exception:
        pass


def get_app_icon():
    """Image de l'icône (PIL) : fichiers/icon.png, fichiers/icon.ico ou icon.ico ; sinon None."""
    for relative in (("fichiers", "icon.png"), ("fichiers", "icon.ico"), ("icon.ico",)):
        path = os.path.join(base_dir, *relative)
        if os.path.isfile(path):
            try:
                img = Image.open(path)
                img.load()
                return img.convert("RGBA")
            except Exception:
                continue
    return None


def make_tray_image():
    icon = get_app_icon()
    if icon is not None:
        return icon.resize((64, 64))
    img = Image.new("RGBA", (64, 64), (24, 24, 27, 255))
    d = ImageDraw.Draw(img)
    d.rounded_rectangle((8, 14, 56, 42), radius=5, outline=(56, 189, 248, 255), width=4)
    d.ellipse((28, 48, 36, 56), fill=(56, 189, 248, 255))
    return img


def start_tray():
    try:
        import pystray

        menu = pystray.Menu(
            pystray.MenuItem("Afficher l'adresse", lambda icon, item: ui_queue.put(("show", None)), default=True),
            pystray.MenuItem("Quitter", lambda icon, item: ui_queue.put(("quit", None))),
        )
        icon = pystray.Icon(APP_NAME, make_tray_image(), "Remota", menu)
        threading.Thread(target=icon.run, daemon=True).start()
        runtime["tray"] = icon
        return icon
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Accès distant (4G) : tunnel Cloudflare gratuit + relais Worker
# ---------------------------------------------------------------------------

CLOUDFLARED_URL = "https://github.com/cloudflare/cloudflared/releases/latest/download/cloudflared-windows-amd64.exe"
TUNNEL_URL_RE = re.compile(r"https://([a-z0-9-]+)\.trycloudflare\.com")
CREATE_NO_WINDOW = 0x08000000

tunnel_state = {"proc": None, "stop": True, "url": "", "generation": 0}
_job_handle = None


def cloudflared_path() -> str:
    return os.path.join(os.path.dirname(get_config_path()), "cloudflared.exe")


def ensure_cloudflared() -> str:
    path = cloudflared_path()
    if os.path.exists(path) and os.path.getsize(path) > 1000000:
        return path
    ui_queue.put(("remote_status", "Téléchargement de cloudflared..."))
    import urllib.request

    tmp = path + ".tmp"
    req = urllib.request.Request(CLOUDFLARED_URL, headers={"User-Agent": "Remota/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r, open(tmp, "wb") as f:
        while True:
            chunk = r.read(1 << 16)
            if not chunk:
                break
            f.write(chunk)
    os.replace(tmp, path)
    return path


def _assign_to_job(proc):
    """Windows : cloudflared est arrêté automatiquement si le serveur disparaît."""
    global _job_handle
    if sys.platform != "win32":
        return
    try:
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)

        class BASIC(ctypes.Structure):
            _fields_ = [
                ("PerProcessUserTimeLimit", ctypes.c_int64),
                ("PerJobUserTimeLimit", ctypes.c_int64),
                ("LimitFlags", ctypes.c_uint32),
                ("MinimumWorkingSetSize", ctypes.c_size_t),
                ("MaximumWorkingSetSize", ctypes.c_size_t),
                ("ActiveProcessLimit", ctypes.c_uint32),
                ("Affinity", ctypes.c_size_t),
                ("PriorityClass", ctypes.c_uint32),
                ("SchedulingClass", ctypes.c_uint32),
            ]

        class IO(ctypes.Structure):
            _fields_ = [(n, ctypes.c_uint64) for n in (
                "ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
                "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

        class EXT(ctypes.Structure):
            _fields_ = [
                ("BasicLimitInformation", BASIC),
                ("IoInfo", IO),
                ("ProcessMemoryLimit", ctypes.c_size_t),
                ("JobMemoryLimit", ctypes.c_size_t),
                ("PeakProcessMemoryUsed", ctypes.c_size_t),
                ("PeakJobMemoryUsed", ctypes.c_size_t),
            ]

        kernel32.CreateJobObjectW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p]
        kernel32.CreateJobObjectW.restype = ctypes.c_void_p
        kernel32.SetInformationJobObject.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_uint32]
        kernel32.SetInformationJobObject.restype = ctypes.c_int
        kernel32.AssignProcessToJobObject.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        kernel32.AssignProcessToJobObject.restype = ctypes.c_int

        if _job_handle is None:
            job = kernel32.CreateJobObjectW(None, None)
            info = EXT()
            info.BasicLimitInformation.LimitFlags = 0x2000  # KILL_ON_JOB_CLOSE
            kernel32.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info))
            _job_handle = job
        kernel32.AssignProcessToJobObject(_job_handle, int(proc._handle))
    except Exception:
        pass


def register_with_relay(tunnel_url: str) -> bool:
    if not RELAY_URL:
        ui_queue.put(("remote_status", "relay_url manquant dans la configuration"))
        return False
    import urllib.error
    import urllib.request

    body = json.dumps({"url": tunnel_url}).encode("utf-8")
    for attempt in range(5):
        try:
            req = urllib.request.Request(
                RELAY_URL + "/_relay/register",
                data=body,
                method="POST",
                headers={
                    "Content-Type": "application/json",
                    "Authorization": "Bearer " + RELAY_SECRET,
                    "User-Agent": "Remota/1.0",
                },
            )
            with urllib.request.urlopen(req, timeout=15) as r:
                if 200 <= r.status < 300:
                    return True
        except urllib.error.HTTPError as e:
            if e.code == 401:
                ui_queue.put(("remote_status", "Secret refusé : il diffère de celui saisi dans le Worker"))
                return False
            if e.code == 503:
                ui_queue.put(("remote_status", "Le Worker n'a pas encore de RELAY_SECRET : saisis-le dans Workers Studio"))
                return False
        except Exception:
            pass
        time.sleep(3 * (attempt + 1))
    ui_queue.put(("remote_status", "Impossible de joindre le Worker (vérifie relay_url et Internet)"))
    return False


def _register_and_report(url: str):
    if register_with_relay(url):
        ui_queue.put(("remote_status", f"Actif : {RELAY_URL}"))


def clear_relay():
    if not RELAY_URL:
        return
    try:
        import urllib.request

        req = urllib.request.Request(
            RELAY_URL + "/_relay/clear",
            method="DELETE",
            headers={"Authorization": "Bearer " + RELAY_SECRET, "User-Agent": "Remota/1.0"},
        )
        urllib.request.urlopen(req, timeout=4).close()
    except Exception:
        pass


def tunnel_manager(port: int, generation: int):
    def alive() -> bool:
        return (not tunnel_state["stop"]) and tunnel_state["generation"] == generation

    while alive():
        try:
            exe = ensure_cloudflared()
        except Exception:
            ui_queue.put((
                "remote_status",
                "Téléchargement de cloudflared impossible : place cloudflared.exe dans " + os.path.dirname(get_config_path()),
            ))
            for _ in range(30):
                if not alive():
                    return
                time.sleep(1)
            continue

        ui_queue.put(("remote_status", "Démarrage du tunnel..."))
        try:
            proc = subprocess.Popen(
                [exe, "tunnel", "--url", f"http://127.0.0.1:{port}", "--no-autoupdate"],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                text=True,
                encoding="utf-8",
                errors="replace",
                creationflags=CREATE_NO_WINDOW if sys.platform == "win32" else 0,
            )
        except Exception:
            ui_queue.put(("remote_status", "Impossible de lancer cloudflared"))
            time.sleep(15)
            continue

        tunnel_state["proc"] = proc
        _assign_to_job(proc)

        found = False
        try:
            for line in proc.stdout:
                if not alive():
                    break
                if not found:
                    m = TUNNEL_URL_RE.search(line)
                    if m and m.group(1) != "api":
                        found = True
                        tunnel_state["url"] = m.group(0)
                        ui_queue.put(("remote_status", "Tunnel prêt, enregistrement auprès du relais..."))
                        threading.Thread(target=_register_and_report, args=(m.group(0),), daemon=True).start()
        except Exception:
            pass

        try:
            proc.terminate()
        except Exception:
            pass
        tunnel_state["proc"] = None
        tunnel_state["url"] = ""

        if not alive():
            return
        ui_queue.put(("remote_status", "Tunnel interrompu, nouvelle tentative..."))
        time.sleep(5)


def start_tunnel(port: int):
    tunnel_state["stop"] = False
    tunnel_state["generation"] += 1
    threading.Thread(target=tunnel_manager, args=(port, tunnel_state["generation"]), daemon=True).start()


def stop_tunnel():
    tunnel_state["stop"] = True
    tunnel_state["generation"] += 1
    proc = tunnel_state.get("proc")
    if proc is not None:
        try:
            proc.terminate()
        except Exception:
            pass
    tunnel_state["url"] = ""


def set_remote_enabled(enabled: bool):
    remote_state["enabled"] = bool(enabled)
    config["remote_enabled"] = bool(enabled)
    save_config()
    if enabled:
        start_tunnel(runtime.get("port", DEFAULT_PORT))
    else:
        stop_tunnel()
        threading.Thread(target=clear_relay, daemon=True).start()


def make_qr_photo(text: str, box_size: int = 5):
    try:
        import qrcode
        from PIL import ImageTk

        qr = qrcode.QRCode(box_size=box_size, border=2)
        qr.add_data(text)
        qr.make(fit=True)
        raw = qr.make_image(fill_color="black", back_color="white")
        pil_img = raw.get_image() if hasattr(raw, "get_image") else raw
        return ImageTk.PhotoImage(pil_img.convert("RGB"))
    except Exception:
        return None


# ---------------------------------------------------------------------------
# Fenêtre (adresse, QR code, PIN) + boucle principale
# ---------------------------------------------------------------------------

def run_server(port: int):
    socketio.run(app, host="0.0.0.0", port=port, allow_unsafe_werkzeug=True)


class HaloOverlay:
    """Anneau coloré qui suit la souris, par-dessus tout l'écran (visible sur le data show).
    Fenêtre transparente, au premier plan, sans prise de focus et traversée par les clics."""

    TRANSPARENT = "#010203"

    def __init__(self, root):
        self.root = root
        self.win = None
        self.size = 0
        self.enabled = False
        self.job = None

    def configure(self, enabled: bool, size: int):
        self.enabled = bool(enabled)
        if self.job is not None:
            try:
                self.root.after_cancel(self.job)
            except Exception:
                pass
            self.job = None
        if not self.enabled:
            self._destroy()
            return
        if self.win is None or size != self.size:
            self._build(size)
        self._tick()

    def _destroy(self):
        if self.win is not None:
            try:
                self.win.destroy()
            except Exception:
                pass
        self.win = None
        self.size = 0

    def _build(self, size: int):
        self._destroy()
        try:
            win = tk.Toplevel(self.root)
            win.overrideredirect(True)
            win.attributes("-topmost", True)
            win.attributes("-transparentcolor", self.TRANSPARENT)
            win.attributes("-alpha", 0.9)
            win.configure(bg=self.TRANSPARENT)
            canvas = tk.Canvas(win, width=size, height=size, bg=self.TRANSPARENT, highlightthickness=0)
            canvas.pack()
            thick = max(4, size // 12)
            edge = 2
            canvas.create_oval(edge, edge, size - edge, size - edge, outline="#111111", width=thick + 4)
            canvas.create_oval(edge + 2, edge + 2, size - edge - 2, size - edge - 2, outline="#fbbf24", width=thick)
            win.geometry(f"{size}x{size}+0+0")
            win.update_idletasks()
            self._click_through(win)
            self.win = win
            self.size = size
        except Exception:
            self.win = None
            self.size = 0

    @staticmethod
    def _click_through(win):
        try:
            user32 = ctypes.windll.user32
            hwnd = user32.GetParent(win.winfo_id()) or win.winfo_id()
            gwl_exstyle = -20
            style = user32.GetWindowLongW(hwnd, gwl_exstyle)
            # LAYERED | TRANSPARENT (clics traversants) | TOOLWINDOW | NOACTIVATE
            style |= 0x00080000 | 0x00000020 | 0x00000080 | 0x08000000
            user32.SetWindowLongW(hwnd, gwl_exstyle, style)
        except Exception:
            pass

    def _tick(self):
        if not self.enabled or self.win is None:
            return
        try:
            point = ctypes.wintypes.POINT()
            ctypes.windll.user32.GetCursorPos(ctypes.byref(point))
            half = self.size // 2
            self.win.geometry(f"{self.size}x{self.size}+{point.x - half}+{point.y - half}")
        except Exception:
            pass
        self.job = self.root.after(25, self._tick)


def run_ui(url: str, pin: str, start_hidden: bool):
    root = tk.Tk()
    root.title("Remota")
    halo = HaloOverlay(root)
    window_icon = get_app_icon()
    if window_icon is not None:
        try:
            from PIL import ImageTk
            root._icon_ref = ImageTk.PhotoImage(window_icon.resize((64, 64)))
            root.iconphoto(True, root._icon_ref)
        except Exception:
            pass
    root.resizable(False, False)
    root.attributes("-topmost", True)

    login_url = f"{url}/#pin={pin}"

    tk.Label(
        root,
        text="Serveur actif. Scanne le QR code avec ton téléphone\nou ouvre cette adresse :",
        font=("Segoe UI", 10),
        pady=8,
        justify="center",
    ).pack(padx=14)

    qr_label = tk.Label(root)
    qr_label.pack()
    qr_photo = make_qr_photo(login_url)
    if qr_photo is not None:
        qr_label.configure(image=qr_photo)
        qr_label.image = qr_photo
    else:
        qr_label.configure(text="(QR code indisponible)", fg="gray")

    entry = tk.Entry(root, font=("Segoe UI", 11, "bold"), justify="center", width=34)
    entry.insert(0, url)
    entry.configure(state="readonly")
    entry.pack(pady=4)

    mdns_var = tk.StringVar(value="")
    tk.Label(root, textvariable=mdns_var, font=("Segoe UI", 9), fg="gray").pack()

    tk.Label(root, text=f"Code PIN : {pin}", font=("Segoe UI", 12, "bold"), pady=4).pack()
    tk.Label(
        root,
        text="Le QR code se connecte tout seul. Sinon, saisis le PIN une fois sur le téléphone.",
        font=("Segoe UI", 8),
        fg="gray",
    ).pack(padx=10)

    status_var = tk.StringVar(value="")
    tk.Label(root, textvariable=status_var, font=("Segoe UI", 9), fg="green").pack()

    def copy_url():
        root.clipboard_clear()
        root.clipboard_append(url)
        root.update()
        status_var.set("Copié dans le presse-papier !")

    def hide_window():
        root.withdraw()

    def show_window():
        root.deiconify()
        root.lift()
        root.attributes("-topmost", True)

    def quit_app():
        set_left_hold(False)
        if remote_state["enabled"]:
            clear_relay()
        stop_tunnel()
        for fn in (runtime.get("mdns_stop"),):
            if fn:
                try:
                    fn()
                except Exception:
                    pass
        tray_icon = runtime.get("tray")
        if tray_icon is not None:
            try:
                tray_icon.stop()
            except Exception:
                pass
        os._exit(0)

    def open_config():
        try:
            os.startfile(get_config_path())  # type: ignore[attr-defined]
        except Exception:
            status_var.set("Fichier : " + get_config_path())

    remote_status_var = tk.StringVar(value="Démarrage..." if remote_state["enabled"] else "Désactivé")
    remote_win = {"w": None}

    def open_remote_window():
        existing = remote_win["w"]
        if existing is not None and existing.winfo_exists():
            existing.deiconify()
            existing.lift()
            return

        win = tk.Toplevel(root)
        remote_win["w"] = win
        win.title("Remota · Accès distant (4G)")
        win.resizable(False, False)
        win.attributes("-topmost", True)

        tk.Label(
            win,
            text="Accès depuis Internet (gratuit) via Cloudflare",
            font=("Segoe UI", 10, "bold"),
            pady=8,
        ).pack(padx=14)

        enabled_var = tk.BooleanVar(value=remote_state["enabled"])

        def toggle_remote():
            set_remote_enabled(enabled_var.get())
            remote_status_var.set("Démarrage..." if enabled_var.get() else "Désactivé")

        tk.Checkbutton(win, text="Activer l'accès distant", variable=enabled_var, command=toggle_remote).pack()
        tk.Label(
            win,
            textvariable=remote_status_var,
            font=("Segoe UI", 9),
            fg="green",
            wraplength=380,
            justify="center",
        ).pack(pady=4, padx=10)

        if not RELAY_URL:
            tk.Label(
                win,
                text="Renseigne « relay_url » (adresse du Worker) dans la configuration.",
                fg="red",
                wraplength=380,
            ).pack(pady=6)
        else:
            remote_photo = make_qr_photo(f"{RELAY_URL}/#pin={REMOTE_PIN}")
            remote_qr = tk.Label(win)
            remote_qr.pack()
            if remote_photo is not None:
                remote_qr.configure(image=remote_photo)
                remote_qr.image = remote_photo
            else:
                remote_qr.configure(text="(QR code indisponible)", fg="gray")
            remote_entry = tk.Entry(win, font=("Segoe UI", 10, "bold"), justify="center", width=46)
            remote_entry.insert(0, RELAY_URL)
            remote_entry.configure(state="readonly")
            remote_entry.pack(pady=4, padx=10)
            tk.Label(win, text=f"Code PIN distant : {REMOTE_PIN}", font=("Segoe UI", 12, "bold"), pady=4).pack()

        copy_var = tk.StringVar(value="")

        def copy_text(value, message):
            root.clipboard_clear()
            root.clipboard_append(value)
            root.update()
            copy_var.set(message)

        frame = tk.Frame(win)
        frame.pack(pady=6)
        tk.Button(
            frame, text="Copier l'adresse", width=16,
            command=lambda: copy_text(RELAY_URL, "Adresse copiée"),
        ).pack(side="left", padx=4)
        tk.Button(
            frame, text="Copier le secret du relais", width=24,
            command=lambda: copy_text(RELAY_SECRET, "Secret copié : colle-le dans Workers Studio > Secrets > RELAY_SECRET"),
        ).pack(side="left", padx=4)
        tk.Label(win, textvariable=copy_var, font=("Segoe UI", 9), fg="gray", wraplength=380).pack(pady=(0, 10), padx=10)

    tray = start_tray()

    btn_frame = tk.Frame(root)
    btn_frame.pack(pady=6)
    tk.Button(btn_frame, text="Copier l'adresse", command=copy_url, width=15).pack(side="left", padx=4)
    tk.Button(
        btn_frame,
        text="Masquer" if tray else "Fermer",
        command=hide_window,
        width=9,
    ).pack(side="left", padx=4)
    tk.Button(btn_frame, text="Quitter", command=quit_app, width=9).pack(side="left", padx=4)

    options_frame = tk.Frame(root)
    options_frame.pack(pady=(0, 10))

    autostart_var = tk.BooleanVar(value=is_autostart())

    def toggle_autostart():
        if not set_autostart(autostart_var.get()):
            autostart_var.set(is_autostart())
            status_var.set("Démarrage Windows indisponible")

    auto_check = tk.Checkbutton(
        options_frame,
        text="Lancer avec Windows",
        variable=autostart_var,
        command=toggle_autostart,
    )
    auto_check.pack(side="left", padx=6)
    if not autostart_available():
        auto_check.configure(state="disabled")

    tk.Button(options_frame, text="Configuration", command=open_config, width=14).pack(side="left", padx=6)

    tk.Button(root, text="Accès distant (4G)", command=open_remote_window, width=24).pack(pady=(0, 10))

    def poll():
        try:
            while True:
                msg, data = ui_queue.get_nowait()
                if msg == "show":
                    show_window()
                elif msg == "remote_status":
                    remote_status_var.set(str(data))
                elif msg == "mdns":
                    mdns_var.set(f"ou {data}")
                elif msg == "halo":
                    halo.configure(data.get("enabled", False), data.get("size", 80))
                elif msg == "quit":
                    quit_app()
        except queue.Empty:
            pass
        root.after(200, poll)

    root.protocol("WM_DELETE_WINDOW", hide_window)
    if start_hidden and tray:
        root.withdraw()
    root.after(200, poll)
    root.mainloop()


if __name__ == "__main__":
    if not acquire_single_instance():
        notify_root = tk.Tk()
        notify_root.withdraw()
        notify_root.attributes("-topmost", True)
        messagebox.showinfo(
            "Remota",
            "Une instance du serveur est déjà en cours d'exécution.",
        )
        notify_root.destroy()
        sys.exit(0)

    migrate_autostart()

    try:
        preferred_port = int(config.get("port") or DEFAULT_PORT)
    except (TypeError, ValueError):
        preferred_port = DEFAULT_PORT
    port = pick_port(preferred_port)

    runtime["port"] = port
    threading.Thread(target=run_server, args=(port,), daemon=True).start()
    if remote_state["enabled"]:
        start_tunnel(port)

    threading.Thread(target=download_socketio_client, daemon=True).start()

    ip = get_local_ip()
    threading.Thread(target=start_mdns, args=(ip, port), daemon=True).start()

    run_ui(f"http://{ip}:{port}", PIN, start_hidden="--minimized" in sys.argv)