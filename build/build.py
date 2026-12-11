import ast
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path


def fail(message):
    # Remonte l'erreur jusqu'au bouton "Copier l'erreur pour l'IA"
    print(message)
    print("::error::" + message.replace("%", "%25").replace("\r", "").replace("\n", "%0A"))
    sys.exit(1)


def run(title, cmd):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace")
    print(proc.stdout)
    if proc.returncode != 0:
        fail(title + " :\n" + "\n".join(proc.stdout.splitlines()[-30:]))


src = Path("build")
cfg = json.loads((src / "config.json").read_text(encoding="utf-8"))
code = (src / "app.py").read_text(encoding="utf-8")
html = (src / "page.html").read_text(encoding="utf-8")
code = code.replace("{{HTML_PAGE}}", repr(html))
Path("app_to_build.py").write_text(code, encoding="utf-8")

# 1. Syntaxe
try:
    tree = ast.parse(code, "app.py")
    compile(code, "app.py", "exec")
except SyntaxError as error:
    fail(f"Erreur de syntaxe Python, ligne {error.lineno} : {error.msg}\n{error.text or ''}")

# 2. Bibliothèques
run("Installation des bibliothèques impossible",
    [sys.executable, "-m", "pip", "install", "pyinstaller", "pillow", "-r", str(src / "requirements.txt")])

# 3. Imports principaux (ceux placés dans un try ne sont pas vérifiés)
modules = set()
for node in tree.body:
    if isinstance(node, ast.Import):
        modules.update(alias.name.split(".")[0] for alias in node.names)
    elif isinstance(node, ast.ImportFrom) and node.level == 0:
        modules.add(node.module.split(".")[0])
check = ("import importlib.util, sys; "
         "print(','.join(m for m in sys.argv[1:] if m not in sys.builtin_module_names "
         "and importlib.util.find_spec(m) is None))")
missing = subprocess.run([sys.executable, "-c", check, *sorted(modules)],
                         capture_output=True, text=True).stdout.strip()
if missing:
    fail("Modules introuvables : " + missing + "\nAjoute le bon paquet pip dans BIBLIOTHEQUES, "
         "ou mets tout le code dans un seul fichier Python.")

# 4. Compilation
name = cfg["name"]
cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--name", name]
if cfg["onefile"]:
    cmd.append("--onefile")
if cfg["windowed"]:
    cmd.append("--windowed")
if cfg["icon"]:
    # Convertit l'image en vrai fichier .ico
    from PIL import Image
    icon = Path("icon_ok.ico").resolve()
    Image.open(src / "icon.ico").convert("RGBA").resize((256, 256)).save(icon)
    cmd += ["--icon", str(icon)]
for module in cfg["hidden"].split(","):
    if module.strip():
        cmd += ["--hidden-import", module.strip()]
if cfg.get("files") or cfg["icon"]:
    # Seuls les fichiers choisis cette fois sont embarqués
    bundle = Path("fichiers").resolve()
    bundle.mkdir(exist_ok=True)
    for filename in cfg.get("files", []):
        shutil.copy(src / "files" / filename, bundle / filename)
    if cfg["icon"] and not (bundle / "icon.png").exists():
        # L'icône choisie est aussi disponible dans le programme : fichiers/icon.png
        from PIL import Image
        Image.open(src / "icon.ico").convert("RGBA").save(bundle / "icon.png")
    cmd += ["--add-data", f"{bundle}{os.pathsep}fichiers"]
cmd += shlex.split(cfg["extra"])
cmd.append("app_to_build.py")
run("Erreur PyInstaller", cmd)

out = Path("out")
out.mkdir(exist_ok=True)
if cfg["onefile"]:
    shutil.copy(Path("dist") / f"{name}.exe", out)
else:
    shutil.make_archive(str(out / name), "zip", "dist", name)
