#!/usr/bin/env python3
"""Enregistrement durable d'un kernelspec Python (#23997).

Origine -- review `[Hermes]` de #23941 : le kernelspec `coursia-canonical`
avait ete enregistre dans la config Jupyter utilisateur avec un `argv[0]`
pointant dans un scratchpad de session. Un tel noyau fonctionne le jour de sa
creation et meurt au nettoyage du scratchpad.

Le detecteur (`check_kernelspec_temp_paths.py`, meme dossier) mesure la
classe sur un poste, apres coup, et son dernier mot est « reenregistrer le
noyau sur un interpreteur durable ». Cet organe est CE geste : il ecrit la
definition avec un interpreteur durable, et refuse d'en ecrire une autre.

    python scripts/notebook_tools/register_python_kernelspec.py NOM INTERPRETEUR

    python scripts/notebook_tools/register_python_kernelspec.py \
        coursia-canonical "%USERPROFILE%\\.conda\\envs\\coursia-canonical\\python.exe"

CE QU'IL ECRIT
--------------
Un seul fichier : `<dossier>/<NOM>/kernel.json`, dans le dossier utilisateur
de Jupyter (`%APPDATA%\\jupyter\\kernels` sous Windows,
`~/Library/Jupyter/kernels` sous macOS, `~/.local/share/jupyter/kernels` sous
Linux ; `JUPYTER_DATA_DIR` passe avant ces trois-la -- la cible de
`jupyter kernelspec install --user`), avec

    {"argv": [INTERPRETEUR, "-m", "ipykernel_launcher", "-f", "{connection_file}"],
     "display_name": NOM, "language": "python"}

CE QU'IL REFUSE, TOUJOURS AVANT ECRITURE (rien n'est touche)
-----------------------------------------------------------
1. `argv[0]-ephemere` (rc 1) -- le sujet de #23997 : l'interpreteur est sous
   une racine temporaire (`%TEMP%`, `/tmp`, `/var/tmp`, `/dev/shm`), sous un
   `scratchpad` de session, ou sous un `.tmp` de depot. Le predicat est celui
   du detecteur (`classify_interpreter`, `temp_roots`), mesure sur la machine
   qui enregistre : la machine qui ecrit la definition est celle qui la vit.
2. Incident (rc 2) : nom invalide, interpreteur non absolu (une commande nue
   telle que `python` se resout par `PATH` au demarrage du noyau, pas a
   l'enregistrement -- la definition serait celle d'un autre poste),
   interpreteur absent, `ipykernel` non importable dans l'interpreteur cible
   (sonde mesuree, sauf `--skip-kernel-check`), definition existante d'une
   autre langage, dossier de kernelspec non inscriptible.

Si une definition Python du meme nom existe deja, elle est SAUVEGARDEE octet
pour octet a cote (`kernel.json.bak-<horodatage UTC>`) avant d'etre
remplacee. L'ecriture est atomique (fichier temporaire du meme dossier, puis
renommage) et la definition est relue : une definition relue que le detecteur
refuserait est replacee par sa sauvegarde (ou mise a cote, si elle vient
d'etre creee) et le passage rend 2. Rien n'est jamais supprime.

Usage en test : `--kernelspec-dir` designe un autre dossier de kernelspecs ;
`--temp-root` ajoute une racine temporaire a refuser (repetable), comme au
detecteur.

Codes de sortie : 0 ecrit (ou « aurait ecrit » sous `--dry-run`), 1 refuse
(`argv[0]` ephemere), 2 incident -- un incident n'est pas un quitus.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

if __package__:  # pragma: no cover - chemin d'import en paquet
    from .check_kernelspec_temp_paths import classify_interpreter, temp_roots
else:  # chemin d'import direct (outillage)
    from check_kernelspec_temp_paths import classify_interpreter, temp_roots

RC_WRITTEN = 0
RC_REFUSED = 1
RC_INCIDENT = 2

#: Nom d'un kernelspec : un nom de dossier, sans separateur ni point initial.
KERNEL_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
#: Le depot suit ses definitions avec un seul espace d'indentation
#: (`scripts/kernels/*/kernel.json`) ; la definition ecrite fait de meme.
JSON_INDENT = 1
BACKUP_PREFIX = "kernel.json.bak-"
REJECTED_SUFFIX = ".rejected-"
KERNEL_CHECK_TIMEOUT = 60.0

#: Verdicts du compte rendu.
ACTION_ECRIT = "ecrit"
ACTION_AURAIT_ECRIT = "aurait-ecrit"
ACTION_DEJA_CONFORME = "deja-conforme"
ACTION_REFUSE = "refuse"
ACTION_INCIDENT = "incident"

REFUS_EPHEMERE = "argv[0]-ephemere"
INCIDENT_NOM = "nom-invalide"
INCIDENT_NON_ABSOLU = "interpreteur-non-absolu"
INCIDENT_ABSENT = "interpreteur-absent"
INCIDENT_ILLISIBLE = "definition-existante-illisible"
INCIDENT_AUTRE_LANGAGE = "definition-existante-autre-langage"
INCIDENT_IPYKERNEL = "ipykernel-non-importable"
INCIDENT_SONDE = "sonde-ipykernel-non-verifiable"
INCIDENT_ECRITURE = "ecriture-impossible"
INCIDENT_POST_CONDITION = "definition-relue-refusee-par-le-detecteur"

DETECTOR = "scripts/notebook_tools/check_kernelspec_temp_paths.py"


def user_kernelspec_dir() -> Path:
    """Dossier utilisateur des kernelspecs (cible de `jupyter kernelspec install --user`).

    Meme ordre que `jupyter_core.paths.jupyter_data_dir` : `JUPYTER_DATA_DIR`
    designe deja le dossier de Jupyter, on n'y ajoute donc pas `jupyter` ;
    macOS ne lit pas `~/.local/share`.
    """
    if os.environ.get("JUPYTER_DATA_DIR"):
        return Path(os.environ["JUPYTER_DATA_DIR"]) / "kernels"
    if os.name == "nt":
        appdata = os.environ.get("APPDATA")
        if not appdata:
            raise OSError("%APPDATA% absent : dossier utilisateur Jupyter indetermine")
        return Path(appdata) / "jupyter" / "kernels"
    if sys.platform == "darwin":
        return Path(os.path.expanduser("~")) / "Library" / "Jupyter" / "kernels"
    data = (os.environ.get("XDG_DATA_HOME")
            or os.path.join(os.path.expanduser("~"), ".local", "share"))
    return Path(data) / "jupyter" / "kernels"


def build_spec(name: str, interpreter: str, display_name: str = "") -> dict:
    """La definition ecrite : l'interpreteur, puis le lanceur de noyau standard."""
    return {
        "argv": [interpreter, "-m", "ipykernel_launcher", "-f", "{connection_file}"],
        "display_name": display_name or name,
        "language": "python",
    }


def probe_ipykernel(interpreter: str, timeout: float = KERNEL_CHECK_TIMEOUT) -> str | None:
    """Raison d'incident si l'interpreteur ne sait pas lancer un noyau, sinon None.

    Le detecteur ne lance pas `ipykernel` (un interpreteur durable dont les
    dependances manquent passe ce garde et echoue a l'execution) : la sonde
    est mesuree ici, avant d'ecrire une definition qui ne demarrerait pas.
    """
    try:
        done = subprocess.run(
            [interpreter, "-c", "import ipykernel, IPython"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=timeout, check=False)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return f"{INCIDENT_SONDE} ({exc})"
    if done.returncode != 0:
        lines = (done.stderr or done.stdout).strip().splitlines()
        detail = lines[-1][:200] if lines else f"rc={done.returncode}"
        return f"{INCIDENT_IPYKERNEL} ({detail})"
    return None


def is_python_definition(spec: object) -> bool:
    """Une definition existante n'est remplacee que si elle declare Python.

    Une definition sans `language` n'est pas tranchee : remplacer un noyau
    d'une autre chaine par un noyau Python sous le meme nom est une decision
    du proprietaire du poste, pas de cet organe.
    """
    if not isinstance(spec, dict):
        return False
    return str(spec.get("language", "")).lower() == "python"


def _stamp() -> str:
    return datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def _sibling(kernel_json: Path, prefix: str, suffix: str = "") -> Path:
    """Un chemin voisin qui n'existe pas encore : jamais deux sauvegardes confondues."""
    candidate = kernel_json.with_name(f"{kernel_json.name}{prefix}{_stamp()}{suffix}")
    index = 1
    while candidate.exists():
        index += 1
        candidate = kernel_json.with_name(
            f"{kernel_json.name}{prefix}{_stamp()}-{index}{suffix}")
    return candidate


def write_atomically(target: Path, payload: bytes) -> None:
    """Ecrit par renommage : le dossier ne voit jamais un `kernel.json` a moitie."""
    target.parent.mkdir(parents=True, exist_ok=True)
    staged = target.with_name(f"{target.name}.new-{os.getpid()}")
    staged.write_bytes(payload)
    os.replace(staged, target)


def post_condition(kernel_json: Path, roots: list[str]) -> str | None:
    """Relit la definition ecrite ; rend la raison d'incident, ou None."""
    try:
        spec = json.loads(kernel_json.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        return f"definition-relue-illisible ({exc})"
    argv = spec.get("argv") if isinstance(spec, dict) else None
    if not (isinstance(argv, list) and argv and isinstance(argv[0], str)):
        return "definition-relue-sans-argv"
    reason = classify_interpreter(argv[0], roots)
    return f"{INCIDENT_POST_CONDITION} ({reason})" if reason else None


def register(
    name: str,
    interpreter: str,
    kernelspec_dir: Path,
    *,
    display_name: str = "",
    extra_roots: list[str] | None = None,
    dry_run: bool = False,
    skip_kernel_check: bool = False,
) -> tuple[int, dict]:
    """Le geste complet ; rend (code de sortie, compte rendu)."""
    kernel_json = Path(kernelspec_dir) / name / "kernel.json"
    report: dict = {
        "kernel": name,
        "path": str(kernel_json),
        "argv0": interpreter,
        "backup": None,
        "reason": None,
    }

    def outcome(action: str, code: int, reason: str | None = None) -> tuple[int, dict]:
        report["action"] = action
        report["reason"] = reason
        return code, report

    if not KERNEL_NAME.fullmatch(name):
        return outcome(ACTION_INCIDENT, RC_INCIDENT, INCIDENT_NOM)

    expanded = os.path.normpath(os.path.expandvars(os.path.expanduser(interpreter)))
    report["argv0"] = expanded
    roots = temp_roots(extra_roots)
    reason = classify_interpreter(expanded, roots)
    if reason:
        return outcome(ACTION_REFUSE, RC_REFUSED, f"{REFUS_EPHEMERE} ({reason})")
    if not os.path.isabs(expanded):
        return outcome(ACTION_INCIDENT, RC_INCIDENT, INCIDENT_NON_ABSOLU)
    if not os.path.isfile(expanded):
        return outcome(ACTION_INCIDENT, RC_INCIDENT, INCIDENT_ABSENT)

    previous: bytes | None = None
    existing: object = None
    backup: Path | None = None
    if kernel_json.exists():
        try:
            previous = kernel_json.read_bytes()
        except OSError as exc:
            return outcome(ACTION_INCIDENT, RC_INCIDENT, f"{INCIDENT_ILLISIBLE} ({exc})")
        try:
            existing = json.loads(previous.decode("utf-8"))
        except (UnicodeDecodeError, ValueError) as exc:
            return outcome(
                ACTION_INCIDENT, RC_INCIDENT, f"{INCIDENT_ILLISIBLE} ({exc})")
        if not is_python_definition(existing):
            return outcome(ACTION_INCIDENT, RC_INCIDENT, INCIDENT_AUTRE_LANGAGE)

    spec = build_spec(name, expanded, display_name)
    if existing == spec:
        # Rejouer l'enregistrement sur la meme definition ne cree pas une
        # sauvegarde : l'operation est idempotente.
        return outcome(ACTION_DEJA_CONFORME, RC_WRITTEN)

    if not skip_kernel_check:
        incident = probe_ipykernel(expanded)
        if incident:
            return outcome(ACTION_INCIDENT, RC_INCIDENT, incident)

    if previous is not None:
        backup = _sibling(kernel_json, ".bak-")
        report["backup"] = str(backup)
    if dry_run:
        return outcome(ACTION_AURAIT_ECRIT, RC_WRITTEN)

    payload = (json.dumps(spec, indent=JSON_INDENT, ensure_ascii=False) + "\n").encode("utf-8")
    try:
        if backup is not None and previous is not None:
            backup.write_bytes(previous)
            if backup.read_bytes() != previous:
                return outcome(
                    ACTION_INCIDENT, RC_INCIDENT,
                    f"{INCIDENT_ECRITURE} (sauvegarde non fidele : {backup})")
        write_atomically(kernel_json, payload)
    except OSError as exc:
        return outcome(ACTION_INCIDENT, RC_INCIDENT, f"{INCIDENT_ECRITURE} ({exc})")

    incident = post_condition(kernel_json, roots)
    if incident:
        try:
            if backup is not None and previous is not None:
                write_atomically(kernel_json, previous)
                incident += " ; definition precedente restauree"
            else:
                os.replace(kernel_json, _sibling(kernel_json, REJECTED_SUFFIX))
                incident += " ; definition creee mise de cote"
        except OSError as exc:  # pragma: no cover - restoration elle-meme impossible
            incident += f" ; restauration en echec ({exc})"
        return outcome(ACTION_INCIDENT, RC_INCIDENT, incident)
    return outcome(ACTION_ECRIT, RC_WRITTEN)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Enregistre un kernelspec Python sur un interpreteur durable "
                    "et refuse tout argv[0] sous un chemin temporaire (#23997).")
    parser.add_argument("nom", help="Nom du kernelspec (un nom de dossier).")
    parser.add_argument(
        "interpreteur",
        help="Chemin absolu, durable et existant de l'interpreteur Python "
             "(%%VAR%% et ~ sont resolus a l'enregistrement).")
    parser.add_argument(
        "--display-name", default="",
        help="Nom affiche du noyau (defaut : le nom du kernelspec).")
    parser.add_argument(
        "--kernelspec-dir",
        help="Dossier de kernelspecs cible au lieu du dossier utilisateur "
             "de Jupyter (usage en test).")
    parser.add_argument(
        "--temp-root", action="append", default=[],
        help="Racine temporaire supplementaire a refuser (repetable).")
    parser.add_argument(
        "--dry-run", action="store_true",
        help="Dit ce qui serait ecrit, sans rien ecrire.")
    parser.add_argument(
        "--skip-kernel-check", action="store_true",
        help="Ne sonde pas `import ipykernel` dans l'interpreteur cible.")
    parser.add_argument("--json", action="store_true", help="Sortie machine.")
    args = parser.parse_args(argv)

    try:
        kernelspec_dir = (Path(args.kernelspec_dir) if args.kernelspec_dir
                          else user_kernelspec_dir())
    except OSError as exc:
        print(f"INCIDENT {args.nom} : {exc} -- rien ecrit", file=sys.stderr)
        return RC_INCIDENT

    code, report = register(
        args.nom, args.interpreteur, kernelspec_dir,
        display_name=args.display_name, extra_roots=args.temp_root,
        dry_run=args.dry_run, skip_kernel_check=args.skip_kernel_check)
    action = report["action"]

    if args.json:
        print(json.dumps({"verdict": action.upper().replace("-", "_"), "rc": code, **report},
                         indent=2, ensure_ascii=False))
        return code

    check = f"python {DETECTOR}"
    if args.kernelspec_dir:
        check += f" --kernelspec-dir {args.kernelspec_dir}"
    if action == ACTION_ECRIT:
        print(f"ENREGISTRE {report['kernel']} -> {report['path']}")
        print(f"  argv[0] = {report['argv0']}")
        if report["backup"]:
            print(f"  sauvegarde de la definition precedente : {report['backup']}")
        print(f"Verifie : {check}")
    elif action == ACTION_DEJA_CONFORME:
        print(f"DEJA CONFORME {report['kernel']} -> {report['path']} (rien ecrit)")
        print(f"  argv[0] = {report['argv0']}")
        print(f"Verifie : {check}")
    elif action == ACTION_AURAIT_ECRIT:
        print(f"AURAIT ECRIT {report['kernel']} -> {report['path']} (rien ecrit)")
        print(f"  argv[0] = {report['argv0']}")
        if report["backup"]:
            print(f"  sauvegarde de la definition precedente : {report['backup']}")
        print(f"Verifie apres l'ecriture : {check}")
    elif action == ACTION_REFUSE:
        print(f"REFUSE {report['kernel']} : {report['reason']} -- rien ecrit")
        print(f"  argv[0] = {report['argv0']}")
        print("Un noyau enregistre sur un chemin temporaire meurt au premier "
              "nettoyage : choisir un interpreteur durable.")
    else:
        print(f"INCIDENT {report['kernel']} : {report['reason']} -- rien ecrit",
              file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())
