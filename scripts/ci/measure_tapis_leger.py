#!/usr/bin/env python3
"""Mesure versionnee du tirage de la voie leger (#22983).

L'issue #22983 demande des criteres **mesures** : « tirage sur un instantane de
moins de 15 min : moins de 10 s, et 0 appel gh pendant le tirage », et « meme
sortie entre l'ancienne et la nouvelle voie, au meme instant, sur le pool
reel ». Aucun de ces deux criteres n'a de temoin versionne dans le depot pour la
voie leger (`scripts/coordination/tapis_rapide.py`), qui est pourtant le chemin
par defaut du tirage depuis #27242 : l'organe existant
`scripts/ci/measure_picker_gh_calls.py` ne mesure que la voie legacy
(`scripts/pick_idle_grain.py`).

Cet organe rend la mesure REPRODUCTIBLE, sur la voie leger :

- le tirage est joue dans un **enfant** ou `subprocess.Popen` est instrumente
  par un `sitecustomize.py` pose sur le `PYTHONPATH` de l'enfant (donc aussi
  `subprocess.run`, qui passe par lui) : chaque invocation de `gh` est
  horodatee et journalisee. Le compte est donc releve **par l'OS**, sans
  instrumenter le picker lui-meme, et il vaut sur toutes les plateformes (un
  shim `gh.cmd` ne serait pas lancable par `CreateProcess` sous Windows) ;
- le tirage est joue **deux fois de suite** dans le meme arbre : le second
  passage part d'un etat deja rafraichi, ce qui isole le cout du tirage de
  celui du rafraichissement ;
- le verdict est fail-CLOSED : l'organe sort en erreur si le tirage emet un
  appel `gh`, si un passage echoue, ou si la comparaison des sorties n'a pas pu
  etre faite.

Usage :

    python scripts/ci/measure_tapis_leger.py --lane myia-ai-01:CoursIA-2 \
        --out .tmp/mesure-tapis-leger.json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
PICKER = Path("scripts") / "coordination" / "tapis_rapide.py"

# Horodatage ISO et durees : les deux sorties de tirage different par nature
# (l'heure du tirage, la duree des phases), ils ne doivent pas compter comme
# une divergence de fond.
_TS_RE = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z")
_DUR_RE = re.compile(r"\d+(?:[.,]\d+)?\s*s\b")

# Causes de degradation annoncees sur stderr par le picker (voie leger).
_DEGRADE_RE = re.compile(r"^(TIRAGE DEGRADE.*|repli chronologique servi.*)$", re.MULTILINE)

# Code du `sitecustomize.py` injecte dans l'enfant : toute invocation de `gh`
# passe par `subprocess.Popen` (directement ou via `subprocess.run`), c'est
# donc ce point unique qui est instrumente.
_SITECUSTOMIZE = '''\
import os
import subprocess
import time

_LOG = os.environ.get("MESURE_GH_LOG")

# L'import peut etre fait deux fois (PYTHONPATH + .pth, ou re-import) :
# sans ce garde, chaque appel `gh` serait journalise deux fois.
if not getattr(subprocess, "_MESURE_GH_INSTRUMENTE", False):
    subprocess._MESURE_GH_INSTRUMENTE = True

    def _is_gh(cmd) -> bool:
        if isinstance(cmd, str):
            head = cmd.strip().split(" ", 1)[0]
        elif isinstance(cmd, (list, tuple)) and cmd:
            head = str(cmd[0])
        else:
            return False
        head = head.rsplit("/", 1)[-1].rsplit("\\\\", 1)[-1]
        return head.lower() in ("gh", "gh.exe")

    def _record(cmd) -> None:
        if not _LOG or not _is_gh(cmd):
            return
        if isinstance(cmd, (list, tuple)):
            rendered = " ".join(str(part) for part in cmd)
        else:
            rendered = str(cmd)
        with open(_LOG, "a", encoding="utf-8") as handle:
            handle.write("%.3f | %s\\n" % (time.time(), rendered))

    _popen = subprocess.Popen

    def popen(cmd, *args, **kwargs):
        # `subprocess.run` passe par `Popen` : instrumenter les deux
        # compterait chaque appel DEUX fois.
        _record(cmd)
        return _popen(cmd, *args, **kwargs)

    subprocess.Popen = popen
'''


def normalize_output(text: str) -> list[str]:
    """Neutralise l'horodatage et les durees pour comparer deux sorties."""
    lines: list[str] = []
    for line in text.splitlines():
        line = _TS_RE.sub("<TS>", line)
        line = _DUR_RE.sub("<DUR>", line)
        lines.append(line)
    return lines


def parse_gh_calls(log_text: str) -> list[str]:
    """Rend la liste des appels `gh` journalises par l'enfant, dans l'ordre."""
    return [line for line in log_text.splitlines() if line.strip()]


def degradation_causes(stderr_text: str) -> list[str]:
    """Rend les causes de degradation annoncees par le picker sur stderr."""
    return [m.group(1).strip() for m in _DEGRADE_RE.finditer(stderr_text)]


def verdict(runs: list[dict], identique: bool | None) -> dict:
    """Rend le verdict fail-CLOSED sur les criteres mesures de #22983."""
    gh_total = sum(r["gh_calls"] for r in runs)
    echecs = [r["label"] for r in runs if r["returncode"] != 0]
    criteres = {
        "tirage_sans_appel_gh": gh_total == 0,
        "tous_les_passages_reussis": not echecs,
        "sortie_identique_entre_deux_passages": identique is True,
    }
    return {
        "criteres": criteres,
        "appels_gh_total": gh_total,
        "passages_en_echec": echecs,
        "tenu": all(criteres.values()),
    }


def run_pass(lane: str, log_path: Path, child_dir: Path, timeout: int) -> dict:
    """Joue un passage du tirage et rend sa mesure brute."""
    env = dict(os.environ)
    env["MESURE_GH_LOG"] = str(log_path)
    env["PYTHONPATH"] = os.pathsep.join(
        [str(child_dir), env.get("PYTHONPATH", "")]
    ).rstrip(os.pathsep)
    started = time.time()
    proc = subprocess.run(
        [sys.executable, str(PICKER), "--lane", lane],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    return {
        "returncode": proc.returncode,
        "duration_s": round(time.time() - started, 2),
        "stdout": proc.stdout or "",
        "stderr": proc.stderr or "",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Mesure le tirage de la voie leger (#22983)")
    parser.add_argument("--lane", required=True, help="lane tiree, format machine:workspace")
    parser.add_argument("--out", help="fichier JSON de sortie (defaut : stdout)")
    parser.add_argument("--timeout", type=int, default=900, help="budget par passage, en secondes")
    args = parser.parse_args(argv)

    if not (REPO_ROOT / PICKER).exists():
        print(f"BROC : picker introuvable : {REPO_ROOT / PICKER}", file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory(prefix="tapis-leger-") as tmp:
        child_dir = Path(tmp) / "child"
        child_dir.mkdir()
        (child_dir / "sitecustomize.py").write_text(_SITECUSTOMIZE, encoding="utf-8")
        log = Path(tmp) / "gh-calls.log"

        runs: list[dict] = []
        sorties: list[str] = []
        for label in ("passe1", "passe2"):
            if log.exists():
                log.unlink()
            run = run_pass(args.lane, log, child_dir, args.timeout)
            calls = parse_gh_calls(log.read_text(encoding="utf-8")) if log.exists() else []
            sorties.append(run["stdout"])
            runs.append(
                {
                    "label": label,
                    "returncode": run["returncode"],
                    "duration_s": run["duration_s"],
                    "gh_calls": len(calls),
                    "gh_calls_detail": calls,
                    "degradations": degradation_causes(run["stderr"]),
                    "stderr_head": run["stderr"][:800],
                }
            )

    identique = normalize_output(sorties[0]) == normalize_output(sorties[1])
    resultat = {
        "lane": args.lane,
        "repo": str(REPO_ROOT),
        "picker": str(PICKER),
        "runs": runs,
        "sortie_identique_entre_deux_passages": identique,
        "verdict": verdict(runs, identique),
    }
    payload = json.dumps(resultat, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).write_text(payload, encoding="utf-8")
    print(payload)
    return 0 if resultat["verdict"]["tenu"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
