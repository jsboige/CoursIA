#!/usr/bin/env python3
"""Scripts embarques du runner en retard sur `main` (#31373).

Le garde de fraicheur de `supervise.sh` (`assert_image_fresh`, #14801/#16134)
compare l'image a la COPIE EPINGLEE du contexte de build, jamais a `main` :
c'est voulu (seul `supervise.sh pin` deplace la reference). Le revers est
silencieux. Sur po-2025, l'epingle du 26/10 portait l'entrypoint de #22326 ;
#22760 (export `GIT_ALTERNATE_OBJECT_DIRECTORIES` au processus runner) a
merge le 27/10, et l'image du slot ne l'a jamais recu. Le garde rendait
« fraiche » a chaque redemarrage du service, et chaque recreation du depot
de job par `actions/checkout` retelechargeait les ~23 500 blobs du partial
clone un par un : 7 a 13 min de checkout (job 152945029459, 10,74 min entre
le `git checkout` et le premier `Updating files`).

Cet organe tourne DANS le slot (le job `mirror-state-pr-advisory.yml`, sans
checkout) et compare ce qui s'y execute a `main` :

- `/opt/runner/<f>` : la copie qui S'EXECUTE (`ENTRYPOINT` de l'image) ;
- `/opt/runner-dist/<f>` : la copie que porte l'IMAGE. En mode persistent,
  `/opt/runner` est un volume par slot, restaure depuis `runner-dist`
  seulement quand il est vide : il peut garder un entrypoint plus ancien que
  l'image elle-meme. Les deux lectures distinguent les deux remedes.

Les fins de ligne sont normalisees (CRLF -> LF) avant l'empreinte : un
checkout Windows sans `eol=lf` ne doit pas fabriquer un faux retard.

Sorties :

- rc 0 : FRESH -- chaque script lu est identique a `main`.
- rc 1 : STALE -- au moins un script differe de `main` ; le rapport nomme le
  fichier, les deux empreintes, la copie en cause et le geste de remede.
- rc 2 : UNKNOWN -- reference illisible (reseau) ou aucun script embarque
  (slot non conteneurise : runner WSL natif). Une lecture ratee n'est pas
  une fraicheur mesuree.

Run (dans le slot) :
    python3 check_runner_image_drift.py [--ref main] [--json]
    python3 check_runner_image_drift.py --reference-dir DIR   # temoin local
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path

FILES = ("entrypoint.sh", "work_cache_health.sh")
RUN_DIR = Path("/opt/runner")
DIST_DIR = Path("/opt/runner-dist")
REPO = "jsboige/CoursIA"
SOURCE_DIR = "scripts/ci/docker/linux-runner"
RAW_URL = "https://raw.githubusercontent.com/{repo}/{ref}/{path}"

REMEDY_IMAGE = (
    "reconstruire l'image depuis main sur l'hote : `supervise.sh pin` lance "
    "depuis un checkout a jour de main, puis `docker build -t <image> "
    "<epingle>` (commande imprimee par `pin`) ; les conteneurs ephemeres "
    "prennent la nouvelle image au job suivant."
)
REMEDY_VOLUME = (
    "l'image est a jour mais le volume persistent `/opt/runner` du slot garde "
    "une copie plus ancienne : la restauration depuis `/opt/runner-dist` "
    "n'a lieu que sur un volume vide."
)


def fingerprint(data: bytes) -> str:
    """Empreinte sha256 apres normalisation CRLF -> LF."""
    return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def read_file(path: Path) -> bytes | None:
    try:
        return path.read_bytes()
    except OSError:
        return None


def fetch_reference(name: str, ref: str, repo: str = REPO,
                    timeout: float = 30.0) -> bytes | None:
    url = RAW_URL.format(repo=repo, ref=ref, path=f"{SOURCE_DIR}/{name}")
    try:
        with urllib.request.urlopen(url, timeout=timeout) as resp:
            return resp.read()
    except (urllib.error.URLError, OSError, ValueError):
        return None


def compare_file(name: str, run: bytes | None, dist: bytes | None,
                 reference: bytes | None) -> dict:
    """Etat d'un script : FRESH, STALE (copie en cause nommee) ou UNKNOWN."""
    ref_fp = fingerprint(reference) if reference is not None else None
    run_fp = fingerprint(run) if run is not None else None
    dist_fp = fingerprint(dist) if dist is not None else None
    entry = {"file": name, "reference": ref_fp, "run": run_fp, "dist": dist_fp}
    if ref_fp is None:
        entry.update(status="UNKNOWN", reason="reference-illisible")
    elif run_fp is None:
        entry.update(status="UNKNOWN", reason="script-absent-du-slot")
    elif run_fp == ref_fp:
        entry.update(status="FRESH")
    elif dist_fp is not None and dist_fp == ref_fp:
        entry.update(status="STALE", copy="volume")
    else:
        entry.update(status="STALE", copy="image")
    return entry


def verdict(entries: list[dict]) -> str:
    statuses = {e["status"] for e in entries}
    if "STALE" in statuses:
        return "STALE"
    if "UNKNOWN" in statuses:
        return "UNKNOWN"
    return "FRESH"


def measure(run_dir: Path, dist_dir: Path, ref: str,
            reference_dir: Path | None = None) -> dict:
    entries = []
    for name in FILES:
        if reference_dir is not None:
            reference = read_file(reference_dir / name)
        else:
            reference = fetch_reference(name, ref)
        entries.append(compare_file(name, read_file(run_dir / name),
                                    read_file(dist_dir / name), reference))
    return {"ref": ref, "runner": os.environ.get("RUNNER_NAME", ""),
            "verdict": verdict(entries), "files": entries}


def render(report: dict) -> str:
    runner = report["runner"] or "ce slot"
    lines = []
    for e in report["files"]:
        if e["status"] == "FRESH":
            lines.append(f"{e['file']} : identique a {report['ref']} "
                         f"({e['run'][:12]}).")
        elif e["status"] == "UNKNOWN":
            lines.append(f"{e['file']} : non mesure ({e['reason']}).")
        else:
            where = ("volume persistent /opt/runner" if e["copy"] == "volume"
                     else "image du slot")
            lines.append(f"{e['file']} : EN RETARD ({where}) -- execute "
                         f"{e['run'][:12]}, {report['ref']} {e['reference'][:12]}.")
    if report["verdict"] == "STALE":
        copies = {e.get("copy") for e in report["files"] if e["status"] == "STALE"}
        remedy = REMEDY_IMAGE if "image" in copies else REMEDY_VOLUME
        lines.append(f"Scripts du runner {runner} en retard sur "
                     f"{report['ref']}. Remede : {remedy}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ref", default="main")
    parser.add_argument("--run-dir", type=Path, default=RUN_DIR)
    parser.add_argument("--dist-dir", type=Path, default=DIST_DIR)
    parser.add_argument("--reference-dir", type=Path, default=None,
                        help="lire la reference sur disque (temoin local)")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    report = measure(args.run_dir, args.dist_dir, args.ref, args.reference_dir)
    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        print(render(report))
    return {"FRESH": 0, "STALE": 1}.get(report["verdict"], 2)


if __name__ == "__main__":
    sys.exit(main())
