#!/usr/bin/env python3
"""Mesure les `Cache not found` sur les cles `lake-*` (critere de sortie de #27727).

Usage :
    python scripts/ci/measure_lake_cache_misses.py --since 2026-11-28T01:26:02Z --until 2026-12-05T01:26:02Z
    python scripts/ci/measure_lake_cache_misses.py --days 7 --out .tmp/mesure.json

L'instrument reproduit la methode du releve de depart (#19658, commentaire
7046514879 du 2026-11-20) : les courses de `main` de la fenetre, un zip de
journaux Actions par course, et la relecture des deux lignes emises par
`actions/cache/restore@v4` :

- `Cache not found for input keys: lake-<cle exacte>, lake-<prefixe>` -- la
  cle exacte **et** le prefixe de restauration sont absents ;
- `Cache restored from key: lake-...` -- la famille a ete servie.

Chaque jambe lue est classee dans **une** des trois categories, ce qui donne
la partition du releve de depart :

- `miss` -- au moins une ligne `Cache not found` portant une cle `lake-*` ;
- `served` -- une restauration `lake-*`, et aucun miss ;
- `sans_restauration` -- aucune ligne `lake-*` (matrice sautee, lakefile non
  touche, job sans cache).

Deux lectures croisees s'ajoutent au compte brut :

- `lakefile_change` -- pour chaque famille, le lakefile de la fenetre a-t-il
  bouge ? Un miss sur une cle dont le lakefile n'a pas bouge n'est pas un
  premier build : c'est une eviction. La correspondance famille -> chemin
  vient du manifeste `scripts/lean/ci_lakes.json` (source de verite de la
  matrice), pas d'un devinement par nom de repertoire ;
- `eviction_prouvee` -- un miss sur une cle **exactement identique** a une
  cle servie plus tot dans la fenetre : l'entree de cache a ete presente,
  puis a disparu. C'est la preuve directe de l'eviction par quota.

Ce que ca ne mesure pas : la cause de l'eviction (le quota de 10 Go du
depot), ni les courses de refs de PR (la mesure porte sur `main`, comme le
releve de depart).

Verdict, dans cet ordre :

- `ROUGE` -- au moins une jambe en `miss` ;
- `INCOMPLET` -- aucun miss, mais la fenetre n'a pas ete lue en entier
  (course illisible, borne `--max-runs` atteinte, course exclue) ;
- `VERT` -- aucun miss, fenetre lue en entier.

Un `VERT` exige donc que **toutes** les courses listees aient ete relues :
une course en cours (archive pas encore disponible) ou une course exclue ne
peut pas produire un vert.

Limites annoncees :

- chaque course telechargee est une archive de journaux (les jambes Lean
  pesent quelques centaines de Ko) : la mesure est donc plus lente qu'un
  simple listing ;
- chaque entree `<n>_<job>.txt` de l'archive est comptee comme une jambe,
  Lean ou non : un job sans cache tombe dans `sans_restauration` ;
- une course dont l'archive est indisponible (expiree, ou encore en cours)
  est comptee dans `courses.illisibles` et le verdict devient `INCOMPLET` --
  jamais une absence silencieuse ;
- `--exclude-run` sert a reproduire un releve publie pendant qu'une course
  s'executait ou se rejouait (ses journaux ne sont plus ceux du releve) : la
  course est listee dans `courses.exclues`, non lue, et le verdict ne peut
  pas etre `VERT` ;
- la colonne `lakefile_change` est lue dans l'historique **git local** : sur
  un clone superficiel, elle vaut `null` (l'information n'y est pas, elle
  n'est pas devinee) ;
- `releve_le` est l'heure de la lecture : pour une fenetre encore ouverte
  (`--until` absent), c'est la seule borne de fin que porte le rapport.

Sortie : JSON sur stdout, ou `--out <fichier>`.
"""

from __future__ import annotations

import argparse
import io
import json
import os
import re
import subprocess
import sys
import zipfile
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any
from urllib.parse import urlencode

REPO_ROOT = Path(__file__).resolve().parents[2]
REPO_SLUG = os.environ.get("GH_REPO", "jsboige/CoursIA")
LAKE_MANIFEST = REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"

MISS_MARKER = "Cache not found for input keys:"
RESTORE_MARKER = "Cache restored from key:"
LAKE_PREFIX = "lake-"
SHARED_SOURCE_FAMILY = "mathlib-src"

# Les trois fichiers dont le contenu entre dans la cle du cache per-lake
# (`hashFiles(...)` dans le workflow) : un changement de l'un d'eux change
# la cle, donc rend le miss attendu.
LAKEFILE_NAMES = ("lakefile.lean", "lakefile.toml", "lean-toolchain")

# Detection des workflows porteurs d'un cache `lake-*` : une cle de cache
# `lake-...`, ou un appel a l'action composite / au workflow `lean-build`.
LAKE_KEY_RE = re.compile(r"^\s*key:\s*lake-", re.MULTILINE)
LEAN_BUILD_RE = re.compile(r"uses:\s*\S*lean-build")

# Format de cle, deux generations coexistent dans l'historique :
#   `lake-<famille>-<os>-<hachage>` (os present depuis le correctif #28475)
#   `lake-<famille>-<hachage>`      (format du releve de depart du 2026-11-20)
# Le hachage est hexadecimal ; l'os est l'un des trois noms de runner.
HASH_SUFFIX_RE = re.compile(r"-[0-9a-f]{8,}$")
OS_SUFFIX_RE = re.compile(r"-(?:Linux|Windows|macOS)$")


def _parse_iso(value: str) -> datetime:
    """Lit un horodatage ISO 8601 en UTC (le `Z` est accepte)."""
    text = value.strip().replace("Z", "+00:00")
    moment = datetime.fromisoformat(text)
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc)


def _iso(moment: datetime) -> str:
    return moment.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def family_of(key: str) -> str | None:
    """Famille d'une cle `lake-*`.

    `lake-conway_lean-Linux-1a2b3c4d` -> `conway_lean` ;
    `lake-mathlib-src-Linux-<rev>` -> `mathlib-src` (source partagee) ;
    `lake-conway_lean-1a2b3c4d` -> `conway_lean` (format sans os).
    """
    if not key.startswith(LAKE_PREFIX):
        return None
    corps = key[len(LAKE_PREFIX) :].rstrip("-")
    corps = HASH_SUFFIX_RE.sub("", corps)
    corps = OS_SUFFIX_RE.sub("", corps)
    corps = corps.rstrip("-")
    return corps or None


def is_shared_source(key: str) -> bool:
    """Vrai pour la cle du cache de SOURCE Mathlib partage (tranche 2)."""
    return family_of(key) == SHARED_SOURCE_FAMILY


def parse_log(text: str) -> tuple[list[list[str]], list[str]]:
    """Relit un journal de jambe : (misses lake-*, restaurations lake-*).

    `actions/cache/restore@v4` n'ecrit `Cache not found for input keys:` que
    lorsque **rien** n'a ete servi : ni la cle exacte, ni un prefixe de
    `restore-keys`. Le message liste alors la cle exacte **puis** les prefixes
    demandes -- le premier element est donc la cle exacte.
    """
    misses: list[list[str]] = []
    restores: list[str] = []
    for line in text.splitlines():
        if MISS_MARKER in line:
            payload = line.split(MISS_MARKER, 1)[1]
            keys = [part.strip() for part in payload.split(",") if part.strip()]
            lake_keys = [key for key in keys if key.startswith(LAKE_PREFIX)]
            if lake_keys:
                misses.append(lake_keys)
        if RESTORE_MARKER in line:
            key = line.split(RESTORE_MARKER, 1)[1].strip()
            if key.startswith(LAKE_PREFIX):
                restores.append(key)
    return misses, restores


def leg_class(misses: list[list[str]], restores: list[str]) -> str:
    """Classe une jambe dans la partition exclusive du releve de depart."""
    if misses:
        return "miss"
    if restores:
        return "served"
    return "sans_restauration"


def detect_workflows(root: Path = REPO_ROOT) -> list[str]:
    """Workflows de l'arbre qui portent (ou appellent) un cache `lake-*`."""
    workflows: list[str] = []
    for path in sorted((root / ".github" / "workflows").glob("*.yml")):
        text = path.read_text(encoding="utf-8", errors="replace")
        if LAKE_KEY_RE.search(text) or LEAN_BUILD_RE.search(text):
            workflows.append(path.name)
    return workflows


def lake_manifest(root: Path = REPO_ROOT) -> dict[str, str]:
    """Correspondance `display-name` -> `project-path` du manifeste des lacs.

    Source de verite : `scripts/lean/ci_lakes.json` (la matrice lean-ci y
    declare le chemin de chaque lac). Un manifeste absent ou illisible donne
    une correspondance vide : la colonne `lakefile_change` vaut alors
    `null` pour toutes les familles, pas un `false` invente.
    """
    path = root / "scripts" / "lean" / "ci_lakes.json"
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    lakes = data.get("lakes") if isinstance(data, dict) else None
    if not isinstance(lakes, list):
        return {}
    mapping: dict[str, str] = {}
    for lake in lakes:
        if not isinstance(lake, dict):
            continue
        nom = lake.get("display-name")
        chemin = lake.get("project-path")
        if isinstance(nom, str) and isinstance(chemin, str):
            mapping[nom] = chemin
    return mapping


def changed_files(
    since: datetime,
    until: datetime,
    root: Path = REPO_ROOT,
) -> set[str] | None:
    """Fichiers modifies dans la fenetre ; None si l'historique est illisible.

    Le controle de superficialite est explicite : sur un clone `shallow`,
    `git log --since` repond sans erreur mais ne voit qu'une fraction de
    l'historique -- le resultat serait une absence d'information presentee
    comme une absence de changement.
    """
    proc = subprocess.run(
        ["git", "-C", str(root), "rev-parse", "--is-shallow-repository"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0 or proc.stdout.strip() == "true":
        return None
    proc = subprocess.run(
        [
            "git",
            # `core.quotePath=false` (#28809) : les chemins cites ne se
            # comparent ni ne s'ouvrent -- la mesure perdrait ces commits.
            "-c",
            "core.quotePath=false",
            "-C",
            str(root),
            "log",
            f"--since={_iso(since)}",
            f"--until={_iso(until)}",
            "--name-only",
            "--pretty=format:",
            "--",
            "*lakefile.lean",
            "*lakefile.toml",
            "*lean-toolchain",
            "*lake-manifest.json",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        return None
    return {line.strip() for line in proc.stdout.splitlines() if line.strip()}


def lakefile_changed(
    family: str,
    manifest: dict[str, str],
    changed: set[str] | None,
) -> bool | None:
    """Le lakefile de la famille a-t-il bouge dans la fenetre ?

    `None` = information indisponible (famille hors manifeste, ou historique
    illisible). `False` = le lakefile n'a pas bouge : un miss sur cette
    famille n'est donc pas un premier build.
    """
    if changed is None:
        return None
    chemin = manifest.get(family)
    if chemin is None:
        return None
    prefixe = chemin.rstrip("/") + "/"
    return any(
        path.startswith(prefixe) and path.rsplit("/", 1)[-1] in LAKEFILE_NAMES
        for path in changed
    )


def _gh_json(path: str) -> dict[str, Any]:
    """Appelle l'API REST en lecture via `gh` (le jeton n'est jamais affiche)."""
    proc = subprocess.run(
        ["gh", "api", path],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh api {path} : {proc.stderr[:300].strip()}")
    return json.loads(proc.stdout)


def list_runs(
    workflow: str,
    branch: str,
    since: datetime,
    until: datetime | None,
) -> list[dict[str, Any]]:
    """Courses du workflow sur la branche, creees dans la fenetre.

    La fenetre est bornee **cote serveur** quand la fin est connue
    (`created=<depuis>..<jusqua>`) : la pagination ne remonte alors que les
    courses de la fenetre, sans dependre de l'ordre de tri de l'API.
    """
    runs: list[dict[str, Any]] = []
    page = 1
    while True:
        fenetre = (
            f"{_iso(since)}..{_iso(until)}" if until else f">={_iso(since)}"
        )
        query = urlencode(
            {
                "branch": branch,
                "per_page": 100,
                "page": page,
                "created": fenetre,
            }
        )
        data = _gh_json(
            f"repos/{REPO_SLUG}/actions/workflows/{workflow}/runs?{query}"
        )
        batch = data.get("workflow_runs", [])
        if not batch:
            return runs
        for run in batch:
            created = _parse_iso(run["created_at"])
            if created < since:
                continue
            if until is not None and created > until:
                continue
            runs.append(run)
        if len(batch) < 100:
            return runs
        page += 1


def fetch_run_logs(run_id: int) -> bytes | None:
    """Archive des journaux d'une course (un zip par course), ou None."""
    proc = subprocess.run(
        ["gh", "api", f"repos/{REPO_SLUG}/actions/runs/{run_id}/logs"],
        capture_output=True,
    )
    if proc.returncode != 0 or not proc.stdout:
        return None
    return proc.stdout


def leg_entries(archive: bytes) -> list[tuple[str, str]]:
    """Entrees du zip qui sont des journaux de jambe : (nom de job, texte).

    L'archive contient un fichier par jambe (`<index>_<nom du job>.txt`) et un
    `system.txt` par job (`<nom du job>/system.txt`) : les entrees avec une
    barre oblique sont les journaux systeme, pas des jambes.
    """
    legs: list[tuple[str, str]] = []
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        for name in bundle.namelist():
            if "/" in name or not name.endswith(".txt"):
                continue
            job = name.split("_", 1)[-1][: -len(".txt")]
            legs.append((job, bundle.read(name).decode("utf-8", "replace")))
    return legs


def system_log_count(archive: bytes) -> int:
    """Entrees `<job>/system.txt` de l'archive : journaux runner, pas des jambes.

    Chaque job livre deux entrees : son journal (`<n>_<job>.txt`) et son
    `system.txt`. Le second ne porte aucune ligne d'`actions/cache` : compte
    comme une jambe, il tombe dans « sans restauration ». Le releve de depart
    affiche un denominateur superieur au nombre de journaux de jambe ; ce
    compte permet de verifier, fenetre par fenetre, si l'ecart s'explique
    ainsi. Les `system.txt` sont exclus du reste de la mesure.
    """
    with zipfile.ZipFile(io.BytesIO(archive)) as bundle:
        return sum(1 for name in bundle.namelist() if name.endswith("/system.txt"))


def measure(
    since: datetime,
    until: datetime | None,
    branch: str,
    workflows: list[str],
    max_runs: int,
    exclude_runs: set[int] | None = None,
) -> dict[str, Any]:
    """Relit les journaux de la fenetre et rend le rapport."""
    manifest = lake_manifest()
    changed = changed_files(since, until or datetime.now(timezone.utc))
    exclus = exclude_runs or set()

    runs: dict[int, dict[str, Any]] = {}
    for workflow in workflows:
        for run in list_runs(workflow, branch, since, until):
            runs.setdefault(int(run["id"]), run)
    ordered = sorted(runs.values(), key=lambda item: item["created_at"])

    lues = 0
    illisibles = 0
    tronquees = False
    exclues_vues: set[int] = set()
    journaux_systeme = 0
    classes: Counter[str] = Counter()
    misses_par_famille: Counter[str] = Counter()
    restaurations_par_famille: Counter[str] = Counter()
    lignes_miss = 0
    evictions = 0
    detail: list[dict[str, Any]] = []
    servies: set[str] = set()
    par_course: list[dict[str, Any]] = []

    for run in ordered:
        identifiant = int(run["id"])
        if identifiant in exclus:
            exclues_vues.add(identifiant)
            par_course.append(
                {
                    "run": identifiant,
                    "created_at": run["created_at"],
                    "event": run.get("event"),
                    "conclusion": run.get("conclusion"),
                    "exclue": True,
                    "jambes": 0,
                    "miss": 0,
                    "served": 0,
                    "sans_restauration": 0,
                    "illisibles": 0,
                }
            )
            continue
        if max_runs and lues >= max_runs:
            tronquees = True
            break
        archive = fetch_run_logs(identifiant)
        entree = {
            "run": identifiant,
            "created_at": run["created_at"],
            "event": run.get("event"),
            "conclusion": run.get("conclusion"),
            "exclue": False,
            "jambes": 0,
            "miss": 0,
            "served": 0,
            "sans_restauration": 0,
            "illisibles": 0,
        }
        par_course.append(entree)
        if archive is None:
            illisibles += 1
            entree["illisibles"] = 1
            continue
        lues += 1
        journaux_systeme += system_log_count(archive)
        for job, text in leg_entries(archive):
            entree["jambes"] += 1
            misses, restores = parse_log(text)
            classe = leg_class(misses, restores)
            classes[classe] += 1
            entree[classe] += 1
            for key in restores:
                famille = family_of(key)
                if famille:
                    restaurations_par_famille[famille] += 1
                servies.add(key)
            for keys in misses:
                lignes_miss += 1
                exacte = keys[0]
                familles = {family_of(key) for key in keys}
                familles.discard(None)
                for famille in familles:
                    misses_par_famille[famille] += 1
                if exacte in servies:
                    evictions += 1
                detail.append(
                    {
                        "run": identifiant,
                        "created_at": run["created_at"],
                        "job": job,
                        "cles": keys,
                        "famille": sorted(familles),
                        "famille_partagee": any(is_shared_source(k) for k in keys),
                        "eviction_prouvee": exacte in servies,
                    }
                )

    familles: dict[str, Any] = {}
    for famille in sorted(set(misses_par_famille) | set(restaurations_par_famille)):
        familles[famille] = {
            "miss": misses_par_famille.get(famille, 0),
            "restaures": restaurations_par_famille.get(famille, 0),
            "lakefile_change": lakefile_changed(famille, manifest, changed),
        }

    partagees = misses_par_famille.get(SHARED_SOURCE_FAMILY, 0)
    total_miss = sum(misses_par_famille.values())
    if total_miss:
        verdict = "ROUGE"
    elif tronquees or illisibles or exclues_vues:
        verdict = "INCOMPLET"
    else:
        verdict = "VERT"

    return {
        "fenetre": {
            "depuis": _iso(since),
            "jusqua": _iso(until) if until else None,
            "branche": branch,
        },
        "releve_le": _iso(datetime.now(timezone.utc)),
        "workflows": workflows,
        "courses": {
            "liste": len(ordered),
            "lues": lues,
            "illisibles": illisibles,
            "tronquees": tronquees,
            "exclues": sorted(exclues_vues),
        },
        "jambes": {
            "lues": sum(classes.values()),
            "miss": classes.get("miss", 0),
            "served": classes.get("served", 0),
            "sans_restauration": classes.get("sans_restauration", 0),
        },
        "journaux_systeme": journaux_systeme,
        "misses": {
            "lignes": lignes_miss,
            "per_lake": total_miss - partagees,
            "source_partagee": partagees,
            "familles_touchees": len(misses_par_famille),
            "eviction_prouvee": evictions,
        },
        "familles": familles,
        "par_course": par_course,
        "legs_avec_miss": detail,
        "verdict": verdict,
    }


def render(report: dict[str, Any]) -> str:
    """Rendu humain du rapport."""
    fenetre = report["fenetre"]
    courses = report["courses"]
    jambes = report["jambes"]
    misses = report["misses"]
    releve = report.get("releve_le")
    if fenetre["jusqua"]:
        borne = fenetre["jusqua"]
    else:
        borne = f"(ouverte, lue jusqu'a {releve})" if releve else "(ouverte)"
    lignes = [
        f"Fenetre {fenetre['depuis']} -> {borne}"
        f" (branche {fenetre['branche']})",
        f"Workflows : {', '.join(report['workflows']) or '(aucun detecte)'}",
        f"Courses : {courses['liste']} listees, {courses['lues']} lues,"
        f" {courses['illisibles']} illisibles"
        f" | tronquees : {'oui' if courses['tronquees'] else 'non'}",
        f"Jambes lues : {jambes['lues']} | miss {jambes['miss']}"
        f" | served {jambes['served']}"
        f" | sans restauration {jambes['sans_restauration']}",
        f"Journaux systeme (non comptes) : {report.get('journaux_systeme', 0)}",
        f"Misses lake-* : {misses['lignes']} ligne(s)"
        f" (per-lake {misses['per_lake']},"
        f" source partagee {misses['source_partagee']})"
        f" sur {misses['familles_touchees']} famille(s)"
        f" | eviction prouvee {misses['eviction_prouvee']}",
    ]
    for famille, stats in report["familles"].items():
        if not stats["miss"]:
            continue
        change = stats["lakefile_change"]
        marque = (
            "inconnu"
            if change is None
            else (
                "lakefile change dans la fenetre"
                if change
                else "lakefile inchange"
            )
        )
        lignes.append(
            f"  - {famille} : {stats['miss']} miss(s),"
            f" {stats['restaures']} restauration(s) ({marque})"
        )
    exclues = report["courses"].get("exclues") or []
    if exclues:
        lignes.append(f"Courses exclues : {', '.join(str(i) for i in exclues)}")
    avec_miss = [
        entree
        for entree in report.get("par_course", [])
        if entree["miss"] or entree["illisibles"]
    ]
    if avec_miss:
        lignes.append(
            f"Courses avec au moins un miss ou une jambe illisible"
            f" ({len(avec_miss)}) :"
        )
    for entree in avec_miss:
        lignes.append(
            f"  - run {entree['run']} ({entree['created_at']},"
            f" {entree['event']}, {entree['conclusion']}) :"
            f" {entree['jambes']} jambes, {entree['miss']} en miss"
        )
    lignes.append(f"Verdict : {report['verdict']}")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Mesure les `Cache not found` sur les cles `lake-*` (#27727)."
    )
    parser.add_argument("--since", help="debut de la fenetre (ISO 8601 UTC)")
    parser.add_argument("--until", help="fin de la fenetre (ISO 8601 UTC)")
    parser.add_argument(
        "--days",
        type=float,
        default=7.0,
        help="longueur de la fenetre en jours si `--since` n'est pas donne",
    )
    parser.add_argument("--branch", default="main", help="branche mesuree")
    parser.add_argument(
        "--workflows",
        help="workflows mesures (comma-separes) ; par defaut : detection dans l'arbre",
    )
    parser.add_argument(
        "--max-runs",
        type=int,
        default=0,
        help="borne de courses lues (0 = aucune borne)",
    )
    parser.add_argument(
        "--exclude-run",
        help="courses exclues, separees par des virgules (une course rejouee "
        "apres un releve publie : ses journaux ne sont plus ceux du releve)",
    )
    parser.add_argument("--out", help="fichier JSON de sortie")
    args = parser.parse_args(argv)

    now = datetime.now(timezone.utc)
    since = (
        _parse_iso(args.since)
        if args.since
        else now - timedelta(days=args.days)
    )
    until = _parse_iso(args.until) if args.until else None
    exclus = {
        int(morceau.strip())
        for morceau in (args.exclude_run or "").split(",")
        if morceau.strip()
    }

    workflows = (
        [name.strip() for name in args.workflows.split(",") if name.strip()]
        if args.workflows
        else detect_workflows()
    )
    if not workflows:
        print("Aucun workflow porteur d'un cache lake-* detecte.", file=sys.stderr)
        return 1

    report = measure(since, until, args.branch, workflows, args.max_runs, exclus)
    payload = json.dumps(report, ensure_ascii=False, indent=2)
    if args.out:
        Path(args.out).write_text(payload, encoding="utf-8")
    print(render(report))
    if not args.out:
        print()
        print(payload)
    return 0


if __name__ == "__main__":
    sys.exit(main())
