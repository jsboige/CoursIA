#!/usr/bin/env python3
"""Classe un rouge de gate : **herite de la base** ou **introduit par la PR**.

Motif (friction montee en c0362 par cette lane, mesuree sur #32293 et #32367) :
le verdict du `PR gate` ne distingue pas un echec **herite de `main`** d'un
echec **introduit par la PR**. Les deux se lisent comme « la PR est rouge »,
donc chaque lane re-derive le defaut a la main -- un rejeu local de 150 s
par PR, sur une cause qui ne lui appartient pas.

Chaine de causalite mesuree le 16/12 (preuve dans le corps de la PR) :

* sur `main` (`85aa3f72b0a85`), ``pytest scripts/notebook_tools/tests/
  test_check_lib_versions.py -q`` rend **2 failed, 155 passed** -- une
  divergence fantome (CsvHelper 27.1.1) ;
* sur la tete de #32293 (`f0b2a188`), qui **ne touche aucun de ces fichiers**,
  le shard `Scripts Tests (CPU) (1)` echoue sur **exactement les deux memes
  tests** (2 failed, 13 027 passed) ;
* le `PR gate` herite alors le rouge, et la lane voit une PR rouge alors que
  son diff est innocent.

Ce que fait cet organe
----------------------
Il repond a UNE question, celle que le gate ne repond pas : **le test qui
echoue ici echoue-t-il deja sans la PR ?**

La reponse est donnee par deux lectures, jamais par une intuition :

1. **Le jeu d'echecs de la base.** Le run le plus recent du **meme workflow**
   sur la branche de base est lu, ses jambes rouges sont ouvertes, et les
   identifiants de tests en echec sont extraits de leurs journaux. Un test
   d'echec present des deux cotes est **herite** : la preuve est directe, le
   meme test echoue sans la PR.
2. **Le rejeu local sur la base** (option `--replay`). Pour les tests qui
   n'apparaissent pas dans le jeu d'echecs de la base -- la base a pu ne pas
   exercer ce fichier, ou son run n'a pas rendu de verdict -- le fichier de
   test est rejoue dans un worktree jetable a la base. C'est le discriminant
   de reference quand le run de la base est muet.

Sortie
------
Chaque test en echec de la PR est classe :

``herite_de_la_base``
    le meme identifiant echoue dans le run de la base : le rouge n'appartient
    pas a la PR (preuve directe).
``candidat_introduit_par_la_pr``
    le test echoue ici et n'apparait pas dans les echecs de la base. Ce n'est
    **pas** encore une preuve : la base a pu ne pas exercer ce fichier. Avec
    ``--replay``, le rejeu sur la base tranche.
``inconnu``
    ni la base n'a rendu de verdict, ni le rejeu n'a pu trancher.

Chaque ligne porte aussi le **REMEDE** (``remede`` en JSON) : ce qu'il faut
faire quand le gate est rouge. Pour ``herite_de_la_base``, le remede n'est pas
le rerun mais ``gh pr update-branch`` -- le workflow checkout le commit de
fusion calcule au declenchement de l'evenement, un rerun rejoue le meme commit
et resterait rouge.

Le verdict par defaut est **sans consequence** : l'organe mesure et nomme, il
ne pose aucune retenue et ne bloque aucun merge (``--strict`` ne fait que
changer le code de sortie).

Usage
-----
    python scripts/ci/classify_pr_gate_red.py --pr 32293
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --json
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --replay
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --base-ref origin/main

Sortie : 0 = lecture faite ; 1 = ``--strict`` et au moins un candidat non
 tranche ; 2 = instrument incomplet (reseau, GH_TOKEN, API).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO = "jsboige/CoursIA"
RED = {"failure", "timed_out"}
GREEN = {"success", "neutral", "skipped"}

#: Identifiant de test dans un journal pytest : ``FAILED chemin/fichier.py::nom``.
FAILED_ID = re.compile(r"\b(?:FAILED|ERROR)\s+([^\s:]+\.py::[^\s]+)")
#: Run et job encodes dans l'URL d'un check-run : ``/actions/runs/<run>/job/<job>``.
RUN_JOB_URL = re.compile(r"/actions/runs/(\d+)(?:/job/(\d+))?")

#: Borne de travail : combien de jambes rouges de la base on ouvre.
MAX_BASE_JOBS = 6
#: Delai d'un rejeu local, en secondes.
REPLAY_TIMEOUT = 1800

#: Le REMEDE par verdict : ce qu'il faut faire quand le gate est rouge.
#:
#: Le cas `herite_de_la_base` est le plus utile, et son remede n'est pas
#: evident : `scripts-tests.yml` checkout le commit de fusion calcule au
#: declenchement de l'evenement, donc un rerun seul rejoue le MEME commit et
#: resterait rouge (mesure du 2026-12-16, sur #32293 / #32367 / #32344 apres
#: le merge de #32372). Le remede est `gh pr update-branch` : la fusion de
#: base sans conflit ne rearme pas le DWELL et ne perime pas les approbations
#: (git-workflow §9).
REMEDES = {
    "herite_de_la_base": (
        "remede : `gh pr update-branch` -- le workflow checkout le commit de "
        "fusion calcule au declenchement de l'evenement ; un rerun seul rejoue "
        "le meme commit et resterait rouge (fusion de base sans conflit : le "
        "DWELL n'est pas rearme, git-workflow §9)"
    ),
    "candidat_introduit_par_la_pr": (
        "remede : corriger la cause dans la PR et rejouer -- le test echoue "
        "avec la PR et pas sans elle"
    ),
    "inconnu": (
        "remede : `--replay` (rejeu local sur la base) pour trancher ; "
        "`--strict` ne fait alors que changer le code de sortie"
    ),
}


def _add_sibling_paths() -> None:
    """Rend atteignables `scripts/` et `scripts/ci/` pour les imports voisins.

    Les organes voisins (`scripts/check_run_state.py`) sont importes, jamais
    recopies : une copie divergerait du fold par nom, qui est la source
    unique du « dernier verdict par nom ».
    """
    here = os.path.dirname(os.path.abspath(__file__))
    scripts_root = os.path.dirname(here)
    for path in (scripts_root, here):
        if path not in sys.path:
            sys.path.insert(0, path)


_add_sibling_paths()


def _gh(args: list[str]) -> str:
    """Un appel `gh api` en texte. Erreur -> RuntimeError (rc 2 au final)."""
    proc = subprocess.run(
        ["gh", "api", *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh api {' '.join(args[:4])}... -> {proc.returncode}: {proc.stderr[:200]}"
        )
    return proc.stdout


def _gh_json(args: list[str]) -> object:
    """Un appel `gh api` decode en JSON."""
    return json.loads(_gh(args))


# --------------------------------------------------------------------------
# Lecture pure (les tests n'ont besoin que d'elle)
# --------------------------------------------------------------------------
def parse_failing_tests(log: str) -> list[str]:
    """Identifiants de tests en echec dans un journal pytest.

    On lit la section `short test summary info`, mais on ne s'y limite pas :
    une ligne `FAILED chemin::test` est un fait dans n'importe quelle position
    du journal. Les doublons sont elimines, l'ordre du journal est conserve
    (l'ordre de sortie de pytest est l'ordre de decouverte).
    """
    seen: dict[str, None] = {}
    for match in FAILED_ID.finditer(log or ""):
        seen.setdefault(match.group(1), None)
    return list(seen)


def parse_run_id(details_url: str) -> int | None:
    """Identifiant de run dans l'URL d'un check-run, ou None."""
    match = RUN_JOB_URL.search(details_url or "")
    if not match:
        return None
    return int(match.group(1))


def parse_job_id(details_url: str) -> int | None:
    """Identifiant de job dans l'URL d'un check-run, ou None."""
    match = RUN_JOB_URL.search(details_url or "")
    if not match or not match.group(2):
        return None
    return int(match.group(2))


def classify(
    pr_tests: list[str],
    base_tests: set[str],
    base_verdict: bool,
) -> list[dict]:
    """Classe chaque identifiant de test en echec de la PR.

    ``base_verdict`` dit si le run de la base a **rendu** un verdict (au moins
    une rouge lue, ou un run vert lu) : sans verdict de base, l'absence d'un
    test dans le jeu d'echecs ne prouve rien et le test reste ``inconnu``.
    """
    out: list[dict] = []
    for test_id in pr_tests:
        if test_id in base_tests:
            verdict = "herite_de_la_base"
            reason = "le meme test echoue dans le run de la base"
        elif base_verdict:
            verdict = "candidat_introduit_par_la_pr"
            reason = (
                "le test echoue ici et n'apparait pas dans les echecs de la base ; "
                "la base a pu ne pas exercer ce fichier -- le rejeu local tranche"
            )
        else:
            verdict = "inconnu"
            reason = "la base n'a pas rendu de verdict exploitable sur ce test"
        out.append(
            {
                "test": test_id,
                "verdict": verdict,
                "raison": reason,
                "remede": REMEDES[verdict],
            }
        )
    return out


def summarize(classification: list[dict]) -> dict:
    """Compte par verdict, dans un ordre stable."""
    counts = {
        "herite_de_la_base": 0,
        "candidat_introduit_par_la_pr": 0,
        "inconnu": 0,
    }
    for row in classification:
        counts[row["verdict"]] = counts.get(row["verdict"], 0) + 1
    return counts


# --------------------------------------------------------------------------
# Lecture reseau
# --------------------------------------------------------------------------
def read_check_runs(sha: str) -> list[dict]:
    """Check-runs d'une tete, en REST."""
    payload = _gh_json(
        [f"repos/{REPO}/commits/{sha}/check-runs?per_page=100"]
    )
    if not isinstance(payload, dict):
        raise RuntimeError("check-runs : reponse inattendue")
    runs = payload.get("check_runs") or []
    return [run for run in runs if isinstance(run, dict)]


def fold_latest(legs: list[dict]) -> dict[str, dict]:
    """Derniere jambe par nom (source unique : `scripts/check_run_state.py`).

    L'import est tente, jamais reimplemente : le fold par nom est la source
    unique du « dernier verdict par nom » (cf. #11808/#11869), et une copie
    divergerait sur les cas de collision de noms et de jambe `skipped`.
    """
    try:
        from check_run_state import fold_latest as _fold
    except ImportError:
        _fold = None
    if _fold is not None:
        return _fold(legs)
    # Repli fail-closed : sans le module voisin, on garde la derniere jambe
    # rencontree (l'ordre REST est le plus recent d'abord).
    best: dict[str, dict] = {}
    for leg in legs:
        name = leg.get("name") or "?"
        if name not in best:
            best[name] = leg
    return best


def read_job_log(job_id: int) -> str:
    """Journal d'une job, en texte."""
    return _gh([f"repos/{REPO}/actions/jobs/{job_id}/logs"])


def read_run(run_id: int) -> dict:
    """Metadonnees d'un run (dont le chemin de workflow)."""
    payload = _gh_json([f"repos/{REPO}/actions/runs/{run_id}"])
    if not isinstance(payload, dict):
        raise RuntimeError(f"run {run_id} : reponse inattendue")
    return payload


def read_run_jobs(run_id: int) -> list[dict]:
    """Jambes d'un run.

    L'endpoint « get a workflow run » ne rend **pas** la liste des jambes :
    il faut l'endpoint dedie aux jobs. Sans lui, la base parait muette.
    """
    payload = _gh_json(
        [f"repos/{REPO}/actions/runs/{run_id}/jobs?per_page=100"]
    )
    if not isinstance(payload, dict):
        return []
    jobs = payload.get("jobs") or []
    return [job for job in jobs if isinstance(job, dict)]


def failing_tests_of_run(run_id: int, max_jobs: int = MAX_BASE_JOBS) -> tuple[set[str], bool]:
    """Jeux d'echecs d'un run : (identifiants en echec, le run a-t-il rendu un verdict ?).

    Seules les jambes **rouges** sont ouvertes : une jambe verte ne porte pas
    d'echec de test. La lecture est bornee par ``max_jobs`` : un run de la base
    peut avoir plusieurs jambes rouges, et un journal de shard pese 200 Ko.
    """
    jobs = read_run_jobs(run_id)
    verdict = bool(jobs)
    tests: set[str] = set()
    for job in [job for job in jobs if (job.get("conclusion") or "") in RED][:max_jobs]:
        job_id = job.get("id")
        if not job_id:
            continue
        try:
            tests.update(parse_failing_tests(read_job_log(int(job_id))))
        except RuntimeError:
            verdict = False
            break
    return tests, verdict


def base_run_for(workflow_path: str, base_branch: str) -> int | None:
    """Run le plus recent du workflow donne sur la branche de base.

    On privilegie le run **conclus** le plus recent : un run en cours n'a pas
    de verdict. Un run `cancelled` est un run sans verdict de code (le gate
    lui-meme le dit : une annulation n'est pas un echec), donc il est ecarte
    lui aussi quand un run conclus existe.
    """
    payload = _gh_json(
        [
            f"repos/{REPO}/actions/workflows/{workflow_path}/runs"
            f"?branch={base_branch}&per_page=20"
        ]
    )
    if not isinstance(payload, dict):
        return None
    runs = payload.get("workflow_runs") or []
    for run in runs:
        if not isinstance(run, dict):
            continue
        if run.get("status") != "completed":
            continue
        if run.get("conclusion") in RED:
            return int(run["id"])
    for run in runs:
        if isinstance(run, dict) and run.get("status") == "completed":
            if run.get("conclusion") in GREEN:
                return int(run["id"])
    return None


# --------------------------------------------------------------------------
# Rejeu local sur la base
# --------------------------------------------------------------------------
def replay_on_base(base_ref: str, test_files: list[str]) -> dict[str, list[str]]:
    """Rejoue des fichiers de test dans un worktree jetable a la base.

    Rend un dictionnaire ``fichier de test -> identifiants en echec sur la
    base``. Le worktree est **retire** a la fin, sans `--force` : un worktree
    sale signifie que le rejeu a modifie l'arbre, et il faut le dire plutot
    que de le vider de force.
    """
    if not test_files:
        return {}
    worktree = tempfile.mkdtemp(prefix="classify-pr-gate-red-")
    shutil.rmtree(worktree, ignore_errors=True)
    created = False
    try:
        add = subprocess.run(
            ["git", "worktree", "add", "--detach", worktree, base_ref],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if add.returncode != 0:
            raise RuntimeError(f"git worktree add -> {add.returncode}: {add.stderr[:200]}")
        created = True
        out: dict[str, list[str]] = {}
        for test_file in test_files:
            proc = subprocess.run(
                [sys.executable, "-m", "pytest", test_file, "-q"],
                cwd=worktree,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=REPLAY_TIMEOUT,
            )
            out[test_file] = parse_failing_tests(proc.stdout or "")
        return out
    finally:
        if created:
            subprocess.run(
                ["git", "worktree", "remove", worktree],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        shutil.rmtree(worktree, ignore_errors=True)


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------
def analyse(
    pr: int,
    base_branch: str,
    base_ref: str,
    with_replay: bool,
) -> dict:
    """Analyse complete d'une PR : lecture du gate, de la base, et rejeu."""
    pull = _gh_json([f"repos/{REPO}/pulls/{pr}"])
    if not isinstance(pull, dict):
        raise RuntimeError(f"PR {pr} : reponse inattendue")
    head = pull.get("head") or {}
    sha = head.get("sha") or ""
    if not sha:
        raise RuntimeError(f"PR {pr} : tete introuvable")

    legs = fold_latest(read_check_runs(sha))
    reds = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() in RED
    }

    pr_tests: list[str] = []
    pr_jobs: list[dict] = []
    for name, leg in sorted(reds.items()):
        job_id = parse_job_id(leg.get("details_url") or "")
        run_id = parse_run_id(leg.get("details_url") or "")
        failing: list[str] = []
        if job_id:
            try:
                failing = parse_failing_tests(read_job_log(job_id))
            except RuntimeError:
                failing = []
        pr_tests.extend(failing)
        pr_jobs.append(
            {
                "name": name,
                "job_id": job_id,
                "run_id": run_id,
                "failing_tests": failing,
                "url": leg.get("details_url") or "",
            }
        )

    # La base : pour chaque workflow porte par une jambe rouge de la PR, le
    # run le plus recent sur la branche de base. Les jeux d'echecs de la base
    # sont **fusionnes** : un test peut echouer dans le shard de la base ou
    # dans un autre job du meme workflow, et la question posee -- « ce test
    # echoue-t-il deja sans la PR ? » -- se repond par l'union.
    base_tests: set[str] = set()
    base_verdict = False
    base_sources: list[dict] = []
    workflows: list[str] = []
    for job in pr_jobs:
        if not job["run_id"]:
            continue
        try:
            path = read_run(job["run_id"]).get("path") or ""
        except RuntimeError:
            path = ""
        if path and path not in workflows:
            # L'endpoint Actions attend le NOM du fichier de workflow, pas son
            # chemin complet (`.github/workflows/pr-gate.yml` -> `pr-gate.yml`).
            workflows.append(os.path.basename(path))
    for path in workflows:
        base_run = base_run_for(path, base_branch)
        if not base_run:
            base_sources.append({"workflow": path, "run": None, "verdict": False})
            continue
        tests, verdict = failing_tests_of_run(base_run)
        base_tests |= tests
        base_verdict = base_verdict or verdict
        base_sources.append(
            {"workflow": path, "run": base_run, "verdict": verdict,
             "failing_tests": sorted(tests)}
        )

    classification = classify(pr_tests, base_tests, base_verdict)

    replay: dict[str, list[str]] = {}
    if with_replay:
        candidates = {
            row["test"].split("::", 1)[0]
            for row in classification
            if row["verdict"] != "herite_de_la_base"
        }
        replay = replay_on_base(base_ref, sorted(candidates))
        for row in classification:
            if row["verdict"] == "herite_de_la_base":
                continue
            base_failures = replay.get(row["test"].split("::", 1)[0], [])
            if row["test"] in base_failures:
                row["verdict"] = "herite_de_la_base"
                row["raison"] = "le rejeu sur la base reproduit le meme echec"
                row["remede"] = REMEDES["herite_de_la_base"]
            elif row["verdict"] == "candidat_introduit_par_la_pr":
                row["raison"] = (
                    "le rejeu sur la base ne reproduit pas l'echec : le test "
                    "echoue seulement avec la PR"
                )

    return {
        "pr": pr,
        "head": sha,
        "red_jobs": pr_jobs,
        "base_branch": base_branch,
        "base_sources": base_sources,
        "base_failing_tests": sorted(base_tests),
        "base_verdict": base_verdict,
        "classification": classification,
        "counts": summarize(classification),
        "replay": replay,
    }


def _print_report(result: dict) -> None:
    counts = result["counts"]
    print(f"PR #{result['pr']} — tete {result['head'][:12]}")
    print(f"base : branche {result['base_branch']}")
    for source in result["base_sources"]:
        print(
            f"  workflow {source['workflow']} — run {source['run']} — "
            + ("verdict rendu" if source["verdict"] else "aucun verdict lisible")
        )
    print(
        "verdict de la base : "
        + ("rendu" if result["base_verdict"] else "ABSENT (aucune base exploitable)")
    )
    if not result["classification"]:
        print("aucun test en echec releve sur les jambes rouges de la PR")
        return
    for row in result["classification"]:
        print(f"  [{row['verdict']}] {row['test']}")
        print(f"      {row['raison']}")
        print(f"      {row.get('remede') or REMEDES.get(row['verdict'], '')}")
    print(
        "compte : "
        + ", ".join(f"{key} = {value}" for key, value in counts.items())
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Classe les tests en echec d'une PR : herites de la base ou "
            "introduits par la PR (rejeu local en option)."
        )
    )
    parser.add_argument("--pr", required=True, help="numero de la PR")
    parser.add_argument(
        "--base-branch", default="main", help="branche de base (defaut : main)"
    )
    parser.add_argument(
        "--base-ref",
        default="origin/main",
        help="ref rejouee pour le discriminant local (defaut : origin/main)",
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="rejouer les fichiers de test sur la base (discriminant local)",
    )
    parser.add_argument("--json", action="store_true", help="sortie JSON")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="code de sortie 1 si un candidat n'est pas tranche",
    )
    args = parser.parse_args(argv)

    try:
        result = analyse(
            pr=int(args.pr),
            base_branch=args.base_branch,
            base_ref=args.base_ref,
            with_replay=bool(args.replay),
        )
    except RuntimeError as exc:
        print(f"ERREUR instrument : {exc}", file=sys.stderr)
        return 2
    except (ValueError, TypeError, KeyError) as exc:
        print(f"ERREUR lecture : {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        _print_report(result)

    if args.strict and result["counts"].get("candidat_introduit_par_la_pr"):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
