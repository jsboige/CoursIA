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
``infra_pas_contenu``
    le rouge **n'est pas** un echec de contenu : le gate nomme un check mort
    sans verdict (mur de temps declare, annulation, runner perdu). Mesure du
    2026-12-16 sur le rouge reel de #32389 : « checks that hit their declared
    timeout-minutes: Scripts Tests (CPU) (2) (cancelled, 47m29s, declared
    timeout-minutes: 44) » — aucun test n'y est nomme, et un organe limite aux
    identifiants pytest y reste muet. Le remede est alors celui que le gate
    lui-meme ecrit : relancer la jambe **enfant**, jamais le gate (#15905).
``dwell_minuteur``
    le rouge n'est pas un defaut : le gate annonce son plancher d'age de tete
    (« DWELL -- tete du ..., 42 min -- plancher 120 min, reste 78 min »).
    Mesure du 2026-12-16 sur le rouge reel de #32390. Le gate y ecrit « rien a
    corriger dans le code : cette jambe est un minuteur » : la lane enchaîne
    un autre grain, la candidate attend.

Chaque ligne porte aussi le **REMEDE** (``remede`` en JSON) : ce qu'il faut
faire quand le gate est rouge. Pour ``herite_de_la_base``, le remede n'est pas
le rerun mais ``gh pr update-branch`` -- le workflow checkout le commit de
fusion calcule au declenchement de l'evenement, un rerun rejoue le meme commit
et resterait rouge.

Une jambe rouge dont le **journal** n'a pas pu etre lu sort en ``inconnu``,
avec la raison : elle ne disparait pas du rapport. Une lecture qui echoue ne
se lit pas comme une absence de rouge -- la branche base dit la meme chose
depuis toujours (« je n'ai pas pu lire »), la branche PR le disait moins
(mesure du 2026-12-16, revue Hermes de #32384 : l'organe rendait « aucun
test ni check en echec releve » sur une PR qui portait deux jambes rouges).

Le verdict par defaut est **sans consequence** : l'organe mesure et nomme, il
ne pose aucune retenue et ne bloque aucun merge (``--strict`` ne fait que
changer le code de sortie).

Deux moities
-------------
La **lecture et le classement** vivent dans le module pur
``scripts/ci/pr_gate_red_classify.py`` : il lit un texte (le verdict du gate,
un journal pytest) et rend des donnees -- il ne parle ni au reseau, ni au
disque, ni a l'horloge, ni au journal, et n'importe jamais l'organe. L'organe
garde les **effets** : lecture des check-runs, rejeu local, rapport, code de
sortie.

La scission est nee du **cliquet de taille** : l'organe mesurait 960 lignes,
au-dela du plafond des scripts neufs (800 lignes). Les deux moities restent
sous le plafond, sans epinglage (`scripts/tests/test_script_size_ratchet.py`).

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
import shutil
import subprocess
import sys
import tempfile

REPO = "jsboige/CoursIA"
#: Borne de travail : combien de jambes rouges de la base on ouvre.
MAX_BASE_JOBS = 6
#: Borne de travail : combien de runs candidats de la base on essaie.
MAX_BASE_RUNS = 4
#: Delai d'un rejeu local, en secondes.
REPLAY_TIMEOUT = 1800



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

# --------------------------------------------------------------------------
# La moitie pure : lecture du verdict du gate, classement, compte
# --------------------------------------------------------------------------
# L'organe ne recalcule aucun verdict : il lit le texte que le gate a
# publie et le module pur en fait le classement. La dependance va dans un
# seul sens -- le module pur n'importe JAMAIS l'organe.
try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Les noms publics du module pur, reexportes tels quels : les tests et les
#: appelants existants ne changent pas d'adresse.
ANSI = _pur.ANSI
ANSI_ANY = _pur.ANSI_ANY
FAILED_ID = _pur.FAILED_ID
GATE_CHECK_ENTRY = _pur.GATE_CHECK_ENTRY
GATE_CLAUSE_DWELL = _pur.GATE_CLAUSE_DWELL
GATE_CLAUSE_FAILING = _pur.GATE_CLAUSE_FAILING
GATE_CLAUSE_TIMEOUT = _pur.GATE_CLAUSE_TIMEOUT
GATE_CLAUSE_UNCONCLUDED = _pur.GATE_CLAUSE_UNCONCLUDED
GREEN = _pur.GREEN
RED = _pur.RED
REMEDES = _pur.REMEDES
REMEDE_JOURNAL_ILLEGIBLE = _pur.REMEDE_JOURNAL_ILLEGIBLE
RUN_JOB_URL = _pur.RUN_JOB_URL
VERDICT_DWELL = _pur.VERDICT_DWELL
VERDICT_INFRA = _pur.VERDICT_INFRA
_named_checks = _pur._named_checks
classify = _pur.classify
classify_checks = _pur.classify_checks
classify_dwell = _pur.classify_dwell
classify_unreadable = _pur.classify_unreadable
parse_dwell = _pur.parse_dwell
parse_failing_tests = _pur.parse_failing_tests
parse_gate_checks = _pur.parse_gate_checks
parse_job_id = _pur.parse_job_id
parse_run_id = _pur.parse_run_id
summarize = _pur.summarize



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

    Sans le module voisin, l'organe **echoue** (fail-closed) au lieu de
    replier : un repli « on garde la premiere jambe rencontree » depend de
    l'ordre REST, qui n'est pas une garantie, et rend un « PR gate rouge »
    faux sur un cas ou la jambe la plus recente est verte (mesure du
    2026-12-16, revue Hermes de #32384 : le repli sans voisin rendait
    `failure` la ou le voisin rendait `success`).
    """
    try:
        from check_run_state import fold_latest as _fold
    except ImportError as exc:
        raise RuntimeError(
            "module voisin `scripts/check_run_state.py` absent : le fold par nom "
            "ne peut pas etre reimplemente (fail-closed) -- "
            f"{exc}"
        ) from exc
    return _fold(legs)


def read_job_log(job_id: int) -> str:
    """Journal d'une job, en texte, sans sequence d'echappement.

    Les journaux CI **portent** des sequences d'echappement terminal (540
    d'echappements dans le seul journal d'un shard, mesure du 2026-12-16) :
    elles sont retirees ici, avant toute lecture, pour qu'un identifiant de
    test ne soit pas coupe au milieu par une sequence de couleur.
    """
    return ANSI_ANY.sub("", _gh([f"repos/{REPO}/actions/jobs/{job_id}/logs"]))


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
    tests, verdict, _checks = run_evidence(run_id, max_jobs)
    return tests, verdict


def run_evidence(
    run_id: int,
    max_jobs: int = MAX_BASE_JOBS,
    errors: list[str] | None = None,
) -> tuple[set[str], bool, dict]:
    """Preuves d'un run : (tests en echec, le run a-t-il rendu un verdict, checks du gate).

    Les trois lectures partagent **un seul** passage de journaux : un shard de
    200 Ko n'est pas lu deux fois pour la meme question.

    ``errors`` receoit, si on le fournit, la raison pour laquelle un journal
    n'a pas pu etre lu : la base dit alors « je n'ai pas pu lire », jamais
    « il n'y avait rien » (la branche PR doit dire la meme chose -- mesurage
    du 2026-12-16 sur la revue Hermes de #32384).
    """
    jobs = read_run_jobs(run_id)
    verdict = bool(jobs)
    tests: set[str] = set()
    checks: dict[str, list[dict]] = {"failing": [], "timed_out": [], "unconcluded": []}
    for job in [job for job in jobs if (job.get("conclusion") or "") in RED][:max_jobs]:
        job_id = job.get("id")
        if not job_id:
            continue
        try:
            log = read_job_log(int(job_id))
        except RuntimeError as exc:
            verdict = False
            if errors is not None:
                errors.append(f"job {job_id} : {exc}")
            break
        tests.update(parse_failing_tests(log))
        parsed = parse_gate_checks(log)
        for key in checks:
            checks[key].extend(parsed[key])
    return tests, verdict, checks


def _base_reason(read_errors: list[str]) -> str:
    """Pourquoi la base n'a pas rendu de verdict exploitable.

    La base dit **« je n'ai pas pu lire »**, jamais « il n'y avait rien » :
    c'est la meme regle que la branche PR (revue Hermes de #32384 : les deux
    branches doivent rendre le meme verdict d'illisibilite).
    """
    if read_errors:
        return "aucun journal de la base lisible : " + " ; ".join(read_errors)
    return "aucun verdict exploitable dans les runs candidats"


def base_runs_for(workflow_path: str, base_branch: str) -> list[int]:
    """Runs candidats du workflow donne sur la branche de base, par ordre de preference.

    On privilegie les runs **rouges** conclus (ceux qui portent un echec de
    contenu a comparer), puis les verts (un run vert rend un verdict : rien
    n'y echoue, c'est une base exploitable). Un run en cours n'a pas de
    verdict, un run `cancelled` non plus -- le gate lui-meme le dit : une
    annulation n'est pas un echec.

    La liste est **ordonnee** et l'analyse la parcourt jusqu'a trouver un run
    lisible : un run ancien peut avoir perdu ses jobs (mesure du 2026-12-16 :
    le run `48505715726`, du 2026-12-10, ne rend **aucune** jambe -- l'API
    ne sert plus ses enregistrements), et s'arreter sur lui ferait dire
    « base absente » alors qu'un run plus recent, lui, est lisible.
    """
    payload = _gh_json(
        [
            f"repos/{REPO}/actions/workflows/{workflow_path}/runs"
            f"?branch={base_branch}&per_page=20"
        ]
    )
    if not isinstance(payload, dict):
        return []
    runs = payload.get("workflow_runs") or []
    reds: list[int] = []
    greens: list[int] = []
    for run in runs:
        if not isinstance(run, dict):
            continue
        if run.get("status") != "completed":
            continue
        if run.get("conclusion") in RED:
            reds.append(int(run["id"]))
        elif run.get("conclusion") in GREEN:
            greens.append(int(run["id"]))
    return reds + greens


def base_run_for(workflow_path: str, base_branch: str) -> int | None:
    """Premier run candidat du workflow sur la branche de base, ou None."""
    candidates = base_runs_for(workflow_path, base_branch)
    return candidates[0] if candidates else None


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
    pr_checks: dict[str, list[dict]] = {
        "failing": [],
        "timed_out": [],
        "unconcluded": [],
    }
    for name, leg in sorted(reds.items()):
        job_id = parse_job_id(leg.get("details_url") or "")
        run_id = parse_run_id(leg.get("details_url") or "")
        failing: list[str] = []
        log = ""
        log_error = ""
        checks: dict[str, list[dict]] = {
            "failing": [],
            "timed_out": [],
            "unconcluded": [],
        }
        if job_id:
            try:
                log = read_job_log(job_id)
            except RuntimeError as exc:
                # Une lecture qui echoue ne se lit PAS comme « rien » : la
                # jambe est muette, pas verte (revue Hermes de #32384,
                # 2026-12-16 : l'organe rendait « aucun test ni check en echec
                # releve » sur une PR qui portait deux jambes rouges).
                log = ""
                log_error = str(exc)
        else:
            log_error = "aucun identifiant de job dans l'URL du check-run"
        failing = parse_failing_tests(log)
        checks = parse_gate_checks(log)
        pr_tests.extend(failing)
        for key in pr_checks:
            pr_checks[key].extend(checks[key])
        dwell = parse_dwell(log)
        pr_jobs.append(
            {
                "name": name,
                "job_id": job_id,
                "run_id": run_id,
                "failing_tests": failing,
                "gate_checks": checks,
                "dwell": dwell,
                "journal_illisible": bool(log_error),
                "raison_illisible": log_error,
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
    base_checks: dict[str, list[dict]] = {
        "failing": [],
        "timed_out": [],
        "unconcluded": [],
    }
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
    # Les checks que le gate nomme sont resolus vers leur run **ENFANT** : c'est
    # ce run qui porte les tests en echec, et c'est son workflow qui doit etre
    # compare a la base. Le workflow du gate, lui, n'a pas de base recente
    # (le gate ne tourne que sur `pull_request` et sur quelques `push`) : sans
    # ce detour, la base rend « absente » et l'heritage devient introuvable.
    for check_name in _named_checks(pr_checks):
        leg = legs.get(check_name)
        if not leg:
            continue
        run_id = parse_run_id(leg.get("details_url") or "")
        if not run_id:
            continue
        try:
            path = read_run(run_id).get("path") or ""
        except RuntimeError:
            path = ""
        if path:
            name = os.path.basename(path)
            if name not in workflows:
                workflows.append(name)
    for path in workflows:
        candidates = base_runs_for(path, base_branch)
        if not candidates:
            base_sources.append({"workflow": path, "run": None, "verdict": False})
            continue
        # On parcourt les candidats jusqu'a trouver un run **lisible** : un run
        # ancien peut avoir perdu ses jobs, et s'arreter sur lui ferait dire
        # « base absente » alors qu'un run plus recent est lisible.
        used: tuple[set[str], bool, dict] | None = None
        used_run: int | None = None
        tried: list[int] = []
        read_errors: list[str] = []
        for candidate in candidates[:MAX_BASE_RUNS]:
            tried.append(candidate)
            tests, verdict, checks = run_evidence(candidate, errors=read_errors)
            if verdict or tests or checks["failing"] or checks["timed_out"]:
                used = (tests, verdict, checks)
                used_run = candidate
                break
        if used is None:
            base_sources.append(
                {"workflow": path, "run": None, "verdict": False,
                 "candidates": tried,
                 "raison": _base_reason(read_errors)}
            )
            continue
        tests, verdict, checks = used
        base_tests |= tests
        base_verdict = base_verdict or verdict
        for key in base_checks:
            base_checks[key].extend(checks[key])
        base_sources.append(
            {"workflow": path, "run": used_run, "verdict": verdict,
             "failing_tests": sorted(tests),
             "gate_checks": checks,
             "candidates": tried,
             "raison": _base_reason(read_errors)}
        )

    classification = classify(pr_tests, base_tests, base_verdict)
    classification += classify_checks(pr_checks, base_checks, base_verdict)
    # Le DWELL n'est ni un test ni un check : c'est un minuteur annonce par le
    # gate. Il passe avant tout, car il dit explicitement qu'il n'y a rien a
    # corriger dans le code.
    for job in pr_jobs:
        if job.get("dwell"):
            classification.insert(0, classify_dwell(job["name"], job["dwell"]))
    # Une jambe rouge dont le journal n'a pas pu etre lu sort en `inconnu` :
    # elle ne peut ni disparaitre (silence presente comme une absence de
    # rouge) ni etre presente comme un verdict de contenu.
    for job in pr_jobs:
        if job.get("journal_illisible"):
            classification.insert(
                0, classify_unreadable(job["name"], job["raison_illisible"])
            )

    replay: dict[str, list[str]] = {}
    if with_replay:
        candidates = {
            row["test"].split("::", 1)[0]
            for row in classification
            if row["verdict"] != "herite_de_la_base"
            and row.get("kind") == "test"
        }
        replay = replay_on_base(base_ref, sorted(candidates))
        for row in classification:
            if row["verdict"] == "herite_de_la_base":
                continue
            if row.get("kind") != "test":
                # Un check n'a pas de fichier de test a rejouer : le rejeu ne
                # peut rien dire de lui (il est tranche par la lecture du gate).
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
            + (
                f" ({source['raison']})"
                if source.get("raison") and not source["verdict"]
                else ""
            )
        )
    print(
        "verdict de la base : "
        + ("rendu" if result["base_verdict"] else "ABSENT (aucune base exploitable)")
    )
    if not result["classification"]:
        print(
            "aucun test ni check en echec releve sur les jambes rouges de la PR"
        )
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
