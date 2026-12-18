#!/usr/bin/env python3
"""Classe un rouge de gate : **herite de la base** ou **introduit par la PR**.

Motif (friction montee en c0362 par cette lane, mesuree sur #32293 et #32367) :
le verdict du `PR gate` ne distingue pas un echec **herite de `main`** d'un
echec **introduit par la PR**. Les deux se lisent comme « la PR est rouge »,
donc chaque lane re-derive le defaut a la main -- un rejeu local de 150 s
par PR, sur une cause qui ne lui appartient pas.

Chaine de causalite mesuree le 16/12 (preuve dans le corps de la PR) : sur
`main` (`85aa3f72b0a85`), ``pytest scripts/notebook_tools/tests/
test_check_lib_versions.py -q`` rend **2 failed, 155 passed** -- une divergence
fantome (CsvHelper 27.1.1) ; sur la tete de #32293 (`f0b2a188`), qui **ne
touche aucun de ces fichiers**, le shard `Scripts Tests (CPU) (1)` echoue sur
**exactement les deux memes tests** (2 failed, 13 027 passed) ; le `PR gate`
herite alors le rouge, et la lane voit une PR rouge alors que son diff est
innocent.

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

Le **mode « run »** (`--run <run_id>`) repond a la meme question pour un
**run de workflow** plutot qu'une PR : « quels tests ont echoue dans ce
shard, et la base les echoue-t-elle aussi ? » (#32169). La base est alors le
run du meme workflow sur la branche de base **anterieur** au run analyse :
l'etat d'avant, pas l'etat d'apres.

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
    timeout-minutes: 44) » — aucun test n'y est nomme. Le remede est alors
    celui que le gate lui-meme ecrit : relancer la jambe **enfant**, jamais le
    gate (#15905).
``dwell_minuteur``
    le rouge n'est pas un defaut : le gate annonce son plancher d'age de tete
    (« DWELL -- tete du ..., 42 min -- plancher 120 min, reste 78 min »), et
    ecrit « rien a corriger dans le code : cette jambe est un minuteur » :
    la lane enchaîne un autre grain, la candidate attend.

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

Cinq moities
------------
La **lecture et le classement** vivent dans le module pur
``scripts/ci/pr_gate_red_classify.py`` : il lit un texte (le verdict du gate,
un journal pytest) et rend des donnees -- il ne parle ni au reseau, ni au
disque, ni a l'horloge, ni au journal, et n'importe jamais l'organe. Le
**rejeu local** (worktree jetable + pytest) est isole dans
``scripts/ci/pr_gate_red_replay.py`` : il ecrit sur le depot, la ou l'organe
ne fait que lire GitHub. Le **choix de la base**, le **mode run**, la
**lecture paginee des jambes** et le **rendu en texte** ont chacun leur
module (`pr_gate_red_base.py`, `pr_gate_red_run.py`, `pr_gate_red_jobs.py`,
`pr_gate_red_report.py`). L'organe garde le reste : lecture des check-runs
et des runs, calcul, code de sortie.

La scission est nee du **cliquet de taille** : l'organe mesurait 960 lignes,
au-dela du plafond des scripts neufs (800 lignes). Les moities restent sous
le plafond, sans epinglage (`scripts/tests/test_script_size_ratchet.py`).

Usage
-----
    python scripts/ci/classify_pr_gate_red.py --pr 32293
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --json
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --replay
    python scripts/ci/classify_pr_gate_red.py --pr 32293 --base-ref origin/main
    python scripts/ci/classify_pr_gate_red.py --run 48505715726

Sortie : 0 = lecture faite ; 1 = ``--strict`` et au moins un candidat non
 tranche ; 2 = instrument incomplet (reseau, GH_TOKEN, API).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys

REPO = "jsboige/CoursIA"
#: Borne de travail : combien de jambes rouges de la base on ouvre.
MAX_BASE_JOBS = 6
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
classify_legs = _pur.classify_legs
classify_population_tronquee = _pur.classify_population_tronquee
classify_unreadable = _pur.classify_unreadable

#: Le choix de la base est **partage** par le mode PR et le mode run : il vit
#: dans son module, comme le mode run. L'organe ne fait que le relayer en
#: passant ses lectures -- la dependance va dans un seul sens.
try:
    import pr_gate_red_base as _base
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_base as _base  # type: ignore[no-redef]

#: Borne de travail : combien de runs candidats de la base on essaie.
MAX_BASE_RUNS = _base.MAX_BASE_RUNS

#: La lecture des jambes d'un run est **paginee** et isolee : elle vit dans
#: son module, comme le choix de la base et le mode run. L'organe ne fait
#: que le relayer en passant ses lectures -- la dependance va dans un seul
#: sens.
try:
    import pr_gate_red_jobs as _jobs
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_jobs as _jobs  # type: ignore[no-redef]

#: Le rendu en texte est isole : l'organe lit GitHub et rend des donnees,
#: le module de rendu les imprime. La dependance va dans un seul sens.
try:
    import pr_gate_red_report as _report
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_report as _report  # type: ignore[no-redef]
#: Le rejeu local (worktree jetable + pytest) est isole : il ecrit sur le
#: depot, la ou l'organe ne fait que lire GitHub. Le module est **importe**,
#: jamais recopie.
try:
    import pr_gate_red_replay as _replay
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_replay as _replay  # type: ignore[no-redef]

#: La lecture des check-runs est **paginee** : elle vit dans son module,
#: pour la meme raison de plafond que les autres moities.
try:
    import pr_gate_red_checks as _checks
except ImportError:  # pragma: no cover - repli quand l'organe est importe en paquet
    from scripts.ci import pr_gate_red_checks as _checks  # type: ignore[no-redef]
parse_dwell = _pur.parse_dwell

parse_failing_tests = _pur.parse_failing_tests
parse_gate_checks = _pur.parse_gate_checks
parse_job_id = _pur.parse_job_id
parse_run_id = _pur.parse_run_id
summarize = _pur.summarize


#: `gh` refuse d'afficher un journal qui porte des sequences d'echappement
#: terminal sans `--allow-escape-sequences` (mesure du 2026-12-16 sur gh
#: 2.106.0) ; les versions plus anciennes ne connaissent pas le drapeau et
#: le refusent. On le tente, on **retombe sans lui** quand `gh` le refuse,
#: et on ne le retentera plus (le support est memorise pour le process).
GH_ESCAPE_FLAG = "--allow-escape-sequences"

#: None = inconnu, True = version qui connait le drapeau, False = version
#: qui l'ignore.
_GH_ESCAPE_SUPPORT: bool | None = None


def _gh_once(args: list[str], with_escape: bool) -> subprocess.CompletedProcess:
    """Un appel `gh api`, avec ou sans le drapeau d'echappement."""
    prefix = ["gh", "api", GH_ESCAPE_FLAG] if with_escape else ["gh", "api"]
    return subprocess.run(
        [*prefix, *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def _gh(args: list[str]) -> str:
    """Un appel `gh api` en texte. Erreur -> RuntimeError (rc 2 au final).

    Le drapeau d'echappement est passe quand la version de `gh` du siege le
    connait ; sur une version plus ancienne, l'appel est rejoue sans lui --
    c'est le message d'erreur de `gh` qui le dit, jamais une supposition sur
    la version.
    """
    global _GH_ESCAPE_SUPPORT
    if _GH_ESCAPE_SUPPORT is False:
        proc = _gh_once(args, False)
    else:
        proc = _gh_once(args, True)
        if proc.returncode != 0 and "unknown flag" in (proc.stderr or ""):
            # `gh` ne connait pas le drapeau : on rejoue sans, et on ne le
            # retentera plus sur ce process.
            _GH_ESCAPE_SUPPORT = False
            proc = _gh_once(args, False)
        elif proc.returncode == 0:
            _GH_ESCAPE_SUPPORT = True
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
    """Check-runs d'une tete, **paginees** (la population entiere)."""
    return _checks.read_check_runs(sys.modules[__name__], sha)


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


def read_job_payload(job_id: int) -> dict:
    """Charge utile d'un job : elle porte les `steps[]` de la jambe.

    C'est la que se lit le **pas** qui a echoue. Le journal, lui, ne dit pas
    dans quel pas l'echec a eu lieu -- il ne donne que la commande (mesure du
    2026-12-18 sur #32802 : le rouge des trois jambes « Scripts Tests (CPU) »
    etait porte par le pas « Recensement des lectures hors filtre (#31204) »,
    invisible dans le journal).
    """
    payload = _gh_json([f"repos/{REPO}/actions/jobs/{job_id}"])
    return payload if isinstance(payload, dict) else {}


def read_run(run_id: int) -> dict:
    """Metadonnees d'un run (dont le chemin de workflow)."""
    payload = _gh_json([f"repos/{REPO}/actions/runs/{run_id}"])
    if not isinstance(payload, dict):
        raise RuntimeError(f"run {run_id} : reponse inattendue")
    return payload


def read_run_jobs(run_id: int) -> list[dict]:
    """Jambes d'un run, lues **page par page**.

    L'endpoint "get a workflow run" ne rend **pas** la liste des jambes :
    il faut l'endpoint dedie aux jobs. Sans lui, la base parait muette.

    La lecture est paginee : l'endpoint rend 100 jobs par page, et une
    lecture sans pagination perdait les jambes au-dela -- avec elles,
    l'echec qu'elles portaient (revue du coordinateur sur #32409, 2026-12-17 :
    "un seul echec en 101e position disparait"). Au-dela de la borne, la
    troncature est **signalee** : l'inventaire n'est pas rendu comme complet.
    """
    return _jobs.read_run_jobs(sys.modules[__name__], run_id)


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

    ``errors`` recoit, si on le fournit, la raison pour laquelle un journal
    n'a pas pu etre lu : la base dit alors "je n'ai pas pu lire", jamais
    "il n'y avait rien" (la branche PR doit dire la meme chose -- mesurage
    du 2026-12-16 sur la revue Hermes de #32384).

    Un inventaire **tronque** ne rend aucun verdict : les jambes non lues
    peuvent porter l'echec, donc le silence du run ne prouve rien.
    """
    return _jobs.run_evidence(
        sys.modules[__name__], run_id, max_jobs=max_jobs, errors=errors
    )


#: La raison d'une base muette : « je n'ai pas pu lire », jamais « il n'y avait
#: rien » (revue Hermes de #32384 -- les deux branches doivent rendre le meme
#: verdict d'illisibilite). Le module de base porte la formulation ; l'organe
#: et le mode run ne font que la relayer.
_base_reason = base_reason = _base.base_reason


def base_runs_for(
    workflow_path: str,
    base_branch: str,
    before: str | None = None,
    exclude_run_id: int | None = None,
    exclude_head_sha: str | None = None,
) -> list[int]:
    """Runs candidats du workflow donne sur la branche de base.

    La selection vit dans `scripts/ci/pr_gate_red_base.py` : elle est
    partagee par le mode PR et le mode run.
    """
    return _base.base_runs_for(
        sys.modules[__name__],
        workflow_path,
        base_branch,
        before=before,
        exclude_run_id=exclude_run_id,
        exclude_head_sha=exclude_head_sha,
    )


def base_run_for(workflow_path: str, base_branch: str) -> int | None:
    """Premier run candidat du workflow sur la branche de base, ou None."""
    candidates = base_runs_for(workflow_path, base_branch)
    return candidates[0] if candidates else None


def pick_base_run(
    workflow: str,
    base_branch: str,
    before: str | None = None,
    errors: list[str] | None = None,
    exclude_run_id: int | None = None,
    exclude_head_sha: str | None = None,
) -> tuple[tuple[set[str], bool, dict] | None, int | None, list[int]]:
    """Choisit le run de base **lisible** : (preuves, run retenu, candidats)."""
    return _base.pick_base_run(
        sys.modules[__name__],
        workflow,
        base_branch,
        before=before,
        errors=errors,
        exclude_run_id=exclude_run_id,
        exclude_head_sha=exclude_head_sha,
    )


# --------------------------------------------------------------------------
# Rejeu local sur la base
# --------------------------------------------------------------------------
def replay_on_base(base_ref: str, test_files: list[str]) -> dict[str, list[str]]:
    """Rejoue des fichiers de test dans un worktree jetable a la base.

    Le rejeu **ecrit** sur le depot (worktree jetable) : il est isole dans
    `scripts/ci/pr_gate_red_replay.py`, qui tient le plafond de taille des
    scripts neufs et separe la preoccupation « rejeu local » de la lecture
    GitHub. Le module est **importe**, jamais recopie.
    """
    return _replay.replay_on_base(base_ref, test_files, timeout=REPLAY_TIMEOUT)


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

    # La population des check-runs peut etre **tronquee** a la borne de
    # lecture : les check-runs non lus peuvent porter le rouge. La troncature
    # est **declaree** (elle porte les check-runs lus), jamais absorbée en
    # silence : une population partielle ne se lit pas comme une population
    # entiere (revue du coordinateur sur #32409, 2026-12-17).
    population = ""
    try:
        check_runs = read_check_runs(sha)
    except _checks.PopulationTronquee as exc:
        check_runs = list(exc.runs)
        population = str(exc)
    legs = fold_latest(check_runs)
    reds = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() in RED
    }
    # Les jambes **annulees** ne sont pas rouges (leur conclusion n'est pas
    # dans `RED`), mais `gh pr checks` les rend `fail` : quand la PR n'a
    # aucun rouge de contenu, le silence de l'organe laisse croire que tout
    # va bien. Elles sont donc lues, et nommees -- mais seulement si la PR
    # n'a **aucun** rouge : sinon la classification n'est pas vide et les
    # annulations n'ajouteraient que du bruit (mesure du 2026-12-18 sur
    # #32562 : run 50274126535, etape `Aggregate check verdicts`).
    annules = {
        name: leg
        for name, leg in legs.items()
        if (leg.get("conclusion") or "").lower() == "cancelled"
    }

    pr_tests, pr_jobs, pr_checks = _jobs.collect_red_legs(
        reds, read_job_log, read_job_payload
    )
    annulees = (
        _jobs.collect_cancelled_logs(annules, read_job_log) if not pr_jobs else []
    )

    # La base : pour chaque workflow porte par une jambe rouge de la PR, le
    # run le plus recent sur la branche de base. Les jeux d'echecs de la base
    # sont **fusionnes** : un test peut echouer dans le shard de la base ou
    # dans un autre job du meme workflow, et la question posee -- « ce test
    # echoue-t-il deja sans la PR ? » -- se repond par l'union.
    base_tests: set[str] = set()
    base_verdict = False
    base_sources: list[dict] = []
    base_read_errors: list[str] = []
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
        read_errors: list[str] = []
        used, used_run, tried = pick_base_run(path, base_branch, errors=read_errors)
        # Les lectures perdues sont portees jusqu'au classement : une base
        # qui a rendu un verdict mais perdu une lecture candidate ne couvre
        # pas la lecture perdue -- imputer « candidat » sur ce silence
        # serait accuser la PR d'un echec que la base n'a pas pu montrer.
        base_read_errors.extend(read_errors)
        if used is None:
            base_sources.append(
                {"workflow": path, "run": None, "verdict": False,
                 "candidates": tried,
                 "read_errors": list(read_errors),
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
             "read_errors": list(read_errors),
             "raison": _base_reason(read_errors, verdict)}
        )

    classification = classify(pr_tests, base_tests, base_verdict, base_read_errors)
    classification += classify_checks(
        pr_checks, base_checks, base_verdict, base_read_errors
    )
    # Un rouge porte par un **PAS** du workflow (un script qui sort en 1) ne
    # porte ni identifiant de test ni clause de gate : sans cette ligne, il
    # disparaissait du verdict, et la lane le rediagnostiquait a la main
    # (mesure du 2026-12-18 sur #32802).
    base_green = bool(
        base_verdict and not base_tests and not any(base_checks.values())
    )
    classification += _pur.classify_steps(pr_jobs, base_green)
    # Une jambe ANNULEE n'est pas un rouge : elle est nommee quand la PR
    # n'a aucun rouge de contenu, pour que le silence de l'organe ne se
    # lise pas comme « rien a corriger » la ou `gh pr checks` rend `fail`.
    for row in annulees:
        classification.append(_pur.classify_cancelled(row["name"], row["log"]))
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
    # Une population de check-runs tronquee sort en `inconnu` : les
    # check-runs non lus peuvent porter le rouge, donc la population lue ne
    # prouve ni l'absence ni la presence d'un echec.
    if population:
        classification.insert(0, classify_population_tronquee(population))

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
        "annules": [
            {
                "name": row["name"],
                "job_id": row["job_id"],
                "starved": _pur.parse_starved(row["log"]),
                "journal_illisible": row["journal_illisible"],
            }
            for row in annulees
        ],
        "base_branch": base_branch,
        "base_sources": base_sources,
        "base_failing_tests": sorted(base_tests),
        "base_verdict": base_verdict,
        "base_read_errors": base_read_errors,
        "base_lecture": "incomplete" if base_read_errors else "lisible",
        "population_check_runs": {
            "tronquee": bool(population),
            "raison": population,
        },
        "classification": classification,
        "counts": summarize(classification),
        "replay": replay,
    }


def analyse_run(run_id: int, base_branch: str) -> dict:
    """Analyse complete d'un **run** de workflow (mode « run »).

    Le corps du mode run vit dans `scripts/ci/pr_gate_red_run.py` : reunis
    dans un seul fichier, les deux modes depassaient le plafond des scripts
    neufs (800 lignes, `scripts/tests/test_script_size_ratchet.py`). Le
    module **recoit** les lectures -- il n'importe jamais l'organe, et la
    dependance va dans un seul sens.
    """
    from pr_gate_red_run import analyse_run as _analyse_run

    return _analyse_run(run_id, base_branch, sys.modules[__name__])


#: Le rendu en texte est isole dans son module ; le nom public reste le
#: meme (les tests et les appelants existants ne changent pas d'adresse).
_print_report = _report.print_report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Classe les tests en echec : herites de la base ou introduits par "
            "la PR (rejeu local en option). Le mode « run » vise un run de "
            "workflow plutot qu'une PR."
        )
    )
    parser.add_argument("--pr", type=int, help="numero de la PR (mode PR)")
    parser.add_argument(
        "--run",
        type=int,
        help="identifiant du run de workflow a analyser (mode run)",
    )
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

    if bool(args.pr) == bool(args.run):
        parser.error("il faut exactement un de --pr et --run")
    if args.run and (args.replay or args.base_ref != "origin/main"):
        # Un drapeau ignore en silence est un mensonge : le mode run compare
        # a un run de la base, il ne rejoue rien en local.
        parser.error(
            "--replay et --base-ref ne s'appliquent qu'au mode --pr : le mode "
            "run compare a un run de base, il ne rejoue aucun test en local"
        )

    try:
        if args.run:
            result = analyse_run(
                run_id=int(args.run),
                base_branch=args.base_branch,
            )
        else:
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
