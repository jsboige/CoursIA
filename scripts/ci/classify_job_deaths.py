#!/usr/bin/env python3
"""Classify CI job deaths on a branch: infrastructural vs real failures.

Issue #15055 : les 4 rouges de main de la fenetre 2026-09-06T13:32Z ->
2026-09-07T11:05Z ne sont pas des regressions de contenu mais des jobs morts
sur le parc de runners auto-heberges. Le défaut mesuré : le motif de mort
n'est PAS visible au niveau run (la conclusion agrégée masque la cause), et
l'identifier exigeait d'ouvrir chaque job à la main.

Pourtant la cause est LISIBLE PAR API : GitHub pose une annotation sur le
check-run du job quand il meurt d'une cause infrastructurelle. Cet outil la
lit et rend le motif comptable sans intervention manuelle :

  * ``NO_RUNNER_ACQUIRED``   -- "The job was not acquired by Runner of type
    self-hosted even after multiple attempts". Job cancelled, jamais assigne
    (runner_name vide, 0/0 steps), ~3 min entre queue et annulation : le
    dispatcher GitHub a renonce apres echecs repetes d'acquisition du runner.
  * ``RUNNER_LOST_COMM``     -- "The self-hosted runner lost communication
    with the server". Job failure, runner assigne, N/M steps resolues, les
    suivantes en ``null`` : l'agent a perdu la connexion en cours de route.
  * ``TIMEOUT``              -- "has exceeded the maximum execution time"
    (``timeout-minutes`` du workflow).
  * ``OOM``                  -- "Out of memory." Job failure, runner assigne,
    etape courante en ``null`` (jamais resolue), aucune etape en ``failure`` :
    le parc a manque de memoire et le job est mort en cours d'execution. La
    cause est le PARC, pas le diff.
  * ``WORKER_DEATH``         -- mort du parc qui se manifeste en ``failure``
    d'ETAPE : le worker xdist meurt (famine de ressources), le pool se detruit,
    pytest sort en ``INTERNALERROR`` ou laisse une exception de teardown ;
    l'etape conclud ``failure`` et l'annotation reste **generique**
    ("Process completed with exit code 1."). RIEN, cote check-run, ne distingue
    ce cas d'un rouge de contenu -- le LOG est la seule surface qui les separe,
    et il faut l'avoir pour trancher. Mesure 2026-09-21 sur trois jobs de la
    meme suite, trois runners du meme hote : deux morts de worker (aucun test
    nomme au log, signature de mort presente) et un vrai rouge de contenu
    (``short test summary`` avec le test nomme). Classe deliberement
    **conservatrice** : ``short test summary`` present -> jamais reclasse.
  * ``REAL_STEP_FAILURE``    -- au moins une etape en ``failure`` ET aucun
    signe de mort de session au log : le vrai rouge de contenu, le seul qui
    exige une correction du code.
  * ``CANCELLED_OTHER``      -- cancelled sans annotation d'acquisition :
    concurrence (``cancel-in-progress`` inconditionnel, ex. quarto), annulation
    manuelle ou supersession.
  * ``SUPERSEDED_DEATH``    -- mort observee dans une tentative **remplacee**
    depuis : le job est mort, puis une tentative plus recente du meme job a
    ete rejouee. Mesure 2026-12-20 (run ``50514352763``, PR #33013) :
    ``actions/runs/<id>/jobs`` rend par defaut la derniere tentative
    seulement -- 5 jobs, 0 echec -- alors que ``filter=all`` rend les 15 jobs
    des 3 tentatives, dont **2 echecs** (jobs ``155865438126`` et
    ``156294036666``, morts de worker xdist sur
    ``myia-po-2024-linux-docker-1``). Sous la famine de runners, ou chaque
    rouge est rejoue, un run cachait sa propre mort : le census des morts
    d'infra ne comptait plus ce qu'il mesure. La classe est **neutre** --
    elle ne dit ni infra ni contenu, la cause reste celle de la tentative
    courante -- le champ ``cause`` porte le verdict de la cause (annotation
    puis log, comme pour la tentative courante) et le champ ``resolved`` dit
    si la reprise a reussi.

Acceptance #15055 couverte par cette tranche :
  * critere 1 : la cause de l'absence d'assignation est NOMMEE (echec
    d'acquisition, annotation verbatim) et distinguable d'une annulation par
    concurrence dans la trace elle-meme ;
  * critere 2 : le motif de mort est identifiable sans ouvrir le job a la main.

Usage :
  python scripts/ci/classify_job_deaths.py --created 2026-09-06..2026-09-07
  python scripts/ci/classify_job_deaths.py --hours 24 --report census.md
  python scripts/ci/classify_job_deaths.py --sha <SHA complet 40 chars> --json
  python scripts/ci/classify_job_deaths.py --run 34066220916

``--hours N`` est la forme periodique (fenetre glissante des N dernieres
heures) : c'est celle que porte le census planifie
(``.github/workflows/job-deaths-census-advisory.yml``). Elle est exclusive de
``--created``, dont elle est le raccourci calcule.

Une fenetre parcourt les echecs, les annulations puis les succes obtenus
apres plusieurs tentatives. Seuls les runs retenus comptent dans le plafond
``--max-runs``. La recherche par SHA inclut aussi ces succes rejoues.

Note : ``actions/runs?head_sha=`` exige le SHA complet -- un prefixe de 12
caracteres rend 0 run, zero propre indiscernable d'une absence reelle
(mesure #15055). L'argument --sha valide donc la longueur.
"""
from __future__ import annotations

import argparse
from collections.abc import Iterator
import json
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone

REPO_SLUG = "jsboige/CoursIA"

# Annotations verbatim posees par GitHub sur le check-run du job. Le prefixe
# suffit : le texte integral varie selon la version du service.
ANNOTATION_CLASSES: list[tuple[str, str]] = [
    ("not acquired by Runner", "NO_RUNNER_ACQUIRED"),
    ("lost communication with the server", "RUNNER_LOST_COMM"),
    ("exceeded the maximum execution time", "TIMEOUT"),
    # Mesure 2026-09-21 (job 106270875399, runner myia-ai-01-wsl-8) : GitHub
    # pose l'annotation "Out of memory." sur un job tue par le parc. Sans
    # cette entree la classe tombait en UNCATEGORIZED_FAILURE et le rapport
    # annoncait "morts infrastructurelles : 0" -- l'instrument rendait la mort
    # indistinguable d'un rouge de contenu, soit exactement ce qu'il existe
    # pour supprimer.
    ("Out of memory", "OOM"),
    ("The runner has received a shutdown signal", "RUNNER_LOST_COMM"),
]

# Classes dont la cause est le PARC et non le diff. Source unique : la somme
# ``infra`` et son detail sont tous deux derives de cette constante, pour
# qu'une classe ajoutee ici ne puisse pas rester hors du total. La forme
# precedente nommait ces classes DEUX fois -- la somme dans un tuple, le
# detail dans une f-string -- et une troisieme classe n'aurait ete comptee
# que si les deux sites etaient edites (c'est par la que OOM est passe :
# classable, mais hors somme).
INFRA_DEATH_CLASSES: tuple[str, ...] = (
    "NO_RUNNER_ACQUIRED",
    "RUNNER_LOST_COMM",
    "OOM",
    "WORKER_DEATH",
    "GIT_OBJECT_MISSING",
)

# Signatures de mort de SESSION, lues au LOG (pas a l'annotation). Deux sont
# mesurees firsthand le 2026-09-21 sur des jobs de la meme suite, meme hote :
#   * "can't start new thread"        -- job 106268236606 (runner wsl-7) :
#     `pthread_create` rend EAGAIN, stack dans le teardown d'execnet
#     (multi.py termkill -> gateway_base.py _thread.start_new_thread).
#   * "KeyError: <WorkerController"   -- job 106253882998 (runner wsl-8) :
#     le worker `gw5` meurt en cours de session, le scheduleur loadscope
#     d'xdist leve sur un worker encore enregistre (loadscope.py _assign_work_unit).
# La troisieme est RAPPORTEE (triage po-2025, job 106258931264) et non relue
# par moi : abort natif de la roue Linux de HiGHS.
WORKER_DEATH_SIGNATURES: tuple[str, ...] = (
    "can't start new thread",
    "KeyError: <WorkerController",
    "Fatal Python error: Aborted",
    # Signature du garde-fou du depot lui-meme (`scripts/ci/xdist_watchdog.py`,
    # #16288 / #19915) : le watchdog tue un groupe xdist rendu muet, et le
    # job finit en `failure` d'etape SANS nommer aucun test. Mesure
    # 2026-12-20 (job 156294036666, PR #33013, runner
    # `myia-po-2024-linux-docker-1`) : le log porte
    # "##[error]XDIST-WATCHDOG: BLOQUE -- silence de sortie depuis 480 s" et
    # "##[error]XDIST-WATCHDOG: workers morts : gw0", plus
    # "memory.events: ... oom 2, oom_kill 1". Sans ces deux needles, le
    # classifieur rendait ce job REAL_STEP_FAILURE -- un **faux rouge de
    # contenu** pour une mort de parc. Le watchdog annote aussi le
    # check-run ("XDIST-WATCHDOG: workers morts : gw1"), mais l'annotation
    # n'est pas lue quand une etape a echoue : la lecture du log reste le
    # chemin qui tranche.
    "XDIST-WATCHDOG: BLOQUE",
    "XDIST-WATCHDOG: workers morts",
)

# Signatures de la famille GIT_OBJECT_MISSING (issue #18312, mesuree le
# 2026-09-28 sur 13 jobs) : l'hote ne trouve pas un objet du depot au
# checkout ou a la comparaison de base. Le clone est incomplet, git va
# chercher l'objet a la demande et le transfert echoue. Trois signatures,
# toutes lues a l'ANNOTATION du check-run (c'est la surface qu'avait
# balayee la mesure fondatrice) :
#   * "fatal: Could not read <sha>" puis exit 128 -- jobs 108750636316
#     (ai-01-wsl-5, MD Hierarchy Drift Advisory) et 109081425089
#     (ai-01-wsl-2, Notebook Kernel Drift Guard).
#   * "could not fetch <sha> from promisor remote" puis "fetch-pack:
#     invalid index-pack output" -- job 108953753880 (ai-01-wsl-10,
#     Translation Drift Check, etape Checkout PR).
#   * "Process completed with exit code 128." pose sur l'etape de CHECKOUT
#     elle-meme -- jobs 108980481356 (ai-01-wsl-4) et 108947216571
#     (po-2024-linux-docker-4).
# Ce qui n'est PAS en cause : le diff (ces jobs repassent verts au rejeu a
# tete constante, 8 jambes mesurees par po-2025) -- d'ou le classement infra.
GIT_OBJECT_MISSING_NEEDLES: tuple[str, ...] = (
    "from promisor remote",
    "invalid index-pack output",
)

# "Could not read " exige un SHA adjacent : le verbe seul se rencontre dans
# des messages de contenu (fichier illisible par un test), seul le couple
# verbe + hexa designe l'operation git sur un objet du depot.
GIT_OBJECT_READ_RE = re.compile(r"Could not read [0-9a-fA-F]{7,40}")
GIT_PROMISOR_FETCH_RE = re.compile(
    r"could not fetch [0-9a-fA-F]{40} from promisor remote", re.IGNORECASE
)
GIT_PROMISOR_TRANSFER_FAILURE_NEEDLES: tuple[str, ...] = (
    "fatal: early eof",
    "fetch-pack: invalid index-pack output",
)


def git_object_missing(job: dict, annotations: list[dict]) -> bool:
    """L'annotation designe-t-elle un objet git introuvable (issue #18312) ?

    Conservateur par construction, comme worker_death_from_log : les deux
    premieres signatures sont non ambigues (un fetch promisor ou un
    index-pack invalide ne vient jamais d'un rouge de contenu). La troisieme
    -- exit 128 nu -- n'est retenue QUE si les etapes en echec sont toutes
    des checkouts : un exit 128 sur une etape de test reste un rouge de
    contenu, l'organe ne doit pas offrir de blanchiment.
    """
    messages = [a.get("message", "") for a in annotations]
    if any(needle in m for needle in GIT_OBJECT_MISSING_NEEDLES for m in messages):
        return True
    if any(GIT_OBJECT_READ_RE.search(m) for m in messages):
        return True
    if any("exit code 128" in m for m in messages):
        failed = [
            s for s in (job.get("steps") or [])
            if s.get("conclusion") == "failure"
        ]
        if failed and all(
            "checkout" in (s.get("name") or "").lower() for s in failed
        ):
            return True
    return False


def git_object_missing_from_log(log_text: str) -> bool:
    """Reconnaît le fetch promisor interrompu dans le journal brut du job.

    Les annotations d'un check-run peuvent ne contenir que l'étape et son
    code de sortie. Pour éviter de reclasser un simple timeout ou une erreur
    de contenu, le journal doit nommer un SHA complet demandé au promisor et
    une fin de transfert Git tronquée.
    """
    if not log_text or not GIT_PROMISOR_FETCH_RE.search(log_text):
        return False
    lowered = log_text.lower()
    if TEST_SUMMARY_MARKER in lowered:
        return False  # un test nomme en echec garde priorite sur le teardown
    return any(
        needle in lowered for needle in GIT_PROMISOR_TRANSFER_FAILURE_NEEDLES
    )

# Marqueur du bloc que pytest imprime quand il a NOMME des tests en echec. Sa
# presence est ce qui rend une reclassification impossible : si pytest a
# nomme un test, c'est un rouge de contenu, meme si un teardown echoue ensuite.
TEST_SUMMARY_MARKER = "short test summary"

# Cap de lecture du log : les logs mesures font 74-467 Ko ; au-dela de cette
# borne on lit quand meme (le motif chercher est court) mais on garde une
# limite pour ne pas charger un log aberrant en memoire.
LOG_CAP_BYTES = 8_000_000

#: Drapeau `gh api` qui autorise les sequences d'echappement ANSI dans la
#: sortie (#19095). Les gh qui refusent de les sortir le font sans ce
#: drapeau ; les gh anterieurs ne le connaissent pas et le rejettent.
JOB_LOG_ESCAPE_FLAG = "--allow-escape-sequences"


def job_log_api_commands(job_id: int | str) -> list[list[str]]:
    """Les tentatives de lecture du log d'un job, dans l'ordre.

    ARGV de `gh api`, sans le binaire : la premiere tentative porte le
    drapeau `--allow-escape-sequences` (les gh qui refusent les sequences
    ANSI sans lui -- #19095, la panne qui tuait le census a chaque tir
    depuis le 22/09), la seconde ne le porte pas (les gh anterieurs
    rejettent le drapeau inconnu).

    La POLITIQUE est ici, pas chez celui qui execute : la sentinelle main-red
    (#30734) lit le meme log par SON runner -- pour que ses tests n'aient
    aucun appel GitHub -- et doit donc partager ces deux tentatives plutot
    que d'en ecrire une copie qui divergerait en silence et rendrait le
    geste inerte sur les `gh` qui refusent les sequences ANSI.
    """
    url = f"repos/{REPO_SLUG}/actions/jobs/{job_id}/logs"
    return [["api", JOB_LOG_ESCAPE_FLAG, url], ["api", url]]


def is_unknown_flag_error(stderr: str) -> bool:
    """Le `gh` a-t-il refuse le drapeau inconnu ? (declenche le repli)"""
    return "unknown flag" in (stderr or "")


def gh_api(path: str, params: str = "") -> dict | list:
    """GET un chemin de l'API GitHub via gh, echoue bruyamment."""
    url = f"repos/{REPO_SLUG}/{path}{params}"
    result = subprocess.run(
        ["gh", "api", url],
        capture_output=True,
        text=True,
        timeout=60,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode != 0:
        raise RuntimeError(f"gh api {url} failed: {result.stderr.strip()[:200]}")
    return json.loads(result.stdout)


def classify_job(job: dict, annotations: list[dict]) -> str:
    """Retourne la classe de mort d'un job terminal non-success.

    Priorite : une etape reellement echouee est un rouge de contenu, meme si
    une annotation infrastructurelle coexiste (le runner peut mourir pendant
    les steps de post-processing d'un echec legitime).
    """
    if job.get("conclusion") == "skipped":
        return "SKIPPED"
    if job.get("conclusion") == "success":
        return "SUCCESS"
    steps = job.get("steps") or []
    if any(s.get("conclusion") == "failure" for s in steps):
        return "REAL_STEP_FAILURE"
    messages = [a.get("message", "") for a in annotations]
    for needle, klass in ANNOTATION_CLASSES:
        if any(needle in m for m in messages):
            return klass
    if job.get("conclusion") == "failure":
        return "UNCATEGORIZED_FAILURE"
    return "CANCELLED_OTHER"


def fetch_run_jobs(run_id: int, all_attempts: bool = True) -> list[dict]:
    """Les jobs d'un run, **toutes tentatives comprises** par defaut.

    Mesure 2026-12-20 (run `50514352763`, PR #33013) : l'API
    `actions/runs/<id>/jobs` rend par defaut la **derniere** tentative
    seulement (`filter=latest`) -- 5 jobs, 0 echec -- alors que
    `filter=all` rend les 15 jobs des 3 tentatives, dont **2 echecs**
    (jobs `155865438126` et `156294036666`, morts de worker xdist sur le
    runner `myia-po-2024-linux-docker-1`). Un run rejoue cache donc sa
    propre mort : sous la famine de runners, ou chaque rouge est rejoue,
    le census des morts d'infra ne comptait plus ce qu'il mesure.

    `all_attempts=False` restitue l'ancien comportement (tentative la plus
    recente seule) -- c'est ce que veut la sentinelle main-red, qui
    mesure l'etat COURANT de main et non son historique.
    """
    jobs: list[dict] = []
    page = 1
    while True:
        params = (
            f"?per_page=100&filter={'all' if all_attempts else 'latest'}"
            f"&page={page}"
        )
        data = gh_api(f"actions/runs/{run_id}/jobs", params)
        batch = data.get("jobs", [])
        jobs.extend(batch)
        if len(batch) < 100:
            return jobs
        page += 1


def attempt_of(job: dict) -> int:
    """Numero de tentative du run ou du job (1 si absent)."""
    try:
        return int(job.get("run_attempt") or 1)
    except (TypeError, ValueError):
        return 1


def latest_attempts_by_name(jobs: list[dict]) -> dict[str, tuple[int, str | None]]:
    """Pour chaque NOM de job : (tentative la plus recente, sa conclusion)."""
    latest: dict[str, tuple[int, str | None]] = {}
    for job in jobs:
        name = job.get("name", "?")
        attempt = attempt_of(job)
        if attempt >= latest.get(name, (0, None))[0]:
            latest[name] = (attempt, job.get("conclusion"))
    return latest


def fetch_annotations(job_id: int) -> list[dict]:
    try:
        data = gh_api(f"check-runs/{job_id}/annotations")
    except RuntimeError as exc:
        # Seul un vrai 404 (job sans annotations) est une classe valide :
        # l'absence d'annotation vaut CANCELLED_OTHER / UNCATEGORIZED_FAILURE.
        # Tout autre echec — 401/403/429, 5xx, panne reseau — doit remonter
        # bruyamment : le transformer en [] masquerait precisement la cause
        # que l'instrument doit rendre fiable.
        if "HTTP 404" not in str(exc):
            raise
        return []
    return data if isinstance(data, list) else []


def fetch_job_log(job_id: int) -> str:
    """Log brut d'un job, ou "" quand le blob est absent.

    Le log est la SEULE surface qui separe une mort de worker d'un rouge de
    contenu des lors que l'etape conclud ``failure`` avec une annotation
    generique. Un job tue avant l'upload rend ``BlobNotFound`` : c'est un
    resultat legitime (la mort est alors deja nommee par l'annotation), pas
    une erreur -- mais tout autre echec doit remonter bruyamment, sinon
    l'instrument perdrait precisement la cause qu'il doit nommer.
    """
    # `--allow-escape-sequences` : les logs de job contiennent regulierement
    # des sequences d'echappement ANSI (couleurs de steps), et les gh >= 2.63
    # refusent de les sortir sans ce drapeau — c'est la panne qui tuait le
    # census a chaque tir depuis le 22/09 (#19095, run 37202480910). Le repli
    # couvre les gh anterieurs au garde-fou, qui sortaient le log sans rien
    # demander et rejetteraient le drapeau inconnu.
    # La POLITIQUE (drapeau + repli) est dans `job_log_api_commands` : elle
    # est partagee avec la sentinelle main-red (#30734), qui lit le meme log.
    commands = job_log_api_commands(job_id)
    url = commands[0][-1]
    result = subprocess.run(
        ["gh", *commands[0]],
        capture_output=True,
        timeout=120,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode != 0 and is_unknown_flag_error(result.stderr):
        result = subprocess.run(
            ["gh", *commands[1]],
            capture_output=True,
            timeout=120,
            encoding="utf-8",
            errors="replace",
        )
    body = result.stdout or ""
    if result.returncode != 0:
        if "BlobNotFound" in body or "BlobNotFound" in (result.stderr or ""):
            return ""
        raise RuntimeError(
            f"gh api {url} failed: {(result.stderr or '').strip()[:200]}"
        )
    if "BlobNotFound" in body:
        return ""
    return body[:LOG_CAP_BYTES]


def worker_death_from_log(log_text: str) -> bool:
    """Le log montre-t-il une mort de session plutot qu'un rouge de test ?

    Conservateur PAR CONSTRUCTION, sur deux conditions mesurees le 2026-09-21 :
      * une SIGNATURE de mort de session est presente ; ET
      * pytest n'a NOMME aucun test en echec (pas de bloc
        ``short test summary``).
    Le second point est le garde-fou : un rouge de contenu peut preceder un
    teardown qui echoue, et ce cas doit RESTER un rouge de contenu. Un log
    absent ne reclasse rien (on garde le verdict de l'etape).
    """
    if not log_text:
        return False
    if TEST_SUMMARY_MARKER in log_text:
        return False
    return any(sig in log_text for sig in WORKER_DEATH_SIGNATURES)


SHA_RE = re.compile(r"[0-9a-fA-F]{40}")


def is_valid_sha(sha: str) -> bool:
    """SHA complet hex (40 chars). Un rayon d'authentification ou 40
    caracteres non-hexadécimaux donnent le meme zero propre qu'un sha
    absent : le contrat exige le format exact, pas seulement la longueur."""
    return SHA_RE.fullmatch(sha) is not None


def parse_created(created: str) -> str:
    if ".." not in created:
        raise SystemExit("--created exige une fenetre START..END (dates ISO)")
    return created


def window_from_hours(hours: int, now: datetime | None = None) -> str:
    """Fenetre glissante START..END sur les ``hours`` dernieres heures.

    Le census est un rapport PERIODIQUE : exiger de l'appelant qu'il calcule
    deux bornes ISO a chaque execution est ce qui a laisse l'instrument
    dormir (rien ne l'invoquait). ``--hours 24`` est la forme qu'un cron peut
    porter tel quel.

    ``now`` est injectable pour que la borne soit testable sans horloge
    reelle — le calcul est la seule chose que ce helper fait, il doit etre
    deterministic dans un test.
    """
    if hours <= 0:
        raise SystemExit("--hours exige un entier strictement positif")
    end = now or datetime.now(timezone.utc)
    start = end - timedelta(hours=hours)
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    return f"{start.strftime(fmt)}..{end.strftime(fmt)}"


def iter_api_runs(params: str) -> Iterator[dict]:
    """Pagine les resultats bruts, limites par l'API a 1000 runs filtres."""
    for page in range(1, 11):
        data = gh_api("actions/runs", f"?{params}&per_page=100&page={page}")
        batch = data.get("workflow_runs", [])
        yield from batch
        if len(batch) < 100:
            break
        if page == 10:
            print(
                "limite API de 1000 runs atteinte, resultats possiblement tronques",
                file=sys.stderr,
            )


def iter_red_runs(
    branch: str, event: str, created: str, max_runs: int
) -> list[dict]:
    """Runs rouges puis succes rejoues de la fenetre, sous un plafond commun.

    ``branch`` vide omet le filtre : sur l'evenement ``pull_request`` le
    parametre API ``branch`` designe la branche HEAD de la PR, pas sa base
    (mesure #18312 : ``branch=main&event=pull_request`` rend 0 run, zero
    propre indiscernable d'une absence reelle). La mesure du critere de
    fermeture de #18312 exige toutes branches -- c'est ce que balayait la
    mesure fondatrice des 414 runs du 28/09.
    """
    runs: list[dict] = []
    seen: set[int] = set()
    branch_param = f"branch={branch}&" if branch else ""
    for status in ("failure", "cancelled", "success"):
        params = f"{branch_param}event={event}&status={status}&created={created}"
        for run in iter_api_runs(params):
            if status == "success" and attempt_of(run) <= 1:
                continue
            if run["id"] in seen:
                continue
            seen.add(run["id"])
            runs.append(run)
            if len(runs) >= max_runs:
                print(
                    f"cap --max-runs={max_runs} atteint, fenetre tronquee",
                    file=sys.stderr,
                )
                return runs[:max_runs]
    return runs


def dur(started: str | None, completed: str | None) -> str:
    if not started or not completed:
        return "-"
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    try:
        delta = datetime.strptime(completed, fmt) - datetime.strptime(
            started, fmt
        )
    except ValueError:
        return "-"
    minutes = int(delta.total_seconds() // 60)
    return f"{minutes}m{int(delta.total_seconds() % 60):02d}s"


def analyse_runs(runs: list[dict]) -> dict:
    rows: list[dict] = []
    for run in runs:
        run_id = run["id"]
        jobs = fetch_run_jobs(run_id)
        if not jobs and run.get("conclusion") == "cancelled":
            # Run annule avant toute creation de job (signature mesuree le
            # 2026-09-07T23:02:33Z : 5 workflows annules en bloc, 4 s apres
            # la pousse precedente). Distinct de NO_RUNNER_ACQUIRED, ou un
            # job existe et attend ~3 min avant l'annotation d'echec
            # d'acquisition. Sans cette ligne, ces runs seraient comptes
            # dans runs_scanned mais invisibles dans les rows.
            rows.append(
                {
                    "run_id": run_id,
                    "workflow": run.get("name", "?"),
                    "job_id": run_id,
                    "job": "(no jobs created)",
                    "class": "RUN_CANCELLED_NO_JOBS",
                    "conclusion": "cancelled",
                    "runner": "(none)",
                    "steps": "-",
                    "duration": dur(run.get("created_at"), run.get("updated_at")),
                    "run_created": run.get("created_at"),
                    "url": f"https://github.com/{REPO_SLUG}/actions/runs/{run_id}",
                    "head_sha": run.get("head_sha", "")[:10],
                }
            )
            continue
        latest = latest_attempts_by_name(jobs)
        for job in jobs:
            if job.get("conclusion") in ("success", "skipped"):
                continue
            name = job.get("name", "?")
            attempt = attempt_of(job)
            current = attempt >= latest.get(name, (0, None))[0]
            if not current:
                # Tentative ANTERIEURE : sa mort ne decrit plus l'etat
                # courant du job -- une tentative plus recente l'a
                # remplacee. Elle reste une mort OBSERVEE (c'est
                # precisement celle que l'API ne rendait pas), mais elle
                # n'est ni infra ni contenu : la cause est celle de la
                # tentative courante. `resolved` dit si la reprise a
                # reussi (verdict vert) ou non (echec repete).
                klass = "SUPERSEDED_DEATH"
                resolved = latest.get(name, (0, None))[1] == "success"
                # La CAUSE de la mort est celle de la tentative anterieure :
                # elle se lit comme celle de la tentative courante (annotation
                # puis log -- une mort de worker ne se voit qu'au log).
                # La classe, elle, reste neutre : la mort est OBSERVEE, elle
                # ne decrit plus l'etat courant du job.
                cause = classify_job(job, fetch_annotations(job["id"]))
                if cause == "REAL_STEP_FAILURE":
                    log_text = fetch_job_log(job["id"])
                    if git_object_missing_from_log(log_text):
                        cause = "GIT_OBJECT_MISSING"
                    elif worker_death_from_log(log_text):
                        cause = "WORKER_DEATH"
            else:
                annotations = fetch_annotations(job["id"])
                klass = classify_job(job, annotations)
                resolved = False
                cause = ""
                if klass == "REAL_STEP_FAILURE" and git_object_missing(
                    job, annotations
                ):
                    # Famille #18312 : l'etape a conclu `failure` (checkout ou
                    # comparaison de base) mais l'ANNOTATION porte une signature
                    # d'objet git introuvable -- c'est le clone de l'hote, pas le
                    # contenu. Teste AVANT worker_death : les annotations sont
                    # deja chargees, ce test ne coute aucun fetch de log.
                    klass = "GIT_OBJECT_MISSING"
                if klass == "REAL_STEP_FAILURE":
                    # Le log est déjà la source canonique de WORKER_DEATH. Il
                    # porte aussi les détails Git absents de certaines
                    # annotations (récurrence #18312 : early EOF / invalid
                    # index-pack puis fetch promisor). Une seule lecture sert aux
                    # deux diagnostics ; la réclassification promisor reste
                    # conditionnée à un SHA complet et une fin de transfert.
                    log_text = fetch_job_log(job["id"])
                    if git_object_missing_from_log(log_text):
                        klass = "GIT_OBJECT_MISSING"
                    elif worker_death_from_log(log_text):
                        # Le log ne nomme aucun test et porte une signature de
                        # mort de session -- c'est le parc, pas le contenu.
                        klass = "WORKER_DEATH"
            if klass in ("SUCCESS", "SKIPPED"):
                continue
            steps = job.get("steps") or []
            done = sum(1 for s in steps if s.get("conclusion") == "success")
            rows.append(
                {
                    "run_id": run_id,
                    "workflow": run.get("name", "?"),
                    "job_id": job["id"],
                    "job": job.get("name", "?"),
                    "class": klass,
                    "conclusion": job.get("conclusion"),
                    "attempt": attempt,
                    "resolved": resolved,
                    "cause": cause if klass == "SUPERSEDED_DEATH" else "",
                    "runner": job.get("runner_name") or "(none)",
                    "steps": f"{done}/{len(steps)}",
                    "duration": dur(job.get("started_at"), job.get("completed_at")),
                    "run_created": run.get("created_at"),
                    "url": f"https://github.com/{REPO_SLUG}/actions/runs/{run_id}",
                    "head_sha": run.get("head_sha", "")[:10],
                }
            )
    counts: dict[str, int] = {}
    for r in rows:
        counts[r["class"]] = counts.get(r["class"], 0) + 1
    return {"rows": rows, "counts": counts}


def render_markdown(payload: dict) -> str:
    counts = payload["counts"]
    total = sum(counts.values())
    infra = sum(counts.get(k, 0) for k in INFRA_DEATH_CLASSES)
    breakdown = ", ".join(
        f"{k}={counts.get(k, 0)}" for k in INFRA_DEATH_CLASSES
    )
    out = ["# Audit job deaths (issue #15055)", ""]
    timeout = counts.get("TIMEOUT", 0)
    superseded = counts.get("SUPERSEDED_DEATH", 0)
    out.append(
        f"Jobs morts non-skips analyses : **{total}** | "
        f"morts infrastructurelles : **{infra}** "
        f"({breakdown}) | "
        f"REAL_STEP_FAILURE={counts.get('REAL_STEP_FAILURE', 0)} | "
        f"TIMEOUT={timeout} (config timeout-minutes, hors sante du parc) | "
        f"SUPERSEDED_DEATH={superseded} (mort observee dans une tentative "
        f"remplacee depuis --ni infra ni contenu) | "
        f"AUTRES={total - infra - counts.get('REAL_STEP_FAILURE', 0) - timeout - superseded}"
    )
    out.append("")
    out.append(
        "| Run | Workflow | Job | Classe | Tent. | Runner | Steps | Duree | SHA |"
    )
    out.append("|---|---|---|---|---|---|---|---|---|")
    for r in payload["rows"]:
        attempt = r.get("attempt", "?")
        if r.get("class") == "SUPERSEDED_DEATH":
            cause = r.get("cause") or "?"
            attempt = (
                f"{attempt} (reprise {'verte' if r.get('resolved') else 'echouee'}"
                f" ; cause {cause})"
            )
        out.append(
            f"| [{r['run_id']}]({r.get('url', '')}) | {r['workflow']} | "
            f"{r['job']} | **{r['class']}** | {attempt} | {r['runner']} | "
            f"{r['steps']} | {r['duration']} | {r['head_sha']} |"
        )
    out.append("")
    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--branch", default="main", help="branche analysee (defaut main) ; "
        "chaine vide = toutes branches (requis pour la mesure #18312 : sur "
        "pull_request le filtre branch designe la HEAD de la PR)"
    )
    parser.add_argument(
        "--event", default="push", help="evenement (defaut push)"
    )
    window = parser.add_mutually_exclusive_group()
    window.add_argument(
        "--created",
        type=parse_created,
        help="fenetre ISO START..END, ex. 2026-09-06..2026-09-07",
    )
    window.add_argument(
        "--hours",
        type=int,
        help="fenetre glissante des N dernieres heures (ex. 24), "
        "exclusif de --created",
    )
    parser.add_argument(
        "--sha",
        help="SHA COMPLET 40 chars (un prefixe rend 0 run, mesure #15055)",
    )
    parser.add_argument(
        "--run", type=int, help="analyser un run unique par son id"
    )
    parser.add_argument(
        "--max-runs",
        type=int,
        default=200,
        help="cap de runs rouges et succes rejoues analyses (defaut 200)",
    )
    parser.add_argument("--json", action="store_true", help="JSON sur stdout")
    parser.add_argument(
        "--report",
        type=str,
        default=None,
        help="chemin du rapport markdown a ecrire",
    )
    args = parser.parse_args()

    if args.run:
        run = gh_api(f"actions/runs/{args.run}")
        runs = [run]
    elif args.sha:
        if not is_valid_sha(args.sha):
            print(
                "--sha exige un SHA complet hexadécimal (40 chars "
                "[0-9a-fA-F]) : un prefixe ou des caracteres non-hex "
                "rendent 0 run, zero propre indiscernable d'une absence "
                "reelle",
                file=sys.stderr,
            )
            return 2
        runs = []
        seen: set[int] = set()
        for run in iter_api_runs(f"head_sha={args.sha}"):
            conclusion = run.get("conclusion")
            if conclusion == "skipped" or (
                conclusion == "success" and attempt_of(run) <= 1
            ):
                continue
            if run["id"] not in seen:
                seen.add(run["id"])
                runs.append(run)
    elif args.created or args.hours:
        created = args.created or window_from_hours(args.hours)
        runs = iter_red_runs(args.branch, args.event, created, args.max_runs)
    else:
        parser.error("--created, --hours, --sha ou --run requis")
        return 2

    payload = analyse_runs(runs)
    payload["issue"] = 15055
    payload["generated_at"] = datetime.now(timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    payload["runs_scanned"] = len(runs)

    if args.json:
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    text = render_markdown(payload)
    if args.report:
        with open(args.report, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        print(f"Report written: {args.report}", file=sys.stderr)
    if not args.json:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
