#!/usr/bin/env python3
"""Tests for classify_job_deaths.py — issue #15055.

Classification is unit-tested on synthetic job + annotation payloads
matching the API shapes measured on the four red cases of 2026-09-06/07.
No network access: the classifier is a pure function.
"""
from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

from classify_job_deaths import classify_job  # noqa: E402
import classify_job_deaths as mod  # noqa: E402


def _job(conclusion: str, steps: list[dict] | None = None) -> dict:
    return {
        "id": 1,
        "name": "test-job",
        "conclusion": conclusion,
        "runner_name": "some-runner",
        "steps": steps or [],
    }


ANN_NOT_ACQUIRED = [{"message": (
    "The job was not acquired by Runner of type self-hosted even after "
    "multiple attempts"
)}]
ANN_LOST_COMM = [{"message": (
    "The self-hosted runner lost communication with the server. Verify the "
    "machine is running and has a healthy network connection"
)}]
ANN_TIMEOUT = [{"message": (
    "The job running on runner X has exceeded the maximum execution time "
    "of 60 minutes"
)}]


def test_no_runner_acquired():
    """#14945/#14931 : cancelled, 0/0 steps, annotation d'echec d'acquisition."""
    job = _job("cancelled", steps=[])
    assert classify_job(job, ANN_NOT_ACQUIRED) == "NO_RUNNER_ACQUIRED"


def test_no_runner_acquired_runner_empty_is_not_required():
    """La classe tient sur l'annotation, pas sur runner_name vide (le champ
    peut etre absent selon la version d'API) — la regression du discriminant
    serait silencieuse autrement."""
    job = _job("cancelled", steps=[])
    job.pop("runner_name")
    assert classify_job(job, ANN_NOT_ACQUIRED) == "NO_RUNNER_ACQUIRED"


def test_runner_lost_comm():
    """#14958/#14854 : failure, N/M steps resolues, aucune en failure."""
    steps = [
        {"number": 1, "name": "Set up job", "conclusion": "success"},
        {"number": 2, "name": "Checkout", "conclusion": "success"},
        {"number": 3, "name": "Build", "conclusion": None},
        {"number": 4, "name": "Test", "conclusion": None},
    ]
    assert classify_job(_job("failure", steps), ANN_LOST_COMM) == "RUNNER_LOST_COMM"


def test_real_step_failure_wins_over_infra_annotation():
    """Une etape reellement echouee est un rouge de contenu, meme si le
    runner est mort ensuite (steps de post-processing)."""
    steps = [
        {"number": 1, "name": "Checkout", "conclusion": "success"},
        {"number": 2, "name": "Run tests", "conclusion": "failure"},
    ]
    assert classify_job(_job("failure", steps), ANN_LOST_COMM) == "REAL_STEP_FAILURE"


def test_timeout():
    steps = [{"number": 1, "name": "Build", "conclusion": "success"}]
    assert classify_job(_job("failure", steps), ANN_TIMEOUT) == "TIMEOUT"


def test_oom_annotation_is_classified():
    """Mesure 2026-09-21 (job 106270875399, runner myia-ai-01-wsl-8) : le job
    meurt d'un manque de memoire du parc, GitHub pose "Out of memory." sur le
    check-run, et l'etape courante reste en `null` (jamais resolue). Avant
    l'ajout de la classe, ce cas tombait en UNCATEGORIZED_FAILURE."""
    steps = [
        {"number": 1, "name": "Set up job", "conclusion": "success"},
        {"number": 2, "name": "Install dependencies", "conclusion": "success"},
        {"number": 3, "name": "Run tests", "conclusion": None},
        {"number": 4, "name": "Post Run actions/checkout@v4", "conclusion": None},
    ]
    ann = [
        {"message": "Node.js 20 is deprecated. The following actions target "
                    "Node.js 20 but are being forced to run on Node.js 24"},
        {"message": "Out of memory."},
    ]
    assert classify_job(_job("failure", steps), ann) == "OOM"


def test_real_step_failure_wins_over_oom_annotation():
    """Contrat de priorite preserve : une famine memoire peut se manifester en
    exit 1 sur un teardown qui echoue, mais une etape REELLEMENT en echec reste
    un rouge de contenu. Ajouter OOM ne doit pas offrir de blanchiment."""
    steps = [
        {"number": 1, "name": "Checkout", "conclusion": "success"},
        {"number": 2, "name": "Run tests", "conclusion": "failure"},
    ]
    ann = [{"message": "Out of memory."}]
    assert classify_job(_job("failure", steps), ann) == "REAL_STEP_FAILURE"


def test_oom_is_counted_as_infrastructural():
    """Le demi-correctif a mesurer : classer OOM sans le compter laisse le
    rapport annoncer "morts infrastructurelles : 0" sur une mort du parc --
    l'instrument resterait menteur. La somme `infra` ET son detail derivent de
    INFRA_DEATH_CLASSES, donc les deux sites ne peuvent plus diverger."""
    import classify_job_deaths as mod

    payload = {
        "counts": {"OOM": 2, "REAL_STEP_FAILURE": 1},
        "rows": [],
    }
    text = mod.render_markdown(payload)
    assert "morts infrastructurelles : **2**" in text
    assert "AUTRES=0" in text, "3 morts, 2 infra, 1 contenu -> 0 autre"
    for klass in mod.INFRA_DEATH_CLASSES:
        assert f"{klass}=" in text, f"{klass} absent du detail infra"
    assert "OOM=2" in text


# --------------------------------------------------------------------------
# Mort de WORKER : l'etape conclud `failure` avec une annotation generique
# --------------------------------------------------------------------------
# Extraits reels des logs mesures le 2026-09-21 sur le workflow
# "Scripts Tests (CPU)", trois runners du meme hote. Le job 106268236606
# (wsl-7) meurt dans le TEARDOWN xdist -- pytest avait fini sa session
# (`pytest_sessionfinish` -> `dsession.teardown_nodes`) quand le pool explose.
LOG_TEARDOWN_DEATH = (
    '  File ".../_pytest/terminal.py", line 961, in pytest_sessionfinish\n'
    '  File ".../xdist/dsession.py", line 99, in pytest_sessionfinish\n'
    '    nm.teardown_nodes()\n'
    '  File ".../execnet/multi.py", line 337, in termkill\n'
    '    termreply = workerpool.spawn(termfunc)\n'
    '  File ".../execnet/gateway_base.py", line 155, in start\n'
    '    _thread.start_new_thread(func, args)\n'
    "RuntimeError: can't start new thread\n"
)
# Variante du 106253882998 (wsl-8) : le worker meurt EN PLEINE session et le
# planificateur loadscope tombe sur un worker deja disparu.
LOG_XDIST_INTERNALERROR = (
    'INTERNALERROR>   File ".../xdist/scheduler/loadscope.py", line 98, '
    'in _assign_work_unit\n'
    'INTERNALERROR> KeyError: <WorkerController gw5>\n'
)
# Controle positif du 106261152819 (wsl-5) : pytest NOMME son echec.
LOG_CONTENT_RED = (
    '======================= short test summary info '
    '========================\n'
    'FAILED scripts/audit/tests/test_scan_duplicate_test_pairs.py::'
    'test_retroactive_control_sees_third_pair_pre_consolidation\n'
    '= 1 failed, 14430 passed, 97 skipped, 8 xfailed, 3 warnings '
    'in 244.69s (0:04:04) =\n'
)

ANN_EXIT_1 = [
    {"message": "Node.js 20 is deprecated. The following actions target "
                "Node.js 20 but are being forced to run on Node.js 24"},
    {"message": "Process completed with exit code 1."},
]


def _step_failure_job() -> dict:
    """Forme mesuree : `Run tests` conclut `failure`, annotation generique."""
    steps = [
        {"number": 1, "name": "Set up job", "conclusion": "success"},
        {"number": 2, "name": "Checkout", "conclusion": "success"},
        {"number": 3, "name": "Run tests", "conclusion": "failure"},
        {"number": 4, "name": "Post Run actions/checkout@v4",
         "conclusion": "success"},
    ]
    return {
        "id": 106268236606,
        "name": "Scripts Tests (CPU)",
        "conclusion": "failure",
        "runner_name": "myia-ai-01-wsl-7",
        "steps": steps,
    }


def test_worker_death_predicate_on_measured_logs():
    """Le predicat, sur les logs reels : signature + aucun test nomme."""
    import classify_job_deaths as mod

    assert mod.worker_death_from_log(LOG_TEARDOWN_DEATH) is True
    assert mod.worker_death_from_log(LOG_XDIST_INTERNALERROR) is True
    assert mod.worker_death_from_log(LOG_CONTENT_RED) is False


def test_named_failures_are_never_reclassified():
    """Garde-fou : un rouge de contenu peut mourir ensuite (teardown qui
    echoue). Des que pytest a NOMME un test, la classe de contenu est
    conservee -- le predicat est conservateur par construction, sinon
    l'organe offrirait un blanchiment a tout rouge suivi d'une mort."""
    import classify_job_deaths as mod

    mixed = LOG_TEARDOWN_DEATH + LOG_CONTENT_RED
    assert mod.worker_death_from_log(mixed) is False


def test_worker_death_signature_beats_a_step_failure():
    """Le defaut mesure : `Run tests` = failure + annotation "Process
    completed with exit code 1." classait le job en REAL_STEP_FAILURE, donc
    l'organe designait le DIFF alors que le log ne nomme aucun test et porte
    la signature de mort du pool. Deux des quatre rouges de la suite ce
    jour-la (jobs 106268236606 wsl-7 et 106253882998 wsl-8) basculent."""
    import classify_job_deaths as mod

    run = {
        "id": 7,
        "name": "Scripts Tests (CPU)",
        "conclusion": "failure",
        "created_at": "2026-09-21T08:40:00Z",
        "updated_at": "2026-09-21T08:47:00Z",
        "head_sha": "f" * 40,
    }
    orig = (mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log)
    mod.fetch_run_jobs = lambda run_id: [_step_failure_job()]
    mod.fetch_annotations = lambda job_id: ANN_EXIT_1
    mod.fetch_job_log = lambda job_id: LOG_TEARDOWN_DEATH
    try:
        payload = mod.analyse_runs([run])
    finally:
        mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log = orig
    assert payload["rows"][0]["class"] == "WORKER_DEATH"


def test_log_absent_keeps_the_step_verdict():
    """Un log absent (blob jamais uploade, cf job OOM 106270875399) ne
    reclasse RIEN : la classe de l'etape est conservee. Fail-closed, sinon
    la moindre expiration de log blanchirait un vrai rouge de contenu."""
    import classify_job_deaths as mod

    assert mod.worker_death_from_log("") is False

    run = {
        "id": 8,
        "name": "Scripts Tests (CPU)",
        "conclusion": "failure",
        "created_at": "2026-09-21T08:40:00Z",
        "updated_at": "2026-09-21T08:47:00Z",
        "head_sha": "f" * 40,
    }
    orig = (mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log)
    mod.fetch_run_jobs = lambda run_id: [_step_failure_job()]
    mod.fetch_annotations = lambda job_id: ANN_EXIT_1
    mod.fetch_job_log = lambda job_id: ""
    try:
        payload = mod.analyse_runs([run])
    finally:
        mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log = orig
    assert payload["rows"][0]["class"] == "REAL_STEP_FAILURE"


def test_the_log_is_fetched_only_for_the_ambiguous_class():
    """Cout borne : le fetch du log ne doit se declencher QUE sur
    REAL_STEP_FAILURE. Une classe tranchee par l'annotation (OOM) ne doit pas
    payer un appel reseau supplementaire -- sinon un scan de N jobs rouges
    couterait N fetchs de plusieurs centaines de Ko."""
    import classify_job_deaths as mod

    run = {
        "id": 9,
        "name": "Scripts Tests (CPU)",
        "conclusion": "failure",
        "created_at": "2026-09-21T08:40:00Z",
        "updated_at": "2026-09-21T08:47:00Z",
        "head_sha": "f" * 40,
    }
    oom_job = _step_failure_job()
    for step in oom_job["steps"]:
        step["conclusion"] = None
    calls: list[int] = []
    orig = (mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log)
    mod.fetch_run_jobs = lambda run_id: [oom_job]
    mod.fetch_annotations = lambda job_id: [{"message": "Out of memory."}]
    mod.fetch_job_log = lambda job_id: calls.append(job_id) or ""
    try:
        payload = mod.analyse_runs([run])
    finally:
        mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log = orig
    assert payload["rows"][0]["class"] == "OOM"
    assert calls == [], "le log a ete fetch pour une classe deja tranchee"


def test_worker_death_is_counted_as_infrastructural():
    """Meme exigence que pour OOM : la classe doit entrer dans la SOMME infra
    et dans son detail, sinon le rapport annonce une mort du parc comme un
    rouge de contenu."""
    import classify_job_deaths as mod

    assert "WORKER_DEATH" in mod.INFRA_DEATH_CLASSES
    payload = {"counts": {"WORKER_DEATH": 2, "REAL_STEP_FAILURE": 1}, "rows": []}
    text = mod.render_markdown(payload)
    assert "morts infrastructurelles : **2**" in text
    assert "WORKER_DEATH=2" in text
    assert "AUTRES=0" in text


# --------------------------------------------------------------------------
# Famille GIT_OBJECT_MISSING (#18312) : l'hote ne trouve pas un objet git,
# au checkout ou a la comparaison de base. Annotations mesurees le 28/09.
# --------------------------------------------------------------------------

ANN_COULD_NOT_READ = [
    {"message": "Node.js 20 is deprecated. The following actions target "
                "Node.js 20 but are being forced to run on Node.js 24"},
    {"message": "fatal: Could not read 8f2a9b1c4d5e6f7a8b9c0d1e2f3a4b5c6d7e8f9a"},
    {"message": "Process completed with exit code 128."},
]

ANN_PROMISOR = [
    {"message": "error: Could not fetch 4d5e6f7a8b9c0d1e2f3a4b5c6d7e8f9a0b1c2d3"
                "e4f5a6 from promisor remote"},
    {"message": "fetch-pack: invalid index-pack output"},
    {"message": "Process completed with exit code 128."},
]

ANN_EXIT_128_CHECKOUT = [{"message": "Process completed with exit code 128."}]

ANN_EXIT_128_TESTS = [
    {"message": "Process completed with exit code 128."},
]


def _checkout_failure_job() -> dict:
    """Forme mesuree (jobs 108980481356, 108947216571) : l'etape Checkout
    conclut `failure`, annotation generique exit 128."""
    steps = [
        {"number": 1, "name": "Set up job", "conclusion": "success"},
        {"number": 2, "name": "Checkout PR", "conclusion": "failure"},
        {"number": 3, "name": "Post Run actions/checkout@v4",
         "conclusion": "success"},
    ]
    return {
        "id": 108980481356,
        "name": "Drift check",
        "conclusion": "failure",
        "runner_name": "myia-ai-01-wsl-4",
        "steps": steps,
    }


def _drift_failure_job() -> dict:
    """Forme mesuree (job 108750636316, MD Hierarchy Drift Advisory) : c'est
    l'etape de COMPARAISON de base qui echoue -- le clone etait incomplet,
    git va chercher l'objet a la demande et echoue."""
    steps = [
        {"number": 1, "name": "Set up job", "conclusion": "success"},
        {"number": 2, "name": "Checkout PR", "conclusion": "success"},
        {"number": 3, "name": "Drift check vs baseline", "conclusion": "failure"},
    ]
    return {
        "id": 108750636316,
        "name": "MD Hierarchy Drift Advisory",
        "conclusion": "failure",
        "runner_name": "myia-ai-01-wsl-5",
        "steps": steps,
    }


def _run(job_id: int) -> dict:
    return {
        "id": job_id,
        "name": "Workflow",
        "conclusion": "failure",
        "created_at": "2026-09-28T08:40:00Z",
        "updated_at": "2026-09-28T08:47:00Z",
        "head_sha": "f" * 40,
    }


def _classified(
    job: dict,
    annotations: list[dict],
    log_calls: list | None = None,
    log_text: str | None = None,
):
    """analyse_runs sur un run d'un seul job, fetchs monkeypatches."""
    import classify_job_deaths as mod

    orig = (mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log)
    mod.fetch_run_jobs = lambda run_id: [job]
    mod.fetch_annotations = lambda job_id: annotations
    if log_calls is not None:
        mod.fetch_job_log = (
            lambda job_id: log_calls.append(job_id) or LOG_TEARDOWN_DEATH
        )
    elif log_text is not None:
        mod.fetch_job_log = lambda job_id: log_text
    else:
        mod.fetch_job_log = lambda job_id: ""
    try:
        payload = mod.analyse_runs([_run(job["id"])])
    finally:
        mod.fetch_run_jobs, mod.fetch_annotations, mod.fetch_job_log = orig
    return payload["rows"][0]["class"]


def test_git_object_missing_could_not_read_beats_step_failure():
    """Le defaut mesure : le drift check conclut `failure` -> REAL_STEP_FAILURE,
    alors que l'annotation nomme l'objet introuvable. La reclassification
    tranche par l'annotation DEJA chargee : le log n'est jamais fetch."""
    log_calls: list[int] = []
    klass = _classified(
        _drift_failure_job(), ANN_COULD_NOT_READ, log_calls=log_calls
    )
    assert klass == "GIT_OBJECT_MISSING"
    assert log_calls == [], "le log a ete fetch pour une annotation tranchee"


def test_git_object_missing_promisor_remote_beats_step_failure():
    """Signature 2 : fetch promisor interrompu, sur l'etape Checkout elle-meme
    (job 108953753880) -- l'etape en echec est un checkout, la famille
    s'applique par les deux branches du predicat."""
    assert _classified(_checkout_failure_job(), ANN_PROMISOR) == "GIT_OBJECT_MISSING"


def test_git_object_missing_reads_promisor_transfer_failure_from_job_log():
    """Récurrence PR #25178 quand l'annotation ne porte pas les détails Git."""
    log_text = """\
2026-11-08T01:07:43.0407616Z ##[error]error: RPC failed; curl 28 Operation too slow.
2026-11-08T01:07:43.0436568Z ##[error]fatal: early EOF
2026-11-08T01:07:43.0454643Z ##[error]fatal: fetch-pack: invalid index-pack output
2026-11-08T01:07:43.3992603Z ##[error]fatal: could not fetch 86196305442ebdccfc0dcc3a02ad741111c1b595 from promisor remote
2026-11-08T01:07:43.4074929Z ##[error]The process '/usr/bin/git' failed with exit code 128
"""
    assert (
        _classified(
            _checkout_failure_job(), [], log_text=log_text
        )
        == "GIT_OBJECT_MISSING"
    )


def test_named_test_failure_beats_promisor_teardown_failure():
    """Un fetch interrompu en teardown ne blanchit pas un test nomme rouge."""
    log_text = (
        "short test summary info\nFAILED tests/test_content.py::test_proof\n"
        "fatal: early EOF\n"
        "fatal: could not fetch " + "a" * 40 + " from promisor remote\n"
    )
    assert _classified(
        _step_failure_job(), ANN_EXIT_128_TESTS, log_text=log_text
    ) == "REAL_STEP_FAILURE"


def test_truncated_transfer_without_promisor_sha_stays_content_failure():
    """Un EOF seul ne suffit pas à transformer un échec en incident Git."""
    log_text = "fatal: early EOF\nfatal: fetch-pack: invalid index-pack output\n"
    assert (
        _classified(
            _step_failure_job(), ANN_EXIT_128_TESTS, log_text=log_text
        )
        == "REAL_STEP_FAILURE"
    )


def test_checkout_step_exit_128_is_git_object_missing():
    """Signature 3 : exit 128 nu sur une etape de checkout (jobs 108980481356,
    108947216571) -- retenue parce que TOUTES les etapes en echec sont des
    checkouts."""
    assert (
        _classified(_checkout_failure_job(), ANN_EXIT_128_CHECKOUT)
        == "GIT_OBJECT_MISSING"
    )


def test_exit_128_on_a_test_step_stays_content_failure():
    """Garde anti-blanchiment : exit 128 sur `Run tests` reste un rouge de
    contenu. La signature 3 exige le nom d'etape checkout, sinon tout exit
    128 serait une mere de parc."""
    job = _step_failure_job()
    assert (
        _classified(job, ANN_EXIT_128_TESTS) == "REAL_STEP_FAILURE"
    )


def test_could_not_read_without_a_sha_is_not_the_family():
    """Le verbe seul ne suffit pas : "Could not read config.json" est un
    message de contenu, seul le couple verbe + hexa designe l'operation git
    sur un objet du depot."""
    import classify_job_deaths as mod

    job = _step_failure_job()
    ann = [{"message": "Could not read config.json"}]
    assert mod.git_object_missing(job, ann) is False


def test_git_object_missing_is_counted_as_infrastructural():
    """Meme exigence que pour OOM et WORKER_DEATH : la classe entre dans la
    SOMME infra et son detail -- sinon le census annonce une famille #18312
    comme un rouge de contenu."""
    import classify_job_deaths as mod

    assert "GIT_OBJECT_MISSING" in mod.INFRA_DEATH_CLASSES
    payload = {
        "counts": {"GIT_OBJECT_MISSING": 3, "REAL_STEP_FAILURE": 1},
        "rows": [],
    }
    text = mod.render_markdown(payload)
    assert "morts infrastructurelles : **3**" in text
    assert "GIT_OBJECT_MISSING=3" in text
    assert "AUTRES=0" in text


def test_empty_branch_omits_the_branch_filter():
    """#18312 : sur pull_request, le parametre API ``branch`` designe la HEAD
    de la PR -- ``branch=main&event=pull_request`` rend 0 run. Une branche
    vide doit OMITTRE le parametre, pas l'envoyer vide : c'est la seule forme
    qui balaye toutes branches comme la mesure fondatrice."""
    import classify_job_deaths as mod

    captured: list[str] = []

    def fake_gh_api(path: str, params: str = "") -> dict:
        captured.append(params)
        return {"workflow_runs": []}

    orig = mod.gh_api
    mod.gh_api = fake_gh_api
    try:
        mod.iter_red_runs("", "pull_request", "2026-09-28..2026-09-29", 10)
    finally:
        mod.gh_api = orig
    assert captured, "aucun appel emis"
    assert all("branch=" not in p for p in captured), captured

    captured.clear()
    mod.gh_api = fake_gh_api
    try:
        mod.iter_red_runs("main", "push", "2026-09-28..2026-09-29", 10)
    finally:
        mod.gh_api = orig
    assert all("branch=main&" in p for p in captured), captured


def test_fetch_job_log_tolerates_blob_not_found_only():
    """Un blob absent (job tue avant l'upload) rend "" ; toute autre panne
    (auth, reseau) doit remonter bruyamment -- sinon l'instrument perdrait
    silencieusement la seule surface qui separe une mort du parc d'un rouge
    de contenu."""
    import subprocess

    import classify_job_deaths as mod

    class _R:
        def __init__(self, rc, out, err):
            self.returncode, self.stdout, self.stderr = rc, out, err

    orig = mod.subprocess.run
    try:
        mod.subprocess.run = lambda *a, **k: _R(
            1, "<Error><Code>BlobNotFound</Code></Error>", ""
        )
        assert mod.fetch_job_log(1) == ""
        mod.subprocess.run = lambda *a, **k: _R(1, "", "gh: HTTP 401: Bad credentials")
        try:
            mod.fetch_job_log(1)
            raise AssertionError("401 doit propager, pas rendre \"\"")
        except RuntimeError:
            pass
        mod.subprocess.run = lambda *a, **k: _R(0, "some log text", "")
        assert mod.fetch_job_log(1) == "some log text"
    finally:
        mod.subprocess.run = orig
    assert orig is subprocess.run


def test_job_log_api_commands_porte_le_drapeau_puis_le_repli():
    """#30734 (R1) : la POLITIQUE de lecture du log vit dans le classifieur --
    le drapeau `--allow-escape-sequences` d'abord (#19095), puis la tentative
    sans drapeau pour les `gh` anterieurs qui rejettent le drapeau inconnu.

    La sentinelle main-red importe ces ARGV au lieu d'en ecrire une copie :
    une copie divergerait en silence et rendrait le geste inerte sur les
    `gh` qui refusent les sequences ANSI.
    """
    commands = mod.job_log_api_commands(145896940945)
    assert commands == [
        [
            "api",
            "--allow-escape-sequences",
            "repos/jsboige/CoursIA/actions/jobs/145896940945/logs",
        ],
        ["api", "repos/jsboige/CoursIA/actions/jobs/145896940945/logs"],
    ]
    assert mod.JOB_LOG_ESCAPE_FLAG == "--allow-escape-sequences"


def test_is_unknown_flag_error_reconnait_le_message_reel_de_gh():
    """Message mesure sur `gh api` 2.91.0 (2026-12-06) : « unknown flag:
    --allow-escape-sequences » -- c'est ce message qui declenche le repli."""
    assert mod.is_unknown_flag_error(
        "unknown flag: --allow-escape-sequences"
    ) is True
    assert mod.is_unknown_flag_error("gh: HTTP 401: Bad credentials") is False
    assert mod.is_unknown_flag_error("") is False


def test_fetch_job_log_relit_sans_drapeau_quand_gh_le_rejette():
    """Le repli est branche sur `fetch_job_log` lui-meme : un `gh` qui
    rejette le drapeau inconnu (rc 1, « unknown flag ») declenche la seconde
    tentative, et le log est lu quand meme (#19095, #30734 R1)."""
    import subprocess

    class _R:
        def __init__(self, rc, out, err):
            self.returncode, self.stdout, self.stderr = rc, out, err

    appels: list[list[str]] = []

    def _run(cmd, *a, **k):
        appels.append(list(cmd))
        if "--allow-escape-sequences" in cmd:
            return _R(1, "", "unknown flag: --allow-escape-sequences")
        return _R(0, "some log text", "")

    orig = mod.subprocess.run
    try:
        mod.subprocess.run = _run
        assert mod.fetch_job_log(7) == "some log text"
    finally:
        mod.subprocess.run = orig
    assert appels == [
        ["gh", "api", "--allow-escape-sequences",
         "repos/jsboige/CoursIA/actions/jobs/7/logs"],
        ["gh", "api", "repos/jsboige/CoursIA/actions/jobs/7/logs"],
    ]


def test_fetch_job_log_ne_relit_pas_sur_une_autre_erreur():
    """Une panne qui n'est pas le drapeau inconnu (401) ne declenche PAS le
    repli : une seconde tentative ne servirait a rien, et l'echec remonte."""
    import subprocess

    class _R:
        def __init__(self, rc, out, err):
            self.returncode, self.stdout, self.stderr = rc, out, err

    appels: list[list[str]] = []

    def _run(cmd, *a, **k):
        appels.append(list(cmd))
        return _R(1, "", "gh: HTTP 401: Bad credentials")

    orig = mod.subprocess.run
    try:
        mod.subprocess.run = _run
        try:
            mod.fetch_job_log(8)
            raise AssertionError("401 doit propager, pas rendre \"\"")
        except RuntimeError:
            pass
    finally:
        mod.subprocess.run = orig
    assert len(appels) == 1, appels


def test_cancelled_without_annotation_is_other():
    """Quarto (cancel-in-progress inconditionnel) : cancelled sans annotation
    d'acquisition -> classe distincte de NO_RUNNER_ACQUIRED."""
    assert classify_job(_job("cancelled", steps=[]), []) == "CANCELLED_OTHER"


def test_uncategorized_failure():
    steps = [{"number": 1, "name": "Build", "conclusion": "success"}]
    assert classify_job(_job("failure", steps), []) == "UNCATEGORIZED_FAILURE"


def test_shutdown_signal_is_lost_comm():
    """Variante d'agent : shutdown signal recu pendant le job."""
    ann = [{"message": "The runner has received a shutdown signal"}]
    assert classify_job(_job("failure", []), ann) == "RUNNER_LOST_COMM"


def test_fetch_annotations_tolerates_only_true_404():
    """Review ai-01 : seuls les 404 (job sans annotations) sont une classe
    valide ; un 401 (auth perimee) ou une panne reseau doit remonter
    bruyamment, jamais se fondre dans CANCELLED_OTHER."""
    import classify_job_deaths as mod

    mod.gh_api = lambda *a, **k: (_ for _ in ()).throw(
        RuntimeError("gh api repos/jsboige/CoursIA/check-runs/1/annotations "
                     "failed: gh: HTTP 404: Not Found (HTTP 404)")
    )
    assert mod.fetch_annotations(1) == []
    mod.gh_api = lambda *a, **k: (_ for _ in ()).throw(
        RuntimeError("gh api repos/jsboige/CoursIA/check-runs/1/annotations "
                     "failed: gh: HTTP 401: Bad credentials (HTTP 401)")
    )
    try:
        mod.fetch_annotations(1)
        raise AssertionError("401 doit propager, pas rendre []")
    except RuntimeError:
        pass
    mod.gh_api = lambda *a, **k: (_ for _ in ()).throw(
        RuntimeError("gh api repos/jsboige/CoursIA/check-runs/1/annotations "
                     "failed: connection refused")
    )
    try:
        mod.fetch_annotations(1)
        raise AssertionError("panne reseau doit propager, pas rendre []")
    except RuntimeError:
        pass


def test_sha_validation_is_hex_40_and_rejects_non_hex():
    """Review ai-01 : --sha exige exactement [0-9a-fA-F]{40}, pas seulement
    une longueur de 40 — sinon un sha non-hex rend un zero propre."""
    from classify_job_deaths import is_valid_sha

    assert is_valid_sha("f" * 40)
    assert is_valid_sha("0" * 40)
    assert not is_valid_sha("g" * 40)
    assert not is_valid_sha("z" * 40)
    assert not is_valid_sha("f" * 39)
    assert not is_valid_sha("f" * 41)
    assert not is_valid_sha("f" * 40 + "g")
    assert not is_valid_sha("")


def test_run_cancelled_no_jobs_is_a_distinct_signature():
    """Batch de supersession mesure le 2026-09-07T23:02:33Z : run cancelled
    avec ZERO jobs (annulation avant creation). analyse_runs doit l'emettre
    en RUN_CANCELLED_NO_JOBS — sinon il est compté scanné mais invisible."""
    import classify_job_deaths as mod

    run = {
        "id": 42,
        "name": "Secret Scan",
        "conclusion": "cancelled",
        "created_at": "2026-09-07T23:02:33Z",
        "updated_at": "2026-09-07T23:02:40Z",
        "head_sha": "f5b46030",
    }
    orig_jobs, orig_ann = mod.fetch_run_jobs, mod.fetch_annotations
    mod.fetch_run_jobs = lambda run_id: []
    mod.fetch_annotations = lambda job_id: []
    try:
        payload = mod.analyse_runs([run])
    finally:
        mod.fetch_run_jobs = orig_jobs
        mod.fetch_annotations = orig_ann
    assert len(payload["rows"]) == 1
    assert payload["rows"][0]["class"] == "RUN_CANCELLED_NO_JOBS"


def test_window_from_hours_is_a_rolling_window():
    """--hours est un raccourci CALCULE de --created : la borne haute est
    l'instant present, la basse son decalage exact. Deterministe par `now`
    injecte — sans horloge reelle dans le test."""
    from datetime import datetime, timedelta, timezone

    from classify_job_deaths import window_from_hours

    now = datetime(2026, 9, 21, 9, 40, 0, tzinfo=timezone.utc)
    assert window_from_hours(24, now) == "2026-09-20T09:40:00Z..2026-09-21T09:40:00Z"
    assert window_from_hours(6, now) == "2026-09-21T03:40:00Z..2026-09-21T09:40:00Z"
    # Le franchissement d'un mois n'est pas un cas special : c'est le meme
    # `timedelta`, et un census mensuel (`--hours 720`) y passe.
    assert window_from_hours(720, now) == (
        "2026-08-22T09:40:00Z..2026-09-21T09:40:00Z"
    )
    assert timedelta(hours=24) == timedelta(days=1)


def test_window_from_hours_rejects_non_positive():
    """0 ou negatif rendrait `START..END` a l'envers : l'API repondrait 0 run,
    un zero propre indiscernable d'une absence reelle (meme piege que --sha
    tronque). Fail bruyant plutot que silence."""
    from classify_job_deaths import window_from_hours

    for bad in (0, -1):
        try:
            window_from_hours(bad)
            raise AssertionError(f"--hours {bad} doit refuser")
        except SystemExit:
            pass


def test_hours_reaches_the_api_window(monkeypatch, capsys):
    """Cablage de bout en bout : `--hours 24` doit arriver a l'appel API en
    fenetre START..END de 24 h. Tester le helper seul laisserait passer la
    regression qui compte ici — un `--hours` accepte puis IGNORE (l'appelant
    retombant sur sa valeur par defaut) rendrait un census silencieusement
    faux, non un crash."""
    import re as _re

    import classify_job_deaths as mod

    captured: dict[str, str] = {}

    def fake_iter_red_runs(branch, event, created, max_runs):
        captured["created"] = created
        return []

    monkeypatch.setattr(mod, "iter_red_runs", fake_iter_red_runs)
    monkeypatch.setattr(
        sys, "argv", ["classify_job_deaths.py", "--hours", "24"]
    )
    assert mod.main() == 0

    window = captured["created"]
    match = _re.fullmatch(
        r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)\.\."
        r"(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z)",
        window,
    )
    assert match, f"fenetre non conforme : {window!r}"
    from datetime import datetime

    fmt = "%Y-%m-%dT%H:%M:%SZ"
    span = datetime.strptime(match.group(2), fmt) - datetime.strptime(
        match.group(1), fmt
    )
    assert span.total_seconds() == 24 * 3600


def test_hours_and_created_are_mutually_exclusive():
    """Deux fenetres contradictoires dans le meme appel : argparse doit
    refuser (rc 2) plutot que d'en privilegier une en silence."""
    import subprocess

    script = REPO_ROOT / "scripts" / "ci" / "classify_job_deaths.py"
    result = subprocess.run(
        [
            sys.executable,
            str(script),
            "--hours",
            "24",
            "--created",
            "2026-09-06..2026-09-07",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert result.returncode == 2
    assert "not allowed with" in result.stderr


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print(f"{name} OK")
    print("All tests passed.")
