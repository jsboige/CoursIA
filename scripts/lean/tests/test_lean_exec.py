#!/usr/bin/env python3
"""Tests de l'organe d'execution Lean confine (T1+T2, issue #15666).

Discriminants exiges par le cahier des charges §6 et le dispatch P0 :

- ``test_admission_cap_machine_wide_two_worktrees`` : deux demandeurs
  concurrents depuis deux repertoires distincts ne depassent JAMAIS ensemble
  le cap — c'est le controle qui distingue un cap machine-wide d'un cap par
  arbre.
- ``test_timeout_kills_whole_tree`` : le timeout tue TOUTE la descendance.
- ``test_planted_orphan_is_detected`` : controle par **faux negatif** du
  detecteur — un enfant orphelin qui DOIT etre attrape l'est ; sans ce
  controle, l'organe rendrait « propre » exactement comme sur une machine
  sans Lean.
- ``test_positive_control_real_lake`` : une compilation ciblee REELLE
  (``lake env lean``) passe sous le budget et publie ses metriques.

Discriminants T2 (admission raffinee — lease/file/budget) :

- ``test_compute_granted_min_of_sources`` : le parallelisme accorde est le
  MINIMUM des budgets CPU/RAM/commit, porte disque incluse, contrainte
  serrante NOMMEE.
- ``test_fail_closed_missing_telemetry_source`` : telemetrie manquante =
  refus fail-closed nommant la source (pression SIMULEE, pas reelle).
- ``test_tree_lease_same_tree_second_refused_then_released`` : UN SEUL
  acteur par arbre, refus actionnable, lease libere en fin de run.
- ``test_tree_lease_stale_autobroken`` / ``test_tree_lease_foreign_host_never_broken`` :
  peremption reprise de tree_lock (meme-host pid mort uniquement).
- ``test_queue_wait_admits_after_release`` / ``test_queue_timeout_refuses`` /
  ``test_queue_full_refuses`` : file bornee observable, refus explicites.
- ``test_status_shows_queue_and_tree_leases`` : observabilite de la file et
  des leases.

Les tests d'admission et de confinement tournent avec des enfants Python
(sleepers) : ils ne dependent pas du toolchain Lean. Le controle positif, lui,
est skippe si ``lake`` est absent.

Execution directe (sans pytest) :
    python scripts/lean/tests/test_lean_exec.py
Ou via pytest :
    pytest scripts/lean/tests/test_lean_exec.py
"""

import base64
import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import lean_exec as le  # noqa: E402
import lean_exec_pids as pids  # noqa: E402

LEAN_EXEC = str(Path(__file__).resolve().parent.parent / "lean_exec.py")
PY = sys.executable
REPO_ROOT = Path(__file__).resolve().parents[3]

SLEEP_CMD = [PY, "-c", "import time; time.sleep(4)"]


# Porte ressources neutralisee pour les tests en sous-processus (#18024) : ils
# eprouvent le cap, le lease, la file et le kill-tree, pas la RAM libre de
# l'hote. Avec le defaut 2048 Mo/job, un runner a MemAvailable < 2 Go rend
# ram=0 et l'admission refuse tout (exit 125). La porte RAM/commit/disque est
# couverte a part, parametres fixes (test_compute_granted_min_of_sources et
# voisins). Un ``extra`` explicite surcharge ces valeurs.
NEUTRAL_RESOURCE_GATE = {
    "LEAN_EXEC_MEM_PER_JOB_MB": "1",
    "LEAN_EXEC_COMMIT_PER_JOB_MB": "1",
    "LEAN_EXEC_MIN_FREE_GB": "0",
}

# Skip motive par POPULATION NATIVE d'admission (#19382, durci c.184) :
# les 5 tests suivants dependent d'une admission qui ne partage pas le
# cap machine avec des lean etrangers. La porte du cap (`lean_exec.py:1628`,
# `if native_pop + budget > cap`) refuse le test si un job voisin (autre
# runner sur la meme machine po-2026 wsl-2 a wsl-5, cf job 111974793791
# rouge de #19373) detient deja 1+ lean dans la population native.
#
# Le skip vise maintenant la bonne condition (population native > 0), pas
# la latence du scan (la latence 15 s du body etait rapportee, pas
# mesuree dans un log -- un scan de 3 lean prends ~300 ms, le skip sur
# latence ne protege rien). Le monkey-patch `neutralized_native_pop`
# simule la population native = 0 dans la session pytest, comme
# `LEAN_EXEC_WSL=off` neutralise deja la population WSL dans le
# sous-processus. Fallback skip : si le patch echoue, on skip avec le
# compte mesure dans le motif.
_ADMISSION_NATIVE_POP_SKIP_THRESHOLD = 0


@pytest.fixture
def neutralized_native_pop(monkeypatch):
    """Neutralise la population native (lean/lake vivants de l'hote) pour
    les tests d'admission qui dependent d'un cap machine deterministe.
    Idem `LEAN_EXEC_WSL=off` pour la population WSL (cf lean_exec.py:265).
    Le monkey-patch evite le cap refuse par les lean etrangers (jobs
    voisins sur la meme machine po-2026 wsl-2 a wsl-5, job 111974793791
    fondateur)."""
    monkeypatch.setattr(
        le, "scan_native_population",
        lambda: (0, "neutralized: test (monkeypatch)"),
    )


@pytest.fixture(scope="module")
def native_pop_count() -> int:
    """Compte la population native reelle du runner (pour le motif de skip
    fallback). Mesure une fois par module pytest."""
    n, _src = le.scan_native_population()
    return n


def _skip_if_native_pop_nonempty(n: int) -> None:
    if n > _ADMISSION_NATIVE_POP_SKIP_THRESHOLD:
        pytest.skip(
            f"runner porte {n} lean/lake etrangers dans la population "
            f"native (seuil {_ADMISSION_NATIVE_POP_SKIP_THRESHOLD}) : "
            f"le cap machine `native_pop + budget > cap` refuse "
            f"l'admission partagee. Mesure ai-01 (2026-10-06) = 0. "
            f"Famille reste declenchee, skip motive -- voir #19382."
        )


def _env(state: Path, **extra) -> dict:
    env = os.environ.copy()
    env["LEAN_EXEC_STATE_DIR"] = str(state)
    env["LEAN_EXEC_WSL"] = "off"
    env.update(NEUTRAL_RESOURCE_GATE)
    env.update({k: str(v) for k, v in extra.items()})
    return env


def _run(state: Path, args: list[str], cwd: Path | None = None,
         timeout: float = 120, **extra) -> subprocess.CompletedProcess:
    return subprocess.run(
        [PY, LEAN_EXEC, *args], env=_env(state, **extra),
        cwd=str(cwd) if cwd else None,
        capture_output=True, text=True, timeout=timeout,
        encoding="utf-8", errors="replace",
    )


def _last(state: Path) -> dict:
    return json.loads(
        (state / "last_run.json").read_text(encoding="utf-8")
    )


# ---------------------------------------------------------------------------
# Resolution d'etat + bornage de commande (pur, sans spawn)
# ---------------------------------------------------------------------------

def test_state_dir_resolution():
    """Meme chaine que gpu.py:438, plus un override d'isolation pour les tests."""
    saved = {k: os.environ.get(k) for k in
             ("LEAN_EXEC_STATE_DIR", "LOCALAPPDATA", "XDG_STATE_HOME")}
    try:
        for k in saved:
            os.environ.pop(k, None)
        os.environ["LEAN_EXEC_STATE_DIR"] = r"C:\tmp\iso"
        assert le.state_dir() == Path(r"C:\tmp\iso")
        os.environ.pop("LEAN_EXEC_STATE_DIR")
        os.environ["LOCALAPPDATA"] = r"C:\Users\x\AppData\Local"
        os.environ["XDG_STATE_HOME"] = "/xdg"
        assert le.state_dir() == Path(r"C:\Users\x\AppData\Local") / (
            "CoursIA" if os.name == "nt" else "coursia") / "lean_exec"
        os.environ.pop("LOCALAPPDATA")
        got = le.state_dir()
        assert "xdg" in got.parts, got
        os.environ.pop("XDG_STATE_HOME")
        assert ".local" in str(le.state_dir())
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def test_bound_command_inserts_kjobs():
    """Le parallelisme est borne explicitement, jamais le defaut."""
    assert le.bound_command(["lake", "build"], 5) == [
        "lake", "build", "-Kjobs=5"]
    # Un flag deja pose par l'appelant est respecte (decidable, pas ecrase).
    assert le.bound_command(["lake", "build", "-Kjobs=2"], 5) == [
        "lake", "build", "-Kjobs=2"]
    # Hors build : jamais de reecriture de la ligne de commande.
    assert le.bound_command(["lake", "env", "lean", "X.lean"], 5) == [
        "lake", "env", "lean", "X.lean"]
    assert le.bound_command(["lean", "X.lean"], 5) == ["lean", "X.lean"]


# ---------------------------------------------------------------------------
# Admission machine-wide — deux worktrees concurrents
# ---------------------------------------------------------------------------

def test_admission_cap_machine_wide_two_worktrees(
        neutralized_native_pop, native_pop_count):
    _skip_if_native_pop_nonempty(native_pop_count)
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        w1, w2, w3 = (Path(td) / n for n in ("w1", "w2", "w3"))
        for w in (w1, w2, w3):
            w.mkdir()
        cap = dict(LEAN_EXEC_CAP=2, LEAN_EXEC_BUDGET=1)
        # Les deux premiers runs tiennent leur part du cap jusqu'a ce que le
        # 3e demandeur ait rendu sa decision, pas pendant une duree fixe
        # (#18027) : sous Windows natif, une admission coute ~6 s (tasklist
        # seul ~3,6 s, mesure sur myia-ai-01), plus que les 4 s de SLEEP_CMD.
        # Les deux premiers etaient donc morts quand le 3e comptait les runs
        # vivants (live_registered_budgets), et il etait admis : [0, 0, 0].
        release = Path(td) / "release"
        hold = Path(td) / "hold.py"
        hold.write_text(
            "import os, sys, time\n"
            "deadline = time.monotonic() + 90\n"
            "while not os.path.exists(sys.argv[1]) and time.monotonic() < deadline:\n"
            "    time.sleep(0.05)\n",
            encoding="utf-8",
        )
        hold_cmd = [PY, str(hold), str(release)]
        procs = [
            subprocess.Popen(
                [PY, LEAN_EXEC, "run", "--json", "--", *hold_cmd],
                env=_env(state, **cap), cwd=str(w),
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            for w in (w1, w2)
        ]
        # Synchronisation sur l'etat OBSERVABLE, pas sur une duree : le 3e
        # demandeur ne doit partir qu'une fois les DEUX premiers enregistres.
        # L'enregistrement est ecrit sous le verrou d'admission, juste apres
        # le spawn+resume (lean_exec.py:854), donc sa presence prouve que le
        # run occupe deja sa part du cap. Un delai fixe courait apres la
        # machine : mesure #15940, sleep(0.5) laissait w2 non enregistre et
        # le 3e demandeur se faisait admettre a sa place -> {w1, w3}.
        def _registered() -> int:
            return len(list((state / "runs").glob("*.json")))

        deadline = time.monotonic() + 30.0
        while _registered() < 2 and time.monotonic() < deadline:
            time.sleep(0.05)
        assert _registered() >= 2, (
            "les deux premiers runs devaient s'enregistrer sous 30 s, "
            f"vu {_registered()}")

        # Commande immediate pour le 3e : admis a tort, il rend 0 tout de
        # suite au lieu d'attendre une liberation qui ne viendra qu'apres lui.
        third = _run(state, ["run", "--json", "--", PY, "-c", "pass"],
                     cwd=w3, **cap)
        release.write_text("", encoding="utf-8")
        for p in procs:
            p.wait(timeout=60)
        codes = [p.returncode for p in procs] + [third.returncode]
        assert codes.count(0) == 2, f"attendu 2 admissions, vu {codes}"
        assert third.returncode == le.EXIT_REFUSED, (
            f"le 3e demandeur devait etre refuse, vu {third.returncode}")
        # Le refus se lit sur le stdout du 3e run : last_run.json est partage
        # par le state dir et les 3 runs concurrents y ecrivent.
        refused = json.loads(third.stdout[third.stdout.index("{"):])
        assert "cap" in (refused.get("reason") or ""), refused.get("reason")


def test_admission_refuses_when_population_unmeasurable():
    """Fail-closed : pas de telemetrie = pas de lancement optimiste.

    Le scan est patche plutot que rendu introuvable : sous Windows
    ``tasklist.exe`` se resout via System32 meme avec un PATH vide, donc
    vider PATH ne testerait pas la branche fail-closed.
    """
    saved_state = os.environ.get("LEAN_EXEC_STATE_DIR")
    saved_scan = le.scan_native_population
    with tempfile.TemporaryDirectory() as td:
        os.environ["LEAN_EXEC_STATE_DIR"] = str(Path(td) / "s")
        le.scan_native_population = lambda: (-1, "unavailable: test")
        try:
            rc = le.run_command(SLEEP_CMD, timeout_s=10, as_json=True)
            assert rc == le.EXIT_REFUSED, rc
            res = json.loads(
                (le.state_dir() / "last_run.json").read_text("utf-8"))
            assert "unmeasurable" in res["reason"], res["reason"]
        finally:
            le.scan_native_population = saved_scan
            if saved_state is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_state


# ---------------------------------------------------------------------------
# Confinement : le timeout tue toute la descendance
# ---------------------------------------------------------------------------

def test_timeout_kills_whole_tree():
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        pidfile = Path(td) / "grandchild.pid"
        root = (
            "import subprocess,sys,time;"
            "p=subprocess.Popen([sys.executable,'-c',"
            "'import time;time.sleep(120)']);"
            f"open(r'{pidfile}','w').write(str(p.pid));"
            "time.sleep(120)"
        )
        rc = _run(state, ["run", "--json", "--timeout", "3", "--",
                          PY, "-c", root], timeout=90)
        res = _last(state)
        assert rc.returncode == le.EXIT_TIMEOUT, (
            f"attendu {le.EXIT_TIMEOUT}, vu {rc.returncode}")
        assert res["status"] == "timeout"
        assert res["orphans"] == [], f"orphelins: {res['orphans']}"
        deadline = time.time() + 10
        while time.time() < deadline and not pidfile.exists():
            time.sleep(0.2)
        if pidfile.exists():
            gpid = int(pidfile.read_text().strip())
            time.sleep(1.5)
            assert not le.pid_alive(gpid), (
                f"le petit-fils {gpid} a survecu au timeout")


def test_normal_exit_is_clean():
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  timeout=60)
        res = _last(state)
        assert rc.returncode == le.EXIT_OK, rc.returncode
        assert res["orphans"] == []
        assert res["child_exit_code"] == 0


def test_child_failure_maps_to_exit_1():
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        rc = _run(state, ["run", "--json", "--", PY, "-c", "import sys; sys.exit(3)"],
                  timeout=60)
        res = _last(state)
        assert rc.returncode == le.EXIT_CHILD, rc.returncode
        assert res["child_exit_code"] == 3
        assert res["status"] == "child_failed"


# ---------------------------------------------------------------------------
# Confinement : `resume_process` compte les threads SUSPENDUS, pas les ouvrables
# ---------------------------------------------------------------------------

_WINDOWS_ONLY = pytest.mark.skipif(
    os.name != "nt",
    reason=(
        "CREATE_SUSPENDED et le suspend count rendu par ResumeThread n'ont "
        "pas d'equivalent POSIX : le test y mesurerait sa propre sonde "
        "(reserve 2, arbitrage #15666)."
    ),
)


@_WINDOWS_ONLY
def test_resume_process_does_not_count_a_root_never_suspended():
    """Controle negatif du compteur de reprise (#15900).

    Un root lance SANS ``CREATE_SUSPENDED`` n'a aucun thread a reprendre : le
    compteur doit rendre 0, sinon la garde fail-closed ``if n_resumed == 0:``
    ne se declenche jamais et le run publie un confinement qui n'a pas eu
    lieu. Le compteur precedent rendait ici le nombre de threads simplement
    OUVRABLES (mesure : 3 sur un enfant ``python -c time.sleep``).
    """
    proc = subprocess.Popen(SLEEP_CMD)
    try:
        time.sleep(0.5)
        assert le.resume_process(proc.pid) == 0, (
            "un root jamais suspendu ne compte aucun thread repris")
    finally:
        proc.kill()
        proc.wait(timeout=30)


@_WINDOWS_ONLY
def test_resume_process_counts_a_suspended_root_and_really_resumes_it():
    """Controle positif : un root ``CREATE_SUSPENDED`` compte >= 1 ET repart.

    La seconde moitie est ce qui distingue « le compteur a vu une vraie
    suspension » de « le compteur compte encore n'importe quel thread » : le
    root ne peut atteindre sa sortie que si la reprise a effectivement eu
    lieu (un processus suspendu ne se termine pas tout seul).
    """
    proc = subprocess.Popen(
        [PY, "-c", "import time; time.sleep(0.3)"],
        creationflags=le.CREATE_SUSPENDED,
    )
    try:
        time.sleep(0.5)
        assert le.resume_process(proc.pid) >= 1, (
            "un root reellement suspendu doit etre compte")
        assert proc.wait(timeout=30) == 0, (
            "le root suspendu devait repartir apres reprise")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait(timeout=30)


@pytest.mark.parametrize("prev,expected", [
    (0, False),           # suspend count precedent 0 : thread seulement OUVRABLE
    (1, True),            # precedent 1 : le thread etait reellement suspendu
    (2, True),            # suspendu deux fois : toujours un vrai suspendu
    (0xFFFFFFFF, False),  # (DWORD)-1 : echec de ResumeThread
    (-1, False),          # le defaut c_int SIGNE : le compteur inerte d'avant #15900
])
def test_resume_prev_count_discriminates(prev, expected):
    """Pin portable du discriminant #15900 (reserve Hermes 2026-09-13 : aucun
    siege CI n'execute les tests ``_WINDOWS_ONLY`` -- la non-regression ne
    doit pas tenir sur la seule mesure d'auteur). La discrimination des
    valeurs rendues par ResumeThread est la cause racine : avec le restype
    par defaut (signe), l'echec arrive en -1 et le compteur ne distingue
    plus un suspendu d'un echec d'appel."""
    assert le._prev_marks_suspended(prev) is expected


def test_unresumed_root_aborts_killing_the_job_before_the_verdict(monkeypatch):
    """Pin portable de la garde fail-closed (meme reserve) : pour
    ``n_resumed == 0``, le statut vaut internal-error/EXIT_INTERNAL, le
    backend porte le suffixe ``-resume-failed``, ET l'effet de bord de nettoyage
    a lieu AVANT le rendu -- terminate_job d'abord, kill_pids ensuite. C'est
    l'assertion discriminante « le refus precede l'effet de bord ». Sans
    processus : la garde est extraite et pilotee avec des doublons."""
    order = []

    class FakeJob:
        ok = True
        handle = 1

        def terminate(self):
            order.append("terminate-job")

    def fake_kill(pids):
        order.append(("kill-pids", list(pids)))

    monkeypatch.setattr(le, "kill_pids", fake_kill)
    monkeypatch.setattr(le, "descendants_of", lambda pid: {pid + 1, pid + 2})
    monkeypatch.setattr(le.time, "sleep", lambda _s: None)

    result = {"backend": "windows-job"}
    le._abort_unresumed_root(result, FakeJob(), root_pid=100)

    assert result["status"] == "internal-error"
    assert result["exit_code"] == le.EXIT_INTERNAL
    assert result["backend"] == "windows-job-resume-failed"
    assert "resumed 0 threads" in result["reason"]
    assert order == [
        "terminate-job",
        ("kill-pids", [102, 101]),  # tri desc : les enfants profonds d'abord
    ], "le job doit mourir avant le kill des descendants, avant le rendu"


def test_resume_restype_declaration_pinned_in_source():
    """Pin CI-executable de la DECLARATION restype (item 2 de l'acceptance
    #16195 : un restype remis a ``c_int`` doit faire rougir au moins un
    organe). Les pins comportementaux (``test_resume_prev_count_discriminates``
    et les sondes ``_WINDOWS_ONLY``) ne rougissent PAS sur ce revert : le
    ``-1`` signe est deja rejete par ``_prev_marks_suspended``, et un runner
    Linux n'execute jamais l'appel Win32. Seule la declaration est l'organe
    -- ce pin source tourne sur chaque runner de ``scripts-tests.yml``."""
    source = Path(le.__file__).read_text(encoding="utf-8")
    assert "k32.ResumeThread.restype = ctypes.c_ulong" in source, (
        "la declaration restype c_ulong de ResumeThread (#15940) a ete "
        "retiree ou modifiee : un revert vers c_int lirait (DWORD)-1 en "
        "signe et reouvrirait #15900")


@_WINDOWS_ONLY
def test_resume_thread_restype_declared_unsigned():
    """Controle d'identite Windows vif (limite declaree par la review Hermes
    de #15940 : « je n'ai pas execute la sonde Windows, aucun poste Windows
    accessible depuis ce siege »). Apres un passage reel de ``resume_process``,
    le kernel32 partage porte bien restype ``c_ulong`` : le revert ``c_int``
    rend ce controle rouge meme si les threads suspendus se comptent encore."""
    import ctypes

    proc = subprocess.Popen(SLEEP_CMD)
    try:
        time.sleep(0.5)
        le.resume_process(proc.pid)
        assert ctypes.windll.kernel32.ResumeThread.restype is ctypes.c_ulong, (
            "ResumeThread.restype doit rester c_ulong apres resume_process")
    finally:
        proc.kill()
        proc.wait(timeout=30)


@pytest.mark.skipif(
    os.name != "nt",
    reason=(
        "propriete Windows : un orphelin garde le PID de son parent mort "
        "comme PPID ; sous POSIX le noyau reparente a PID 1 et "
        "descendants_of(parent_mort) est structurellement vide -- le test "
        "mesurerait le noyau, pas find_orphans (reserve 2, arbitrage #15666)"
    ),
)
def test_planted_orphan_is_detected():
    """Controle par faux negatif : un orphelin qui DOIT etre attrape l'est.

    L'enfant est plante HORS confinement (parent mort, enfant vivant) : le
    detecteur doit le lister — sinon l'organe rendrait « propre » a tort.
    """
    with tempfile.TemporaryDirectory() as td:
        pidfile = Path(td) / "orphan.pid"
        planter = (
            "import subprocess,sys,time;"
            "p=subprocess.Popen([sys.executable,'-c',"
            "'import time;time.sleep(120)']);"
            f"open(r'{pidfile}','w').write(str(p.pid));"
            "time.sleep(1)"
        )
        parent = subprocess.Popen([PY, "-c", planter])
        parent.wait(timeout=30)
        deadline = time.time() + 10
        while time.time() < deadline and not pidfile.exists():
            time.sleep(0.2)
        assert pidfile.exists(), "le planteur n'a pas ecrit le pid"
        orphan = int(pidfile.read_text().strip())
        try:
            time.sleep(0.5)
            orphans = le.find_orphans(parent.pid, None)
            assert orphan in orphans, (
                f"orphelin {orphan} non detecte (vu {orphans})")
        finally:
            le.kill_pids([orphan])


# ---------------------------------------------------------------------------
# Registre : peremption (reprise de tree_lock)
# ---------------------------------------------------------------------------

def test_stale_run_record_is_swept_foreign_host_preserved():
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        runs = state / "runs"
        runs.mkdir(parents=True)
        dead = {"pid": 999999999, "host": le.host_id(), "budget": 2}
        foreign = {"pid": 1, "host": "autre-machine/nt", "budget": 2}
        (runs / "dead.json").write_text(json.dumps(dead), encoding="utf-8")
        (runs / "foreign.json").write_text(json.dumps(foreign), encoding="utf-8")
        saved = os.environ.get("LEAN_EXEC_STATE_DIR")
        os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
        try:
            swept = le.sweep_stale_runs()
            assert "dead" in swept
            assert (runs / "foreign.json").exists(), (
                "un run d'un autre namespace de pids ne doit jamais etre "
                "auto-retire (tree_lock.py:138)")
            total, live = le.live_registered_budgets()
            assert total == 0 and live == []
        finally:
            if saved is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved


# ---------------------------------------------------------------------------
# Controle positif : compilation ciblee reelle sous le cap
# ---------------------------------------------------------------------------

def _find_toolchain() -> str | None:
    """Un toolchain du depot DEJA installe (elan), pour ne pas declencher de
    telechargement pendant un test. Override : LEAN_EXEC_CONTROL_TOOLCHAIN."""
    override = os.environ.get("LEAN_EXEC_CONTROL_TOOLCHAIN")
    if override:
        return override
    try:
        out = subprocess.run(["elan", "toolchain", "list"],
                             capture_output=True, text=True, timeout=30,
                             encoding="utf-8", errors="replace")
        installed = {ln.strip() for ln in out.stdout.splitlines() if ln.strip()}
    except (OSError, subprocess.SubprocessError):
        installed = set()
    for candidate in REPO_ROOT.rglob("lean-toolchain"):
        if ".lake" in candidate.parts:
            continue
        content = candidate.read_text(encoding="utf-8").strip()
        if content in installed:
            return content
    return None


def test_positive_control_real_lake(
        neutralized_native_pop, native_pop_count):
    """Une compilation ciblee REELLE passe sous le budget et publie ses metriques."""
    _skip_if_native_pop_nonempty(native_pop_count)
    # Reserve 3 (arbitrage #15666) : un print+return rend « passed » sans
    # rien controler -- pire que pas de controle. pytest.skip rend un « s »
    # visible dans le rapport.
    if shutil.which("lake") is None:
        pytest.skip("lake absent du PATH")
    toolchain = _find_toolchain()
    if not toolchain:
        pytest.skip("aucun lean-toolchain du depot n'est installe via elan")
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = Path(td) / "control"
        proj.mkdir()
        (proj / "lean-toolchain").write_text(toolchain, encoding="utf-8")
        (proj / "lakefile.toml").write_text(
            'name = "t1control"\nversion = "0.1.0"\n'
            "defaultTargets = [\"T1Control\"]\n\n"
            "[[lean_lib]]\nname = \"T1Control\"\n",
            encoding="utf-8",
        )
        (proj / "T1Control.lean").write_text(
            "theorem t1_control : 1 + 1 = 2 := rfl\n", encoding="utf-8")
        rc = _run(
            state,
            ["run", "--json", "--timeout", "900", "--budget", "2", "--",
             "lake", "env", "lean", "T1Control.lean"],
            cwd=proj, timeout=1200,
            LEAN_EXEC_CAP=4, LEAN_NUM_THREADS=4,
        )
        res = _last(state)
        assert rc.returncode == le.EXIT_OK, (
            f"compilation reelle en echec: {rc.returncode}\n"
            f"stderr={rc.stderr[-2000:]}\nstdout={rc.stdout[-2000:]}")
        assert res["orphans"] == []
        print(
            f"POSITIVE CONTROL OK: duration={res['duration_s']}s "
            f"backend={res['backend']} cap={res['cap']} "
            f"population_before={res['population_before']} "
            f"cmd={res.get('cmd_effective')}"
        )


# ---------------------------------------------------------------------------
# T2 : budget au minimum des sources, fail-closed telemetrie
# ---------------------------------------------------------------------------

_T2_KNOBS = (
    "LEAN_EXEC_RESERVE_CORES", "LEAN_EXEC_MEM_PER_JOB_MB",
    "LEAN_EXEC_COMMIT_PER_JOB_MB", "LEAN_EXEC_MIN_FREE_GB",
)


def _plenty_resources() -> dict:
    return {
        "cpu": {"ok": True, "logical_cores": 16},
        "ram": {"ok": True, "avail_mb": 32768},
        "commit": {"ok": True, "avail_mb": 49152},
        "disk": {"ok": True, "free_gb": 100.0},
    }


def test_compute_granted_min_of_sources():
    """Le parallelisme accorde est le MIN des budgets CPU/RAM/commit, et la
    porte disque refuse (spec #15666 §2) — chacune des sources doit pouvoir
    etre la contrainte serrante, nommee dans le detail."""
    saved = {k: os.environ.get(k) for k in _T2_KNOBS}
    try:
        os.environ["LEAN_EXEC_RESERVE_CORES"] = "2"
        os.environ["LEAN_EXEC_MEM_PER_JOB_MB"] = "2048"
        os.environ["LEAN_EXEC_COMMIT_PER_JOB_MB"] = "3072"
        os.environ["LEAN_EXEC_MIN_FREE_GB"] = "2"
        plenty = _plenty_resources()
        granted, detail = le.compute_granted(4, plenty, 0)
        assert granted == 4 and detail["binding"] is None, (granted, detail)

        low_ram = {**plenty, "ram": {"ok": True, "avail_mb": 2048}}
        granted, detail = le.compute_granted(4, low_ram, 0)
        assert granted == 1 and detail["binding"] == "ram", (granted, detail)

        low_commit = {**plenty, "commit": {"ok": True, "avail_mb": 3072}}
        granted, detail = le.compute_granted(4, low_commit, 0)
        assert granted == 1 and detail["binding"] == "commit", (granted, detail)

        # Population active mangee par le budget CPU : 16 - 2 - 14 = 0.
        granted, detail = le.compute_granted(4, plenty, 14)
        assert granted == 0 and detail["binding"] == "cpu", (granted, detail)

        low_disk = {**plenty, "disk": {"ok": True, "free_gb": 1.0}}
        granted, detail = le.compute_granted(4, low_disk, 0)
        assert granted == 0 and detail["binding"] == "disk", (granted, detail)
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def test_commit_nonbinding_under_heuristic_overcommit():
    """Regression CI (#16098, run 34799567581) : sur un runner Linux en
    overcommit heuristique (vm.overcommit_memory 0 ou 1), CommitLimit -
    Committed_AS est NEGATIF a l'etat sain — le noyau alloue au-dela sans
    refuser. La valeur reste mesuree et publiee, mais seule cpu/ram serre
    l'admission : un headroom commit negatif non contraignant ne doit pas
    vetoyer tout run (11 tests rouges sur les runners, 0 en local)."""
    saved = {k: os.environ.get(k) for k in _T2_KNOBS}
    try:
        os.environ["LEAN_EXEC_RESERVE_CORES"] = "2"
        os.environ["LEAN_EXEC_MEM_PER_JOB_MB"] = "2048"
        os.environ["LEAN_EXEC_COMMIT_PER_JOB_MB"] = "3072"
        os.environ["LEAN_EXEC_MIN_FREE_GB"] = "2"
        plenty = _plenty_resources()
        heuristic = {
            **plenty,
            "commit": {"ok": True, "avail_mb": -6144, "binding": False},
        }
        granted, detail = le.compute_granted(4, heuristic, 0)
        assert granted == 4 and detail["binding"] is None, (granted, detail)
        assert detail["commit"] == -2, detail
        assert detail["commit_binding"] is False, detail
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def test_commit_binding_under_strict_overcommit():
    """Symetrique du precedent : sous overcommit strict (vm.overcommit_memory=2,
    ou Windows via GlobalMemoryStatusEx), le meme headroom negatif REFUSE —
    la contrainte commit est alors reelle et doit rester serrante."""
    saved = {k: os.environ.get(k) for k in _T2_KNOBS}
    try:
        os.environ["LEAN_EXEC_RESERVE_CORES"] = "2"
        os.environ["LEAN_EXEC_MEM_PER_JOB_MB"] = "2048"
        os.environ["LEAN_EXEC_COMMIT_PER_JOB_MB"] = "3072"
        os.environ["LEAN_EXEC_MIN_FREE_GB"] = "2"
        plenty = _plenty_resources()
        strict = {
            **plenty,
            "commit": {"ok": True, "avail_mb": -6144, "binding": True},
        }
        granted, detail = le.compute_granted(4, strict, 0)
        assert granted == 0 and detail["binding"] == "commit", (granted, detail)
        assert detail["commit_binding"] is True, detail
    finally:
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v


def test_commit_binding_truth_table():
    """Review #16098 (CONCERNS Hermes) : le fix CI (`strict = mode == 2`)
    mettait le mode ILLISIBLE (None) dans la branche advisory — l'inverse du
    fail-closed promis par la docstring de ``_overcommit_mode``. Trois etats
    distincts, pas deux : None = contraignant (l'organe serre quand il ne
    peut pas savoir), 0 et 1 = advisory (headroom negatif sain documente),
    2 = contraignant. NB : ``!= 1`` (suggestion litterale de la review)
    rendrait le mode 0 contraignant et recasserait les runners sains en
    heuristique — la table ci-dessous est le contrat."""
    assert le._commit_binding(None) is True, "illisible -> fail-closed"
    assert le._commit_binding(0) is False, "heuristique -> advisory"
    assert le._commit_binding(1) is False, "always -> advisory"
    assert le._commit_binding(2) is True, "strict -> contraignant"


@pytest.mark.skipif(os.name == "nt", reason="branche /proc/meminfo = POSIX")
def test_measure_resources_commit_binding_through_real_path():
    """Le chemin INTEGRAL ``measure_resources`` -> ``_overcommit_mode``, sans
    flag ``binding`` injecte — l'angle mort pointe par la review #16098 : les
    tests T2 existants injectaient le drapeau directement, le chemin de
    decision n'etait jamais exerce. Headroom commit NEGATIF sur les quatre
    modes : seul None et 2 serrent l'admission."""
    # Four granted jobs plus the two reserved cores must fit independently
    # of the host CPU count: this test exercises the commit limit.
    saved_cpu_count = le.os.cpu_count
    saved_mode = le._overcommit_mode
    saved_mi = le._proc_meminfo_mb
    saved_state = os.environ.get("LEAN_EXEC_STATE_DIR")
    saved = {k: os.environ.get(k) for k in _T2_KNOBS}
    try:
        le.os.cpu_count = lambda: 8
        with tempfile.TemporaryDirectory() as td:
            os.environ["LEAN_EXEC_STATE_DIR"] = str(Path(td) / "s")
            os.environ["LEAN_EXEC_RESERVE_CORES"] = "2"
            os.environ["LEAN_EXEC_MEM_PER_JOB_MB"] = "2048"
            os.environ["LEAN_EXEC_COMMIT_PER_JOB_MB"] = "3072"
            os.environ["LEAN_EXEC_MIN_FREE_GB"] = "2"
            le._proc_meminfo_mb = lambda: {
                "MemAvailable": 32768,
                "CommitLimit": 6144, "Committed_AS": 9216,  # -3072 Mo
            }

            le._overcommit_mode = lambda: None
            res = le.measure_resources()
            assert res["commit"]["binding"] is True, res["commit"]
            assert res["commit"]["avail_mb"] == -3072, res["commit"]
            granted, detail = le.compute_granted(4, res, 0)
            assert granted == 0 and detail["binding"] == "commit", (
                granted, detail)

            le._overcommit_mode = lambda: 2
            res = le.measure_resources()
            assert res["commit"]["binding"] is True, res["commit"]

            for mode in (0, 1):
                le._overcommit_mode = lambda m=mode: m
                res = le.measure_resources()
                assert res["commit"]["binding"] is False, (mode, res["commit"])
                granted, detail = le.compute_granted(4, res, 0)
                assert granted == 4 and detail["binding"] is None, (
                    mode, granted, detail)
    finally:
        le.os.cpu_count = saved_cpu_count
        le._overcommit_mode = saved_mode
        le._proc_meminfo_mb = saved_mi
        for k, v in saved.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        if saved_state is None:
            os.environ.pop("LEAN_EXEC_STATE_DIR", None)
        else:
            os.environ["LEAN_EXEC_STATE_DIR"] = saved_state


def test_fail_closed_missing_telemetry_source():
    """Fail-closed par source : une telemetrie manquante refuse le run en
    NOMMANT la source (spec #15666 §2), jamais de lancement optimiste.
    Pression SIMULEE (telemetrie patchee), pas une vraie saturation —
    exigence explicite du cahier des charges §6."""
    saved_state = os.environ.get("LEAN_EXEC_STATE_DIR")
    saved_measure = le.measure_resources
    with tempfile.TemporaryDirectory() as td:
        os.environ["LEAN_EXEC_STATE_DIR"] = str(Path(td) / "s")

        def _broken_ram():
            res = saved_measure()
            res["ram"] = {"ok": False}
            return res

        le.measure_resources = _broken_ram
        try:
            rc = le.run_command(SLEEP_CMD, timeout_s=10, as_json=True)
            assert rc == le.EXIT_REFUSED, rc
            res = json.loads(
                (le.state_dir() / "last_run.json").read_text("utf-8"))
            assert "telemetry unavailable" in res["reason"], res["reason"]
            assert "ram" in res["reason"], res["reason"]
        finally:
            le.measure_resources = saved_measure
            if saved_state is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_state


def test_granted_jobs_reported_and_thread_capped():
    """Le run admis publie le budget detaille ; LEAN_NUM_THREADS jamais au
    dela du granted (demande explicite respectee en dessous)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        rc = _run(state, ["run", "--json", "--",
                          PY, "-c", "import os; print(os.environ.get('LEAN_NUM_THREADS'))"],
                  timeout=60, LEAN_EXEC_JOBS=1)
        assert rc.returncode == le.EXIT_OK, rc.stdout + rc.stderr
        res = _last(state)
        assert res["granted_jobs"] == 1, res.get("granted_jobs")
        assert res["budgets"]["requested"] == 1
        assert "1" in (rc.stdout or ""), rc.stdout


# ---------------------------------------------------------------------------
# T2 : lease par arbre — second etage d'admission (reprise tree_lock)
# ---------------------------------------------------------------------------

def _lake_fixture(td: Path, name: str = "t2lake") -> Path:
    proj = td / name
    proj.mkdir(parents=True, exist_ok=True)
    (proj / "lakefile.toml").write_text(
        'name = "t2"\nversion = "0.1.0"\n', encoding="utf-8")
    return proj


@contextmanager
def _state_env(state: Path):
    """LEAN_EXEC_STATE_DIR pose pour le PRESENT processus : tree_lease_path
    et queue_dir calculent alors dans le state isole du test, pas dans le
    %LOCALAPPDATA% reel de la machine (piege des 4 premiers echecs)."""
    saved = os.environ.get("LEAN_EXEC_STATE_DIR")
    os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
    try:
        yield
    finally:
        if saved is None:
            os.environ.pop("LEAN_EXEC_STATE_DIR", None)
        else:
            os.environ["LEAN_EXEC_STATE_DIR"] = saved


def test_tree_lease_same_tree_second_refused_then_released():
    """Discriminant : UN SEUL acteur par arbre, vu machine-wide. Le refus du
    second demandeur est ACTIONNABLE (pid/host/caller du holder), et le
    lease est libere a la fin du premier run."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td))
        with _state_env(state):
            lease = le.tree_lease_path(proj.resolve())
        cap = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_FORCE_BACKENDS="native")
        first = subprocess.Popen(
            [PY, LEAN_EXEC, "run", "--json", "--caller", "t2-first", "--",
             *SLEEP_CMD],
            env=_env(state, **cap), cwd=str(proj),
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        deadline = time.monotonic() + 30.0
        while time.monotonic() < deadline and not lease.exists():
            time.sleep(0.05)
        assert lease.exists(), "le lease du 1er run n'est pas apparu sous 30 s"

        second = _run(state, ["run", "--json", "--caller", "t2-second", "--",
                              *SLEEP_CMD], cwd=proj, timeout=60, **cap)
        assert second.returncode == le.EXIT_REFUSED, second.returncode
        refused = json.loads(second.stdout[second.stdout.index("{"):])
        reason = refused.get("reason") or ""
        assert "tree" in reason, reason
        assert "t2-first" in reason, reason  # refus actionnable
        assert first.wait(timeout=60) == 0

        deadline = time.monotonic() + 15.0
        while time.monotonic() < deadline and lease.exists():
            time.sleep(0.1)
        assert not lease.exists(), "lease non libere apres la fin du 1er run"


def test_tree_lease_stale_autobroken():
    """Peremption reprise de tree_lock.py:139 : holder du MEME host au pid
    mort => break visible (TREE_LEASE_BROKEN), puis acquisition."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td))
        with _state_env(state):
            lease = le.tree_lease_path(proj.resolve())
        lease.parent.mkdir(parents=True, exist_ok=True)
        lease.write_text(json.dumps({
            "pid": 999999999, "host": le.host_id(), "tree": str(proj),
            "cmd": ["lake", "build"], "caller": "dead-holder",
            "budget": 1, "started_epoch": 0.0,
        }), encoding="utf-8")
        rc = _run(state, ["run", "--json", "--",
                          PY, "-c", "print('ok')"], cwd=proj, timeout=60,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_FORCE_BACKENDS="native")
        assert rc.returncode == le.EXIT_OK, rc.stdout + rc.stderr
        assert "TREE_LEASE_BROKEN" in rc.stderr, rc.stderr
        assert "stale" in rc.stderr, rc.stderr


def test_tree_lease_foreign_host_never_broken():
    """Reprise tree_lock.py:138 : un holder d'un host etranger n'est JAMAIS
    auto-casse (pids non comparables entre namespaces)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td))
        with _state_env(state):
            lease = le.tree_lease_path(proj.resolve())
        lease.parent.mkdir(parents=True, exist_ok=True)
        lease.write_text(json.dumps({
            "pid": 1, "host": "autre-machine/nt", "tree": str(proj),
            "cmd": ["lake", "build"], "caller": "etranger",
            "budget": 1, "started_epoch": 0.0,
        }), encoding="utf-8")
        rc = _run(state, ["run", "--json", "--",
                          PY, "-c", "print('ok')"], cwd=proj, timeout=60,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_FORCE_BACKENDS="native")
        assert rc.returncode == le.EXIT_REFUSED, rc.returncode
        refused = json.loads(rc.stdout[rc.stdout.index("{"):])
        reason = refused.get("reason") or ""
        assert "tree" in reason and "autre-machine" in reason, reason
        assert lease.exists(), "un lease etranger ne doit pas etre auto-casse"


# ---------------------------------------------------------------------------
# T2 : file bornee observable
# ---------------------------------------------------------------------------

def _wait_for(condition, timeout_s: float = 30.0, what: str = "condition"):
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if condition():
            return
        time.sleep(0.05)
    assert condition(), f"{what} non atteinte sous {timeout_s} s"


def _spawn_lease_holder(state: Path, cwd: Path, release: Path, **cap):
    """Lance un run qui TENIENT la place (lease) jusqu'a un signal EXPLICITE.

    #19382 : un test de file ne doit dependre d'aucune DUREE. Un holder
    court (`sleep 3`, `--timeout 12`) peut expirer AVANT que le demandeur
    suivant ne tente sa place : le cap se libere, le demandeur est ADMIS, et
    le test qui attend un REFUS echoue -- faux rouge sur runner charge, sur
    une PR qui ne touche aucun fichier Lean (instance du 25/10, job
    121179706186, runner `myia-po-2023-linux-docker-1` : `AssertionError: 0`,
    attendu 125).

    Le holder attend un fichier `release` : la liberation devient un GESTE du
    test, pas une horloge. `--timeout 180` n'est qu'un filet de securite --
    le holder sort de toute facon quand le test ecrit `release`.
    """
    hold = cwd / "hold.py"
    hold.write_text(
        "import os, sys, time\n"
        "deadline = time.monotonic() + 180\n"
        "while not os.path.exists(sys.argv[1]) and time.monotonic() < deadline:\n"
        "    time.sleep(0.05)\n",
        encoding="utf-8",
    )
    return subprocess.Popen(
        [PY, LEAN_EXEC, "run", "--json", "--timeout", "180", "--",
         PY, str(hold), str(release)],
        env=_env(state, **cap), cwd=str(cwd),
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )


def _release_holder(holder, release: Path, timeout_s: int = 60):
    """Libere le holder : le cap redevient disponible. Rend son code de
    sortie, ou None s'il n'a pas fini dans le delai (un appel dans un
    `finally` ne doit pas masquer l'echec du test)."""
    release.write_text("", encoding="utf-8")
    try:
        return holder.wait(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return None


def test_queue_wait_admits_after_release(
        neutralized_native_pop, native_pop_count):
    """--wait : le demandeur attend en file, est admis quand le cap se
    libere, et publie son temps d'attente.

    #19382 : la liberation est un GESTE (un fichier `release`), pas une
    duree. Le demandeur part en parallele du holder, on mesure un temps
    d'attente REEL (> 0,5 s) avant de liberer la place.
    """
    _skip_if_native_pop_nonempty(native_pop_count)
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        cap = dict(LEAN_EXEC_CAP=1, LEAN_EXEC_BUDGET=1)
        release = Path(td) / "release"
        holder = _spawn_lease_holder(state, Path(td), release, **cap)
        try:
            runs = state / "runs"
            _wait_for(lambda: len(list(runs.glob("*.json"))) >= 1,
                      what="1er run enregistre")
            second = subprocess.Popen(
                [PY, LEAN_EXEC, "run", "--json", "--wait", "25", "--",
                 PY, "-c", "print('ok')"],
                env=_env(state, **cap), cwd=str(td),
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                encoding="utf-8", errors="replace",
            )
            # Le demandeur doit etre EN FILE : c'est l'etat observable qui
            # prouve que le holder tient la place. Liberer avant que le
            # demandeur soit arrived a sa decision d'admission le laisserait
            # passer sans attendre (mesure : l'admission Windows elle-meme
            # coute ~5 s, `tasklist` seul ~3,6 s -- le demandeur n'a pas
            # encore tranche quand la place se libere).
            queue = state / "queue"
            _wait_for(lambda: len(list(queue.glob("*.json"))) >= 1,
                      what="demandeur en file")
            # Attente REELLE (> 0,5 s) avant de liberer la place.
            time.sleep(1.0)
            assert _release_holder(holder, release) == 0
            out, err = second.communicate(timeout=120)
            assert second.returncode == le.EXIT_OK, out + err
            # Le resultat est lu sur la SORTIE du demandeur : `last_run.json`
            # est partage par le state dir, et le holder y ecrit aussi.
            res = json.loads(out[out.index("{"):])
            assert res["status"] == "ok", res
            assert res.get("queue_wait_s", 0.0) >= 0.5, res
        finally:
            _release_holder(holder, release, timeout_s=30)


def test_queue_timeout_refuses(
        neutralized_native_pop, native_pop_count):
    """Delai de file depasse = refus explicite 'wait timeout' (jamais
    d'attente infinie).

    #19382 (2e instance, 25/10) : ce test etait une COURSE. Le premier run
    portait `--timeout 10`, et le second ne tentait sa place qu'APRES que le
    premier soit enregistre. Sur un runner charge, l'ecart entre
    l'enregistrement et la tentative du second a depasse 10 s : le premier
    avait expire, le cap etait libre, et le second a ete ADMIS (0) la ou le
    test attend un REFUS (125) -- `AssertionError: 0`, sur une PR qui ne
    touchait aucun fichier Lean.

    Le holder tient la place jusqu'a un signal EXPLICITE : plus aucune duree
    fixe ne peut expirer entre l'enregistrement et la demande. Le timeout
    d'un run reste couvert par `test_timeout_kills_whole_tree`.
    """
    _skip_if_native_pop_nonempty(native_pop_count)
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        cap = dict(LEAN_EXEC_CAP=1, LEAN_EXEC_BUDGET=1)
        release = Path(td) / "release"
        holder = _spawn_lease_holder(state, Path(td), release, **cap)
        try:
            runs = state / "runs"
            _wait_for(lambda: len(list(runs.glob("*.json"))) >= 1,
                      what="1er run enregistre")
            second = _run(state, ["run", "--json", "--wait", "2", "--",
                                  PY, "-c", "print('ok')"], timeout=60, **cap)
            assert second.returncode == le.EXIT_REFUSED, second.returncode
            refused = json.loads(second.stdout[second.stdout.index("{"):])
            assert "wait timeout" in (refused.get("reason") or ""), \
                refused.get("reason")
        finally:
            _release_holder(holder, release, timeout_s=30)


def test_queue_full_refuses(
        neutralized_native_pop, native_pop_count):
    """File bornee : queue_max atteint = refus explicite du 3e demandeur,
    jamais de croissance silencieuse de la file.

    #19382 : le holder tient la place jusqu'a un signal EXPLICITE, donc le
    3e demandeur trouve TOUJOURS la file pleine (le 2e est en file, le
    holder occupe le cap) -- plus de course avec l'expiration du 1er run.
    """
    _skip_if_native_pop_nonempty(native_pop_count)
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        cap = dict(LEAN_EXEC_CAP=1, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_QUEUE_MAX=1)
        release = Path(td) / "release"
        holder = _spawn_lease_holder(state, Path(td), release, **cap)
        try:
            runs = state / "runs"
            _wait_for(lambda: len(list(runs.glob("*.json"))) >= 1,
                      what="1er run enregistre")
            second = subprocess.Popen(
                [PY, LEAN_EXEC, "run", "--json", "--wait", "25", "--",
                 PY, "-c", "print('ok')"],
                env=_env(state, **cap), cwd=str(td),
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            queue = state / "queue"
            _wait_for(lambda: len(list(queue.glob("*.json"))) >= 1,
                      what="2e demandeur en file")

            third = _run(state, ["run", "--json", "--wait", "1", "--",
                                 PY, "-c", "print('ok')"], timeout=60, **cap)
            assert third.returncode == le.EXIT_REFUSED, third.returncode
            refused = json.loads(third.stdout[third.stdout.index("{"):])
            assert "queue full" in (refused.get("reason") or ""), \
                refused.get("reason")
            # Liberation : le 2e demandeur est alors admis.
            assert _release_holder(holder, release) == 0
            assert second.wait(timeout=60) == 0
        finally:
            _release_holder(holder, release, timeout_s=30)


def test_status_shows_queue_and_tree_leases():
    """Observabilite (spec #15666 §1) : status expose la file et les leases
    d'arbre tenus."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td))
        with _state_env(state):
            lease = le.tree_lease_path(proj.resolve())
            qdir = le.queue_dir()
        lease.parent.mkdir(parents=True, exist_ok=True)
        lease.write_text(json.dumps({
            "pid": os.getpid(), "host": le.host_id(), "tree": str(proj),
            "cmd": ["lake", "build"], "caller": "t2-status",
            "budget": 1, "started_epoch": time.time(),
        }), encoding="utf-8")
        qdir.mkdir(parents=True, exist_ok=True)
        (qdir / "probe.json").write_text(json.dumps({
            "pid": os.getpid(), "host": le.host_id(),
            "cmd": ["lake", "build"], "caller": "t2-queue-probe",
            "since_epoch": time.time(),
        }), encoding="utf-8")

        rc = _run(state, ["status", "--json"], timeout=60)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert any(
            e.get("caller") == "t2-queue-probe" for e in payload["queue"]
        ), payload["queue"]
        assert any(
            t.get("caller") == "t2-status" for t in payload["tree_leases"]
        ), payload["tree_leases"]


# ---------------------------------------------------------------------------
# T3 : backend epingle par lake — premier-ecrivain proprietaire
# ---------------------------------------------------------------------------

def _registry(state: Path) -> dict:
    path = state / "backends.json"
    if not path.exists():
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


def test_backend_first_writer_pins_and_second_run_reuses():
    """Premier run d'un lake sans epingle : le defaut de politique est pose
    ET enregistre (premier-ecrivain proprietaire). Le second run REUTILISE
    l'epingle sans la re-decider."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        cap = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_FORCE_BACKENDS="native")
        first = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                     cwd=proj, timeout=90, **cap)
        assert first.returncode == 0, first.stderr
        out = json.loads(first.stdout[first.stdout.index("{"):])
        assert out["lean_backend"] == "native", out
        assert "default-policy" in out["backend_detail"], out["backend_detail"]
        assert out["child_exit_code"] == 0
        reg = _registry(state)
        assert len(reg) == 1, reg
        key = next(iter(reg))
        assert le._lake_key(proj) == key, (key, le._lake_key(proj))
        assert reg[key]["backend"] == "native"
        assert reg[key]["origin"] == "default-policy"
        assert _last(state)["lean_backend"] == "native"

        second = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                      cwd=proj, timeout=90, **cap)
        out2 = json.loads(second.stdout[second.stdout.index("{"):])
        assert out2["lean_backend"] == "native"
        assert out2["backend_detail"].startswith("epingle="), \
            out2["backend_detail"]
        # L'epingle ne se re-ecrit pas : meme horodatage qu'au premier run.
        assert _registry(state)[key] == reg[key]


def test_backend_mismatch_refused_without_repin():
    """Le piege mesure (lean_server.py:86-89) : viser l'autre backend sans
    --repin = refus ACTIONNABLE, jamais une bascule implicite."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        cap = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_FORCE_BACKENDS="native,wsl")
        first = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                     cwd=proj, timeout=90, **cap)
        assert first.returncode == 0
        reg_before = _registry(state)

        second = _run(state, ["run", "--json", "--backend", "wsl", "--",
                              PY, "-c", "print('ok')"],
                      cwd=proj, timeout=90, **cap)
        assert second.returncode == le.EXIT_REFUSED, second.returncode
        out = json.loads(second.stdout[second.stdout.index("{"):])
        reason = out["reason"] or ""
        assert "--repin" in reason, reason
        assert ".lake/build" in reason, reason
        assert "Mathlib" in reason or "recompilation" in reason, reason
        # Fail-closed : le registre n'a pas bouge.
        assert _registry(state) == reg_before


def test_backend_repin_refused_while_cache_present():
    """--repin avec .lake/build encore la = refus : l'organe ne purge
    JAMAIS un cache lui-meme (la purge verifiee est la porte du repin)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        cap = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_FORCE_BACKENDS="native,wsl")
        first = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                     cwd=proj, timeout=90, **cap)
        assert first.returncode == 0
        reg_before = _registry(state)
        (proj / ".lake" / "build").mkdir(parents=True)

        rc = _run(state, ["run", "--json", "--backend", "wsl", "--repin",
                          "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90, **cap)
        assert rc.returncode == le.EXIT_REFUSED, rc.returncode
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert "purge" in (out["reason"] or ""), out["reason"]
        assert "JAMAIS" in out["reason"], out["reason"]
        assert _registry(state) == reg_before


def test_backend_repin_succeeds_after_purge():
    """Cache purge + --repin = re-epinglage enregistre, puis execution sur
    le nouveau backend. L'epingle initiale est posee directement dans le
    registre (wsl) pour garder le test deterministe : seule la bascule
    wsl->native passe par l'organe, et native s'execute sans traduction."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        with _state_env(state):
            le.save_backends({le._lake_key(proj): {
                "backend": "wsl", "pinned_at": "2026-09-14T00:00:00Z",
                "origin": "fixture",
            }})
        cap = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                   LEAN_EXEC_FORCE_BACKENDS="native")
        rc = _run(state, ["run", "--json", "--backend", "native", "--repin",
                          "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90, **cap)
        assert rc.returncode == 0, rc.stderr
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert out["lean_backend"] == "native"
        assert "repin wsl->native" in out["backend_detail"], \
            out["backend_detail"]
        entry = _registry(state)[le._lake_key(proj)]
        assert entry["backend"] == "native"
        assert "apres purge" in entry["origin"], entry


def test_backend_none_available_fail_closed():
    """Aucun backend disponible (surcharge vide) = refus immediat, pas de
    repli silencieux."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                  LEAN_EXEC_FORCE_BACKENDS="")
        assert rc.returncode == le.EXIT_REFUSED, rc.returncode
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert "aucun backend" in (out["reason"] or ""), out["reason"]
        assert _registry(state) == {}


def test_backend_no_lake_root_runs_native_without_pin():
    """Hors de tout lake : rien a epingler, backend natif, registre vide."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        plain = Path(td) / "plain"
        plain.mkdir()
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  cwd=plain, timeout=90,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                  LEAN_EXEC_FORCE_BACKENDS="")
        assert rc.returncode == 0, rc.stderr
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert out["lean_backend"] == "native"
        assert "no lake root" in out["backend_detail"], out["backend_detail"]
        assert _registry(state) == {}


def _charge_base64_du_prefixe(shell: str) -> str:
    """Decode la charge base64 transportee par le prefixe Git (#35443).

    Le prefixe a la forme ``printf %s '<base64>' | base64 -d > <fichier>
    && . <fichier> && ...`` : on relit la charge et on la decode, parce que
    `wsl.exe` fait evaluer l'argv par un shell de l'invite AVANT le
    `bash -lc` vise -- une affirmation portee sur la chaine brute ne
    verrait pas le corps du helper, qui vit dans la charge.
    """
    marqueur = "printf %s '"
    debut = shell.find(marqueur)
    assert debut >= 0, shell
    fin = shell.find("' | base64 -d", debut)
    assert fin > debut, shell
    charge = shell[debut + len(marqueur):fin]
    return base64.b64decode(charge).decode("utf-8")


def test_wsl_path_mangling_and_translation_form(monkeypatch):
    """Forme pure de la traduction WSL : tout appel d'outil Linux passe par
    bash -lc (l'argv direct de wsl.exe mange les backslashes, mesure
    po-2026 2026-09-14), cwd traduit via --cd, threads exportes dans le
    shell de login, arguments shlex-quotes.

    L'hote est **force** des deux cotes via ``_host_is_windows`` (porte
    unique du cote-hote, l.981 du module) : ``backend_command`` ne traduit
    que depuis Windows et rend la commande telle quelle ailleurs. Sans ce
    forcage, l'epingle n'affirmait sa forme que sur un poste Windows et
    **rougissait sur la CI Linux** (jambe ``Scripts Tests (CPU)`` du
    2026-09-23, 1 failed / 15209 passed). On ne patche PAS ``os.name`` :
    le patch global fait choisir ``WindowsPath`` a tout ``Path()`` pendant
    le test, non instantiable sous Linux — INTERNALERROR, worker xdist
    mort (mesure CI 18:26Z) — d'ou la porte dediee patchable."""
    monkeypatch.setattr(le, "_host_is_windows", lambda: True)
    saved = le.wsl_path_of
    try:
        le.wsl_path_of = lambda p: "/mnt/c/dev/proj"
        cmd, env = le.backend_command(
            ["lake", "build", "--out", "a b.olean"],
            "wsl", {"LEAN_NUM_THREADS": "3"})
        assert cmd[:4] == ["wsl.exe", "--cd", "/mnt/c/dev/proj", "--"]
        assert cmd[4:7] == ["bash", "-lc", cmd[6]]
        shell = cmd[6]
        assert shell.startswith("export LEAN_NUM_THREADS=3;"), shell
        # #35443 -- la declaration Git est BORNEE : le joker `*` est retire,
        # et la source unique est `git_safe_directory.sh`, TRANSPORTEe dans
        # la commande (le shell invite n'a pas forcement le depot sur son
        # disque). Le transport est en base64 : `wsl.exe` fait evaluer
        # l'argv par un shell de l'invite AVANT le `bash -lc` vise, donc
        # un corps de shell brut (backticks, `$(...)`) y serait developpe
        # par le shell de l'hote. Les affirmations portent donc sur la
        # charge DECODEE, pas sur la chaine brute.
        charge = _charge_base64_du_prefixe(shell)
        assert "GIT_CONFIG_VALUE_0='*'" not in charge, charge
        assert "GIT_CONFIG_KEY_0=safe.directory" in charge, charge
        assert "coursia_git_safe_directory /mnt/c/dev/proj" in shell, shell
        assert "'a b.olean'" in shell, shell  # espace = shlex.quote
        assert shell.endswith("lake build --out 'a b.olean'"), shell
        # Sans threads, la parade Git reste limitee au shell de lancement.
        cmd2, _ = le.backend_command(["lake", "build"], "wsl", {})
        assert cmd2[6].endswith("lake build"), cmd2[6]
        assert _charge_base64_du_prefixe(cmd2[6]).startswith(
            "#!/usr/bin/env bash"), cmd2[6]
        # La source unique est un fichier du depot, partage par les DEUX
        # appelants qui lancent Git dans le depot.
        lean_dir = Path(le.__file__).resolve().parent
        helper = lean_dir / "git_safe_directory.sh"
        assert helper.is_file(), str(helper)
        corps = helper.read_text(encoding="utf-8")
        assert "coursia_git_safe_directory()" in corps, corps
        assert "git_safe_directory.sh" in (
            lean_dir / "setup_shared_mathlib.sh").read_text(encoding="utf-8")
        # Les deux autres lanceurs ne portent plus d'export : le Hopf
        # travaille hors depot (`/home/jesse`), et l'import natif ne lance
        # aucun Git.
        for source in (
            lean_dir / "setup_native_lean4_import.py",
            lean_dir.parent / "notebook_tools" / "hopf_s6_reproduction.py",
        ):
            assert "safe.directory" not in source.read_text(encoding="utf-8"), str(source)
        # Backend natif : pas de traduction du tout.
        cmd3, env3 = le.backend_command(
            ["lake", "build"], "native", {"LEAN_NUM_THREADS": "3"})
        assert cmd3 == ["lake", "build"] and env3["LEAN_NUM_THREADS"] == "3"
        # Hote POSIX, backend wsl demande : wsl.exe n'existe pas la-bas, donc
        # commande rendue telle quelle — c'est cette branche que la CI exerce.
        monkeypatch.setattr(le, "_host_is_windows", lambda: False)
        cmd4, _ = le.backend_command(["lake", "build"], "wsl", {})
        assert cmd4 == ["lake", "build"], cmd4
    finally:
        le.wsl_path_of = saved


def test_lake_key_normalizes_case_and_separators():
    r"""C:/Dev/X, c:\dev\x et c:/dev/x designent le MEME lake pour
    l'epinglage (sinon deux jeux d'epingles par lake selon l'appelant)."""
    assert le._lake_key(Path("C:/Dev/X")) == le._lake_key(Path("c:/dev/x"))
    if os.name == "nt":
        assert le._lake_key(Path(r"C:\Dev\X")) == le._lake_key(
            Path("C:/Dev/X"))


def test_backends_cli_report():
    """Sous-commande backends : registre, sondes (surchargees en test) et
    la note de politique mesuree, verifiables sans aucune sonde reelle."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        with _state_env(state):
            le.save_backends({le._lake_key(proj): {
                "backend": "wsl", "pinned_at": "2026-09-14T00:00:00Z",
                "origin": "fixture",
            }})
        rc = _run(state, ["backends", "--json"], timeout=60,
                  LEAN_EXEC_FORCE_BACKENDS="native,wsl")
        assert rc.returncode == 0, rc.stderr
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["pinned_lakes"] == 1
        assert le._lake_key(proj) in payload["registry"], payload["registry"]
        assert payload["probes"]["native"]["available"] is True
        assert "forced" in payload["probes"]["native"]["source"]
        assert payload["default_backend_order"] == list(
            le.DEFAULT_BACKEND_ORDER)
        assert "MESURE" in payload["default_policy_note"]
        # status expose aussi le compte d'epingles.
        st = _run(state, ["status", "--json"], timeout=60)
        stp = json.loads(st.stdout[st.stdout.index("{"):])
        assert stp["pinned_lakes"] == 1, stp.get("pinned_lakes")


# ---------------------------------------------------------------------------
# Review #16160 (19/09) : les 4 defauts, un test de regression par chemin
# ---------------------------------------------------------------------------

def test_tree_lease_released_when_backend_translation_fails():
    """Defaut 1 : backend_command leve OSError quand la traduction WSL
    echoue (wslpath). Sans relai, l'OSError fuit hors de _attempt -- la
    boucle externe ne capte que TimeoutError -- et le tree lease reste
    pose sans proprietaire vivant : le tree reste verrouille pour toutes
    les lanes. Le relai doit refuser ET rendre le lease."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        sentinel = proj / "lease.sentinel"
        released: list[Path | None] = []
        saved = (le.acquire_tree_lease, le.release_tree_lease,
                 le.backend_command)
        cwd = os.getcwd()
        try:
            le.acquire_tree_lease = (
                lambda root, cmd, caller, budget: (sentinel, None))
            le.release_tree_lease = (
                lambda p: released.append(p))
            def _boom(cmd, backend, env, cwd=None):
                raise OSError("wslpath a echoue (simulation)")
            le.backend_command = _boom
            os.chdir(proj)
            with _state_env(state):
                os.environ["LEAN_EXEC_FORCE_BACKENDS"] = "wsl"
                rc = le.run_command(
                    [PY, "-c", "print('never run')"],
                    cap_override=8, budget_override=1, as_json=True)
        finally:
            os.chdir(cwd)
            (le.acquire_tree_lease, le.release_tree_lease,
             le.backend_command) = saved
            os.environ.pop("LEAN_EXEC_FORCE_BACKENDS", None)
        assert rc == le.EXIT_REFUSED, rc
        assert released == [sentinel], released
        last = _last(state)
        assert last["reason"].startswith("backend translation failed"), \
            last["reason"]


def test_kill_switch_wsl_off_refuses_pinned_wsl():
    """Defaut 2 : le kill-switch LEAN_EXEC_WSL=off doit sortir une machine
    DEJA epinglee wsl. Avant le fix, le fast-path de preflight_backends
    rendait [pinned] sans sonder et l'epingle court-circuitait
    l'interrupteur."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        with _state_env(state):
            le.save_backends({le._lake_key(proj): {
                "backend": "wsl", "pinned_at": "2026-09-14T00:00:00Z",
                "origin": "fixture",
            }})
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1, LEAN_EXEC_WSL="off")
        assert rc.returncode == le.EXIT_REFUSED, (
            rc.returncode, rc.stdout, rc.stderr)
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        reason = out["reason"] or ""
        assert "epingle=wsl" in reason, reason
        assert "indisponible" in reason, reason
        # Fail-closed : l'epingle n'est ni modifiee ni detruite.
        assert _registry(state)[le._lake_key(proj)]["backend"] == "wsl"


def test_auto_pin_refused_with_orphan_cache():
    """Defaut 3 : premier epinglage auto sur un lake dont .lake/build
    existe SANS epingle connue = refus actionnable (origine du cache
    inconnue, l'organe ne tranche pas ni ne purge). Le refus exige une
    ambiguite REELLE (deux backends declarables) : a backend unique,
    l'auto-epinglage pose l'unique choix (runner CI posix, couvert par
    test_unknown_cache_sole_backend_auto_pins dans le fichier stdin).
    Apres purge, la politique par defaut s'applique normalement."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        (proj / ".lake" / "build").mkdir(parents=True)
        cap_ambigu = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                          LEAN_EXEC_FORCE_BACKENDS="wsl,native")
        cap_native = dict(LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                          LEAN_EXEC_FORCE_BACKENDS="native")
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90, **cap_ambigu)
        assert rc.returncode == le.EXIT_REFUSED, (
            rc.returncode, rc.stdout, rc.stderr)
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        reason = out["reason"] or ""
        assert "sans epingle connue" in reason, reason
        assert "--backend" in reason, reason
        # Fail-closed : aucune epingle posee par-dessus le cache orphelin.
        assert _registry(state) == {}
        # Purge = la porte : l'auto-epinglage redevient legal (l'enfant
        # PY Windows exige le backend natif ici).
        shutil.rmtree(proj / ".lake")
        rc2 = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                   cwd=proj, timeout=90, **cap_native)
        assert rc2.returncode == 0, rc2.stderr
        out2 = json.loads(rc2.stdout[rc2.stdout.index("{"):])
        assert out2["lean_backend"] == "native", out2
        assert _registry(state)[le._lake_key(proj)]["origin"] == \
            "default-policy"


def test_unreadable_registry_fail_closed_not_overwritten():
    """Defaut 4 : registre PRESENT mais illisible (JSON corrompu) != registre
    vide. Le run doit refuser en nommant le registre, et le fichier doit
    rester BYTE-IDENTIQUE (l'ancien comportement {} laissait save_backends
    re-ecrire par-dessus un registre non lu -- patron #16281)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "t3lake")
        state.mkdir(parents=True)
        corrupt = '{"backend": "wsl", "pinned_at": '  # JSON tronque
        (state / "backends.json").write_text(corrupt, encoding="utf-8")
        # Unite : load_backends leve, absent rend {}.
        with _state_env(state):
            with pytest.raises(ValueError):
                le.load_backends()
        rc = _run(state, ["run", "--json", "--", PY, "-c", "print('ok')"],
                  cwd=proj, timeout=90,
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=1,
                  LEAN_EXEC_FORCE_BACKENDS="native")
        assert rc.returncode == le.EXIT_REFUSED, (
            rc.returncode, rc.stdout, rc.stderr)
        out = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert "registre backends illisible" in (out["reason"] or ""), \
            out["reason"]
        # Le registre corrompu n'a pas ete ecrase.
        assert (state / "backends.json").read_text(
            encoding="utf-8") == corrupt
        # Diagnostic : backends report nomme l'erreur au lieu de compter 0.
        rep = _run(state, ["backends", "--json"], timeout=60,
                   LEAN_EXEC_FORCE_BACKENDS="native")
        payload = json.loads(rep.stdout[rep.stdout.index("{"):])
        assert payload["registry_error"] is not None, payload
        assert payload["pinned_lakes"] == 0, payload


# ---------------------------------------------------------------------------
# Runner direct (convention des tests scripts/lean)
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Interface operateur (case 8 de #15666) : `dry-run` et `doctor`
#
# Les deux commandes se revendiquent LECTURE SEULE, et c'est ce que ces tests
# mesurent : l'invariant n'est pas « la sortie est jolie », c'est « rien n'a
# bouge sur le disque ». Un diagnostic qui ecrit n'est plus un diagnostic —
# il devient une decision dont on ne sait plus si elle a precede ou suivi la
# mesure. Chaque test ci-dessous compare donc l'etat du state dir AVANT/APRES.
# ---------------------------------------------------------------------------

DEAD_PID = 999999999


def test_resolve_backend_dry_decision_identical_without_writing():
    """Le mode dry rend la MEME decision que le mode reel sur un lake non
    epingle (default-policy) mais n'ecrit aucun epinglage.

    C'est la propriete qui autorise `dry-run` a previsualiser sans consommer
    la decision : l'epinglage premier-ecrivain est precisement ce que le run
    reel doit encore poser, donc une previsualisation qui l'ecrirait
    laisserait le run reel avec un choix qu'il n'a pas fait."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "drylake")
        with _state_env(state):
            os.environ["LEAN_EXEC_FORCE_BACKENDS"] = "native"
            try:
                dry_backend, dry_detail = le.resolve_backend(
                    proj.resolve(), "auto", dry=True)
                assert dry_backend == "native", (dry_backend, dry_detail)
                assert "dry-run" in dry_detail, dry_detail
                assert not le.backends_registry_path().exists(), (
                    "dry=True a ecrit le registre des epinglages")
                assert _registry(state) == {}, _registry(state)

                wet_backend, wet_detail = le.resolve_backend(
                    proj.resolve(), "auto")
                assert wet_backend == dry_backend, (dry_backend, wet_backend)
                assert "dry-run" not in wet_detail, wet_detail
                assert le._lake_key(proj.resolve()) in _registry(state), (
                    _registry(state))
            finally:
                os.environ.pop("LEAN_EXEC_FORCE_BACKENDS", None)


def test_resolve_backend_dry_repin_preserves_existing_pin():
    """`dry-run --repin` simule la bascule sans re-ecrire l'epinglage : le
    registre rendu apres l'appel est byte-identique a celui d'avant."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "drylake")
        key = le._lake_key(proj.resolve())
        with _state_env(state):
            le.save_backends({key: {
                "backend": "native", "pinned_at": "2026-09-14T00:00:00Z",
                "origin": "fixture",
            }})
            before = _registry(state)
            os.environ["LEAN_EXEC_FORCE_BACKENDS"] = "native,wsl"
            try:
                backend, detail = le.resolve_backend(
                    proj.resolve(), "wsl", repin=True, dry=True)
            finally:
                os.environ.pop("LEAN_EXEC_FORCE_BACKENDS", None)
            assert backend == "wsl", (backend, detail)
            assert "dry-run" in detail, detail
            assert _registry(state) == before, (
                "dry repin a reecrit le registre", _registry(state))


def test_dry_run_cli_reports_and_leaves_no_trace():
    """`dry-run` rend la decision complete (backend, ressources, budget,
    verdict) et ne laisse AUCUNE trace : ni epinglage, ni entree de file,
    ni lease d'arbre, ni run enregistre."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "drylake")
        rc = _run(state, ["dry-run", "--json", "--cwd", str(proj)],
                  timeout=90, LEAN_EXEC_FORCE_BACKENDS="native",
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=2)
        assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["backend"]["chosen"] == "native", payload["backend"]
        assert payload["backend"]["available"] == ["native"]
        assert payload["backend"]["would_write_pin"] is True, payload["backend"]
        assert payload["verdict"].startswith("ADMIS"), payload["verdict"]
        assert payload["refusal"] is None, payload["refusal"]
        assert payload["granted_jobs"] >= 1, payload["granted_jobs"]
        assert payload["telemetry_ok"] is True
        assert payload["resources"]["cpu"]["ok"] is True

        assert _registry(state) == {}, "dry-run a epingle un backend"
        for sub in ("queue", "trees", "runs"):
            d = state / sub
            lingering = list(d.glob("*.json")) if d.exists() else []
            assert lingering == [], (sub, lingering)


def test_dry_run_cli_refuses_orphan_cache_without_pinning():
    """Cache `.lake/build` present sans epingle connue : la politique
    premier-ecrivain ne tranche PAS (bascule = 1-2 h de Mathlib) — sous
    ambiguite REELLE (deux backends declarables ; a backend unique le
    verdict auto-epingle, cf test_lean_exec_stdin.py). `dry-run` doit
    DIRE le refus — et surtout ne pas epingler pour « debloquer » :
    ce serait prendre la decision qu'il previsualise."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "drylake")
        (proj / ".lake" / "build").mkdir(parents=True, exist_ok=True)
        rc = _run(state, ["dry-run", "--json", "--cwd", str(proj)],
                  timeout=90, LEAN_EXEC_FORCE_BACKENDS="wsl,native")
        assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["backend"]["chosen"] is None, payload["backend"]
        assert payload["backend"]["would_write_pin"] is False
        assert payload["verdict"].startswith("REFUS"), payload["verdict"]
        assert "cache" in payload["backend"]["detail"], payload["backend"]
        assert _registry(state) == {}, "dry-run a epingle malgre le refus"


def test_dry_run_budget_agrees_with_status_admission():
    """Le budget predit par `dry-run` doit etre CELUI que `status` mesure sur
    la meme machine au meme moment : deux commandes de diagnostic qui
    divergent enverraient l'operateur arbitrer entre deux chiffres, ce qui
    est exactement ce qu'un organe existe pour eviter."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        proj = _lake_fixture(Path(td), "drylake")
        caps = dict(LEAN_EXEC_FORCE_BACKENDS="native",
                    LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=2)
        dry = _run(state, ["dry-run", "--json", "--cwd", str(proj)],
                   timeout=90, **caps)
        st = _run(state, ["status", "--json"], timeout=90, **caps)
        assert dry.returncode == 0, dry.stderr
        assert st.returncode == 0, st.stderr
        dp = json.loads(dry.stdout[dry.stdout.index("{"):])
        sp = json.loads(st.stdout[st.stdout.index("{"):])
        if dp["population"]["native"] != sp["population"]["native"]:
            pytest.skip(
                "population native a bouge entre les deux mesures "
                f"({dp['population']['native']} -> "
                f"{sp['population']['native']}) : runner actif, "
                "comparaison non concluante ici")
        assert dp["granted_jobs"] == sp["granted_now"]["jobs"], (
            dp["granted_jobs"], sp["granted_now"])
        assert dp["population"]["native"] == sp["population"]["native"]
        assert dp["headroom"] == sp["headroom"]


def test_doctor_cli_reports_ok_with_named_verdict():
    """`doctor` rend un verdict NOMME, problemes vides sur une installation
    saine. L'absence d'epingle est une NOTE, pas une degradation : un
    diagnostic qui crie au loup sur un state dir neuf ne sert a rien."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        rc = _run(state, ["doctor", "--json"], timeout=90,
                  LEAN_EXEC_FORCE_BACKENDS="native",
                  LEAN_EXEC_CAP=8, LEAN_EXEC_BUDGET=2)
        assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["verdict"] == "OK", payload["problems"]
        assert payload["problems"] == [], payload["problems"]
        assert payload["state_writable"] is True
        assert payload["probes"]["native"]["available"] is True
        assert payload["probes"]["wsl"]["available"] is False
        assert any("aucun lake epingle" in n for n in payload["notes"]), \
            payload["notes"]
        assert payload["granted_now"]["jobs"] >= 1, payload["granted_now"]
        assert payload["granted_now"]["telemetry_ok"] is True


def test_doctor_cli_degrades_when_no_backend_available():
    """Aucun backend disponible : `doctor` le NOMME en probleme et passe
    DEGRADE, tout en rendant 0. Le code de retour ne doit pas se confondre
    avec le verdict — un diagnostic qui sort en erreur quand il constate une
    panne est inutilisable dans un script."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        rc = _run(state, ["doctor", "--json"], timeout=90,
                  LEAN_EXEC_FORCE_BACKENDS="")
        assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["verdict"] == "DEGRADE", payload
        assert any("aucun backend" in p for p in payload["problems"]), \
            payload["problems"]
        assert payload["probes"]["native"]["available"] is False
        assert payload["probes"]["wsl"]["available"] is False


def test_doctor_does_not_sweep_where_status_does():
    """Differentiel `doctor` / `status` sur le meme state dir : un run
    perime SURVIT a `doctor` et DISPARAIT sous `status`.

    C'est l'invariant qui separe un diagnostic d'une reparation. Le volet
    « status » du controle est indispensable : sans lui, le test passerait
    aussi si le balayage etait casse des deux cotes, et ne discriminerait
    rien."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        runs = state / "runs"
        runs.mkdir(parents=True)
        (runs / "stale.json").write_text(json.dumps({
            "pid": DEAD_PID, "host": le.host_id(), "budget": 2,
            "cmd": ["lake", "build"], "caller": "c8-stale-probe",
        }), encoding="utf-8")

        doc = _run(state, ["doctor", "--json"], timeout=90,
                   LEAN_EXEC_FORCE_BACKENDS="native")
        assert doc.returncode == 0, (doc.returncode, doc.stdout, doc.stderr)
        assert (runs / "stale.json").exists(), (
            "doctor a balaye un run perime — il ne doit rien supprimer")

        st = _run(state, ["status", "--json"], timeout=90,
                  LEAN_EXEC_FORCE_BACKENDS="native")
        assert st.returncode == 0, (st.returncode, st.stdout, st.stderr)
        assert not (runs / "stale.json").exists(), (
            "status n'a pas balaye le run perime : le differentiel ne "
            "discrimine plus rien, le controle est vacant")


# ---------------------------------------------------------------------------
# stop — arret d'urgence des runs possedes (case 8 volet 2a)
# ---------------------------------------------------------------------------

def _stop_records(runs: Path) -> None:
    """Quatre records types : vivant (notre host), mort (notre host),
    etranger (autre namespace de pids), illisible."""
    runs.mkdir(parents=True, exist_ok=True)
    (runs / "live.json").write_text(json.dumps({
        "pid": 111, "host": le.host_id(), "cmd": ["lake", "build"],
        "caller": "probe-stop", "started_utc": "2026-10-09T00:00:00Z",
    }), encoding="utf-8")
    (runs / "dead.json").write_text(json.dumps(
        {"pid": DEAD_PID, "host": le.host_id()}), encoding="utf-8")
    (runs / "foreign.json").write_text(json.dumps(
        {"pid": 1, "host": "autre-machine/nt"}), encoding="utf-8")
    (runs / "corrupt.json").write_text("{illisible", encoding="utf-8")


def test_stop_inspect_classifies_and_touches_nothing(capsys):
    """Sans --yes, stop est un diagnostic : il classe (vivant / mort /
    etranger / illisible) et ne retire AUCUN record — sinon l'operateur
    n'inspecte pas, il arrete deja."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        runs = state / "runs"
        _stop_records(runs)
        saved_env = os.environ.get("LEAN_EXEC_STATE_DIR")
        saved_alive = le.pid_alive
        le.pid_alive = lambda pid: pid == 111
        os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
        try:
            rc = le.emergency_stop(run_ids=[], confirm=False, as_json=True)
        finally:
            le.pid_alive = saved_alive
            if saved_env is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_env
        assert rc == le.EXIT_OK
        payload = json.loads(capsys.readouterr().out)
        assert payload["mode"] == "inspect"
        assert payload["would_stop"] == ["live"], payload
        assert payload["stopped"] == []
        assert {e["run"] for e in payload["already_dead"]} == {
            "dead", "corrupt"}, payload["already_dead"]
        assert any("illisible" in e.get("note", "")
                   for e in payload["already_dead"])
        assert [e["run"] for e in payload["skipped_foreign_host"]] == [
            "foreign"], payload["skipped_foreign_host"]
        for name in ("live", "dead", "foreign", "corrupt"):
            assert (runs / f"{name}.json").exists(), (
                f"inspect a retire {name}.json — il ne doit rien toucher")


def test_stop_yes_kills_only_our_live_runs():
    """Avec --yes : seuls les runs vivants de NOTRE host sont tues, les
    records morts suivent, l'etranger et l'illisible survivent (pids non
    comparables / rien d'attribuable)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        runs = state / "runs"
        _stop_records(runs)
        killed = []
        saved_env = os.environ.get("LEAN_EXEC_STATE_DIR")
        saved_alive, saved_kill = le.pid_alive, le._kill_run_tree
        le.pid_alive = lambda pid: pid == 111
        le._kill_run_tree = lambda pid: (killed.append(pid), "killed")[1]
        os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
        try:
            rc = le.emergency_stop(run_ids=[], confirm=True, as_json=False)
        finally:
            le.pid_alive = saved_alive
            le._kill_run_tree = saved_kill
            if saved_env is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_env
        assert rc == le.EXIT_OK
        assert killed == [111], killed
        assert not (runs / "live.json").exists()
        assert not (runs / "dead.json").exists()
        assert (runs / "foreign.json").exists(), (
            "un run d'un autre namespace de pids ne doit jamais etre retire "
            "par stop (meme regle que sweep_stale_runs, tree_lock.py:138)")
        assert (runs / "corrupt.json").exists(), (
            "un record illisible ne peut etre attribue a aucun host : le "
            "retirer a l'aveugle est exactement le geste interdit")


def test_stop_yes_reports_failures_and_unknown_runs():
    """Un kill qui echoue laisse le record en place et rend 1 (echec d'arret,
    distinct du code enfant) ; un run record inconnu rend 125 (demande
    refusee). Un pid mort entre la classification et le kill (already_dead)
    fait retirer son record sans compter comme echec."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        runs = state / "runs"
        runs.mkdir(parents=True)
        (runs / "revive.json").write_text(json.dumps(
            {"pid": 222, "host": le.host_id()}), encoding="utf-8")
        (runs / "vanish.json").write_text(json.dumps(
            {"pid": 333, "host": le.host_id()}), encoding="utf-8")

        def fake_kill(pid: int) -> str:
            return "failed: taskkill rc=1" if pid == 222 else "already_dead"

        saved_env = os.environ.get("LEAN_EXEC_STATE_DIR")
        saved_alive, saved_kill = le.pid_alive, le._kill_run_tree
        le.pid_alive = lambda pid: pid in (222, 333)
        le._kill_run_tree = fake_kill
        os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
        try:
            rc = le.emergency_stop(run_ids=[], confirm=True, as_json=False)
        finally:
            le.pid_alive = saved_alive
            le._kill_run_tree = saved_kill
            if saved_env is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_env
        assert rc == le.EXIT_CHILD, "un kill echoue doit rendre 1"
        assert (runs / "revive.json").exists(), (
            "le record d'un run qu'on n'a pas PU tuer doit rester : "
            "l'operateur doit pouvoir reessayer")
        assert not (runs / "vanish.json").exists(), (
            "un pid mort entre classification et kill est un nettoyage, "
            "pas un echec")

        os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
        try:
            rc_unknown = le.main(["stop", "--run", "ghost", "--json"])
        finally:
            if saved_env is None:
                os.environ.pop("LEAN_EXEC_STATE_DIR", None)
            else:
                os.environ["LEAN_EXEC_STATE_DIR"] = saved_env
        assert rc_unknown == le.EXIT_REFUSED, (
            "un run record inconnu est une demande refusee (125), pas un "
            "echec d'arret (1)")


@pytest.mark.skipif(
    os.name != "posix", reason="le zombie est une notion POSIX")
def test_pid_alive_rejects_reaped_pending_zombie():
    """Controle par faux POSITIF de ``pid_alive`` : un enfant tue mais PAS
    encore reap par son parent est un zombie — il n'execute plus rien, ne
    tient ni budget ni lease. L'ancien instrument (``os.kill(pid, 0)`` seul)
    le declarait vivant pendant tout le poll de ``stop``, qui rendait alors
    ``failed: pid survit au kill`` sur un kill REUSSI (#20016, state=Z
    mesure sur toute la fenetre). Le parent ne reap pas ici, exactement
    comme ``stop``, qui n'est jamais le parent du run arrete."""
    proc = subprocess.Popen(
        [PY, "-c", "import time; time.sleep(120)"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        start_new_session=True)
    try:
        assert le.pid_alive(proc.pid), "le sleeper doit vivre au depart"
        os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        for _ in range(30):  # <=3 s
            if not le.pid_alive(proc.pid):
                break
            time.sleep(0.1)
        assert not le.pid_alive(proc.pid), (
            "un zombie (tue, non reap) n'est pas un processus vivant : "
            "sinon stop --yes rend un echec sur un kill reussi")
    finally:
        proc.wait(timeout=10)


def test_stop_cli_inspect_then_yes_kills_real_process():
    """Controle positif de bout en bout : un VRAI processus vivant, un run
    record honnete pointant dessus, inspect qui ne touche rien, --yes qui
    tue reellement et retire le record. Le kill n'est pas simule : c'est
    taskkill (Windows) / killpg (POSIX) qui travaille."""
    proc = subprocess.Popen(
        [PY, "-c", "import time; time.sleep(120)"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        # #20016/Hermes : sans session propre, le sleeper herite du pgid de
        # pytest et le killpg de `stop --yes` tue la session de test
        # elle-meme sous POSIX (reproduit : SIGKILL -9, deux fois). Miroir
        # de la production, qui spawne toujours en session propre.
        # Le parent ne reap pas de la duree du test (comme `stop`, qui n'est
        # pas le parent) : ce controle exerce donc AUSSI la branche zombie de
        # `pid_alive` — c'est ce qui rendait la jambe POSIX rouge.
        start_new_session=True)
    if os.name == "posix":
        # Precondition du controle positif : si ceci tombe, le test
        # redevient suicidaire sous POSIX (le killpg emporte pytest).
        assert os.getpgid(proc.pid) != os.getpgid(0), (
            "le sleeper doit vivre dans sa propre session, sinon le killpg "
            "de stop --yes tue pytest (#20016)")
    try:
        with tempfile.TemporaryDirectory() as td:
            state = Path(td) / "state"
            runs = state / "runs"
            runs.mkdir(parents=True)
            (runs / "reel.json").write_text(json.dumps({
                "pid": proc.pid, "host": le.host_id(),
                "cmd": [PY, "-c", "import time; time.sleep(120)"],
                "caller": "probe-stop-reel",
            }), encoding="utf-8")

            rc = _run(state, ["stop", "--json"], timeout=90)
            assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
            payload = json.loads(rc.stdout[rc.stdout.index("{"):])
            assert payload["mode"] == "inspect"
            assert payload["would_stop"] == ["reel"], payload
            assert (runs / "reel.json").exists(), (
                "l'inspection CLI n'a pas le droit de retirer le record")

            act = _run(state, ["stop", "--yes", "--json"], timeout=90)
            assert act.returncode == 0, (act.returncode, act.stdout,
                                         act.stderr)
            payload2 = json.loads(act.stdout[act.stdout.index("{"):])
            assert payload2["stopped"] == ["reel"], payload2
            assert not (runs / "reel.json").exists()
            for _ in range(30):  # <=3 s : le kill /F est immediate
                if proc.poll() is not None:
                    break
                time.sleep(0.1)
            assert proc.poll() is not None, (
                "le processus reel doit etre mort apres stop --yes")
    finally:
        if proc.poll() is None:
            proc.kill()


# ---------------------------------------------------------------------------
# recover — recuperation apres crash (case 8 volet 2b)
# ---------------------------------------------------------------------------

# Pid fictif des entrees "-live" : vivant pour les tests in-process
# (monkeypatch ci-dessous), mort pour le sous-processus CLI (pas de
# monkeypatch la). Un pid plausible fixe (ex. 111) est une loterie sur
# la table de processus du runner : flaky mesure run 39124191907 ou
# pid 111 vivant dans le conteneur -> 1 stale/famille au lieu de 2
# (#21301). DEAD_PID - 1 : inexistant par construction, le meme pari
# que DEAD_PID, que ce run demontre mort en CI (runs-dead stale).
FICTIVE_LIVE_PID = DEAD_PID - 1


def _recover_state(state: Path) -> None:
    """Etat residuel post-crash sur les TROIS familles : pour chacune, un
    item mort de notre host (recuperable), un vivant (travail actif), un
    etranger (jamais touche), un illisible (conserve)."""
    for name, directory in (("runs", state / "runs"),
                            ("trees", state / "trees"),
                            ("queue", state / "queue")):
        directory.mkdir(parents=True, exist_ok=True)
        (directory / f"{name}-dead.json").write_text(json.dumps(
            {"pid": DEAD_PID, "host": le.host_id()}), encoding="utf-8")
        (directory / f"{name}-live.json").write_text(json.dumps(
            {"pid": FICTIVE_LIVE_PID, "host": le.host_id()}), encoding="utf-8")
        (directory / f"{name}-foreign.json").write_text(json.dumps(
            {"pid": 1, "host": "autre-machine/nt"}), encoding="utf-8")
        (directory / f"{name}-corrupt.json").write_text("{illisible",
                                                        encoding="utf-8")


def _with_recover_env(state: Path, fn):
    saved_env = os.environ.get("LEAN_EXEC_STATE_DIR")
    saved_alive = le.pid_alive
    le.pid_alive = lambda pid: pid == FICTIVE_LIVE_PID
    os.environ["LEAN_EXEC_STATE_DIR"] = str(state)
    try:
        return fn()
    finally:
        le.pid_alive = saved_alive
        if saved_env is None:
            os.environ.pop("LEAN_EXEC_STATE_DIR", None)
        else:
            os.environ["LEAN_EXEC_STATE_DIR"] = saved_env


def test_recover_inspect_reports_without_sweeping(capsys):
    """Sans --yes, recover est un diagnostic de l'etat residuel : les
    trois familles sont partitionnees (mort/vivant/etranger/illisible) et
    AUCUN fichier ne bouge."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        _recover_state(state)
        rc = _with_recover_env(
            state, lambda: le.recover(confirm=False, as_json=True))
        assert rc == le.EXIT_OK
        payload = json.loads(capsys.readouterr().out)
        assert payload["mode"] == "inspect"
        for fam in ("runs", "tree_leases", "queue"):
            stale = payload["stale"][fam]
            assert len(stale) == 1 and "dead" in stale[0], (fam, stale)
            assert len(payload["live"][fam]) == 1, fam
            assert len(payload["skipped_foreign_host"][fam]) == 1, fam
            assert len(payload["unreadable"][fam]) == 1, fam
        for name in ("runs", "trees", "queue"):
            directory = state / name
            assert len(list(directory.glob("*.json"))) == 4, (
                f"inspect a vide {directory}")


def test_recover_yes_sweeps_all_three_families():
    """Avec --yes : les items morts de notre host partent dans les TROIS
    familles ; vivants, etrangers et illisibles survivent partout."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        _recover_state(state)

        def act():
            return le.recover(confirm=True, as_json=False)

        rc = _with_recover_env(state, act)
        assert rc == le.EXIT_OK
        for name in ("runs", "trees", "queue"):
            directory = state / name
            remaining = {p.stem for p in directory.glob("*.json")}
            assert remaining == {
                f"{name}-live", f"{name}-foreign",
                f"{name}-corrupt"}, (name, remaining)


def test_recover_cli_inspect_then_yes():
    """Controle CLI : inspect rend 0 sans rien toucher, --yes balaye et
    rend 0. Le rc ne porte pas le verdict (meme contrat que doctor)."""
    with tempfile.TemporaryDirectory() as td:
        state = Path(td) / "state"
        _recover_state(state)
        rc = _run(state, ["recover", "--json"], timeout=90)
        assert rc.returncode == 0, (rc.returncode, rc.stdout, rc.stderr)
        payload = json.loads(rc.stdout[rc.stdout.index("{"):])
        assert payload["mode"] == "inspect"
        # Vue du sous-processus : les DEUX pids de notre host (dead + live
        # fictif) sont morts -> 2 stale par famille, 1 etranger, 1 illisible.
        assert all(len(v) == 2 for v in payload["stale"].values()), payload

        # Les pids fictifs ne sont pas vivants pour le sous-processus CLI
        # (pas de monkeypatch la) : -dead ET -live sont balayes, mais le
        # balayage ne touche QUE notre host — les etrangers survivent.
        act = _run(state, ["recover", "--yes", "--json"], timeout=90)
        assert act.returncode == 0, (act.returncode, act.stdout, act.stderr)
        payload2 = json.loads(act.stdout[act.stdout.index("{"):])
        assert payload2["mode"] == "act"
        for fam in ("runs", "tree_leases", "queue"):
            assert len(payload2["swept"][fam]) == 2, (fam, payload2["swept"])
            assert len(payload2["skipped_foreign_host"][fam]) == 1, fam
        for name in ("runs", "trees", "queue"):
            directory = state / name
            remaining = {p.stem for p in directory.glob("*.json")}
            assert remaining == {
                f"{name}-foreign", f"{name}-corrupt"}, (name, remaining)


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    failed = 0
    for fn in tests:
        started = time.time()
        try:
            fn()
            print(f"PASS {fn.__name__} ({time.time() - started:.1f}s)")
        except Exception as exc:  # noqa: BLE001
            failed += 1
            print(f"FAIL {fn.__name__}: {type(exc).__name__}: {exc}")
    print(f"\n{len(tests) - failed}/{len(tests)} tests passes")
    sys.exit(1 if failed else 0)


def test_posix_population_excludes_only_zombies(monkeypatch):
    """Les états vivants comptent, même arrêtés ; seuls les zombies sont exclus."""
    lines = ["R+ lean", "S lake", "T lean", "D lake", "Z lean", "Z+ lake", "S python"]
    assert le._count_live_posix_lines(lines) == 4
    for invalid in (["lean"], [], ["Zombie lean"], ["Z? lean"], ["S lean", "Z? lake"]):
        with pytest.raises(ValueError):
            le._count_live_posix_lines(invalid)
    monkeypatch.setattr(le.os, "name", "posix")
    monkeypatch.setattr(le.subprocess, "run", lambda *a, **k: subprocess.CompletedProcess(a[0], 1, "", "ps failed"))
    assert le.scan_native_population()[0] == -1


@pytest.mark.skipif(sys.platform != "linux", reason="états de processus Linux")
def test_posix_population_real_live_and_zombie(tmp_path):
    """Un vrai processus vivant compte et un enfant zombie ne compte pas."""
    binary = tmp_path / "lean"
    shutil.copy2(shutil.which("sleep"), binary)
    live = subprocess.Popen([str(binary), "15"])
    dead = subprocess.Popen([str(binary), "0"])
    try:
        deadline = time.monotonic() + 5
        while True:
            p = subprocess.run(["ps", "-o", "stat=,comm=", "-p", f"{live.pid},{dead.pid}"],
                               capture_output=True, text=True, check=True,
                               encoding="utf-8", errors="replace")
            rows = p.stdout.splitlines()
            if len(rows) == 2 and any(row.strip().startswith("Z") for row in rows):
                break
            if time.monotonic() >= deadline:
                pytest.fail(f"zombie non observé : {rows}")
            time.sleep(0.02)
        assert le._count_live_posix_lines(rows) == 1
        assert le._count_live_posix_lines([r for r in rows if r.strip().startswith("Z")]) == 0
    finally:
        live.terminate()
        live.wait(timeout=5)
        dead.wait(timeout=5)


# ---------------------------------------------------------------------------
# L'horloge de la mesure : une duree ne vient jamais de l'horloge murale
# (#31379)
# ---------------------------------------------------------------------------

#: L'enfant dort 3 s : il survit au premier tour de supervision (2 s), donc
#: le controle de timeout est exerce au moins une fois.
SLEEP3_CMD = [PY, "-c", "import time; time.sleep(3)"]


class _TempsFaux:
    """Proxy du module `time` : seule l'horloge murale est simulee.

    Le module `time` reste intact pour le reste du processus : seule la vue
    que l'organe consulte est remplacee, et c'est elle qu'il utilise pour
    dater comme pour mesurer.
    """

    def __init__(self, horloge_murale):
        self._horloge_murale = horloge_murale

    def time(self) -> float:
        return self._horloge_murale()

    def __getattr__(self, nom):
        return getattr(time, nom)


class _HorlogeMurale:
    """Horloge murale injectee : sa valeur change apres la premiere lecture.

    C'est ce que fait une horloge NTP qui recule, ou une VM hebergee dont
    l'horloge bondit apres une reprise (#31379).
    """

    def __init__(self, premiere: float, suivantes: float):
        self.premiere = premiere
        self.suivantes = suivantes
        self.appels = 0

    def __call__(self) -> float:
        self.appels += 1
        return self.premiere if self.appels == 1 else self.suivantes


def test_la_duree_ne_devient_jamais_negative_quand_l_horloge_recule(
        monkeypatch, neutralized_native_pop, tmp_path):
    """L'horloge murale recule de 0,2 s pendant le run : la duree reste
    positive et vaut le temps reellement ecoule (#31379).

    L'organe mesure a l'horloge monotone ; l'horloge murale ne date plus que
    le run. Avant la correction, la duree rendue valait -0,2 s (mesure du
    run 48205963183, job 147969813394) et la jambe `Scripts Tests (CPU) (1)`
    rougissait sur le temoin de contrat.
    """
    horloge = _HorlogeMurale(premiere=1_000_000.0, suivantes=999_999.8)
    monkeypatch.setattr(le, "time", _TempsFaux(horloge))
    state = tmp_path / "state"
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    monkeypatch.setenv("LEAN_EXEC_WSL", "off")
    for cle, valeur in NEUTRAL_RESOURCE_GATE.items():
        monkeypatch.setenv(cle, valeur)
    rc = le.run_command(SLEEP3_CMD, timeout_s=30, as_json=True)
    res = json.loads((state / "last_run.json").read_text("utf-8"))
    assert rc == le.EXIT_OK, res
    assert res["status"] == "ok", res
    assert res["duration_s"] >= 1.0, (
        f"duree rendue {res['duration_s']} : l'horloge murale a recule et "
        "n'a pas le droit entrer dans la mesure")


def test_un_bond_de_l_horloge_n_expire_pas_un_run_sain(
        monkeypatch, neutralized_native_pop, tmp_path):
    """L'horloge murale bondit d'une heure : le timeout ne se déclenche pas.

    Le controle de timeout partage la meme horloge que la duree : avant la
    correction, un saut en avant de l'horloge expirait un run parfaitement
    sain, et un saut en arriere le laissait depasser son budget.
    """
    horloge = _HorlogeMurale(premiere=1_000_000.0, suivantes=1_003_600.0)
    monkeypatch.setattr(le, "time", _TempsFaux(horloge))
    state = tmp_path / "state"
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    monkeypatch.setenv("LEAN_EXEC_WSL", "off")
    for cle, valeur in NEUTRAL_RESOURCE_GATE.items():
        monkeypatch.setenv(cle, valeur)
    rc = le.run_command(SLEEP3_CMD, timeout_s=10, as_json=True)
    res = json.loads((state / "last_run.json").read_text("utf-8"))
    assert rc == le.EXIT_OK, (
        f"le run a expire alors que le timeout est de 10 s : {res}")
    assert res["status"] == "ok", res
    assert res["duration_s"] >= 1.0, res["duration_s"]


@pytest.mark.skipif(
    os.name == "nt",
    reason="le chemin du depot est forme Windows : le test bash "
           "s'exerce sous POSIX (temoin mesure en WSL)")
def test_le_helper_nomme_la_racine_du_depot_et_pas_un_joker(tmp_path):
    """#35443 -- la declaration nomme la RACINE du depot, jamais un joker.

    Temoin : un depot factice (un `.git` vide) sous un repertoire de
    travail. La declaration doit pointer CE repertoire ; hors de tout
    depot, elle ne doit rien declarer du tout.
    """
    helper = Path(le.__file__).resolve().parent / "git_safe_directory.sh"
    assert helper.is_file(), str(helper)
    bash = shutil.which("bash")
    if not bash:
        pytest.skip("bash absent de l'image")
    projet = tmp_path / "projet"
    (projet / ".git").mkdir(parents=True)
    hors = tmp_path / "hors_depot"
    hors.mkdir()

    def _declarations(repertoire):
        script = (
            f'. "{helper}"\n'
            f'coursia_git_safe_directory "{repertoire}"\n'
            'echo "$GIT_CONFIG_COUNT|$GIT_CONFIG_KEY_0|$GIT_CONFIG_VALUE_0"\n'
        )
        out = subprocess.run([bash, "-c", script], capture_output=True,
                             text=True, encoding="utf-8", errors="replace",
                             timeout=60)
        assert out.returncode == 0, out.stderr
        return out.stdout.strip()

    assert _declarations(projet) == f"1|safe.directory|{projet}"
    # Hors de tout depot : aucune declaration (pas de joker non plus).
    assert _declarations(hors) == "||"


# ---------------------------------------------------------------------------
# #31773, point 3 -- motif sur stderr, outil mort vs refus, pid attribues
# ---------------------------------------------------------------------------

def _env_organe(monkeypatch, state: Path) -> None:
    """Le meme environnement qu'un run de test : etat isole, WSL coupe,
    portes ressources neutralisees."""
    monkeypatch.setenv("LEAN_EXEC_STATE_DIR", str(state))
    monkeypatch.setenv("LEAN_EXEC_WSL", "off")
    for cle, valeur in NEUTRAL_RESOURCE_GATE.items():
        monkeypatch.setenv(cle, valeur)


def _sleeper_isole(cmd: list[str] | None = None) -> subprocess.Popen:
    """Un sleeper dans son PROPRE groupe de processus.

    Le nettoyage POSIX tue le groupe (`killpg`) : un enfant partageant le
    groupe du test emporterait le test avec lui.
    """
    if os.name == "nt":
        return subprocess.Popen(
            cmd or SLEEP_CMD, creationflags=subprocess.CREATE_NEW_PROCESS_GROUP)
    return subprocess.Popen(cmd or SLEEP_CMD, start_new_session=True)


def test_le_motif_reste_sur_stderr_en_mode_json(
        monkeypatch, neutralized_native_pop, tmp_path, capfd):
    """En mode `--json`, stdout porte le JSON et stderr porte le MOTIF.

    Avant la correction, un run interrompu par une erreur en mode `--json`
    ne laissait AUCUNE trace de la raison sur stderr : l'appelant qui
    parseait stdout voyait un statut, jamais le motif (#31773, point 3).
    """
    state = tmp_path / "state"
    _env_organe(monkeypatch, state)
    rc = le.run_command([PY, "-c", "raise SystemExit(3)"], timeout_s=60,
                        as_json=True)
    capture = capfd.readouterr()
    payload = json.loads(capture.out)  # stdout reste du JSON pur
    assert rc == le.EXIT_CHILD, payload
    assert payload["status"] == "child_failed", payload
    assert "[lean_exec]" in capture.err, (
        f"aucun motif sur stderr en mode --json : {capture.err!r}")
    assert "child_exit_code" in capture.err, capture.err


def test_un_outil_absent_est_un_outil_mort_pas_un_refus(
        monkeypatch, neutralized_native_pop, tmp_path, capfd):
    """Le binaire qui n'existe pas n'est pas un REFUS de l'organe.

    Un refus se remedie en attendrant une place ; un outil mort se remedie
    en l'installant. Les deux doivent se distinguer, sur le statut ET sur
    le code de sortie (#31773, point 3).
    """
    state = tmp_path / "state"
    _env_organe(monkeypatch, state)
    rc = le.run_command(["lean_exec-outil-absent-xyz"], timeout_s=60,
                        as_json=True)
    capture = capfd.readouterr()
    payload = json.loads(capture.out)
    assert payload["status"] == "dead_tool", payload
    assert payload["exit_code"] == le.EXIT_DEAD_TOOL, payload
    assert "lean_exec-outil-absent-xyz" in payload["reason"], payload
    assert rc == le.EXIT_DEAD_TOOL, rc
    assert "outil absent" in capture.err, capture.err


def test_un_refus_de_l_organe_reste_un_refus(
        monkeypatch, neutralized_native_pop, tmp_path, capfd):
    """Le refus de l'organe garde son statut et son code : la distinction
    avec l'outil mort ne doit pas avaler les refus."""
    state = tmp_path / "state"
    _env_organe(monkeypatch, state)
    rc = le.run_command(["lake", "build"], timeout_s=60, as_json=True,
                        cwd=str(tmp_path), guest_cwd="/tmp/invite")
    capture = capfd.readouterr()
    payload = json.loads(capture.out)
    assert payload["status"] == "refused", payload
    assert payload["exit_code"] == le.EXIT_REFUSED, payload
    assert rc == le.EXIT_REFUSED, rc
    assert "[lean_exec]" in capture.err, capture.err


def test_le_nettoyage_ne_tue_pas_un_pid_non_attribue(
        monkeypatch, neutralized_native_pop, tmp_path, capfd):
    """Un pid RECYCLE n'est pas tue par le nettoyage d'un run.

    Le record porte le pid d'un processus vivant -- mais ce pid n'est plus
    celui du run (le systeme l'a attribue a un autre processus depuis la
    mort du notre). La preuve d'appartenance est le couple (pid,
    naissance) : ici elle ne correspond pas, donc rien n'est tue.
    """
    state = tmp_path / "state"
    runs = state / "runs"
    runs.mkdir(parents=True)
    _env_organe(monkeypatch, state)
    proc = _sleeper_isole()
    try:
        record = {
            "pid": proc.pid,
            "pid_birth": (pids.birth(proc.pid) or 0.0) - 3600.0,
            "host": le.host_id(),
            "cmd": SLEEP_CMD,
            "caller": "test-recycle",
            "budget": 1,
        }
        (runs / "run-recycle.json").write_text(
            json.dumps(record), encoding="utf-8")
        le.emergency_stop(run_ids=["run-recycle"], confirm=True, as_json=True)
        payload = json.loads(capfd.readouterr().out)
        assert payload["failed"], payload
        assert "non attribue" in payload["failed"][0]["error"], payload
        assert not payload["stopped"], payload
        assert le.pid_alive(proc.pid), (
            "le processus etranger a ete tue : le nettoyage a suivi le pid "
            "au lieu de la preuve d'appartenance")
    finally:
        proc.kill()
        proc.wait(timeout=30)


def test_le_nettoyage_tue_le_pid_attribue(
        monkeypatch, neutralized_native_pop, tmp_path, capfd):
    """Le CONTROLE POSITIF du precedent : un record dont la naissance
    correspond tue bien son processus.

    Sans ce temoin, le refus precedent passerait aussi quand le nettoyage
    ne tue plus jamais rien.
    """
    state = tmp_path / "state"
    runs = state / "runs"
    runs.mkdir(parents=True)
    _env_organe(monkeypatch, state)
    proc = _sleeper_isole()
    try:
        record = {
            "pid": proc.pid,
            "pid_birth": pids.birth(proc.pid),
            "host": le.host_id(),
            "cmd": SLEEP_CMD,
            "caller": "test-attribue",
            "budget": 1,
        }
        (runs / "run-attribue.json").write_text(
            json.dumps(record), encoding="utf-8")
        le.emergency_stop(run_ids=["run-attribue"], confirm=True, as_json=True)
        payload = json.loads(capfd.readouterr().out)
        assert payload["stopped"] == ["run-attribue"], payload
        assert not payload["failed"], payload
        deadline = time.time() + 10
        while time.time() < deadline and le.pid_alive(proc.pid):
            time.sleep(0.2)
        assert not le.pid_alive(proc.pid), (
            "le processus attribue n'a pas ete tue : le nettoyage ne fait "
            "plus son travail")
    finally:
        proc.kill()
        proc.wait(timeout=30)


def test_find_orphans_ignore_une_racine_recyclee(tmp_path):
    """Les descendants d'une racine RECYCLEE ne sont pas attribues a ce run.

    La racine est la preuve : si elle n'est plus NOTRE processus, la chaine
    de descendants ne prouve plus rien, et le nettoyage ne touche a
    personne (#31773, point 3).
    """
    pidfile = tmp_path / "enfant.pid"
    commande = (
        "import subprocess,sys,time;"
        "p=subprocess.Popen([sys.executable,'-c',"
        "'import time;time.sleep(120)']);"
        f"open(r'{pidfile}','w').write(str(p.pid));"
        "time.sleep(120)"
    )
    parent = _sleeper_isole([PY, "-c", commande])
    try:
        # L'existence du fichier ne suffit pas : `open(..., 'w')` le cree
        # avant l'ecriture du pid, et `int('')` leve. Attendre un contenu
        # parsable (course observee en CI, shard 2 du run 53185897844).
        deadline = time.time() + 15
        enfant = None
        while time.time() < deadline and enfant is None:
            try:
                enfant = int(pidfile.read_text().strip())
            except (FileNotFoundError, ValueError):
                time.sleep(0.2)
        assert enfant is not None, "le parent n'a pas ecrit le pid de l'enfant"
        naissance = pids.birth(parent.pid)
        assert naissance is not None
        assert le.find_orphans(parent.pid, None, naissance), (
            "la racine vivante et son descendant doivent etre listes")
        assert le.find_orphans(parent.pid, None, naissance - 3600.0) == [], (
            "une racine recyclee ne doit attribuer aucun descendant")
    finally:
        try:
            enfant = int(pidfile.read_text().strip())
        except (FileNotFoundError, ValueError):
            enfant = None
        if enfant is not None:
            le.kill_pids([enfant])
        le.kill_pids([parent.pid])
        parent.wait(timeout=30)
