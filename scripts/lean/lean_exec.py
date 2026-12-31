"""Organe canonique d'execution Lean — T1-T3 : cap machine-wide, confinement
kill-tree, budget mesure, backend epingle par lake (See #15666).

Incident du 12 septembre 2026 : ~30 processus ``lean.exe`` a ~95 % CPU ont etouffe
une machine worker (DriveFS tombe, puis Claudish, puis reboot du cluster). Cause
structurelle : chaque appelant lance ``lake``/``lean`` comme il peut, le lease
``.prover.lock`` n'est que par-arbre, et aucun timeout parent ne garantit la mort
de la descendance.

T1 (cette tranche de l'EPIC #15666) ajoute UNIQUEMENT ce qui empeche la recidive :

1. **Cap strict machine-wide** de la population ``lean``/``lake`` admise. L'etat
   vit hors de tout worktree, dans ``%LOCALAPPDATA%\\CoursIA\\lean_exec\\`` sur
   Windows / ``$XDG_STATE_HOME/coursia/lean_exec/`` sinon — meme chaine de
   resolution que ``scripts/genai-stack/commands/gpu.py:438`` (LOCALAPPDATA puis
   XDG_STATE_HOME puis ``~/.local/state``). Le cap se compte par machine, pas par
   arbre : deux worktrees distincts ne peuvent pas depasser ensemble le plafond.
2. **Confinement de l'arbre de processus** : Job Object Windows avec
   ``kill-on-close``, plafonds memoire/CPU et priorite reduite. La fermeture du
   handle (timeout, interruption, fin du superviseur, crash du parent) tue TOUTE
   la descendance. Sous POSIX/WSL : scope systemd si disponible, sinon
   ``setsid`` + ``kill(-pgid)``.
3. **Postcondition « zero descendant orphelin »** verifiee apres chaque run et
   visible en echec (exit 126 + liste des survivants). Un cleanup non prouve
   est un cleanup absent.

Le lease par arbre ``agent_tests/prover/tree_lock.py`` RESTE (second etage sous
l'admission machine-wide, pour l'exclusivite d'un acteur prover par arbre) ; cet
organe reprend sa logique de detection de peremption (pid_alive + host) plutot
que de la doubler.

T2 (cette tranche) raffine l'admission :

1. **Lease par arbre, second etage** : tout run dont le cwd est dans un lake
   (walk-up ``lakefile.*``, reprise de tree_lock.py:77-85) prend un lease
   ``trees/<sha1>.json`` dans le state dir machine-wide — visible de tous les
   worktrees, contrairement a ``.prover.lock`` enterre dans l'arbre. Semantique
   reprise de tree_lock.py:97-161 : creation ``O_CREAT | O_EXCL`` atomique,
   peremption uniquement si holder du MEME host au pid mort, un holder d'un
   host etranger n'est JAMAIS auto-casse (pids non comparables entre
   namespaces, tree_lock.py:138), et la liberation ne retire le fichier QUE si
   le holder est nous (tree_lock.py:164-173).
2. **File bornee observable** : ``--wait S`` met le demandeur en file dans
   ``queue/`` (longueur plafonnee par ``LEAN_EXEC_QUEUE_MAX``, peremption des
   entrants morts) quand le refus est d'occupation (cap ou arbre) ; file
   pleine ou delai depasse = refus explicite, jamais de croissance
   silencieuse. ``status`` expose la file et les leases.
3. **Budget au minimum des budgets** : le parallelisme accorde est
   ``min(jobs_cpu, jobs_ram[, jobs_commit])`` ou ``jobs_cpu = coeurs logiques -
   coeurs reserves - population lean/lake active``, ``jobs_ram =
   MemAvailable // Mo par job``, ``jobs_commit = (CommitLimit - Committed_AS)
   // Mo de commit par job`` (Windows : ``GlobalMemoryStatusEx``), et une
   porte disque (espace libre minimal sur le cwd du run et le state dir).
   La source commit n'est **contraignante que sous overcommit strict**
   (Linux ``vm.overcommit_memory=2`` ou Windows) : en mode heuristique (0) ou
   always (1), ``Committed_AS`` depasse couramment ``CommitLimit`` sans que le
   noyau refuse la moindre allocation — la valeur y est informative mais ne
   vetoye pas l'admission ; **mode d'overcommit illisible = contraignant**
   (fail-closed, review #16098). Toute source de telemetrie manquante = refus
   fail-closed nommant la source (spec #15666 §2) — jamais de lancement
   optimiste.

T3 (cette tranche) epingle le backend d'execution par lake :

4. **Backend epingle par lake, premier-ecrivain proprietaire** : chaque racine
   de lake est liee a UN backend (``wsl`` ou ``native``), enregistre dans
   ``backends.json`` du state dir machine-wide des le premier run. Changer
   d'epinglage exige ``--repin`` ET un cache reellement purge
   (``.lake/build`` absent — l'organe ne purge JAMAIS lui-meme) : viser un
   cache WSL chaud avec ``lake.exe`` Windows ne rend pas un resultat different,
   il rend 1 a 2 heures de recompilation Mathlib (lean_server.py:86-89,
   arbitrage #15666 decision 2). Le defaut d'un lake sans epingle est MESURE
   et ecrit : ``DEFAULT_BACKEND_ORDER`` (WSL d'abord sur po-2026, froid
   8,4 s vs 36,9 s, chaud 0,52 s vs 1,11 s, toolchain 4.33.1 identique des
   deux cotes, caches historiques de la flotte construits sous WSL). Le sous-
   commandement ``backends`` expose le registre et les sondes.

Tout run passe par l'admission sous verrou machine-wide, impose un parallelisme
borne aux enfants (``LEAN_NUM_THREADS`` — le seul levier mesure qui borne la
concurrence reelle de Lake ; ``-Kjobs=N`` est **inerte**, cf.
``bound_command`` et #26480) et publie ses metriques en JSON.

Interface operateur (case 8 de #15666) — diagnostic, arret d'urgence et
recuperation :

5. **Trois commandes de diagnostic, lecture seule** : ``status`` rapporte la
   population, le cap, la file, les leases et l'admission courante ; ``doctor``
   en rend un verdict NOMME (``OK`` / ``DEGRADE``) accompagne de la liste des
   degradations reelles, et ne balaie RIEN — contrairement a ``status`` il ne
   supprime jamais un run ni un lease perime, parce qu'un diagnostic qui
   repare n'est pas un diagnostic (et que ses chiffres ne seraient plus ceux
   qu'il vient de lire) ; ``dry-run`` repond a « que ferait un run ? » —
   backend qui serait choisi, ressources mesurees, budget qui serait accorde,
   verdict d'admission — **sans rien ecrire** : ni epinglage de backend, ni
   lease d'arbre, ni entree de file, ni verrou d'admission. Seule exception
   commune aux deux dernieres : la creation idempotente du state dir, que la
   mesure disque exige pour lire l'espace libre.

6. **``stop`` — arret d'urgence des runs possedes par l'organe** : defaut =
   INSPECT (lister les runs vivants de CET host, leur pid, leur caller),
   ``--yes`` seul arrete. Le pid tue ne vient jamais d'un scan de table de
   processus mais exclusivement du run record — on n'arrete pas un travail
   non possede — et un run d'un host etranger est liste puis saute, jamais
   tue (pids non comparables entre namespaces). Les records de runs deja
   morts ne sont retires qu'en mode action : inspect reste lecture seule.

7. **``recover`` — recuperation apres crash du superviseur** : le
   confinement fait deja mourir l'arbre avec le superviseur ; ce qui survit
   a un crash, c'est l'ETAT (run records, leases d'arbre, entrees de file
   au pid mort). Defaut = inspect ; ``--yes`` balaye les TROIS familles en
   reutilisant les balayages existants (jamais une seconde semantique de
   peremption) — items d'un host etranger et records illisibles conserves.

Codes de sortie stables :
  0    succes (commande terminee, nettoyage prouve ; ``doctor`` et ``dry-run``
       rendent un diagnostic — leur verdict est dans la sortie, jamais dans le
       code de retour, y compris quand il predit un refus)
  1    echec de la commande enfant (code reel dans le JSON) ; ``stop`` :
       echec de l'arret d'un run vivant
  124  timeout (arbre tue, nettoyage prouve)
  125  admission refusee (cap atteint / environnement non mesurable /
       backend epingle en conflit avec la demande) ; ``stop`` : run record
       inconnu
  126  cleanup incomplet : orphelins detectes apres termination
  127  erreur interne a l'organe
  130  interruption (SIGINT) : arbre tue, nettoyage prouve

Env de configuration : ``LEAN_EXEC_STATE_DIR`` (isolation tests), ``LEAN_EXEC_CAP``,
``LEAN_EXEC_BUDGET``, ``LEAN_EXEC_JOBS``, ``LEAN_EXEC_MEM_FRAC``, ``LEAN_EXEC_CPU_PCT``,
``LEAN_EXEC_RESERVE_CORES``, ``LEAN_EXEC_MEM_PER_JOB_MB``, ``LEAN_EXEC_COMMIT_PER_JOB_MB``,
``LEAN_EXEC_MIN_FREE_GB``, ``LEAN_EXEC_QUEUE_MAX``, ``LEAN_EXEC_CALLER``,
``LEAN_EXEC_WSL`` (desactive les sondes WSL si off/0/no ; une epingle WSL
existante n'est pas re-sondee — chemin rapide — et garde son backend),
``LEAN_EXEC_FORCE_BACKENDS`` (surcharge les sondes, virgule-separe, tests).
"""

from __future__ import annotations

import argparse
import base64
import ctypes
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import time
import uuid
from dataclasses import dataclass
from pathlib import Path

# Les DECISIONS d'un run sortent dans deux modules purs :
# `lean_exec_command.py` (le choix du backend, la classe d'un refus
# d'admission, le budget de threads, la forme des messages de la file) et
# `lean_exec_terminaison.py` (quand et comment un run se termine, quel
# verdict il rend, la forme du message). L'organe garde ce qui parle au
# monde -- verrou, lease, registre, sondes, spawn, horloge, tuee -- et ces
# modules ne lisent aucun etat (cliquet `script_size_ceilings.d`). Le journal
# des runs (`lean_exec_journal.py`, ajout seul, #31773) ecrit hors de l'organe.
try:
    from lean_exec_command import (  # noqa: E402
        CLASSE_REJOUABLE,
        CLASSE_TERMINALE,
        attente_possible,
        classer_refus,
        decider_backend,
        message_attente_echouee,
        message_file_pleine,
        threads_effectifs,
    )
    import lean_exec_terminaison as term  # noqa: E402
    import lean_exec_journal as journal  # noqa: E402
    import lean_exec_pids as pids  # noqa: E402
    from guest_root import (  # noqa: E402
        GuestRoot,
        GuestRootError,
        guest_lake_key,
        normalize_guest_root,
    )
except ImportError:  # meme shim que nit_markers (tests hors scripts/lean/)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from lean_exec_command import (  # noqa: E402
        CLASSE_REJOUABLE,
        CLASSE_TERMINALE,
        attente_possible,
        classer_refus,
        decider_backend,
        message_attente_echouee,
        message_file_pleine,
        threads_effectifs,
    )
    import lean_exec_terminaison as term  # noqa: E402
    import lean_exec_journal as journal  # noqa: E402
    import lean_exec_pids as pids  # noqa: E402
    from guest_root import (  # noqa: E402
        GuestRoot,
        GuestRootError,
        guest_lake_key,
        normalize_guest_root,
    )

# Les codes de sortie d'un run ADMIS et termine sont decides par
# `lean_exec_terminaison` ; ceux d'un run qui n'a jamais demarre restent ici.
EXIT_OK = term.EXIT_OK
EXIT_CHILD = term.EXIT_CHILD
EXIT_TIMEOUT = term.EXIT_TIMEOUT
EXIT_REFUSED = 125
EXIT_ORPHANS = term.EXIT_ORPHANS
EXIT_INTERNAL = 127
EXIT_INTERRUPTED = term.EXIT_INTERRUPTED
#: Un OUTIL MORT (le binaire n'existe pas) n'est pas un REFUS de l'organe :
#: un refus se remedie en attendrant une place, un outil mort se remedie en
#: l'installant. Les deux doivent se distinguer (#31773). 122 est libre :
#: 125 est le refus, 126 les orphelins, 127 l'erreur interne.
EXIT_DEAD_TOOL = 122

# winbase.h:416 -- CREATE_SUSPENDED n'est exporte ni par subprocess ni par
# _winapi (mesure Hermes c.5649329240 sur Modules/_winapi.c v3.13.5 : les
# cinq constantes CREATE_* exportees ne l'incluent pas, et le cycle
# suspendu->assigne->repris n'est pas completable en Python pur via _winapi).
# Valeur ABI Win32 stable depuis Windows NT : le litteral est la forme
# robuste. JAMAIS de getattr(..., 0) sur ce drapeau -- une retombee silencieuse
# lance la racine courante et fabrique un run vert non confine (reserve 1 de
# l'arbitrage #15666, issuecomment-5649841267).
CREATE_SUSPENDED = 0x00000004

LEAN_PROC_NAMES = {"lean", "lean.exe", "lake", "lake.exe"}
# Les COMPILATIONS, seules, portent le budget : `lake` est le scheduler et
# ses aides, pas une compilation. Les compter decalait le seuil d'une unite
# et rendait le budget inapplicable (#26480, mesure du 14/11).
LEAN_WORKER_NAMES = {"lean", "lean.exe"}

_STATE_SUBDIR_WIN = ("CoursIA", "lean_exec")
_STATE_SUBDIR_POSIX = ("coursia", "lean_exec")


# ---------------------------------------------------------------------------
# Etat machine-wide — meme chaine de resolution que gpu.py:438
# ---------------------------------------------------------------------------

def machine_state_base() -> Path:
    """Base d'etat user-scope, hors repo. Chaine identique a gpu.py:438
    (LOCALAPPDATA puis XDG_STATE_HOME puis ~/.local/state) — les deux autres
    sites (`scripts/genai-stack/commands/gpu.py`, `scripts/ci/install_prune_task.py:37`)
    l'inlinent avec un sous-repertoire different ; leur consolidation sur ce
    helper est un suivi hors T1 (perimetre = scripts/lean/lean_exec.py)."""
    return Path(
        os.environ.get("LOCALAPPDATA")
        or os.environ.get("XDG_STATE_HOME")
        or str(Path.home() / ".local" / "state")
    )


def state_dir() -> Path:
    """Repertoire d'etat machine-wide de l'organe, hors de tout worktree."""
    override = os.environ.get("LEAN_EXEC_STATE_DIR")
    if override:
        return Path(override)
    subdir = _STATE_SUBDIR_WIN if os.name == "nt" else _STATE_SUBDIR_POSIX
    return machine_state_base().joinpath(*subdir)


def runs_dir() -> Path:
    return state_dir() / "runs"


def queue_dir() -> Path:
    return state_dir() / "queue"


def trees_dir() -> Path:
    return state_dir() / "trees"


# ---------------------------------------------------------------------------
# Liveness pid — reprise de tree_lock.py:51-74 (jamais os.kill(pid, 0) sur
# Windows : CPython y TERMINE le processus cible ; probe ctypes a la place),
# avec UNE divergence deliberee cote POSIX : le zombie est mort (#20016).
# ---------------------------------------------------------------------------

_STILL_ACTIVE = 259
_PROCESS_QUERY_LIMITED_INFORMATION = 0x1000


def host_id() -> str:
    """Identite du namespace de pids (tree_lock.py:46-48) — les pids Windows
    et WSL vivent dans des namespaces separes."""
    return f"{platform.node()}/{os.name}"


def _posix_state(pid: int) -> str | None:
    """Champ 3 (etat) de ``/proc/<pid>/stat``, ou ``None`` si illisible.

    Le nom du processus (champ 2) peut contenir espaces ET parentheses :
    l'ancre est la DERNIERE parenthese fermante, l'etat suit. ``None``
    couvre les deux cas ou l'appelant a deja sa reponse (procfs absent —
    macOS — ou pid disparu entre les deux sondes)."""
    try:
        with open(f"/proc/{pid}/stat", "rb") as fh:
            data = fh.read().decode("utf-8", "replace")
    except OSError:
        return None
    close = data.rfind(")")
    return data[close + 2] if 0 <= close < len(data) - 2 else None


def pid_alive(pid: int) -> bool:
    """True si ``pid`` est vivant sur CE host (tree_lock.py:51-74).

    Divergence POSIX assumee vs le jumeau : ``os.kill(pid, 0)`` REUSSIT sur
    un zombie (l'entree de table survit jusqu'au reap par le parent), et un
    zombie ne vit pas — il n'execute plus rien, ne tient ni budget ni lease.
    Sans cette lecture, ``stop`` rendait ``failed: pid survit au kill`` sur
    un kill REUSSI (mesure sous POSIX : state=Z pendant tout le poll) et les
    sweeps lisaient un run mort comme vivant. Procfs illisible -> on garde
    le verdict de ``kill(pid, 0)`` (fail-safe vers « vivant »)."""
    if pid <= 0:
        return False
    if os.name == "nt":
        kernel32 = ctypes.windll.kernel32
        handle = kernel32.OpenProcess(
            _PROCESS_QUERY_LIMITED_INFORMATION, False, pid
        )
        if not handle:
            return False
        try:
            exit_code = ctypes.c_ulong()
            ok = kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code))
            return bool(ok) and exit_code.value == _STILL_ACTIVE
        finally:
            kernel32.CloseHandle(handle)
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return _posix_state(pid) != "Z"


# ---------------------------------------------------------------------------
# Scan de population machine-wide lean/lake
# ---------------------------------------------------------------------------

def _count_from_lines(lines: list[str]) -> int:
    n = 0
    for line in lines:
        name = line.strip().strip('"').split(",")[0].strip('"')
        name = name.rsplit("\\", 1)[-1].rsplit("/", 1)[-1]
        if name.lower() in LEAN_PROC_NAMES:
            n += 1
    return n


def _count_live_posix_lines(lines: list[str]) -> int:
    """Compte les processus Lean sauf les zombies, sans exclure les autres états."""
    if not lines:
        raise ValueError("sortie ps vide")
    names = []
    for line in lines:
        fields = line.strip().split(maxsplit=1)
        if len(fields) != 2:
            raise ValueError("ligne ps sans état ou nom")
        state, name = fields
        # États Linux documentés et modificateurs de ps ; tout autre format
        # refuse la mesure plutôt que de sous-compter silencieusement.
        if not re.fullmatch(r"[RSDTtZXxKWPI][<NLsl+]*", state):
            raise ValueError(f"état ps inconnu : {state!r}")
        if not state.startswith("Z"):
            names.append(name)
    return _count_from_lines(names)


def scan_native_population() -> tuple[int, str]:
    """Compte les lean/lake vivants cote natif. Echec = mesurable=false."""
    try:
        if os.name == "nt":
            out = subprocess.run(
                ["tasklist", "/FO", "CSV", "/NH"],
                capture_output=True, text=True, timeout=15,
                encoding="utf-8", errors="replace",
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            names = [
                ln.split('","')[0].strip('"') if ln.strip() else ln
                for ln in out.stdout.splitlines()
            ]
            return _count_from_lines(names), "tasklist"
        out = subprocess.run(
            ["ps", "-eo", "stat=,comm="], capture_output=True, text=True, timeout=15,
            encoding="utf-8", errors="replace",
        )
        out.check_returncode()
        return _count_live_posix_lines(out.stdout.splitlines()), "ps"
    except (OSError, subprocess.SubprocessError, ValueError) as exc:
        return -1, f"unavailable: {exc}"


def scan_wsl_population() -> tuple[int, str]:
    """Best-effort : population lean/lake cote WSL vu depuis Windows.
    WSL absent -> (0, "off"). Sonde morte -> (-1, raison) sans bloquer
    l'admission native (rapporte dans le JSON)."""
    if os.name != "nt":
        return 0, "off"
    if os.environ.get("LEAN_EXEC_WSL", "").lower() in ("off", "0", "no"):
        return 0, "off"
    if shutil.which("wsl.exe") is None:
        return 0, "off"
    try:
        out = subprocess.run(
            ["wsl.exe", "--", "ps", "-eo", "comm="],
            capture_output=True, timeout=10,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        raw = out.stdout
        for enc in ("utf-8", "utf-16-le"):
            try:
                text = raw.decode(enc)
                break
            except UnicodeDecodeError:
                continue
        else:
            text = raw.decode("utf-8", errors="replace")
        return _count_from_lines(text.splitlines()), "wsl ps"
    except (OSError, subprocess.SubprocessError) as exc:
        return -1, f"unavailable: {exc}"


# ---------------------------------------------------------------------------
# Registre des runs — staleness reprise de tree_lock.py:122-151
# ---------------------------------------------------------------------------

def read_run(path: Path) -> dict:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def sweep_stale_runs() -> list[str]:
    """Retire les runs dont le pid racine est mort sur CE host. Un run d'un
    host etranger n'est JAMAIS auto-retire (pids non comparables entre
    namespaces, cf tree_lock.py:138) — il ne compte pas non plus comme vivant
    pour le budget : seul un pid vivant du meme host est credible."""
    swept = []
    try:
        paths = list(runs_dir().glob("*.json"))
    except OSError:
        return swept
    for path in paths:
        run = read_run(path)
        pid = int(run.get("pid") or -1)
        h = run.get("host", "<unreadable>")
        if h == host_id() and not pid_alive(pid):
            try:
                path.unlink()
                swept.append(path.stem)
                journal.balaye(state_dir(), path.stem, run, "runs")
            except OSError:
                pass
    return swept


def live_registered_budgets() -> tuple[int, list[dict]]:
    """Somme des budgets des runs vivants (meme host, pid vivant)."""
    total = 0
    live = []
    try:
        paths = list(runs_dir().glob("*.json"))
    except OSError:
        return 0, live
    for path in paths:
        run = read_run(path)
        if run.get("host") != host_id():
            continue
        if not pid_alive(int(run.get("pid") or -1)):
            continue
        total += max(1, int(run.get("budget") or 1))
        live.append(run)
    return total, live


# ---------------------------------------------------------------------------
# Telemetrie des ressources (T2, spec #15666 §2) — chaque source rend
# {ok: bool, ...} ; ok=False => fail-closed, le refus NOMME la source.
# ---------------------------------------------------------------------------

def _memory_status_nt() -> dict | None:
    """GlobalMemoryStatusEx -> avail physique + commit, ou None si l'appel
    echoue (telemetrie manquante, pas de valeur inventee)."""
    try:
        stat = _MEMORYSTATUSEX()
        stat.dwLength = ctypes.sizeof(stat)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat)):
            return None
        return {
            "avail_phys_mb": int(stat.ullAvailPhys // (1024 * 1024)),
            "avail_commit_mb": int(stat.ullAvailPageFile // (1024 * 1024)),
        }
    except Exception:
        return None


def _proc_meminfo_mb() -> dict[str, int] | None:
    """Parse /proc/meminfo en Mo (clés originales conservées). None si
    illisible (telemetrie manquante)."""
    try:
        text = Path("/proc/meminfo").read_text(encoding="ascii")
    except (OSError, ValueError):
        return None
    out: dict[str, int] = {}
    for line in text.splitlines():
        key, sep, val = line.partition(":")
        if not sep:
            continue
        try:
            out[key.strip()] = int(val.strip().split()[0]) // 1024  # kB -> MB
        except (ValueError, IndexError):
            continue
    return out


def _overcommit_mode() -> int | None:
    """/proc/sys/vm/overcommit_memory : 0 heuristique, 1 always, 2 strict.
    None = illisible (le commit reste alors contraignant, fail-closed)."""
    try:
        return int(Path("/proc/sys/vm/overcommit_memory").read_text().strip())
    except (OSError, ValueError):
        return None


def _commit_binding(mode: int | None) -> bool:
    """Le budget commit est-il contraignant ? Trois etats distincts, pas deux
    (review #16098) : sous strict (2), CommitLimit est applique par le noyau —
    contraignant ; sous heuristique (0) ou always (1), un headroom negatif est
    l'etat sain documente — advisory ; **illisible (None) = contraignant**,
    fail-closed : l'organe serre precisement quand il ne peut pas savoir si
    la contrainte est reelle (conteneurs restreints masquant /proc/sys).
    Le fix CI (`== 2`) mettait None dans la branche advisory — l'inverse de
    la promesse de la docstring ci-dessus."""
    if mode is None:
        return True
    return mode == 2


def measure_resources() -> dict:
    """CPU / RAM / commit / disque, chacune avec son drapeau de mesurabilite.
    Un container sans CommitLimit dans /proc/meminfo rend commit ok=False :
    c'est le comportement voulu (fail-closed), pas un bug a masquer."""
    res: dict = {}
    cores = os.cpu_count()
    res["cpu"] = {"ok": bool(cores and cores > 0), "logical_cores": cores or 0}
    if os.name == "nt":
        stat = _memory_status_nt()
        res["ram"] = {
            "ok": stat is not None,
            "avail_mb": (stat or {}).get("avail_phys_mb"),
        }
        res["commit"] = {
            "ok": stat is not None,
            "avail_mb": (stat or {}).get("avail_commit_mb"),
            "binding": True,
        }
    else:
        mi = _proc_meminfo_mb()
        if mi is None:
            res["ram"] = {"ok": False}
            res["commit"] = {"ok": False}
        else:
            avail = mi.get("MemAvailable")
            res["ram"] = {"ok": avail is not None, "avail_mb": avail}
            limit, committed = mi.get("CommitLimit"), mi.get("Committed_AS")
            ok = limit is not None and committed is not None
            # Sous overcommit non strict, CommitLimit - Committed_AS < 0 est
            # l'etat NORMAL d'une machine saine (le noyau alloue au-dela) :
            # la valeur reste mesuree et publiee, mais ne refuse pas le run.
            # Mode illisible (None) : contraignant, fail-closed (review #16098).
            strict = _commit_binding(_overcommit_mode())
            res["commit"] = {
                "ok": ok,
                "avail_mb": (limit - committed) if ok else None,
                "binding": ok and strict,
            }
    try:
        state_dir().mkdir(parents=True, exist_ok=True)
        free_bytes = min(
            shutil.disk_usage(Path.cwd()).free,
            shutil.disk_usage(state_dir()).free,
        )
        res["disk"] = {"ok": True, "free_gb": round(free_bytes / (1024 ** 3), 2)}
    except OSError:
        res["disk"] = {"ok": False}
    return res


def compute_granted(
    requested: int, resources: dict, population: int
) -> tuple[int, dict]:
    """Parallelisme accorde = MINIMUM des budgets CPU/RAM/commit, plus une
    porte disque (spec #15666 §2). Retourne (granted, detail) ; granted 0 =
    refus, detail['binding'] nomme la contrainte serrante."""
    cfg = config()
    cores = int(resources["cpu"].get("logical_cores") or 0)
    jobs_cpu = cores - cfg["reserve_cores"] - population
    jobs_ram = int(resources["ram"].get("avail_mb") or 0) // max(
        1, cfg["mem_per_job_mb"])
    jobs_commit = int(resources["commit"].get("avail_mb") or 0) // max(
        1, cfg["commit_per_job_mb"])
    free_gb = float(resources["disk"].get("free_gb") or 0.0)
    commit_binding = bool(resources["commit"].get("binding", True))
    cands = {"cpu": jobs_cpu, "ram": jobs_ram}
    if commit_binding:
        cands["commit"] = jobs_commit
    granted = min([requested, *cands.values()])
    binding = min(cands, key=cands.get) if granted < requested else None
    detail = {
        "requested": requested,
        "cpu": jobs_cpu,
        "ram": jobs_ram,
        "commit": jobs_commit,
        "commit_binding": commit_binding,
        "population": population,
        "reserve_cores": cfg["reserve_cores"],
        "mem_per_job_mb": cfg["mem_per_job_mb"],
        "commit_per_job_mb": cfg["commit_per_job_mb"],
        "disk_free_gb": free_gb,
        "min_free_gb": cfg["min_free_gb"],
        "binding": binding,
    }
    if free_gb < cfg["min_free_gb"]:
        detail["binding"] = "disk"
        return 0, detail
    return max(0, granted), detail


# ---------------------------------------------------------------------------
# Lease par arbre — second etage sous l'admission machine-wide (T2).
# Semantique reprise de tree_lock.py : O_EXCL atomique, peremption
# meme-host pid mort uniquement, holder etranger jamais casse, release
# seulement si le holder est nous.
# ---------------------------------------------------------------------------

def find_lake_root(start: Path) -> Path | None:
    """Remonte au lakefile.* englobant (reprise tree_lock.py:77-85)."""
    p = Path(start).resolve()
    if p.is_file() or not p.exists():
        p = p.parent
    for candidate in (p, *p.parents):
        if any(
            (candidate / name).exists()
            for name in ("lakefile.lean", "lakefile.toml")
        ):
            return candidate
    return None


def tree_lease_path(root: Path) -> Path:
    key = hashlib.sha1(str(root).encode("utf-8", "replace")).hexdigest()[:16]
    return trees_dir() / f"{key}.json"


def acquire_tree_lease(
    root: Path, cmd: list[str], caller: str, budget: int
) -> tuple[Path | None, str]:
    """Prend le lease d'un arbre, visible machine-wide. A appeler SOUS le
    verrou d'admission (atomicite cap+arbre). Reprise de tree_lock.py:97-161 :
    deux passes max, break d'un stale meme-host puis re-course O_EXCL ; un
    holder vivant ou d'un host etranger = refus actionnable, jamais un break
    silencieux."""
    path = tree_lease_path(root)
    payload = json.dumps(
        {
            "pid": os.getpid(),
            "host": host_id(),
            "tree": str(root),
            "cmd": cmd,
            "caller": caller,
            "budget": budget,
            "started_utc": time.strftime(
                "%Y-%m-%dT%H:%M:%SZ", time.gmtime()
            ),
            "started_epoch": time.time(),
        },
        indent=2,
    )
    for _ in range(2):
        trees_dir().mkdir(parents=True, exist_ok=True)
        try:
            fd = os.open(str(path), os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            holder = read_run(path)
            h_pid = int(holder.get("pid") or -1)
            h_host = holder.get("host", "<unreadable>")
            h_age = time.time() - float(
                holder.get("started_epoch") or time.time()
            )
            desc = (
                f"holder pid={h_pid} host={h_host} "
                f"caller={holder.get('caller')} age={h_age:.0f}s "
                f"cmd={holder.get('cmd')}"
            )
            if h_host == host_id() and not pid_alive(h_pid):
                why = "stale (holder pid dead)"
                try:
                    path.unlink()
                except OSError as exc:
                    return None, f"cannot break stale lease ({exc}): {desc}"
                print(
                    f"[lean_exec] TREE_LEASE_BROKEN reason={why} {desc}",
                    file=sys.stderr, flush=True,
                )
                continue
            return None, (
                f"REFUSED {desc} — un autre run tient cet arbre "
                f"(UN SEUL acteur par arbre, cf .prover.lock #6790)"
            )
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
        return path, "acquired"
    return None, "REFUSED could not acquire tree lease after breaking stale one"


def release_tree_lease(path: Path | None) -> None:
    """Ne retire le lease QUE si son holder est nous (tree_lock.py:164-173)."""
    if path is None:
        return
    try:
        holder = read_run(Path(path))
        if int(holder.get("pid") or -1) == os.getpid():
            Path(path).unlink()
    except OSError:
        pass


def sweep_stale_tree_leases() -> list[str]:
    """Perime les leases dont le holder est mort sur CE host. Un lease d'un
    host etranger n'est JAMAIS auto-retire (tree_lock.py:138)."""
    swept = []
    try:
        paths = list(trees_dir().glob("*.json"))
    except OSError:
        return swept
    for path in paths:
        lease = read_run(path)
        if lease.get("host") == host_id() and not pid_alive(
            int(lease.get("pid") or -1)
        ):
            try:
                path.unlink()
                swept.append(path.stem)
            except OSError:
                pass
    return swept


# ---------------------------------------------------------------------------
# File bornee observable (T2) — refus d'occupation temporisable via --wait
# ---------------------------------------------------------------------------

def queue_entries() -> list[tuple[Path, dict]]:
    out: list[tuple[Path, dict]] = []
    try:
        paths = list(queue_dir().glob("*.json"))
    except OSError:
        return out
    for path in paths:
        entry = read_run(path)
        if entry:
            out.append((path, entry))
    return out


def _tree_lease_entries() -> list[tuple[Path, dict]]:
    out: list[tuple[Path, dict]] = []
    try:
        paths = list(trees_dir().glob("*.json"))
    except OSError:
        return out
    for path in paths:
        entry = read_run(path)
        if entry:
            out.append((path, entry))
    return out


def queue_enter(
    run_id: str, cmd: list[str], caller: str, max_entries: int
) -> tuple[Path | None, str]:
    """Entre en file si elle n'est pas pleine. Les entrants morts du meme
    host ne comptent pas (memes regles de peremption que les runs/, et
    UNE seule implementation : `_sweep_stale_queue`, #20016). A appeler
    SOUS le verrou d'admission."""
    queue_dir().mkdir(parents=True, exist_ok=True)
    _sweep_stale_queue()
    occupied = sum(1 for _ in queue_entries())
    if occupied >= max_entries:
        return None, f"{occupied} waiters >= queue_max {max_entries}"
    path = queue_dir() / f"{run_id}.json"
    path.write_text(
        json.dumps(
            {
                "pid": os.getpid(),
                "host": host_id(),
                "cmd": cmd,
                "caller": caller,
                "since_utc": time.strftime(
                    "%Y-%m-%dT%H:%M:%SZ", time.gmtime()
                ),
                "since_epoch": time.time(),
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    return path, "enqueued"


def queue_remove(path: Path | None) -> None:
    if path is None:
        return
    try:
        path.unlink()
    except OSError:
        pass


# ---------------------------------------------------------------------------
# Backend epingle par lake — premier-ecrivain proprietaire (T3, arbitrage
# #15666 decision 2). Le piege mesure : viser un cache WSL chaud avec
# lake.exe Windows ne rend pas un resultat different, il rend 1-2 h de
# recompilation Mathlib (lean_server.py:86-89).
# ---------------------------------------------------------------------------

BACKENDS = ("native", "wsl")

# Defaut MESURE sur po-2026 (2026-09-14, la machine qui tient le toolchain —
# arbitrage : "je ne tranche pas le defaut depuis une machine qui ne fait pas
# tourner ces builds"). Les deux backends y sont installes au meme toolchain
# (Lake 5.0.0 / Lean 4.33.1) ; projet minimal sans Mathlib :
#   froid (spin toolchain + build) : natif 36,9 s  vs WSL 8,4 s
#   chaud (no-op rebuild)          : natif  1,11 s vs WSL 0,52 s
# et les caches chauds historiques de la flotte sont construits sous WSL.
# Ce defaut ne s'applique qu'a un lake SANS epingle : tout lake connu garde
# le backend qui l'a epingle, quel que soit cet ordre.
DEFAULT_BACKEND_ORDER = ("wsl", "native")

_wsl_backend_memo: tuple[bool, str] | None = None


def backends_registry_path() -> Path:
    return state_dir() / "backends.json"


def load_backends() -> dict:
    """Registre d'epinglage. Fail-closed : un registre PRESENT mais
    illisible (JSON corrompu, forme inattendue, erreur d'IO) LEVE au lieu
    de rendre {} -- sinon l'appelant re-epingle par-dessus un registre
    qu'il n'a pas su lire puis save_backends() l'ecrase (mesure
    indisponible != valeur mesuree, patron #16281). Absent = {} legitime."""
    path = backends_registry_path()
    try:
        raw = path.read_text(encoding="utf-8")
    except FileNotFoundError:
        return {}
    data = json.loads(raw)  # ValueError si corrompu : propage
    if not isinstance(data, dict):
        raise ValueError(
            f"registre backends inattendu (type {type(data).__name__}, "
            f"dict attendu) : {path}")
    return data


def save_backends(registry: dict) -> None:
    path = backends_registry_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(
        json.dumps(registry, indent=2, sort_keys=True), encoding="utf-8")
    tmp.replace(path)


def _lake_key(lake_root) -> str:
    """Cle stable d'un lake : chemin resolu normalise POSIX, casse-agnostique
    (C:/Dev/x et c:/dev/x sont le meme lake pour l'epinglage).

    Une racine RESIDENTE dans l'invite (un `GuestRoot`) n'a pas de forme
    hote : sa cle est sa forme POSIX, **casse preservee** et non resolue
    (POSIX distingue la casse, contrairement au chemin hote). Sur l'hote
    ou vit l'invite (Windows), une cle native commence par une lettre de
    lecteur et une cle POSIX par `/` : les deux espaces de cles sont
    disjoints, donc une racine invite n'est jamais en conflit
    d'epinglage avec un lac natif (#32283)."""
    if isinstance(lake_root, GuestRoot):
        return guest_lake_key(lake_root.posix)
    return str(Path(lake_root).resolve()).replace("\\", "/").lower()


def native_backend_available() -> tuple[bool, str]:
    if os.name != "nt":
        return bool(shutil.which("lake")), "which lake"
    exe = shutil.which("lake") or shutil.which("lake.exe")
    return bool(exe), f"which -> {exe}" if exe else "which lake: absent"


def wsl_backend_available() -> tuple[bool, str]:
    """Toolchain lake cote WSL, vu depuis Windows. Seul le PATH de login le
    voit (~/.elan/bin ; mesure po-2026 2026-09-14 : `wsl -e lake` echoue,
    `bash -lc 'command -v lake'` reussit) — la sonde passe donc par
    bash -lc, bornee et memoisee par processus."""
    global _wsl_backend_memo
    if _wsl_backend_memo is not None:
        return _wsl_backend_memo
    if os.name != "nt":
        _wsl_backend_memo = (False, "off (host posix)")
        return _wsl_backend_memo
    if os.environ.get("LEAN_EXEC_WSL", "").lower() in ("off", "0", "no"):
        _wsl_backend_memo = (False, "off (LEAN_EXEC_WSL)")
        return _wsl_backend_memo
    if shutil.which("wsl.exe") is None:
        _wsl_backend_memo = (False, "wsl.exe absent")
        return _wsl_backend_memo
    try:
        out = subprocess.run(
            ["wsl.exe", "--", "bash", "-lc", "command -v lake"],
            capture_output=True, timeout=10,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        found = out.returncode == 0 and bool(out.stdout.strip())
        _wsl_backend_memo = (
            found, "wsl bash -lc command -v lake"
            + ("" if found else " : introuvable"))
        return _wsl_backend_memo
    except (OSError, subprocess.SubprocessError) as exc:
        _wsl_backend_memo = (False, f"unavailable: {exc}")
        return _wsl_backend_memo


def _probe(backend: str) -> tuple[bool, str]:
    if backend == "wsl":
        return wsl_backend_available()
    return native_backend_available()


def forced_backends() -> list[str] | None:
    """Surcharge de test : LEAN_EXEC_FORCE_BACKENDS='wsl,native' declare la
    disponibilite SANS sonder (chaine vide = aucun backend disponible)."""
    raw = os.environ.get("LEAN_EXEC_FORCE_BACKENDS")
    if raw is None:
        return None
    return [b for b in raw.split(",") if b in BACKENDS]


def sole_backend() -> str | None:
    """Backend UNIQUE offert par la machine, sinon None.

    Sert le cas cache-d'origine-inconnue de resolve_backend : quand un
    seul backend existe (runner CI posix : WSL off par construction, lake
    natif installe par le workflow), l'auto-epinglage ne peut basculer
    vers rien du tout — il n'y a pas d'ambiguite a refuser de trancher.
    La surcharge LEAN_EXEC_FORCE_BACKENDS declare l'univers tel quel :
    une entree unique = backend unique, deux entrees = ambiguite reelle.
    Les sondes sont memoisees par processus : le second appel est gratuit."""
    forced = forced_backends()
    if forced is not None:
        return forced[0] if len(forced) == 1 else None
    available = [b for b in BACKENDS if _probe(b)[0]]
    return available[0] if len(available) == 1 else None


def preflight_backends(
    requested: str, lake_root: Path | None, pinned: str | None,
) -> list[str]:
    """Backends disponibles, calcule HORS verrou d'admission (les sondes
    payent jusqu'a 10 s ; le verrou lui-meme timeout a 10 s). Chemin rapide :
    un lake deja epingle conforme a la demande ne sonde rien."""
    forced = forced_backends()
    if forced is not None:
        return forced
    if lake_root is None:
        return ["native"]
    if pinned and requested in ("auto", pinned):
        # Le fast-path doit sonder quand meme : le kill-switch
        # LEAN_EXEC_WSL=off vit dans wsl_backend_available() -- rendre
        # [pinned] sans sonder fait qu'une machine epinglee WSL ignore
        # l'interrupteur cense l'en sortir. La sonde est memoisee et le
        # kill-switch est teste AVANT tout subprocess : le chemin reste
        # immediat apres le premier appel.
        ok, _src = _probe(pinned)
        return [pinned] if ok else []
    if requested in BACKENDS:
        ok, src = _probe(requested)
        return [requested] if ok else []
    out: list[str] = []
    for backend in DEFAULT_BACKEND_ORDER:
        ok, _src = _probe(backend)
        if ok:
            out.append(backend)
            break  # le defaut n'a besoin que du premier disponible
    return out


def _cache_present(lake_root) -> bool:
    """Le cache `.lake/build` est-il present ?

    Une racine RESIDENTE dans l'invite n'est pas visible depuis l'hote :
    le cache y est pourtant present (c'est la racine preparee). La
    reponse est donc **conservatrice** -- `True` -- : c'est elle qui
    empeche l'auto-epinglage de trancher a l'aveugle une bascule qui
    couterait des heures de recompilation. Le decider reste fail-closed
    (cf. `decider_backend`, palier « cache d'origine inconnue »).
    """
    if isinstance(lake_root, GuestRoot):
        return True
    return (Path(lake_root) / ".lake" / "build").exists()


def resolve_backend(
    lake_root: Path | None,
    requested: str = "auto",
    repin: bool = False,
    available: list[str] | None = None,
    dry: bool = False,
) -> tuple[str | None, str]:
    """Tranche le backend d'un run. Rend (backend, detail) ; backend None =
    refus et detail est la raison ACTIONNABLE. A appeler sous AdmissionLock
    (ecriture du registre premier-ecrivain).

    ``dry=True`` : la decision est rendue SANS etre consommee — aucun
    epinglage n'est ecrit, le registre n'est jamais sauve. C'est le mode
    de `dry-run`, qui doit previsualiser le choix de backend sans qu'un
    diagnostic lecture-seule devienne une decision premier-ecrivain
    (l'epinglage est precisement ce que le run reel doit encore poser).

    - pas de lake englobant -> native, rien a epingler ;
    - pas d'epingle -> premier disponible de DEFAULT_BACKEND_ORDER, epingle
      posee (premier-ecrivain proprietaire) ;
    - pas d'epingle + cache d'origine inconnue -> refus fail-closed, SAUF
      machine a backend unique (runner CI posix) : rien a trancher, epingle
      posee sur l'unique backend ;
    - epingle existante -> elle gagne, auto comme demande conforme ;
    - demande differente de l'epingle -> refus sauf --repin ET cache purge
      (.lake/build absent) : la bascule implicite coute 1-2 h de
      recompilation Mathlib (lean_server.py:86-89) et l'organe ne purge
      JAMAIS un cache lui-meme.

    La DECISION elle-meme -- le choix du backend et la FORME de ses refus --
    est dans `scripts/lean/lean_exec_command.py`. Ici restent les EFFETS :
    la lecture du registre, la sonde du backend unique, l'ecriture de
    l'epinglage."""
    racine = lake_root is not None
    if available is None:
        available = (
            preflight_backends(requested, lake_root, None) if racine else [])
    registre: dict = {}
    epingle: str | None = None
    registre_erreur: str | None = None
    if racine:
        try:
            registre = load_backends()
        except (OSError, ValueError) as exc:
            registre_erreur = str(exc)
        else:
            epingle = (registre.get(_lake_key(lake_root)) or {}).get(
                "backend")
    faits = dict(
        racine_lake=racine,
        demande=requested,
        disponibles=available,
        epingle=epingle,
        repin=repin,
        cache_present=_cache_present(lake_root) if racine else False,
        registre_chemin=str(backends_registry_path()),
        registre_erreur=registre_erreur,
        dry=dry,
    )
    verdict = decider_backend(**faits)
    if verdict.sonde_unique:
        # La SONDE du backend unique est un effet : elle reste ici, et la
        # decision est redonnee avec sa reponse.
        verdict = decider_backend(
            **faits, unique=sole_backend(), unique_sonde=True)
    if verdict.epingle_a_poser is not None and not dry:
        # Unique point d'ecriture de l'epinglage premier-ecrivain. En
        # dry-run il ne fait rien : la decision reste intacte pour le run
        # reel qui suivra la previsualisation.
        backend, origine = verdict.epingle_a_poser
        registre[_lake_key(lake_root)] = {
            "backend": backend,
            "pinned_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "origin": origine,
        }
        save_backends(registre)
    return verdict.backend, verdict.detail


def wsl_path_of(win_path) -> str | None:
    """Chemin WSL d'un chemin Windows (wslpath, sonde bornee 10 s).
    Doit passer par ``bash -lc`` comme la sonde de toolchain : l'appel
    direct ``wsl.exe wslpath C:\\\\...`` mange les backslashes dans l'argv
    (wslpath voit ``C:Usersjsboi...``) alors que le shell les recollecte
    (mesure po-2026 2026-09-14). Le chemin est passe en slashes POSIX
    avant quotation : wslpath accepte les deux formes Windows."""
    posix_form = str(win_path).replace("\\", "/")
    try:
        out = subprocess.run(
            ["wsl.exe", "--", "bash", "-lc",
             f"wslpath -a {shlex.quote(posix_form)}"],
            capture_output=True, timeout=10,
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
        )
        if out.returncode == 0:
            return out.stdout.decode("utf-8", errors="replace").strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return None


def _host_is_windows() -> bool:
    """Porte unique du cote-hote de la traduction WSL. Les tests forcent
    cette porte, jamais ``os.name`` : patcher ``os.name`` globalement fait
    choisir ``WindowsPath`` a tout ``Path()`` construit pendant le patch,
    que pathlib refuse d'instantier sous Linux (worker xdist mort, mesure
    CI 2026-09-23 18:26Z, INTERNALERROR NotImplementedError)."""
    return os.name == "nt"


#: Source unique de la declaration `safe.directory` (#35443) : ce fichier
#: est lu et INLINE dans la commande WSL, pour que le shell n'ait pas a
#: retrouver un fichier sur le disque invite. `setup_shared_mathlib.sh` le
#: source directement.
_GIT_SAFE_DIRECTORY_SCRIPT = Path(__file__).resolve().parent / "git_safe_directory.sh"


def git_safe_directory_prefix(wsl_cwd: str) -> str:
    """Prefixe shell qui rend Git conscient de la propriete du depot vise.

    #35443 -- `safe.directory` doit nommer la **RACINE** d'un depot, et
    l'unique depot reellement vise : un joker (`*`) accordait la confiance
    a tout depot monte sur la machine. La source unique est
    `scripts/lean/git_safe_directory.sh` (voir ce fichier pour le
    perimetre assume) ; elle est INLINEe ici parce que le shell invite
    n'a pas forcement le depot sur son disque.

    **Transport en base64, mesure (#35443).** L'argument de la commande
    WSL traverse DEUX shells : `wsl.exe` fait evaluer la ligne de
    commande par un shell de l'invite AVANT le `bash -lc` vise. Le texte
    du helper evalue tel quel voyait donc ses backticks et ses `$(...)`
    executes par le shell externe, sur ses propres variables -- les
    commentaires du helper devenaient des commandes, et la fonction
    recueillait un `$(find ...)` deja developpe. Le texte est donc
    transporte en base64 : il n'est decode et source QUE dans le shell
    vise (mesure : `echo VALEUR=$(echo INJECTE)` passe tel quel a
    l'invite, `X=VALEUR; echo $X` y rend une valeur vide -- preuve de
    la double evaluation).

    Repertoire de travail hors depot : aucune declaration, le comportement
    d'avant.
    """
    try:
        corps = _GIT_SAFE_DIRECTORY_SCRIPT.read_text(encoding="utf-8")
    except OSError:
        return ""
    charge = base64.b64encode(corps.encode("utf-8")).decode("ascii")
    # Aucun `$` ni backtick dans la chaine : le shell externe de `wsl.exe`
    # developpe les variables de son propre environnement, et un
    # developpement de variable ici laisserait le shell vise avec un nom
    # vide (`> ""` -> « : No such file or directory », mesure #35443).
    # `$$` est resolu par le premier shell qui voit la chaine : les trois
    # occurrences designent le meme fichier.
    return (
        f"printf %s '{charge}' | base64 -d > /tmp/coursia_git_safe_$$.sh "
        "&& . /tmp/coursia_git_safe_$$.sh "
        "&& rm -f /tmp/coursia_git_safe_$$.sh "
        f"&& coursia_git_safe_directory {shlex.quote(wsl_cwd)} && "
    )


def backend_command(
    cmd: list[str], backend: str, env: dict,
    cwd: str | None = None,
    guest_cwd: str | None = None,
) -> tuple[list[str], dict]:
    """Traduit la commande pour son backend. WSL depuis Windows :
    ``wsl --cd <wslpath> -- bash -lc '<cmd>'`` — le PATH de login seul voit
    ~/.elan/bin (mesure po-2026) — et ``LEAN_NUM_THREADS`` passe par export
    explicite dans le shell de login. ``cwd`` explicite = repertoire de
    travail demande par ``run --cwd`` (forme hote ; defaut : ``Path.cwd()``,
    comportement historique). Echec de traduction = OSError (le
    demandeur refuse, pas de repli silencieux en natif qui viserait le cache
    du mauvais backend).

    ``guest_cwd`` = repertoire de travail d'un lac **resident dans
    l'invite** : c'est deja une forme POSIX, elle est donc reprise
    TELLE QUELLE par ``wsl --cd`` (aucune traduction : la traduire
    donnerait `/mnt/...`, c'est-a-dire la forme longue que la racine
    invite vient justement de remplacer)."""
    if guest_cwd:
        if backend != "wsl":
            raise OSError(
                "racine invite {} : le backend `{}` ne la rejoint pas -- "
                "seul `wsl` partage une racine de l'invite".format(
                    guest_cwd, backend)
            )
        wsl_cwd = guest_cwd
    else:
        if backend != "wsl" or not _host_is_windows():
            return cmd, env
        wsl_cwd = wsl_path_of(Path(cwd) if cwd else Path.cwd())
        if not wsl_cwd:
            raise OSError(
                "wslpath a echoue : chemin WSL du cwd introuvable "
                "(backend wsl epingle, refus plutot que repli natif)"
            )
    joined = " ".join(shlex.quote(c) for c in cmd)
    joined = git_safe_directory_prefix(wsl_cwd) + joined
    threads = env.get("LEAN_NUM_THREADS")
    if threads:
        joined = (
            f"export LEAN_NUM_THREADS={shlex.quote(threads)}; {joined}")
    return ["wsl.exe", "--cd", wsl_cwd, "--", "bash", "-lc", joined], env


# ---------------------------------------------------------------------------
# Verrou d'admission machine-wide (ferme la fenetre TOCTOU count->spawn)
# ---------------------------------------------------------------------------

class AdmissionLock:
    """Verrou fichier exclusif dans le state dir : ouvre, lock non-bloquant
    en boucle bornee, unlock/close. msvcrt cote Windows, fcntl cote POSIX."""

    def __init__(self, timeout_s: float = 10.0):
        self.path = state_dir() / "admission.lock"
        self.timeout_s = timeout_s
        self._fh = None

    def __enter__(self) -> "AdmissionLock":
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._fh = open(self.path, "a+b")
        deadline = time.monotonic() + self.timeout_s
        while True:
            if _try_lock(self._fh):
                return self
            if time.monotonic() >= deadline:
                self._fh.close()
                self._fh = None
                raise TimeoutError(
                    f"admission lock busy: {self.path}"
                )
            time.sleep(0.05)

    def __exit__(self, *exc) -> None:
        if self._fh is not None:
            _unlock(self._fh)
            self._fh.close()
            self._fh = None


if os.name == "nt":
    import msvcrt

    def _try_lock(fh) -> bool:
        try:
            msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
            return True
        except OSError:
            return False

    def _unlock(fh) -> None:
        try:
            fh.seek(0)
            msvcrt.locking(fh.fileno(), msvcrt.LK_UNLCK, 1)
        except OSError:
            pass
else:
    import fcntl

    def _try_lock(fh) -> bool:
        try:
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except OSError:
            return False

    def _unlock(fh) -> None:
        try:
            fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
        except OSError:
            pass


# ---------------------------------------------------------------------------
# Confinement Windows — Job Object kill-on-close + plafonds + priorite
# ---------------------------------------------------------------------------

if os.name == "nt":
    class _JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
        _fields_ = [
            ("PerProcessUserTimeLimit", ctypes.c_longlong),
            ("PerJobUserTimeLimit", ctypes.c_longlong),
            ("LimitFlags", ctypes.c_ulong),
            ("MinimumWorkingSetSize", ctypes.c_size_t),
            ("MaximumWorkingSetSize", ctypes.c_size_t),
            ("ActiveProcessLimit", ctypes.c_ulong),
            ("Affinity", ctypes.c_size_t),
            ("PriorityClass", ctypes.c_ulong),
            ("SchedulingClass", ctypes.c_ulong),
        ]

    class _IO_COUNTERS(ctypes.Structure):
        _fields_ = [(n, ctypes.c_ulonglong) for n in (
            "ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
            "ReadTransferCount", "WriteTransferCount", "OtherTransferCount",
        )]

    class _JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
        _fields_ = [
            ("BasicLimitInformation", _JOBOBJECT_BASIC_LIMIT_INFORMATION),
            ("IoInfo", _IO_COUNTERS),
            ("ProcessMemoryLimit", ctypes.c_size_t),
            ("JobMemoryLimit", ctypes.c_size_t),
            ("PeakProcessMemoryUsed", ctypes.c_size_t),
            ("PeakJobMemoryUsed", ctypes.c_size_t),
        ]

    class _JOBOBJECT_CPU_RATE_CONTROL_INFORMATION(ctypes.Structure):
        # union { DWORD CpuRate; DWORD Weight; } -> un seul DWORD (8o total) ;
        # une Structure imbriquee donnerait 12o et l'API rejetterait.
        _fields_ = [
            ("ControlFlags", ctypes.c_ulong),
            ("CpuRate", ctypes.c_ulong),
        ]

    class _MEMORYSTATUSEX(ctypes.Structure):
        _fields_ = [
            ("dwLength", ctypes.c_ulong),
            ("dwMemoryLoad", ctypes.c_ulong),
            ("ullTotalPhys", ctypes.c_ulonglong),
            ("ullAvailPhys", ctypes.c_ulonglong),
            ("ullTotalPageFile", ctypes.c_ulonglong),
            ("ullAvailPageFile", ctypes.c_ulonglong),
            ("ullTotalVirtual", ctypes.c_ulonglong),
            ("ullAvailVirtual", ctypes.c_ulonglong),
            ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
        ]

    JOB_OBJECT_LIMIT_PRIORITY_CLASS = 0x00000020
    JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100
    JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000
    BELOW_NORMAL_PRIORITY_CLASS = 0x00004000
    JOB_OBJECT_CPU_RATE_CONTROL_ENABLE = 0x00000001
    JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP = 0x00000004
    JobObjectExtendedLimitInformation = 9
    JobObjectCpuRateControlInformation = 15
    JobObjectBasicProcessIdList = 3
    PROCESS_TERMINATE = 0x0001
    PROCESS_SET_QUOTA = 0x0100

    def _total_physical_bytes() -> int:
        stat = _MEMORYSTATUSEX()
        stat.dwLength = ctypes.sizeof(stat)
        ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(stat))
        return int(stat.ullTotalPhys)


class WindowsJob:
    """Job Object kill-on-close. Le handle reste ouvert pendant tout le run :
    si le superviseur meurt (crash, kill -9), Windows tue l'arbre lui-meme."""

    def __init__(self, mem_frac: float, cpu_pct: int):
        self.handle = None
        self.ok = False
        self.reason = ""
        k32 = ctypes.windll.kernel32
        self._k32 = k32
        handle = k32.CreateJobObjectW(None, None)
        if not handle:
            self.reason = "CreateJobObjectW failed"
            return
        mem_limit = int(_total_physical_bytes() * mem_frac)
        info = _JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
        info.BasicLimitInformation.LimitFlags = (
            JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
            | JOB_OBJECT_LIMIT_PRIORITY_CLASS
            | JOB_OBJECT_LIMIT_PROCESS_MEMORY
        )
        info.BasicLimitInformation.PriorityClass = BELOW_NORMAL_PRIORITY_CLASS
        info.ProcessMemoryLimit = mem_limit
        if not k32.SetInformationJobObject(
            handle, JobObjectExtendedLimitInformation,
            ctypes.byref(info), ctypes.sizeof(info),
        ):
            self.reason = "SetInformationJobObject(extended) failed"
            k32.CloseHandle(handle)
            return
        rate = _JOBOBJECT_CPU_RATE_CONTROL_INFORMATION()
        rate.ControlFlags = (
            JOB_OBJECT_CPU_RATE_CONTROL_ENABLE
            | JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP
        )
        rate.CpuRate = cpu_pct * 100
        if not k32.SetInformationJobObject(
            handle, JobObjectCpuRateControlInformation,
            ctypes.byref(rate), ctypes.sizeof(rate),
        ):
            # Plafond CPU non pose : le kill-tree + priorite restent valides.
            self.reason = "cpu-rate-cap-unavailable"
        self.handle = handle
        self.ok = True

    def assign(self, pid: int) -> bool:
        k32 = self._k32
        hproc = k32.OpenProcess(
            PROCESS_TERMINATE | PROCESS_SET_QUOTA, False, pid
        )
        if not hproc:
            self.reason = "OpenProcess failed"
            return False
        try:
            if not k32.AssignProcessToJobObject(self.handle, hproc):
                # Nesting de jobs incompatible (parent deja dans un job sans
                # breakaway) : on continue sans confinement job, le fallback
                # PPID-chain prendra le relais a la termination.
                self.reason = "assign-failed-nested-job"
                return False
            return True
        finally:
            k32.CloseHandle(hproc)

    def member_pids(self) -> list[int]:
        k32 = self._k32
        cap = 512
        class _LIST(ctypes.Structure):
            _fields_ = [
                ("NumberOfAssignedProcesses", ctypes.c_ulong),
                ("NumberOfProcessIdsInList", ctypes.c_ulong),
                ("ProcessIdList", ctypes.c_size_t * cap),
            ]
        buf = _LIST()
        buf.NumberOfAssignedProcesses = cap
        if not k32.QueryInformationJobObject(
            self.handle, JobObjectBasicProcessIdList,
            ctypes.byref(buf), ctypes.sizeof(buf), None,
        ):
            return []
        n = buf.NumberOfProcessIdsInList
        return [int(buf.ProcessIdList[i]) for i in range(min(n, cap))]

    def terminate(self) -> None:
        self._k32.TerminateJobObject(self.handle, 1)

    def close(self) -> None:
        if self.handle:
            self._k32.CloseHandle(self.handle)
            self.handle = None


# ---------------------------------------------------------------------------
# Terminaison par chaine PPID — fallback sans Job Object ET sonde d'orphelins
# ---------------------------------------------------------------------------

def snapshot_processes() -> dict[int, int]:
    """{pid: ppid} de tous les processus. Windows: Toolhelp32Snapshot.
    POSIX: ps -o pid=,ppid=."""
    table: dict[int, int] = {}
    if os.name == "nt":
        k32 = ctypes.windll.kernel32
        TH32CS_SNAPPROCESS = 0x00000002

        class _PE(ctypes.Structure):
            _fields_ = [
                ("dwSize", ctypes.c_ulong),
                ("cntUsage", ctypes.c_ulong),
                ("th32ProcessID", ctypes.c_ulong),
                ("th32DefaultHeapID", ctypes.c_size_t),
                ("th32ModuleID", ctypes.c_ulong),
                ("cntThreads", ctypes.c_ulong),
                ("th32ParentProcessID", ctypes.c_ulong),
                ("pcPriClassBase", ctypes.c_long),
                ("dwFlags", ctypes.c_ulong),
                ("szExeFile", ctypes.c_char * 260),
            ]

        snap = k32.CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0)
        if snap == -1 or not snap:
            return table
        try:
            entry = _PE()
            entry.dwSize = ctypes.sizeof(entry)
            if k32.Process32First(snap, ctypes.byref(entry)):
                while True:
                    table[int(entry.th32ProcessID)] = int(
                        entry.th32ParentProcessID
                    )
                    if not k32.Process32Next(snap, ctypes.byref(entry)):
                        break
        finally:
            k32.CloseHandle(snap)
    else:
        out = subprocess.run(
            ["ps", "-eo", "pid=,ppid="],
            capture_output=True, text=True, timeout=15,
            encoding="utf-8", errors="replace",
        )
        for line in out.stdout.splitlines():
            parts = line.split()
            if len(parts) == 2:
                try:
                    table[int(parts[0])] = int(parts[1])
                except ValueError:
                    continue
    return table


def _prev_marks_suspended(prev) -> bool:
    """ResumeThread rend le suspend count PRECEDENT du thread (winbase.h),
    ou (DWORD)-1 en echec. Seul un precedent STRICTEMENT positif designe un
    thread reellement suspendu : 0 = seulement ouvrable, 0xFFFFFFFF = echec
    de l'appel. Avec le restype par defaut (`c_int`, signe), l'echec arrive
    en -1 et le compteur ne discrimine plus rien : c'est la cause racine de
    #15900 — d'ou le restype `c_ulong` pose dans resume_process."""
    return prev != 0xFFFFFFFF and prev > 0


def _abort_unresumed_root(result: dict, job, root_pid: int) -> None:
    """Reserve 1 (arbitrage #15666) : un root cree suspendu et non repris
    n'a PAS ete confine -- l'echec doit invalider le run, pas decorer le
    backend d'un suffixe vert. Le root est encore suspendu : on tue le job
    avant de rendre l'echec (meme ordre que terminate_tree), puis la
    descendance encore vivante."""
    if job is not None and job.handle:
        job.terminate()
        time.sleep(1.0)
    kill_pids(sorted(descendants_of(root_pid), reverse=True))
    result.update(
        status="internal-error",
        exit_code=EXIT_INTERNAL,
        reason=(
            "resume_process resumed 0 threads: the root was "
            "spawned with CREATE_SUSPENDED and could not be "
            "resumed -- confinement is NOT delivered"
        ),
        backend=f"{result['backend']}-resume-failed",
    )


def resume_process(pid: int) -> int:
    """Reprend un processus cree suspendu (CREATE_SUSPENDED) : resume chaque
    thread du pid. Necessaire pour que la racine n'execute rien avant d'etre
    assignee au Job Object — c'est ce qui ferme la fenetre ou un enfant
    pourrait naitre hors du job.

    Rend le nombre de threads **effectivement suspendus** qui ont ete repris
    (jamais le nombre de threads ouverts) : l'appelant s'en sert comme
    assertion de confinement (`if n_resumed == 0:` ⇒ le root n'etait pas
    suspendu ⇒ le confinement n'a pas ete livre). Un root jamais suspendu rend
    donc 0, meme si ses threads ont tous pu etre ouverts (#15900)."""
    if os.name != "nt":
        return 0
    k32 = ctypes.windll.kernel32
    # `ResumeThread` rend le suspend count PRECEDENT du thread (winbase.h), ou
    # (DWORD)-1 en echec ; le defaut ctypes (c_int) lirait ce -1 en signe.
    # C'est cette valeur qui distingue un thread suspendu d'un thread
    # seulement OUVRABLE — le compteur precedent ne pouvait pas le faire, et
    # la garde fail-closed en aval ne se declenchait donc jamais.
    k32.ResumeThread.restype = ctypes.c_ulong
    TH32CS_SNAPTHREAD = 0x00000004
    THREAD_SUSPEND_RESUME = 0x0002

    class _TE(ctypes.Structure):
        _fields_ = [
            ("dwSize", ctypes.c_ulong),
            ("cntUsage", ctypes.c_ulong),
            ("th32ThreadID", ctypes.c_ulong),
            ("th32OwnerProcessID", ctypes.c_ulong),
            ("tpBasePri", ctypes.c_long),
            ("tpDeltaPri", ctypes.c_long),
            ("dwFlags", ctypes.c_ulong),
        ]

    snap = k32.CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0)
    if not snap or snap == -1:
        return 0
    resumed = 0
    try:
        entry = _TE()
        entry.dwSize = ctypes.sizeof(entry)
        if k32.Thread32First(snap, ctypes.byref(entry)):
            while True:
                if entry.th32OwnerProcessID == pid:
                    h = k32.OpenThread(
                        THREAD_SUSPEND_RESUME, False, entry.th32ThreadID
                    )
                    if h:
                        prev = k32.ResumeThread(h)
                        k32.CloseHandle(h)
                        if _prev_marks_suspended(prev):
                            resumed += 1
                if not k32.Thread32Next(snap, ctypes.byref(entry)):
                    break
    finally:
        k32.CloseHandle(snap)
    return resumed


def descendants_of(root_pid: int, table: dict[int, int] | None = None) -> set[int]:
    """Descendants vivants de ``root_pid``. Sous Windows un orphelin GARDE le
    pid de son parent mort comme PPID : la chaine reste donc traicable meme
    apres la mort de la racine et des intermediaires."""
    table = table if table is not None else snapshot_processes()
    children: dict[int, list[int]] = {}
    for pid, ppid in table.items():
        children.setdefault(ppid, []).append(pid)
    found: set[int] = set()
    frontier = list(children.get(root_pid, []))
    while frontier:
        pid = frontier.pop()
        if pid in found:
            continue
        found.add(pid)
        frontier.extend(children.get(pid, []))
    return found


def count_lean_workers(root_pid: int,
                       table: dict[int, int] | None = None) -> int:
    """Nombre de COMPILATIONS lean vivantes sous `root_pid`.

    Seuls les processus `lean` sont comptes : `lake` est le scheduler du
    build (et ses aides), pas une compilation. Le budget de l'organe porte
    sur les compilations concurrentes -- la grandeur que la parallélisme
    accordee controle reellement. Compter le scheduler decalait le seuil
    d'une unite : le run etait tue alors qu'il hebergeait exactement la
    parallélisme qu'on lui avait accordee (#26480).

    La fonction est **pure** (table de processus fournie) : elle se teste
    sans Windows, sans Lake et sans toolchain.
    """
    table = table if table is not None else snapshot_processes()
    return sum(
        1 for p in descendants_of(root_pid, table)
        if _proc_name(p, table) in LEAN_WORKER_NAMES
    )


#: La raison d'une violation du budget vit dans le module de terminaison
#: (c'est lui qui decide de la tuee) ; l'alias garde le nom public.
budget_violation_reason = term.budget_violation_reason


def effective_granted(granted: int, budget: int) -> int:
    """Parallélisme effectivement accordee a un run.

    Le cap machine-wide compte des PROCESSUS (`native_pop + budget <= cap`) :
    le budget est donc le nombre de compilations que le run peut heberger.
    Une parallélisme accordee superieure au budget produirait un run CONCU
    pour violer son propre budget (#26480). On aligne les deux grandeurs.
    """
    return max(0, min(granted, budget))


def cap_memoire(avail_mb: int, mem_per_job_mb: int) -> int:
    """Nombre de compilations Lean que la memoire restante peut heberger.

    Le cap machine-wide compte des PROCESSUS ; la memoire se paie par
    COMPILATION. La grandeur qui doit tenir est donc le **produit**
    ``places x mem_per_job_mb``, pas le seul nombre de processus : a
    6144 Mo libres et 2048 Mo par compilation, trois compilations tiennent,
    quel que soit le cap de processus (#28840).
    """
    return max(0, int(avail_mb) // max(1, int(mem_per_job_mb)))


def raison_depassement_memoire(
    engaged: int, avail_mb: int, mem_per_job_mb: int
) -> str | None:
    """Raison nommee quand ``engaged`` compilations engagees depassent la
    borne memoire, ou ``None``.

    ``engaged`` est le produit des places demandees par la memoire d'une
    compilation : c'est lui qui doit tenir, jamais le compte de processus.
    Fonction **pure** : elle se teste sans Windows, sans Lake, sans
    toolchain -- le temoin du defaut #28840.
    """
    borne = cap_memoire(avail_mb, mem_per_job_mb)
    if engaged <= borne:
        return None
    return (
        f"concurrence effective {engaged} compilations > borne memoire "
        f"{borne} ({avail_mb} Mo disponibles / {mem_per_job_mb} Mo par "
        f"compilation)"
    )


# ---------------------------------------------------------------------------
# Admission machine-wide (T2 #15666, decoupee de `run_command` en tranche T7
# de #26364) — la decision est pure, les effets restent dans `_attempt`.
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AdmissionVerdict:
    """Verdict nomme d'un passage d'admission.

    ``kind`` vaut ``ok``, ou le nom du refus que ``_attempt`` renvoie :
    ``telemetry`` (mesure impossible, fail-closed), ``insufficient`` (budget
    nul), ``cap`` (cap machine-wide sur l'une des deux populations),
    ``memory`` (borne memoire).
    """
    kind: str
    reason: str | None = None
    granted: int = 0
    budgets: dict | None = None
    population: int = 0
    memory_transient: bool = False


def evaluer_admission(
    *,
    native_pop: int,
    population_source: str,
    resources: dict,
    registered: int,
    jobs: int,
    budget: int,
    cap: int,
    mem_per_job_mb: int,
) -> AdmissionVerdict:
    """Tranche l'admission machine-wide sur des mesures DEJA faites.

    L'ordre des paliers est celui de l'organe depuis #15666 : comptage de
    population (fail-closed), telemetrie (fail-closed), budget accorde, cap
    sur la population native, cap sur les budgets enregistres, borne memoire
    sur les deux populations. Le premier palier qui refuse gagne — l'ordre
    est donc une regle, pas un detail : une telemetrie absente se nomme meme
    quand le budget serait aussi insuffisant.

    Les textes de refus sont ceux de l'ancien bloc inline, au caractere pres :
    ce sont eux que lisent les runs refuses et leurs journaux, et
    ``test_lean_exec_admission`` les epingle.

    Fonction **pure** (aucune sonde, aucun verrou, aucune ecriture) : les
    mesures sont fournies par l'appelant, qui garde les effets — verrou,
    lease d'arbre, spawn, enregistrement. ``registered`` vient de
    ``live_registered_budgets()``, une lecture seule.
    """
    if native_pop < 0:
        # Fail-closed : impossible de compter = impossible de plafonner.
        return AdmissionVerdict(
            "telemetry", f"population unmeasurable ({population_source})")
    missing = sorted(k for k, v in resources.items() if not v.get("ok"))
    if missing:
        return AdmissionVerdict(
            "telemetry",
            (
                f"telemetry unavailable: {', '.join(missing)} "
                f"(fail-closed, spec #15666 §2)"
            ),
            population=native_pop,
        )
    granted, budgets = compute_granted(jobs, resources, native_pop)
    # Le cap machine-wide compte des PROCESSUS (`native_pop + budget <= cap`) :
    # le budget est donc le nombre de compilations que ce run peut heberger.
    # Une parallelisme accordee superieure au budget produirait un run CONCU
    # pour violer son propre budget (#26480) : on aligne les deux grandeurs.
    granted = effective_granted(granted, budget)
    if granted < 1:
        return AdmissionVerdict(
            "insufficient",
            (
                f"insufficient budget (binding="
                f"{budgets.get('binding')}): "
                f"cpu={budgets['cpu']} ram={budgets['ram']} "
                f"commit={budgets['commit']} "
                f"disk_free={budgets['disk_free_gb']}GB"
            ),
            granted=granted, budgets=budgets, population=native_pop,
        )
    if native_pop + budget > cap:
        return AdmissionVerdict(
            "cap",
            (
                f"machine-wide cap {cap}: native population "
                f"{native_pop} + requested budget {budget} > cap"
            ),
            granted=granted, budgets=budgets, population=native_pop,
        )
    if registered + budget > cap:
        return AdmissionVerdict(
            "cap",
            (
                f"machine-wide cap {cap}: live registered budgets "
                f"{registered} + requested budget {budget} > cap"
            ),
            granted=granted, budgets=budgets, population=native_pop,
        )
    # La borne memoire se paie par COMPILATION : le produit
    # `places engagees x mem_per_job_mb` doit tenir dans la memoire
    # disponible ; sans cette regle, un run isole calcule sa propre borne RAM
    # contre la memoire ENTIERE et chaque place simultanee la suppose libre
    # (#28840).
    avail_mb = int(resources["ram"].get("avail_mb") or 0)
    for pop_name, pop in (("native population", native_pop),
                          ("live registered budgets", registered)):
        raison_memoire = raison_depassement_memoire(
            pop + budget, avail_mb, mem_per_job_mb)
        if raison_memoire is not None:
            # Retentable seulement si la contention peut se liberer : le run
            # tient dans la borne a lui seul, les autres runs occupent la
            # memoire. Si son budget depasse la borne a lui seul, attendre ne
            # changerait rien (refus structurel).
            return AdmissionVerdict(
                "memory",
                (
                    f"memory bound: {pop_name} {pop} + requested "
                    f"budget {budget} -> {raison_memoire}"
                ),
                granted=granted, budgets=budgets, population=native_pop,
                memory_transient=(
                    budget <= cap_memoire(avail_mb, mem_per_job_mb)),
            )
    return AdmissionVerdict(
        "ok", granted=granted, budgets=budgets, population=native_pop)


def kill_pids(cibles: list[int]) -> None:
    if os.name == "nt":
        k32 = ctypes.windll.kernel32
        for pid in cibles:  # bottom-up fourni par l'appelant
            hproc = k32.OpenProcess(PROCESS_TERMINATE, False, pid)
            if hproc:
                k32.TerminateProcess(hproc, 1)
                k32.CloseHandle(hproc)
    else:
        for pid in cibles:
            try:
                os.kill(pid, signal.SIGKILL)
            except OSError:
                pass


def find_orphans(root_pid: int, job: "WindowsJob | None",
                 naissance_racine: float | None = None) -> list[int]:
    """Postcondition : orphelins = job non vide apres grace, OU descendants
    vivants de la racine (chaine PPID) encore presents.

    Seuls les descendants ATTRIBUES a ce run sont listes. Un pid RECYCLE
    (le systeme l'a attribue a un autre processus depuis la mort du notre)
    n'appartient pas a ce run : il n'est ni liste ni tue (#31773, point 3).
    L'attribution se fait par la naissance -- la racine doit etre NOTRE
    processus, et un descendant doit etre nes apres elle."""
    orphans: set[int] = set()
    if os.name == "nt" and job is not None and job.handle:
        orphans.update(job.member_pids())
    table = snapshot_processes()
    if pids.meme_processus(root_pid, naissance_racine):
        orphans.update(
            p for p in descendants_of(root_pid, table)
            if p in table and pids.posterieur(p, naissance_racine)
        )
    return sorted(orphans)


# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

def config() -> dict:
    cpu = os.cpu_count() or 4
    return {
        "cap": int(os.environ.get("LEAN_EXEC_CAP", max(2, min(8, cpu // 2)))),
        "budget": int(os.environ.get("LEAN_EXEC_BUDGET", 2)),
        "jobs": int(os.environ.get("LEAN_EXEC_JOBS", max(1, cpu // 4))),
        "mem_frac": float(os.environ.get("LEAN_EXEC_MEM_FRAC", 0.80)),
        "cpu_pct": int(os.environ.get("LEAN_EXEC_CPU_PCT", 90)),
        "reserve_cores": int(os.environ.get("LEAN_EXEC_RESERVE_CORES", 2)),
        "mem_per_job_mb": int(os.environ.get("LEAN_EXEC_MEM_PER_JOB_MB", 2048)),
        "commit_per_job_mb": int(
            os.environ.get("LEAN_EXEC_COMMIT_PER_JOB_MB", 3072)),
        "min_free_gb": float(os.environ.get("LEAN_EXEC_MIN_FREE_GB", 2.0)),
        "queue_max": int(os.environ.get("LEAN_EXEC_QUEUE_MAX", 4)),
    }


def bound_command(cmd: list[str], jobs: int) -> list[str]:
    """Parallelisme explicitement borne (regle interim de flotte #15666) :
    ``-Kjobs=N`` insere pour ``lake build`` nu, le flag reste decidable.

    **Avertissement mesure (#26480, 14/11) : ce drapeau est INERTE.** Dans
    Lake, ``-K`` est une CLE DE CONFIGURATION (``-K key[=value]``), pas le
    nombre de jobs ; ni ``-j`` ni ``--jobs`` n'existent, et la source de
    Lake 4.35 ne definit aucune option de configuration ``jobs``. Mesure :
    4 modules independants de ~20 s, meme disque -- ``-Kjobs=1`` donne un
    mural de 23,7 s / 18,4 s, ``-Kjobs=4`` un mural de 19,8 s / 24,3 s :
    la concurrence reelle est la meme dans les deux bras.

    Le seul levier mesure qui borne la concurrence reelle est
    ``LEAN_NUM_THREADS`` (le nombre de heartbeats du runtime Lean, dont
    depend le scheduler ``Task`` de Lake) : meme projet,
    ``LEAN_NUM_THREADS=1`` -> mural 67,3 s / 77,1 s (modules serialises),
    ``LEAN_NUM_THREADS=4`` -> mural 22,3 s / 21,4 s (modules paralleles).
    C'est lui que l'organe pose (cf. `_attempt`). Le drapeau est conserve
    parce qu'il est sans effet, pas parce qu'il bornerait quoi que ce soit :
    le dire ici evite qu'un lecteur lui prête un pouvoir qu'il n'a pas.
    """
    if (
        len(cmd) >= 2
        and cmd[0].rsplit("\\", 1)[-1].rsplit("/", 1)[-1].lower()
        in ("lake", "lake.exe")
        and cmd[1] == "build"
        and not any(a.startswith("-K") or a.startswith("--jobs")
                    for a in cmd[2:])
    ):
        return [cmd[0], cmd[1], f"-Kjobs={jobs}", *cmd[2:]]
    return cmd


# ---------------------------------------------------------------------------
# Le run
# ---------------------------------------------------------------------------

def _write_run_record(run_id: str, record: dict) -> Path:
    runs_dir().mkdir(parents=True, exist_ok=True)
    path = runs_dir() / f"{run_id}.json"
    path.write_text(json.dumps(record, indent=2), encoding="utf-8")
    return path


def _remove_run_record(run_id: str) -> None:
    try:
        (runs_dir() / f"{run_id}.json").unlink()
    except OSError:
        pass


def _emit(result: dict, as_json: bool) -> int:
    state_dir().mkdir(parents=True, exist_ok=True)
    (state_dir() / "last_run.json").write_text(
        json.dumps(result, indent=2), encoding="utf-8"
    )
    journal.fin(state_dir(), result)  # verdict rendu : le run n'est pas mort
    # Le verdict va SUR STDERR dans les DEUX modes : en mode `--json`,
    # stdout porte le JSON et stderr porte le MOTIF (#31773). Un appelant
    # qui parse stdout ne perd pas la raison de l'echec.
    if result.get("status"):
        for ligne in term.lignes_verdict(result):
            print(ligne, file=sys.stderr)
    if as_json:
        print(json.dumps(result, indent=2))
    return result["exit_code"]


def _terminate_run_tree(proc: subprocess.Popen, job: WindowsJob | None,
                        confined: bool,
                        naissance_racine: float | None = None) -> list[int]:
    """Tue l'arbre par tous les moyens, puis verifie la postcondition.

    L'ordre des signaux et les delais de grace sont decides par le module
    `lean_exec_terminaison` ; l'organe n'execute que le plan. Seuls les
    descendants ATTRIBUES a ce run sont tues (#31773, point 3).
    """
    plan = term.plan_terminaison(
        windows=os.name == "nt", confine=confined,
        job_actif=job is not None and job.handle)
    for action, delai_s in plan.actions:
        if action == term.ACTION_ARBRE:
            kill_pids(term.ordre_descendance(pids.attribues(
                descendants_of(proc.pid), naissance_racine)))
        elif action == term.ACTION_JOB:
            job.terminate()
        elif action == term.ACTION_KILLPG:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except OSError:
                pass
        if delai_s:
            time.sleep(delai_s)
    orphans = []
    for _ in range(plan.tours_balayage):
        time.sleep(plan.delai_balayage_s)
        orphans = find_orphans(proc.pid, job if confined else None,
                               naissance_racine)
        if not orphans:
            break
        kill_pids(orphans)
    return orphans


def _horloge_murale() -> float:
    """Horloge murale : pour les estampilles datees, et rien d'autre.

    Elle peut reculer (NTP, VM hebergee suspendue) ou avancer d'une heure :
    une duree mesuree avec elle peut donc devenir negative, et un
    controle de timeout peut expirer un run sain (#31379)."""
    return time.time()


def _horloge_monotone() -> float:
    """Horloge monotone : seule horloge admise pour une duree.

    Elle ne recule jamais : une duree mesuree avec elle est toujours
    positive et elle ne peut pas faire expirer un run sain (#31379)."""
    return time.monotonic()


def run_command(
    cmd: list[str],
    timeout_s: float | None = None,
    cap_override: int | None = None,
    budget_override: int | None = None,
    as_json: bool = False,
    wait_s: float = 0.0,
    caller: str | None = None,
    backend: str = "auto",
    repin: bool = False,
    cwd: str | None = None,
    guest_cwd: str | None = None,
    stdout_file: str | None = None,
    stderr_file: str | None = None,
    stdin_file: str | None = None,
) -> int:
    cfg = config()
    cap = cap_override if cap_override is not None else cfg["cap"]
    budget = budget_override if budget_override is not None else cfg["budget"]
    caller = caller or os.environ.get("LEAN_EXEC_CALLER") or "unknown"
    run_id = uuid.uuid4().hex[:12]
    # Deux prises de depart, deux horloges : `started` est l'estampille
    # datee (affichee, ecrite), `started_mono` sert a mesurer (#31379).
    started = _horloge_murale()
    started_mono = _horloge_monotone()
    journal.debut(state_dir(), run_id, caller, cmd, host_id())  # #31773

    result: dict = {
        "run_id": run_id,
        "cmd": cmd,
        "backend": "windows-job" if os.name == "nt" else "posix",
        "cap": cap,
        "budget": budget,
        "jobs": cfg["jobs"],
        "caller": caller,
        "lean_backend": None,
        "queue_wait_s": 0.0,
        "orphans": [],
        "child_exit_code": None,
        "budget_violation": None,
        "reason": None,
        "duration_s": 0.0,
        "population_before": None,
    }

    # --cwd explicite (capacite #15666 case 1) : recherche du lakefile et
    # travail de l'enfant depuis ce repertoire, pas depuis le cwd du
    # processus appelant. L'appelant migre (lean_notebook_utils.run_lake)
    # passe la forme HOTE — l'organe traduit lui-meme vers le dialecte WSL.
    #
    # --guest-cwd : le lac est RESIDENT dans l'invite. La racine est une
    # forme POSIX : elle n'existe pas sur l'hote, `find_lake_root` n'a donc
    # rien a chercher -- la racine EST le lac, par contrat. La cle
    # d'epinglage est cette forme POSIX (cf. `_lake_key`), ce qui la
    # distingue de tout epinglage natif : ni `--repin`, ni purge (#32283).
    guest_root: GuestRoot | None = None
    if guest_cwd and cwd:
        result.update(status="refused", exit_code=EXIT_REFUSED,
                      reason="--cwd et --guest-cwd se contredisent : "
                             "l'un est une racine hote, l'autre une racine "
                             "de l'invite")
        return _emit(result, as_json)
    if guest_cwd:
        try:
            guest_root = GuestRoot(guest_cwd)
        except GuestRootError as exc:
            result.update(status="refused", exit_code=EXIT_REFUSED,
                          reason="racine invite refusee : {}".format(exc))
            return _emit(result, as_json)
        if backend not in ("wsl", "auto"):
            result.update(status="refused", exit_code=EXIT_REFUSED,
                          reason=("racine invite {} : le backend `{}` ne la "
                                  "rejoint pas -- seul `wsl` partage une "
                                  "racine de l'invite").format(
                                      guest_root.posix, backend))
            return _emit(result, as_json)
        start_dir = None
        lake_root = guest_root
        cwd_effective = guest_root.posix
        result["cwd"] = cwd_effective
        result["guest_root"] = cwd_effective
    else:
        start_dir = Path(cwd).resolve() if cwd else Path.cwd()
        cwd_effective = str(start_dir)
        result["cwd"] = cwd_effective
        lake_root = find_lake_root(start_dir)
    if stdin_file is not None:
        result["stdin_file"] = str(stdin_file)
    result["tree"] = str(lake_root) if lake_root else None

    # Preflight HORS verrou : les sondes de backend (wsl bash -lc, 10 s)
    # ne doivent jamais tenir l'AdmissionLock (timeout 10 s lui-meme). Un
    # lake epingle conforme a la demande ne sonde rien du tout (fast-path).
    # Registre illisible : pas de fast-path sur une mesure indisponible --
    # resolve_backend sous verrou tranchera en fail-closed.
    try:
        entry = load_backends().get(
            _lake_key(lake_root)) if lake_root else None
    except (OSError, ValueError):
        entry = None
    pinned_backend = entry.get("backend") if entry else None
    available = preflight_backends(backend, lake_root, pinned_backend)

    proc = None
    job = None
    confined = True
    tree_lease: Path | None = None
    #: Instant de creation de la racine du run : la preuve d'appartenance
    #: du pid racine, contre le recyclage (#31773, point 3).
    naissance_racine: float | None = None
    granted = cfg["jobs"]
    budgets: dict = {}
    child_out_fh = None
    child_err_fh = None
    child_in_fh = None
    queue_file: Path | None = None
    enqueued_at: float | None = None
    wait_deadline = (
        time.monotonic() + wait_s if attente_possible(wait_s) else None
    )

    # --- Admission machine-wide sous verrou (ferme count->spawn TOCTOU) ---
    def _attempt() -> str:
        """Un passage d'admission complet sous verrou : sweep, telemetrie,
        budget, cap, borne memoire, backend epingle, lease d'arbre, spawn
        confine, enregistrement. Rend 'ok', ou le kind du refus ('telemetry'
        | 'insufficient' | 'cap' | 'memory' | 'backend' | 'tree' | 'spawn'
        | 'internal') pose dans result['reason']."""
        nonlocal proc, job, confined, tree_lease, granted, budgets
        nonlocal child_out_fh, child_err_fh, child_in_fh, naissance_racine
        with AdmissionLock():
            sweep_stale_runs()
            # NB : pas de sweep des tree leases ici — acquire_tree_lease
            # casse lui-meme le stale avec le signal visible
            # TREE_LEASE_BROKEN (semantique tree_lock.py:148-150) ; un sweep
            # premature avalerait ce signal.
            native_pop, native_src = scan_native_population()
            # Les sondes de ressources et le registre ne se paient que si le
            # comptage de population a abouti : le refus fail-closed de
            # population reste rendu sans elles.
            resources = measure_resources() if native_pop >= 0 else {}
            registered = 0
            if native_pop >= 0:
                registered, _live = live_registered_budgets()
            verdict = evaluer_admission(
                native_pop=native_pop,
                population_source=native_src,
                resources=resources,
                registered=registered,
                jobs=cfg["jobs"],
                budget=budget,
                cap=cap,
                mem_per_job_mb=cfg["mem_per_job_mb"],
            )
            if verdict.kind != "ok":
                result.update(
                    status="refused", exit_code=EXIT_REFUSED,
                    reason=verdict.reason,
                )
                if verdict.budgets is not None:
                    result["granted_jobs"] = verdict.granted
                    result["budgets"] = verdict.budgets
                if verdict.kind == "memory":
                    result["memory_transient"] = verdict.memory_transient
                if native_pop >= 0:
                    result["population_before"] = {"native": native_pop}
                return verdict.kind
            granted = verdict.granted
            budgets = verdict.budgets or {}
            result["granted_jobs"] = granted
            result["budgets"] = budgets
            lean_backend, backend_detail = resolve_backend(
                lake_root, requested=backend, repin=repin,
                available=available)
            result["lean_backend"] = lean_backend
            result["backend_detail"] = backend_detail
            if lean_backend is None:
                result.update(
                    status="refused", exit_code=EXIT_REFUSED,
                    reason=backend_detail,
                    population_before={"native": native_pop},
                )
                return "backend"

            if lake_root is not None:
                tree_lease, why = acquire_tree_lease(
                    lake_root, cmd, caller, budget)
                if tree_lease is None:
                    result.update(
                        status="refused", exit_code=EXIT_REFUSED,
                        reason=f"tree lease: {why}",
                        population_before={"native": native_pop},
                    )
                    return "tree"

            env = os.environ.copy()
            # Jamais plus de threads declares que le budget accorde ; la
            # demande explicite de l'appelant reste respectee en dessous.
            env["LEAN_NUM_THREADS"] = str(threads_effectifs(
                env.get("LEAN_NUM_THREADS"), granted))
            try:
                # La forme de l'appel reste celle d'avant pour un lac
                # HOTE : le parametre `guest_cwd` n'est passe que pour une
                # racine invite (les doublures d'organe -- `backend_command`
                # simule dans les tests -- gardent leur signature).
                _commande = bound_command(cmd, granted)
                if guest_root is not None:
                    spawn_cmd, spawn_env = backend_command(
                        _commande, lean_backend, env,
                        cwd=cwd_effective, guest_cwd=guest_root.posix)
                else:
                    spawn_cmd, spawn_env = backend_command(
                        _commande, lean_backend, env, cwd=cwd_effective)
            except OSError as exc:
                # backend_command leve OSError quand la traduction WSL
                # echoue (wslpath, :950) : sans ce relai, l'OSError fuit
                # hors de _attempt -- la boucle externe ne capte que
                # TimeoutError -- et le tree lease reste pose sans
                # proprietaire vivant (le tree reste verrouille pour
                # toutes les lanes).
                release_tree_lease(tree_lease)
                tree_lease = None
                result.update(
                    status="refused", exit_code=EXIT_REFUSED,
                    reason=f"backend translation failed: {exc}",
                )
                return "spawn"
            result["cmd_effective"] = spawn_cmd

            job = None
            popen_kwargs: dict = {"env": spawn_env}
            if cwd is not None and start_dir is not None:
                # Natif : l'enfant travaille depuis start_dir. En WSL,
                # ``wsl --cd`` prime et ce cwd hote ne sert que de point
                # de lancement a wsl.exe (meme effect).
                # Racine invite : le cwd est deja POSIX, il ne peut pas
                # devenir un cwd de processus hote -- `wsl --cd` le porte.
                popen_kwargs["cwd"] = str(start_dir)
            # Capture par fichier (capacite #15666 case 1) : sous Windows,
            # le petit-enfant spawn confine (CREATE_NO_WINDOW + job) n'herite
            # PAS le stdout pipe du grand-parent — sa sortie etait perdue.
            # Passer un handle fichier a Popen est le mecanisme garanti ;
            # sous POSIX c'est uniforme aussi (l'enfant ecrit au meme
            # endroit quelque soit l'OS). Le demandeur lit les fichiers.
            if stdout_file is not None:
                child_out_fh = open(stdout_file, "wb")
                popen_kwargs["stdout"] = child_out_fh
            if stderr_file is not None:
                child_err_fh = open(stderr_file, "wb")
                popen_kwargs["stderr"] = child_err_fh
            # Entree standard par fichier (capacite stdin, #15666) : le
            # mode ``lake env lean --stdin`` de lean_server lit un snippet
            # — meme mecanisme de handle garanti que la capture par fichier
            # (un pipe spawn confine herite mal sous Windows, un handle
            # fichier jamais). Le fichier est lu en binaire et streame tel
            # quel ; wsl.exe le forwarde vers l'enfant Linux si besoin.
            if stdin_file is not None:
                try:
                    child_in_fh = open(stdin_file, "rb")
                except OSError as exc:
                    result.update(
                        exit_code=EXIT_REFUSED, status="refused",
                        reason=f"stdin_file illisible: {exc}",
                    )
                    return "spawn"
                popen_kwargs["stdin"] = child_in_fh
            if os.name == "nt":
                job = WindowsJob(cfg["mem_frac"], cfg["cpu_pct"])
                # SUSPENDED -> assign -> resume : la racine est dans le job
                # AVANT de pouvoir exécuter la moindre instruction, aucun
                # enfant ne peut naitre hors du job.
                popen_kwargs["creationflags"] = (
                    getattr(subprocess, "CREATE_NO_WINDOW", 0) | CREATE_SUSPENDED
                )
            else:
                popen_kwargs["start_new_session"] = True

            try:
                proc = subprocess.Popen(spawn_cmd, **popen_kwargs)
            except OSError as exc:
                if job:
                    job.close()
                release_tree_lease(tree_lease)
                tree_lease = None
                # Un OUTIL MORT (le binaire n'existe pas) n'est pas un REFUS
                # de l'organe : un refus se remedie en attendrant une place,
                # un outil mort se remedie en l'installant. Les deux doivent
                # se distinguer, sur le statut ET sur le code (#31773).
                mort = isinstance(exc, FileNotFoundError)
                result.update(
                    status="dead_tool" if mort else "refused",
                    exit_code=EXIT_DEAD_TOOL if mort else EXIT_REFUSED,
                    reason=(f"outil absent: {spawn_cmd[0]}" if mort
                            else f"spawn failed: {exc}"),
                )
                return "spawn"

            confined = True
            if job is not None:
                if not job.ok or not job.assign(proc.pid):
                    confined = False
                    result["backend"] = f"windows-fallback ({job.reason})"
                # La racine n'execute rien tant qu'elle n'est pas dans le job.
                n_resumed = resume_process(proc.pid)
                result["threads_resumed"] = n_resumed
                if n_resumed == 0:
                    confined = False
                    _abort_unresumed_root(result, job, proc.pid)
                    release_tree_lease(tree_lease)
                    tree_lease = None
                    return "internal"

            # La preuve d'appartenance du pid racine : l'instant de sa
            # creation. Un pid RECYCLE (attribue par le systeme a un autre
            # processus apres la mort du notre) ne porte plus cette
            # naissance : il ne sera ni liste ni tue par ce run (#31773).
            naissance_racine = pids.birth(proc.pid)

            _write_run_record(run_id, {
                "pid": proc.pid,
                "pid_birth": naissance_racine,
                "host": host_id(),
                "cmd": cmd,
                "cwd": cwd_effective,
                "tree": str(lake_root) if lake_root else None,
                "caller": caller,
                "budget": budget,
                "cap": cap,
                "granted_jobs": granted,
                "lean_backend": lean_backend,
                "started_utc": time.strftime(
                    "%Y-%m-%dT%H:%M:%SZ", time.gmtime()
                ),
                "started_epoch": started,
                "confined": confined,
            })
            result["population_before"] = {
                "native": native_pop,
                "wsl": scan_wsl_population()[0],
            }
            return "ok"

    while True:
        try:
            kind = _attempt()
        except TimeoutError as exc:
            queue_remove(queue_file)
            queue_file = None
            result.update(
                status="refused", exit_code=EXIT_REFUSED, reason=str(exc)
            )
            return _emit(result, as_json)
        if kind == "ok":
            queue_remove(queue_file)
            if enqueued_at is not None:
                result["queue_wait_s"] = round(time.monotonic() - enqueued_at, 2)
            queue_file = None
            break
        classe = classer_refus(
            kind, bool(result.get("memory_transient")))
        if classe == CLASSE_TERMINALE:
            return _emit(result, as_json)
        if wait_deadline is None or classe != CLASSE_REJOUABLE:
            queue_remove(queue_file)
            queue_file = None
            return _emit(result, as_json)
        if queue_file is None:
            try:
                with AdmissionLock():
                    queue_file, qreason = queue_enter(
                        run_id, cmd, caller, cfg["queue_max"])
            except TimeoutError as exc:
                result.update(
                    status="refused", exit_code=EXIT_REFUSED, reason=str(exc)
                )
                return _emit(result, as_json)
            if queue_file is None:
                result.update(
                    status="refused", exit_code=EXIT_REFUSED,
                    reason=message_file_pleine(qreason),
                )
                return _emit(result, as_json)
            enqueued_at = time.monotonic()
        if time.monotonic() >= wait_deadline:
            queue_remove(queue_file)
            queue_file = None
            result.update(
                status="refused", exit_code=EXIT_REFUSED,
                reason=message_attente_echouee(wait_s, kind),
            )
            return _emit(result, as_json)
        time.sleep(0.5)

    return _supervise_run(proc, job, confined, granted, budget, timeout_s,
                          started, started_mono, result, child_out_fh,
                          child_err_fh, child_in_fh, tree_lease, run_id,
                          as_json, naissance_racine)


def _supervise_run(proc: subprocess.Popen, job: WindowsJob | None,
                   confined: bool, granted: int, budget: int,
                   timeout_s: float | None, started: float,
                   started_mono: float, result: dict,
                   child_out_fh, child_err_fh, child_in_fh, tree_lease,
                   run_id: str, as_json: bool,
                   naissance_racine: float | None = None) -> int:
    """Surveille le processus admis et rend son verdict ; les DECISIONS
    sont dans `lean_exec_terminaison.py`, l'organe garde les EFFETS.
    """
    # --- Supervision : timeout / interruption / violation de budget ---
    status = term.STATUT_OK
    child_exit = None
    killed = False
    orphans: list[int] = []
    try:
        while True:
            try:
                child_exit = proc.wait(timeout=term.INTERVALLE_SUPERVISION_S)
                break
            except subprocess.TimeoutExpired:
                expire = term.delai_depasse(
                    timeout_s, _horloge_monotone() - started_mono)
                workers = None
                # Budget supervise : ce run ne doit jamais heberger plus de
                # COMPILATIONS lean vivantes que la parallélisme accordee
                # (qui est elle-meme bornee par les places reservees dans le
                # cap machine). Le seuil n'est plus decale par les processus
                # du scheduler `lake` (#26480).
                if (not expire and confined and os.name == "nt"
                        and job is not None):
                    workers = count_lean_workers(proc.pid)
                verdict = term.decider_supervision(
                    expire=expire, workers=workers,
                    granted=granted, budget=budget)
                if not verdict.tuer:
                    continue
                if verdict.reason is not None:
                    result["budget_violation"] = verdict.reason
                status = verdict.status or status
                killed = True
                orphans = _terminate_run_tree(proc, job, confined,
                                              naissance_racine)
                break
    except KeyboardInterrupt:
        verdict = term.decider_interruption()
        status = verdict.status or status
        killed = True
        orphans = _terminate_run_tree(proc, job, confined, naissance_racine)

    # --- Postcondition finale : zero descendant orphelin, echec visible ---
    if not killed:
        plan = term.plan_postcondition()
        for _ in range(plan.tours):
            time.sleep(plan.delai_tour_s)
            orphans = find_orphans(proc.pid, job if confined else None,
                                   naissance_racine)
            if not orphans:
                break
            kill_pids(orphans)
        time.sleep(plan.delai_final_s)
        orphans = find_orphans(proc.pid, job if confined else None,
                               naissance_racine)
        if orphans:
            kill_pids(orphans)
            time.sleep(plan.delai_apres_tuee_s)
            orphans = find_orphans(proc.pid, job if confined else None,
                                   naissance_racine)

    if job is not None:
        job.close()  # kill-on-close : dernier filet, meme sur chemin lent
    # Handles de capture fermes avant le verdict : le contenu est visible
    # pour le demandeur des la sortie de l'organe (flush + close).
    for fh in (child_out_fh, child_err_fh, child_in_fh):
        if fh is not None:
            try:
                fh.close()
            except OSError:
                pass
    release_tree_lease(tree_lease)
    _remove_run_record(run_id)

    result.update({
        "pid": proc.pid,
        "status": status,
        "child_exit_code": child_exit,
        "killed": killed,
        "orphans": orphans,
        "duration_s": round(_horloge_monotone() - started_mono, 2),
    })
    result.update(term.verdict_fin(
        status=status, child_exit=child_exit, orphans=orphans).maj_resultat())
    return _emit(result, as_json)


def _proc_name(pid: int, _table: dict[int, int]) -> str:
    """Nom executable d'un pid (best-effort, pour le filtre lean/lake)."""
    try:
        if os.name == "nt":
            out = subprocess.run(
                ["tasklist", "/FI", f"PID eq {pid}", "/FO", "CSV", "/NH"],
                capture_output=True, text=True, timeout=10,
                encoding="utf-8", errors="replace",
                creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
            )
            for line in out.stdout.splitlines():
                if line.strip():
                    return line.split('","')[0].strip('"').lower()
            return ""
        out = subprocess.run(
            ["ps", "-o", "comm=", "-p", str(pid)],
            capture_output=True, text=True, timeout=10,
            encoding="utf-8", errors="replace",
        )
        return out.stdout.strip().lower()
    except (OSError, subprocess.SubprocessError):
        return ""


# ---------------------------------------------------------------------------
# status
# ---------------------------------------------------------------------------

def status(as_json: bool = False) -> int:
    cfg = config()
    swept = sweep_stale_runs()
    tree_swept = sweep_stale_tree_leases()
    native_pop, native_src = scan_native_population()
    wsl_pop, wsl_src = scan_wsl_population()
    _registered, live = live_registered_budgets()
    waiting = [entry for _path, entry in queue_entries()]
    resources = measure_resources()
    granted, budgets = (0, {})
    if all(v.get("ok") for v in resources.values()):
        granted, budgets = compute_granted(cfg["jobs"], resources, native_pop)
    tree_leases = [entry for _p, entry in _tree_lease_entries()]
    try:
        pinned_count: int | None = len(load_backends())
        registry_error: str | None = None
    except (OSError, ValueError) as exc:
        pinned_count, registry_error = None, str(exc)
    payload = {
        "state_dir": str(state_dir()),
        "config": cfg,
        "population": {
            "native": native_pop, "native_src": native_src,
            "wsl": wsl_pop, "wsl_src": wsl_src,
        },
        "live_runs": live,
        "swept_stale": swept,
        "pinned_lakes": pinned_count,
        "registry_error": registry_error,
        "headroom": max(0, cfg["cap"] - native_pop),
        "queue": waiting,
        "tree_leases": tree_leases,
        "resources": resources,
        "granted_now": {
            "jobs": granted, "budgets": budgets,
            "telemetry_ok": all(v.get("ok") for v in resources.values()),
        },
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        print(f"state: {payload['state_dir']}")
        print(
            f"population: native={native_pop} ({native_src}) "
            f"wsl={wsl_pop} ({wsl_src}) cap={cfg['cap']}"
        )
        print(f"live runs: {len(live)} (swept {len(swept)} stale)")
        if pinned_count is None:
            print(f"pinned lakes: ILLISIBLE ({registry_error})")
        else:
            print(f"pinned lakes: {pinned_count} (backends.json)")
        print(
            f"queue: {len(waiting)} waiting "
            f"(max {cfg['queue_max']}, swept {len(tree_swept)} stale leases)"
        )
        print(f"tree leases: {len(tree_leases)} held")
        print(f"resources: {json.dumps(resources)}")
        print(f"granted now: {granted} job(s)")
    return EXIT_OK


# ---------------------------------------------------------------------------
# backends : registre d'epinglage par lake + sondes (T3)
# ---------------------------------------------------------------------------

def backends_report(as_json: bool = False) -> int:
    try:
        registry = load_backends()
        registry_error: str | None = None
    except (OSError, ValueError) as exc:
        registry, registry_error = {}, str(exc)
    forced = forced_backends()
    if forced is not None:
        probes = {b: (b in forced, "forced (LEAN_EXEC_FORCE_BACKENDS)")
                  for b in BACKENDS}
    else:
        probes = {b: _probe(b) for b in BACKENDS}
    payload = {
        "registry_path": str(backends_registry_path()),
        "pinned_lakes": len(registry),
        "registry": registry,
        "registry_error": registry_error,
        "probes": {
            b: {"available": ok, "source": src}
            for b, (ok, src) in probes.items()
        },
        "default_backend_order": list(DEFAULT_BACKEND_ORDER),
        "default_policy_note": (
            "Defaut MESURE sur po-2026 (2026-09-14) : toolchain identique "
            "Lake 5.0.0 / Lean 4.33.1 des deux cotes, projet minimal sans "
            "Mathlib -- froid natif 36,9 s vs WSL 8,4 s, chaud natif 1,11 s "
            "vs WSL 0,52 s ; caches historiques de la flotte construits "
            "sous WSL. Le defaut ne s'applique qu'a un lake SANS epingle "
            "(premier-ecrivain proprietaire, #15666 decision 2)."
        ),
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        print(f"registry: {payload['registry_path']}")
        if registry_error is not None:
            print(f"registry error: ILLISIBLE ({registry_error})")
        print(f"pinned lakes: {len(registry)}")
        for key in sorted(registry):
            e = registry[key]
            print(f"  {key}: {e.get('backend')} "
                  f"(origin={e.get('origin')}, at={e.get('pinned_at')})")
        for b in BACKENDS:
            ok, src = probes[b]
            print(f"probe {b}: {'OK' if ok else 'ABSENT'} ({src})")
        print(f"default order (lakes sans epingle): "
              f"{' -> '.join(DEFAULT_BACKEND_ORDER)}")
    return EXIT_OK


# ---------------------------------------------------------------------------
# dry-run : « que ferait un run ? » — lecture seule
# ---------------------------------------------------------------------------

def dry_run(
    requested: str = "auto",
    repin: bool = False,
    budget: int | None = None,
    cap: int | None = None,
    cwd: str | None = None,
    guest_cwd: str | None = None,
    as_json: bool = False,
) -> int:
    """Previsualisation d'un run : backend qui serait choisi, ressources
    mesurees, budget qui serait accorde, verdict d'admission.

    N'ECRIT AUCUNE DECISION : pas d'epinglage de registre (`resolve_backend`
    est appele avec `dry=True`), pas de lease d'arbre, pas d'entree de file,
    pas de verrou d'admission. Le seul ecrit est la creation idempotente du
    repertoire d'etat, que `measure_resources` fait pour lire le disque.

    C'est la question a poser AVANT un run qui peut se faire refuser, ou
    couter 1-2 h de recompilation Mathlib (bascule de backend). Sur un run
    qui serait admis le code de sortie reste EXIT_OK : la commande rend un
    diagnostic, elle ne rejoue pas l'admission — le verdict est dans la
    sortie (`verdict:`), pas dans le code de retour.
    """
    cfg = config()
    eff_cap = cfg["cap"] if cap is None else cap
    eff_budget = cfg["budget"] if budget is None else budget
    start_dir = Path(cwd) if cwd else Path.cwd()
    # Racine RESIDENTE dans l'invite : la forme POSIX remplace la
    # recherche d'un lakefile sur l'hote (la racine EST le lac).
    if guest_cwd:
        try:
            root = GuestRoot(guest_cwd)
            start_dir = None
        except GuestRootError as exc:
            root = None
            print("racine invite refusee : {}".format(exc), file=sys.stderr)
    else:
        root = find_lake_root(start_dir)
    try:
        registry = load_backends()
        registry_error: str | None = None
    except (OSError, ValueError) as exc:
        registry, registry_error = {}, str(exc)
    pinned = (registry.get(_lake_key(root)) or {}).get("backend") if root else None
    available = preflight_backends(requested, root, pinned)
    chosen, detail = resolve_backend(
        root, requested=requested, repin=repin, available=available, dry=True,
    )
    would_write_pin = bool(
        chosen is not None and root is not None
        and (pinned is None or pinned != chosen)
    )
    resources = measure_resources()
    missing = sorted(k for k, v in resources.items() if not v.get("ok"))
    native_pop, native_src = scan_native_population()
    # `granted` est la PARALLELISME accordee (`-Kjobs=N`), `budget` est le
    # nombre de places prises dans le cap machine — deux grandeurs distinctes
    # que `run_command` calcule separement (cf `_attempt`). Les confondre
    # ferait predire a `dry-run` un chiffre que le run reel ne produirait pas.
    granted, budgets = (0, {})
    if not missing:
        granted, budgets = compute_granted(cfg["jobs"], resources, native_pop)
    registered, _live = live_registered_budgets()

    # Chaine d'admission reproduite dans l'ORDRE de run_command (_attempt) :
    # le PREMIER refus rencontre est celui que le run reel produirait. Un
    # ordre different rendrait un verdict plausible et faux.
    refusal: str | None = None
    if native_pop < 0:
        refusal = f"population non mesurable ({native_src})"
    elif missing:
        refusal = (f"telemetrie indisponible: {', '.join(missing)} "
                   f"(fail-closed, spec #15666 §2)")
    elif granted < 1:
        refusal = (f"budget insuffisant (binding={budgets.get('binding')}): "
                   f"cpu={budgets.get('cpu')} ram={budgets.get('ram')} "
                   f"commit={budgets.get('commit')} "
                   f"disk_free={budgets.get('disk_free_gb')}GB")
    elif native_pop + eff_budget > eff_cap:
        refusal = (f"cap machine-wide {eff_cap}: population native "
                   f"{native_pop} + budget demande {eff_budget} > cap")
    elif registered + eff_budget > eff_cap:
        refusal = (f"cap machine-wide {eff_cap}: budgets vivants enregistres "
                   f"{registered} + budget demande {eff_budget} > cap")
    elif chosen is None:
        refusal = detail

    verdict = (
        f"ADMIS (parallelisme accorde={granted})" if refusal is None
        else f"REFUS ({refusal})"
    )

    payload = {
        "start_dir": str(root) if guest_cwd else str(start_dir),
        "lake_root": str(root) if root else None,
        "backend": {
            "requested": requested,
            "repin": repin,
            "pinned": pinned,
            "available": available,
            "chosen": chosen,
            "detail": detail,
            "would_write_pin": would_write_pin,
        },
        "registry_error": registry_error,
        "config": cfg,
        "cap": eff_cap,
        "budget": eff_budget,
        "jobs_requested": cfg["jobs"],
        "population": {"native": native_pop, "native_src": native_src},
        "live_registered_budgets": registered,
        "resources": resources,
        "telemetry_ok": not missing,
        "missing_sources": missing,
        "granted_jobs": granted,
        "granted_budgets": budgets,
        "headroom": max(0, eff_cap - native_pop),
        "verdict": verdict,
        "refusal": refusal,
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        print(f"start dir: {payload['start_dir']}")
        print(f"lake root: {payload['lake_root'] or '(aucun)'}")
        if registry_error is not None:
            print(f"registry error: ILLISIBLE ({registry_error})")
        print(f"backend: demande={requested} epingle={pinned} "
              f"disponibles={available or '[]'}")
        print(f"backend choisi: {chosen or 'REFUS'}")
        print(f"  {detail}")
        if would_write_pin:
            print("  (un run reel ecrirait l'epinglage ; dry-run ne l'ecrit pas)")
        print(f"population: native={native_pop} ({native_src}) "
              f"cap={eff_cap} budget={eff_budget} headroom={payload['headroom']}")
        print(f"ressources: {json.dumps(resources)}")
        print(f"parallelisme: demande={cfg['jobs']} accorde={granted} "
              f"(binding={budgets.get('binding')})")
        print(f"verdict: {verdict}")
    return EXIT_OK


# ---------------------------------------------------------------------------
# doctor : diagnostic de l'organe — lecture seule
# ---------------------------------------------------------------------------

def doctor(as_json: bool = False) -> int:
    """Etat de sante de l'organe en une passe : configuration, repertoire
    d'etat, population, cap, telemetrie, registre de backends, runs vivants,
    file, leases d'arbre, sondes.

    Lecture seule : contrairement a `status`, `doctor` ne balaie PAS les
    runs et leases perimes (le balayage supprime des fichiers) — il rapporte
    l'etat tel qu'il est. Seul ecrit : la creation idempotente du repertoire
    d'etat par `measure_resources`.

    Rend un verdict NOMME, `OK` ou `DEGRADE` : les `problems` sont des
    degradations reelles (repertoire d'etat non inscriptible, telemetrie
    illisible, registre illisible, aucun backend, admission a zero, cap
    atteint). Un etat simplement incomplet — aucun lake encore epingle —
    n'est pas une degradation : il va dans `notes`. Un diagnostic qui crie
    au loup sur une installation neuve ne sert a rien.
    """
    cfg = config()
    problems: list[str] = []
    notes: list[str] = []

    sd = state_dir()
    try:
        sd.mkdir(parents=True, exist_ok=True)
        state_writable = True
    except OSError as exc:
        state_writable = False
        problems.append(f"repertoire d'etat non inscriptible ({exc})")

    resources = measure_resources()
    telemetry_ok = all(v.get("ok") for v in resources.values())
    if not telemetry_ok:
        illisibles = sorted(k for k, v in resources.items() if not v.get("ok"))
        problems.append(
            f"telemetrie illisible ({', '.join(illisibles)}) — l'admission "
            "est fail-closed, aucun job ne sera accorde")

    native_pop, native_src = scan_native_population()
    wsl_pop, wsl_src = scan_wsl_population()
    _registered, live = live_registered_budgets()
    waiting = [entry for _path, entry in queue_entries()]
    tree_leases = [entry for _path, entry in _tree_lease_entries()]

    try:
        registry = load_backends()
        registry_error: str | None = None
    except (OSError, ValueError) as exc:
        registry, registry_error = {}, str(exc)
        problems.append(
            f"registre de backends illisible ({exc}) — fail-closed, aucun "
            "epinglage n'est decide tant qu'il n'est pas repare")

    forced = forced_backends()
    if forced is not None:
        probes = {b: (b in forced, "forced (LEAN_EXEC_FORCE_BACKENDS)")
                  for b in BACKENDS}
    else:
        probes = {b: _probe(b) for b in BACKENDS}
    if not any(ok for ok, _src in probes.values()):
        problems.append(
            "aucun backend disponible (native et wsl absents) — tout run "
            "de lake sera refuse")

    granted, budgets = (0, {})
    if telemetry_ok:
        granted, budgets = compute_granted(cfg["jobs"], resources, native_pop)
        if granted == 0:
            problems.append(
                f"admission a 0 job maintenant "
                f"(binding={budgets.get('binding')})")
    if native_pop >= cfg["cap"]:
        problems.append(
            f"cap machine-wide atteint ({native_pop}/{cfg['cap']}) — les "
            "runs suivants passeront par la file ou seront refuses")
    if registry_error is None and not registry:
        notes.append(
            "aucun lake epingle : le premier run d'un lake posera "
            "l'epinglage premier-ecrivain (defaut mesure)")
    if live:
        notes.append(f"{len(live)} run(s) vivant(s)")

    verdict = "OK" if not problems else "DEGRADE"
    payload = {
        "verdict": verdict,
        "problems": problems,
        "notes": notes,
        "state_dir": str(sd),
        "state_writable": state_writable,
        "config": cfg,
        "population": {
            "native": native_pop, "native_src": native_src,
            "wsl": wsl_pop, "wsl_src": wsl_src,
        },
        "headroom": max(0, cfg["cap"] - native_pop),
        "probes": {b: {"available": ok, "source": src}
                   for b, (ok, src) in probes.items()},
        "registry_path": str(backends_registry_path()),
        "pinned_lakes": len(registry) if registry_error is None else None,
        "registry_error": registry_error,
        "live_runs": live,
        "queue": waiting,
        "tree_leases": tree_leases,
        "resources": resources,
        "granted_now": {
            "jobs": granted, "budgets": budgets, "telemetry_ok": telemetry_ok,
        },
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        print(f"state: {payload['state_dir']} "
              f"(ecriture: {'ok' if state_writable else 'REFUSEE'})")
        print(f"config: {json.dumps(cfg)}")
        print(f"population: native={native_pop} ({native_src}) "
              f"wsl={wsl_pop} ({wsl_src}) cap={cfg['cap']} "
              f"headroom={payload['headroom']}")
        for backend in BACKENDS:
            ok, src = probes[backend]
            print(f"probe {backend}: {'OK' if ok else 'ABSENT'} ({src})")
        print(f"registry: {payload['registry_path']}")
        if registry_error is not None:
            print(f"registry error: ILLISIBLE ({registry_error})")
        else:
            print(f"pinned lakes: {len(registry)}")
        print(f"live runs: {len(live)} | queue: {len(waiting)} "
              f"(max {cfg['queue_max']}) | tree leases: {len(tree_leases)}")
        print(f"resources: {json.dumps(resources)}")
        print(f"granted now: {granted} job(s) "
              f"(binding={budgets.get('binding')})")
        for note in notes:
            print(f"note: {note}")
        for problem in problems:
            print(f"problem: {problem}")
        print(f"verdict: {verdict}")
    return EXIT_OK


def _attribue(pid: int, naissance: float | None) -> bool:
    """Le pid enregistre est-il encore le NOTRE processus ?

    La preuve d'appartenance est le couple (pid, naissance) : un pid RECYCLE
    (le systeme l'a attribue a un autre processus depuis la mort du notre) ne
    nous appartient plus (#31773). Le controle est fail-closed : une naissance
    mesurable qui ne correspond pas vaut refus, et une naissance INCONNUE
    (ancien record, ecrit avant la preuve) laisse le comportement d'avant.

    Le controle vit ici, chez l'appelant qui decide de tuer : une porte
    posee plus bas, dans la suppression, pourrait etre contournee par un
    double de test, et le refus doit etre VISIBLE (un echec annonce), pas
    un simple silence."""
    if naissance is None:
        return True
    return pids.meme_processus(pid, naissance, strict=True)


def _kill_run_tree(pid: int) -> str:
    """Tue l'arbre du pid enregistre. Retourne 'killed' | 'already_dead' |
    'failed: <cause>'. Le pid ne vient JAMAIS d'un scan de table de processus :
    uniquement du run record (spec #15666 case 8 — on n'arrete pas un travail
    non possede par l'organe).

    L'appropriation du pid est verifiee par l'appelant (`_attribue`) : ce
    qui tue, c'est la decision du superviseur, pas le geste."""
    if not pid_alive(pid):
        return "already_dead"
    try:
        if os.name == "nt":
            # /T arbre entier, /F force : l'urgence n'a pas de phase gracieuse.
            proc = subprocess.run(
                ["taskkill", "/PID", str(pid), "/T", "/F"],
                capture_output=True, text=True, timeout=15,
                encoding="utf-8", errors="replace",
            )
            if proc.returncode != 0 and pid_alive(pid):
                return f"failed: taskkill rc={proc.returncode}"
        else:
            try:
                os.killpg(os.getpgid(pid), signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                os.kill(pid, signal.SIGKILL)
    except OSError as exc:
        if pid_alive(pid):
            return f"failed: {exc}"
    # Le verdict se mesure sur le pid, pas sur le rc de l'outil de kill :
    # taskkill rend nonzero pour un processus deja mort entre-temps.
    for _ in range(20):  # <=2 s : l'urgence n'attend pas la reap lente
        if not pid_alive(pid):
            return "killed"
        time.sleep(0.1)
    return "failed: pid survit au kill" if pid_alive(pid) else "killed"


def _classify_state_dir(directory: Path) -> dict:
    """Partitionne un state dir (runs/trees/queue) par peremption : vivant
    (notre host, pid vivant — du travail ACTIF, rien a recuperer), mort
    (notre host, pid mort — recuperable), etranger (host different, JAMAIS
    touche), illisible (rien d'attribuable, jamais retire)."""
    live, dead, foreign, unreadable = [], [], [], []
    try:
        paths = sorted(directory.glob("*.json"))
    except OSError:
        paths = []
    for path in paths:
        record = read_run(path)
        if not record:
            unreadable.append(path.stem)
        elif record.get("host") != host_id():
            foreign.append(path.stem)
        elif pid_alive(int(record.get("pid") or -1)):
            live.append(path.stem)
        else:
            dead.append(path.stem)
    return {"live": live, "dead": dead, "foreign": foreign,
            "unreadable": unreadable}


def _sweep_stale_queue() -> list[str]:
    """Retire les entrants de file morts sur CE host. Semantique extraite
    de queue_enter (memes regles de peremption), pour que la recuperation
    apres crash couvre les TROIS familles d'etat et pas deux."""
    swept = []
    for path, entry in queue_entries():
        if entry.get("host") == host_id() and not pid_alive(
            int(entry.get("pid") or -1)
        ):
            try:
                path.unlink()
                swept.append(path.stem)
                journal.balaye(state_dir(), path.stem, entry, "queue")
            except OSError:
                pass
    return swept


def recover(confirm: bool, as_json: bool) -> int:
    """Case 8 volet 2b — recuperation apres crash du superviseur.

    Le confinement fait deja mourir l'arbre avec le superviseur (Job
    Object kill-on-close sous Windows ; scope/setsid sous POSIX) : ce qui
    survit a un crash, c'est l'ETAT — run records, leases d'arbre et
    entrees de file dont le pid est mort. `recover` rend cet etat residuel
    visible (defaut = inspect), puis le balaie sur --yes en REUTILISANT
    les balayages existants — la recuperation n'invente pas une seconde
    semantique de peremption. Un item d'un host etranger n'est jamais
    touche (pids non comparables entre namespaces). Le code de retour est
    EXIT_OK dans tous les cas : comme doctor, le verdict vit dans la
    sortie, pas dans le rc."""
    families = {
        "runs": _classify_state_dir(runs_dir()),
        "tree_leases": _classify_state_dir(trees_dir()),
        "queue": _classify_state_dir(queue_dir()),
    }
    swept: dict[str, list[str]] = {}
    if confirm:
        swept = {
            "runs": sweep_stale_runs(),
            "tree_leases": sweep_stale_tree_leases(),
            "queue": _sweep_stale_queue(),
        }
    payload = {
        "action": "recover",
        "mode": "act" if confirm else "inspect",
        "host": host_id(),
        "stale" if not confirm else "swept": {
            name: (fam["dead"] if not confirm else swept.get(name, []))
            for name, fam in families.items()
        },
        "live": {k: v["live"] for k, v in families.items()},
        "skipped_foreign_host": {
            k: v["foreign"] for k, v in families.items()
        },
        "unreadable": {k: v["unreadable"] for k, v in families.items()},
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        mode = "BALAYAGE" if confirm else "INSPECTION (ajouter --yes pour agir)"
        print(f"recover [{mode}] host={host_id()}")
        for name, fam in families.items():
            stale = swept.get(name, fam["dead"])
            print(f"  {name}: {len(fam['live'])} vivant(s), "
                  f"{len(stale)} "
                  f"{'balaye(s)' if confirm else 'recuperable(s)'}, "
                  f"{len(fam['foreign'])} etranger(s) (jamais touches), "
                  f"{len(fam['unreadable'])} illisible(s)")
            for sid in stale:
                print(f"    {'balaie' if confirm else 'stale'} : {sid}")
            for fid in fam["foreign"]:
                print(f"    etranger : {fid} -- JAMAIS touche")
            for uid in fam["unreadable"]:
                print(f"    illisible : {uid} -- conserve (rien a attribuer)")
    return EXIT_OK


def emergency_stop(run_ids: list[str], confirm: bool, as_json: bool) -> int:
    """Case 8 volet 2a — arret d'urgence des runs possedes par l'organe.

    Defaut = INSPECT : lister ce qui serait arrete, ne rien tuer. L'action
    exige --yes. Un run d'un host etranger n'est JAMAIS tue ni retire (pids
    non comparables entre namespaces, cf sweep_stale_runs) : il est liste et
    saute. Les records de runs deja morts sont retires seulement en mode
    action — inspect reste lecture seule comme doctor."""
    our_host = host_id()
    paths = sorted(runs_dir().glob("*.json"))
    if run_ids:
        wanted = {f"{r}.json" for r in run_ids}
        unknown = [r for r in run_ids if not (runs_dir() / f"{r}.json").exists()]
        paths = [p for p in paths if p.name in wanted]
    else:
        unknown = []

    to_stop, dead, foreign = [], [], []
    for path in paths:
        record = read_run(path)
        if not record:
            dead.append({"run": path.stem, "pid": None,
                         "note": "record illisible"})
            continue
        entry = {
            "run": path.stem,
            "pid": record.get("pid"),
            "pid_birth": record.get("pid_birth"),
            "cmd": record.get("cmd"),
            "caller": record.get("caller"),
            "started_utc": record.get("started_utc"),
        }
        if record.get("host") != our_host:
            foreign.append({**entry, "host": record.get("host")})
        elif pid_alive(record.get("pid") or 0):
            to_stop.append(entry)
        else:
            dead.append(entry)

    stopped, failed = [], []
    if confirm:
        for entry in to_stop:
            if not _attribue(entry["pid"], entry.get("pid_birth")):
                # PID recycle : le pid enregistre n'est plus notre processus.
                # On ne le touche pas, et on ANNONCE le refus (fail-closed).
                failed.append({**entry, "error":
                               "pid non attribue (naissance differente)"})
                continue
            outcome = _kill_run_tree(entry["pid"])
            if outcome == "killed":
                # Le superviseur vivant retirera lui-meme son record ; le
                # retirer ici aussi est idempotent et couvre le superviseur
                # mort (scenario recuperation). Double unlink = sans effet.
                _remove_run_record(entry["run"])
                stopped.append(entry)
            elif outcome == "already_dead":
                _remove_run_record(entry["run"])
                dead.append(entry)
            else:
                failed.append({**entry, "error": outcome})
        for entry in dead:
            # Un record illisible ne se retire pas a l'aveugle : sans pid ni
            # host lisibles, on ne peut rien lui attribuer — il est rapporte.
            if "note" not in entry:
                _remove_run_record(entry["run"])

    payload = {
        "action": "stop",
        "mode": "act" if confirm else "inspect",
        "host": our_host,
        "would_stop": [e["run"] for e in to_stop] if not confirm else [],
        "stopped": [e["run"] for e in stopped],
        "already_dead": [
            {"run": e["run"], "pid": e.get("pid"),
             **({"note": e["note"]} if "note" in e else {})}
            for e in dead
        ],
        "skipped_foreign_host": foreign,
        "failed": failed,
        "unknown_runs": unknown,
    }
    if as_json:
        print(json.dumps(payload, indent=2))
    else:
        mode = "ARRET" if confirm else "INSPECTION (ajouter --yes pour agir)"
        print(f"stop [{mode}] host={our_host}")
        for e in to_stop:
            print(f"  vivant  : {e['run']} pid={e['pid']} "
                  f"caller={e.get('caller')} cmd={shlex.join(e['cmd'] or [])}")
        for e in dead:
            pid = e.get("pid")
            print(f"  mort    : {e['run']} pid={pid}"
                  + (" (record illisible)" if pid is None else ""))
        for e in foreign:
            print(f"  etranger: {e['run']} pid={e.get('pid')} "
                  f"host={e.get('host')} -- JAMAIS touche")
        for e in failed:
            print(f"  echec   : {e['run']} pid={e.get('pid')} -- {e['error']}")
        for r in unknown:
            print(f"  inconnu : {r} (aucun run record de ce nom)")
        if confirm:
            print(f"resultat: {len(stopped)} arrete(s), {len(dead)} record(s) "
                  f"retire(s), {len(failed)} echec(s)")
        else:
            print(f"a arreter sous --yes : {len(to_stop)}")
    if failed:
        return EXIT_CHILD
    if unknown:
        # Un run record inconnu est une demande refusee (operateur), pas un
        # echec de la commande enfant : le code stable 1 reste reserve a
        # l'echec d'arret d'un run reel.
        return EXIT_REFUSED
    return EXIT_OK


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Organe d'execution Lean confine : admission machine-wide (T1/T2), "
            "backend epingle par lake premier-ecrivain (T3), See #15666"
        )
    )
    sub = parser.add_subparsers(dest="action")

    p_run = sub.add_parser("run", help="Executer une commande lean/lake confinee")
    p_run.add_argument("--timeout", type=float, default=None,
                       help="Timeout en secondes (l'arbre entier meurt)")
    p_run.add_argument("--cap", type=int, default=None,
                       help="Cap machine-wide pour CE run uniquement")
    p_run.add_argument("--budget", type=int, default=None,
                       help="Budget lean/lake max de ce run")
    p_run.add_argument("--wait", type=float, default=0.0,
                       help="Attente bornee (s) en file si cap/arbre occupes ;"
                            " 0 = refus immediat")
    p_run.add_argument("--caller", default=None,
                       help="Identite appelant/lane enregistree dans le lease")
    p_run.add_argument("--backend", default="auto",
                       choices=("auto", "native", "wsl"),
                       help="Backend lake : auto = epingle du lake sinon "
                            "defaut mesure ; changer d'epinglage exige "
                            "--repin ET un cache purge")
    p_run.add_argument("--repin", action="store_true",
                       help="Re-epingler le lake vers --backend ; refuse si "
                            ".lake/build existe encore (l'organe ne purge "
                            "JAMAIS lui-meme)")
    p_run.add_argument("--json", action="store_true",
                       help="Resultat JSON sur stdout")
    p_run.add_argument("--cwd", default=None,
                       help="Repertoire de travail de l'enfant et de "
                            "recherche du lakefile (forme hote ; defaut: "
                            "cwd du processus appelant). Capacite #15666 "
                            "case 1, requise par la migration de "
                            "lean_notebook_utils.run_lake.")
    p_run.add_argument("--guest-cwd", default=None,
                       help="Repertoire de travail d'un lac RESIDENT dans "
                            "l'invite (forme POSIX, /home/<user>/<dir>). "
                            "La cle d'epinglage est cette forme : elle ne "
                            "confirme avec aucun lac natif, donc ni "
                            "--repin ni purge (#32283). Impose le backend "
                            "`wsl`.")
    p_run.add_argument("--stdout-file", default=None,
                       help="Fichier de capture du stdout de l'enfant. "
                            "Sous Windows l'enfant confine (CREATE_NO_WINDOW"
                            " + job) n'herite pas le stdout pipe du "
                            "grand-parent : sans ce fichier, sa sortie est "
                            "perdue (mesure #15666 case 1).")
    p_run.add_argument("--stderr-file", default=None,
                       help="Fichier de capture du stderr de l'enfant "
                            "(memes raisons que --stdout-file).")
    p_run.add_argument("--stdin-file", default=None,
                       help="Fichier branche sur l'entree standard de "
                            "l'enfant (mode stdin : 'lake env lean "
                            "--stdin' de lean_server lit un snippet).")
    p_run.add_argument("cmd", nargs=argparse.REMAINDER,
                       help="commande apres --")

    p_status = sub.add_parser("status", help="Population, cap, runs vivants")
    p_status.add_argument("--json", action="store_true")

    p_backends = sub.add_parser(
        "backends", help="Registre d'epinglage par lake + sondes")
    p_backends.add_argument("--json", action="store_true")

    p_dry = sub.add_parser(
        "dry-run",
        help="« Que ferait un run ? » — backend choisi, ressources mesurees, "
             "budget qui serait accorde (lecture seule, n'ecrit rien)")
    p_dry.add_argument("--backend", default="auto",
                       choices=("auto", "native", "wsl"),
                       help="Backend a simuler (auto = epingle sinon defaut)")
    p_dry.add_argument("--repin", action="store_true",
                       help="Simuler un re-epinglage : le registre n'est "
                            "JAMAIS ecrit par dry-run")
    p_dry.add_argument("--budget", type=int, default=None,
                       help="Budget lean/lake a simuler (defaut: config)")
    p_dry.add_argument("--cap", type=int, default=None,
                       help="Cap machine-wide a simuler (defaut: config)")
    p_dry.add_argument("--cwd", default=None,
                       help="Repertoire depuis lequel chercher le lakefile")
    p_dry.add_argument("--guest-cwd", default=None,
                       help="Racine d'un lac resident dans l'invite "
                            "(forme POSIX) : la cle d'epinglage est cette "
                            "forme (#32283)")
    p_dry.add_argument("--json", action="store_true")

    p_doctor = sub.add_parser(
        "doctor", help="Diagnostic de l'organe (lecture seule, ne balaie pas)")
    p_doctor.add_argument("--json", action="store_true")

    p_stop = sub.add_parser(
        "stop",
        help="Arret d'urgence des runs de CET host — defaut : inspecter "
             "seulement ; --yes pour arreter. Un run d'un host etranger "
             "n'est jamais tue")
    p_stop.add_argument("--run", action="append", default=None,
                        metavar="ID",
                        help="Limiter a ce run record (repetable)")
    p_stop.add_argument("--yes", action="store_true",
                        help="Agir : tuer les runs vivants listes et retirer "
                             "les records morts. Sans ce drapeau : inspection.")
    p_stop.add_argument("--json", action="store_true")

    p_rec = sub.add_parser(
        "recover",
        help="Recuperation apres crash du superviseur — etat residuel "
             "(runs morts, leases perimes, file) : defaut inspecter, "
             "--yes pour balayer. Un item d'un host etranger n'est "
             "jamais touche")
    p_rec.add_argument("--yes", action="store_true",
                       help="Agir : balayer l'etat residuel de CET host "
                            "(les balayages existants, pas une seconde "
                            "semantique).")
    p_rec.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    try:
        if args.action == "status":
            return status(as_json=args.json)
        if args.action == "backends":
            return backends_report(as_json=args.json)
        if args.action == "dry-run":
            return dry_run(
                requested=args.backend, repin=args.repin, budget=args.budget,
                cap=args.cap, cwd=args.cwd, guest_cwd=args.guest_cwd,
                as_json=args.json,
            )
        if args.action == "doctor":
            return doctor(as_json=args.json)
        if args.action == "stop":
            return emergency_stop(
                run_ids=args.run or [], confirm=args.yes, as_json=args.json,
            )
        if args.action == "recover":
            return recover(confirm=args.yes, as_json=args.json)
        if args.action == "run":
            cmd = args.cmd
            if cmd and cmd[0] == "--":
                cmd = cmd[1:]
            if not cmd:
                parser.error("run: commande requise (run -- lake build ...)")
            return run_command(
                cmd, timeout_s=args.timeout, cap_override=args.cap,
                budget_override=args.budget, as_json=args.json,
                wait_s=args.wait, caller=args.caller,
                backend=args.backend, repin=args.repin, cwd=args.cwd,
                guest_cwd=args.guest_cwd,
                stdout_file=args.stdout_file, stderr_file=args.stderr_file,
                stdin_file=args.stdin_file,
            )
    except Exception as exc:  # l'organe echoue visiblement, jamais en trace
        print(f"[lean_exec] internal error: {exc}", file=sys.stderr)
        return EXIT_INTERNAL
    parser.print_help()
    return EXIT_INTERNAL


if __name__ == "__main__":
    sys.exit(main())
