#!/usr/bin/env python3
"""La preuve d'appartenance d'un pid a un run (`lean_exec_pids.py`).

Ce module est **pur** : il ne lit aucun etat de l'organe, ne prend aucun
verrou, ne fait aucun effet de bord. Il ne repond qu'a une question :

    ce pid est-il celui de MON run ?

La question n'a pas de reponse par le pid seul. Un pid est **recycle** --
le systeme l'attribue a un autre processus quand le premier meurt. Un
nettoyage guide par le seul pid tuerait alors un processus stranger, et rien
dans le journal ne le dirait (#31773, point 3). La preuve d'appartenance est
le couple **(pid, naissance)** : l'instant de creation du processus.

Trois sources de naissance, dans l'ordre de precision :

- Windows : ``GetProcessTimes`` (FILETIME de creation, ~100 ns) ;
- Linux : ``/proc/<pid>/stat``, champ 22 (``starttime``, ticks depuis le
  boot) -- la naissance est le boot plus les ticks (~10 ms) ;
- POSIX sans procfs : ``ps -o lstart=`` (resolution d'une seconde).

Quand la mesure est impossible, le module ne pretend rien : il rend
``None``. L'appelant decide, et les deux decisions par defaut ne se valent
pas, parce que les deux risques ne se valent pas :

- une **tuee** sans preuve ne se fait pas (fail-closed) ;
- un **filtre** de descendants ne retire un pid que sur une PREUVE de
  recyclage -- une absence de mesure ne retire personne.

Fonctions pures : elles se testent sans Windows, sans Lake et sans
toolchain.
"""
from __future__ import annotations

import ctypes
import os
import subprocess
from datetime import datetime, timezone

#: Tolerance de comparaison des naissances (secondes). Elle absorbe la
#: resolution d'une seconde du repli ``ps -o lstart=`` ; les sources
#: precises (``GetProcessTimes``, ``/proc``) sont exactes et n'en ont pas
#: besoin.
TOLERANCE_S = 1.0

#: Decalage entre l'epoch Windows (1601-01-01) et l'epoch Unix (1970-01-01).
_EPOCH_FILETIME = 11644473600.0

#: `PROCESS_QUERY_LIMITED_INFORMATION` (winbase.h) -- le droit minimal pour
#: lire les temps d'un processus sans le perturber.
_PROCESS_QUERY_LIMITED_INFORMATION = 0x1000

#: Le prototype Win32 est declare une fois : un handle est un POINTEUR, et
#: le `restype` par defaut de ctypes (`c_int`) le tronque sur une adresse
#: 64 bits -- le handle rendu ne serait plus celui demande.
_K32 = None


def _k32():
    global _K32
    if _K32 is None:
        lib = ctypes.WinDLL("kernel32", use_last_error=True)
        lib.OpenProcess.restype = ctypes.c_void_p
        lib.OpenProcess.argtypes = [
            ctypes.c_ulong, ctypes.c_int, ctypes.c_ulong]
        lib.GetProcessTimes.restype = ctypes.c_int
        lib.GetProcessTimes.argtypes = [ctypes.c_void_p] * 5
        lib.CloseHandle.restype = ctypes.c_int
        lib.CloseHandle.argtypes = [ctypes.c_void_p]
        _K32 = lib
    return _K32


def _birth_windows(pid: int) -> float | None:
    """Instant de creation Windows (epoch Unix, secondes)."""
    lib = _k32()
    handle = lib.OpenProcess(_PROCESS_QUERY_LIMITED_INFORMATION, False, pid)
    if not handle:
        return None
    try:
        creation = ctypes.c_ulonglong()
        sortie = ctypes.c_ulonglong()
        noyau = ctypes.c_ulonglong()
        utilisateur = ctypes.c_ulonglong()
        ok = lib.GetProcessTimes(
            handle, ctypes.byref(creation), ctypes.byref(sortie),
            ctypes.byref(noyau), ctypes.byref(utilisateur))
        if not ok:
            return None
        return creation.value / 1e7 - _EPOCH_FILETIME
    finally:
        lib.CloseHandle(handle)


def _boot_time() -> float | None:
    """Instant de boot de l'hote (epoch), lu dans ``/proc/stat``."""
    try:
        with open("/proc/stat", encoding="utf-8", errors="replace") as fh:
            for ligne in fh:
                if ligne.startswith("btime "):
                    return float(ligne.split()[1])
    except (OSError, ValueError, IndexError):
        return None
    return None


def _birth_procfs(pid: int) -> float | None:
    """Instant de creation Linux, lu dans ``/proc/<pid>/stat``."""
    try:
        with open(f"/proc/{pid}/stat", encoding="utf-8", errors="replace") as fh:
            contenu = fh.read()
    except OSError:
        return None
    ferme = contenu.rfind(")")
    if ferme < 0:
        return None
    champs = contenu[ferme + 2:].split()
    # Le champ 22 (`starttime`) est le 20e apres l'etat (champ 3) : le nom
    # du processus peut contenir des espaces et des parentheses, l'ancre est
    # donc la DERNIERE parenthese fermante.
    if len(champs) < 20:
        return None
    try:
        ticks = int(champs[19])
    except ValueError:
        return None
    boot = _boot_time()
    if boot is None:
        return None
    try:
        hz = os.sysconf("SC_CLK_TCK")
    except (AttributeError, ValueError, OSError):
        return None
    return boot + ticks / hz


def _birth_ps(pid: int) -> float | None:
    """Instant de creation POSIX sans procfs (``ps -o lstart=``)."""
    try:
        out = subprocess.run(
            ["ps", "-o", "lstart=", "-p", str(pid)],
            capture_output=True, text=True, timeout=10,
            encoding="utf-8", errors="replace",
        )
    except (OSError, subprocess.SubprocessError):
        return None
    ligne = out.stdout.strip()
    if not ligne:
        return None
    try:
        return datetime.strptime(ligne, "%a %b %d %H:%M:%S %Y").replace(
            tzinfo=timezone.utc).timestamp()
    except ValueError:
        return None


def birth(pid: int) -> float | None:
    """Instant de creation d'un processus (epoch Unix, secondes).

    Rend ``None`` quand la mesure est impossible (pid inexistant, privilege
    insuffisant, procfs absent) : **aucune preuve** n'est alors produite, et
    l'appelant en decide -- voir `meme_processus`.
    """
    if pid <= 0:
        return None
    if os.name == "nt":
        return _birth_windows(pid)
    mesure = _birth_procfs(pid)
    return mesure if mesure is not None else _birth_ps(pid)


def meme_processus(pid: int, naissance: float | None, *,
                   strict: bool = False) -> bool:
    """Le pid porte-t-il la naissance attendue ?

    ``naissance`` a ``None`` = AUCUNE reference : le pid est accepte (rien
    ne peut etre exclu). Sinon le pid n'est accepte que si sa naissance est
    compatible -- un pid **recycle** a une naissance differente.

    ``strict`` decide du cas ou la mesure est IMPOSSIBLE : en mode strict
    (une tuee), on refuse -- pas de preuve, pas d'effet ; en mode lax (un
    filtre de descendants), on accepte -- on ne retire un pid que sur une
    preuve.
    """
    if naissance is None:
        return True
    mesure = birth(pid)
    if mesure is None:
        return not strict
    return abs(mesure - naissance) <= TOLERANCE_S


def posterieur(pid: int, naissance: float | None) -> bool:
    """Le pid est-il nes APRES la naissance de reference ?

    Une mesure impossible n'exclut personne : seule une preuve de recyclage
    (une naissance mesurable et ANTERIEURE a la reference) retire un pid.
    """
    if naissance is None:
        return True
    mesure = birth(pid)
    if mesure is None:
        return True
    return mesure >= naissance - TOLERANCE_S


def attribues(pids, naissance: float | None) -> set[int]:
    """Les pids attribuables a un run : ceux nes apres sa racine.

    Sans reference de naissance, tous les pids sont attribuables -- on ne
    retire jamais un pid sur une absence de mesure.
    """
    if naissance is None:
        return set(pids)
    return {p for p in pids if posterieur(p, naissance)}
