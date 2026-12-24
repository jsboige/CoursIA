#!/usr/bin/env python3
"""Organe d'hygiene de session — rend VISIBLE la derive quotidienne d'un arbre de travail.

Pourquoi cet organe existe
--------------------------
Le geste est deja prescrit (skill ``/coordinate`` phase 2.0 : « revenir sur main, pull,
submodules »). Il n'a pourtant pas ete fait pendant des jours sur ai-01, et la raison est
mesurable : ``git checkout main`` **echouait en silence** parce qu'un worktree residuel
detenait ``main``. L'arbre est donc reste parke sur une branche de feature, et l'organe B.0
qu'on y lancait avait 437 lignes de moins que celui de ``main`` — assez pour inverser des
verdicts de merge.

Ajouter une ligne de prose disant « pense a revenir sur main » n'aurait rien change : la
consigne existait. Ce qui manquait etait un **signal d'echec**. C'est ce que rend ce script.

Il ne repare rien tout seul : il mesure, il nomme, et il rend un code de sortie.

Usage
-----
    python scripts/coordination/session_hygiene.py             # rapport humain
    python scripts/coordination/session_hygiene.py --json      # sortie structuree
    python scripts/coordination/session_hygiene.py --quiet     # seulement RED et AMBER

Codes de sortie : 0 = rien de rouge · 1 = au moins un RED · 2 = erreur d'execution.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Callable

# #26364 (tranche T7) : la COUCHE DE CONTROLE (la FORME des constats de
# branche, de worktrees, d'organe planifie et de verrou de lane) sort dans
# `scripts/coordination/session_hygiene_checks.py` : l'organe ne doit pas
# grossir (cliquet de taille `scripts/ci/script_size_ceilings.d/`). Le module
# est PUR : il ne parle ni au disque, ni a git, ni a l'horloge -- l'organe
# mesure, le module decide.
#
# Le module est un VOISIN : l'organe doit rester importable meme charge
# seul (un `spec_from_file_location` dans les tests). Son dossier rejoint
# donc le `sys.path` avant l'import.
_COORDINATION_DIR = Path(__file__).resolve().parent
if str(_COORDINATION_DIR) not in sys.path:
    sys.path.insert(0, str(_COORDINATION_DIR))

import session_hygiene_checks as lib_checks  # noqa: E402

# #33023 : la reconnaissance d'une PASSATION RENDUE (une session qui a rendu
# la main laisse un processus vivant derriere elle) est elle aussi une
# decision de FORME, prise dans un module PUR : l'organe mesure les fiches de
# passation, les transcripts et l'horloge, le module decide si la passation
# est etablie.
import session_hygiene_passation as lib_passation  # noqa: E402

# #25510 : meme partage pour l'entretien automatique de git.
import session_hygiene_entretien as lib_entretien  # noqa: E402

# Les noms extraits restent ACCESSIBLES depuis l'organe : son espace de noms
# ne change pas, seul le lieu de la DECISION change. Ils sont importes, pas
# recopies : une seule implementation, une seule verite.
from session_hygiene_checks import (  # noqa: E402
    AMBER,
    Check,
    GREEN,
    RED,
    SILENT_INTERVALS,
    _CONSECUTIVE_FAILURES,
    _HEARTBEAT_ELAPSED,
    _JOURNAL_FAILURE_WORDS,
    _JOURNAL_TAIL_LINES,
    _PASS_LONG_S,
    _PASS_STUCK_S,
    _RUN_END_RC,
    _STARTUP_FAILURE,
    journal_verdict as _journal_verdict,
    pass_elapsed_s as _pass_elapsed_s,
    premiere_ligne as _premiere_ligne,
)

# #32481 : le journal de `merge_ready` peut etre **tourne** (archive compressee).
# La queue est donc lue par le module de rotation, qui parcourt les pieces --
# sinon un journal frais apres rotation se lirait comme un organe muet, ce qui
# est un **faux rouge** de vivacite.
from merge_ready_journal import journal_tail  # noqa: E402

# Motifs de noms de fichiers qui portent typiquement un secret. On ne lit JAMAIS la valeur :
# un secret ne s'imprime pas pour prouver qu'il est la.
SECRET_NAME_PATTERNS = [
    re.compile(r"(^|/)\.env($|[.\-])", re.IGNORECASE),
    re.compile(r"\.env\.(bak|sav|backup|old|orig)", re.IGNORECASE),
    re.compile(r"(^|/)(id_rsa|id_ed25519|.*\.pem|.*\.p12|.*\.pfx)$", re.IGNORECASE),
    re.compile(r"(secrets?|credentials?|token)s?\.(json|ya?ml|txt|ini)$", re.IGNORECASE),
]

# Chemins d'organes dont une divergence vs origin/main fausse une mesure publiee.
ORGAN_PATHS = [
    "scripts/check_unaddressed_nits.py",
    "scripts/check_lane_claim.py",
    "scripts/pick_idle_grain.py",
]

# Organes planifies LOCAUX (#17748). Une tache Windows survit a la disparition de son
# siege : mesure du 2026-09-25, le worktree D:\CoursIA\.tmp\wt-merge-ready purge, la
# tache `merge_ready` s'est declenchee toutes les 20 min avec LastTaskResult=2 -- python
# ne trouvait plus le script -- sans ecrire une ligne de journal. 2 h 20 sans merge
# automatique, et rien ne rougissait : la tache etait « prete », le journal se taisait.
# (nom, dossier d'etat sous %LOCALAPPDATA%\CoursIA, intervalle nominal en minutes)
SCHEDULED_ORGANS = [
    ("merge_ready", "merge_ready", 20),
]

#: Sieges CONNUS par organe planifie, du siege courant a l'ancien.
#:
#: Le siege de `merge_ready` a change de place le 24/12 (#34120) : il est
#: passe de la racine du disque (`D:\CoursIA-wt-merge-ready`) au scratch du
#: clone principal (`D:\CoursIA\.tmp\wt-merge-ready`). La tache planifiee
#: vise encore l'ancien siege jusqu'a sa reinstallation -- l'organe LIT le
#: siege que nomme le lanceur (le lieu reel), donc il accepte les DEUX.
#:
#: Cette liste ne sert qu'a NOMMER l'autre emplacement quand le siege
#: nomme manque : le siege s'est deplace, il n'a pas disparu, et le verdict
#: doit le dire au lieu de laisser croire a une disparition.
SIEGES_CONNUS = {
    "merge_ready": (
        Path(r"D:\CoursIA\.tmp\wt-merge-ready"),
        Path(r"D:\CoursIA-wt-merge-ready"),
    ),
}

# Journal de TRAVAIL par organe : la source qui avance a chaque unite de travail
# (pour merge_ready, un verdict par PR evaluee, vide et flush a chaque ligne).
#
# Pourquoi il faut le lire en plus du log de lancement : le lanceur ouvre le log
# du jour et y redirige la sortie de l'organe, mais cette sortie est BUFFERISEE
# cote enfant -- le mtime du log se fige donc des le debut du tir et ne bouge
# plus tant que le tir dure. Mesure du 22/11 sur merge_ready : log fige a 07:03
# (tir lance a 06:56, encore en cours a 11:32) et journal de travail ecrit a
# 11:32 ; l'organe annonçait « journal muet depuis 269 min » alors qu'il
# evaluait 236 PR. Un ROUGE de vivacite ne vaut que si AUCUNE source ne bouge.
JOURNAL_TRAVAIL = {
    "merge_ready": "journal.jsonl",
}


def _age_min(now: float, path: Path) -> int:
    """Age en minutes d'une source de vivacite (mtime). Entier, jamais negatif.

    L'organe MESURE le mtime du fichier, le module pur DECIDE de l'age.
    """
    return lib_checks.age_min(now, path.stat().st_mtime)


def _journal_tail(path: Path, limit: int = _JOURNAL_TAIL_LINES) -> list[str]:
    """Dernieres lignes non vides du journal (lecture bornee : 8 Ko suffisent).

    Le journal peut etre **tourne** (#32481) : le fichier courant ne porte
    alors que les dernieres lignes et l'archive compressee porte le reste.
    La queue est donc lue **par pieces**, de la plus recente a la plus
    ancienne, et l'on s'arrete des que la queue est completee -- sans quoi
    un journal vide (frais apres une rotation) se lirait comme un organe
    muet, ce qui est un **faux rouge**.
    """
    return journal_tail(path, limit=limit)


def git(*args: str, cwd: Path | None = None) -> str:
    """Lance git et rend stdout strippe. Une commande qui echoue rend une chaine vide."""
    try:
        out = subprocess.run(
            ["git", *args],
            cwd=cwd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
    except (OSError, subprocess.SubprocessError):
        return ""
    return out.stdout.strip() if out.returncode == 0 else ""


def git_rc(*args: str, cwd: Path | None = None) -> tuple[int, str, str]:
    """git + code retour + stderr : pour les mesures ou l'ECHEC doit se distinguer du VIDE.

    Le helper ``git()`` rend une chaine vide dans les deux cas, ce qui est juste quand
    l'absence de sortie EST le fait mesure (« pas de stash », « aucune divergence »). C'est
    faux des qu'un verdict en depend : une mesure impossible publiee comme un constat
    fabrique une accusation (nit (b) de #17496 — un ``git diff`` en erreur se lisait comme
    « la branche ne livre rien », donc « parkee sans raison »).

    Rend ``(rc, stdout strippe, stderr strippe)`` ; ``rc = -1`` quand la commande n'a pas
    pu etre lancee du tout.
    """
    try:
        out = subprocess.run(
            ["git", "-c", "core.quotePath=false", *args],
            cwd=cwd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=60,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return -1, "", str(exc)
    return out.returncode, out.stdout.strip(), out.stderr.strip()


def repo_root() -> Path:
    root = git("rev-parse", "--show-toplevel")
    if not root:
        print("session_hygiene: pas un depot git", file=sys.stderr)
        sys.exit(2)
    return Path(root)


def check_fetch(root: Path) -> list[Check]:
    """Le fetch est la premiere mesure : s'il echoue, tout ce qui suit compare a un origin/main perime.

    Le helper ``git()`` rend une chaine vide sur echec, ce qui est juste pour une lecture mais
    faux ici : un fetch rate en silence ferait afficher des verts (``behind``, ``organe:*``)
    calcules contre une reference d'hier. L'organe denonce le geste qui echoue sans le dire ;
    il ne peut pas faire la meme chose a sa premiere etape.

    Le fetch est **borne a ce qui est compare** (#29938) : l'organe ne lit qu'`origin/main`
    (lignes ``check_branch``, ``check_diff``, ``check_organes``), et un ``git fetch origin``
    sans refspec ramene **toutes** les branches du depot -- 1 038 tetes mesurees le
    2026-12-02 sur ce depot. Sur les machines lentes, la negociation de ces refs fait
    expirer le geste (120 s) et la lane tombe en ``[DEGRADED]`` avant la premiere mesure
    (po-2028:CoursIA-2, 09:23Z). On ne gagne du temps qu'en ne telechargeant que ce qui
    est mesure : la doctrine fail-closed reste inchangee, un fetch rate reste ROUGE.
    """
    try:
        out = subprocess.run(
            ["git", "fetch", "origin", "main", "--quiet"],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
        rc, err = out.returncode, out.stderr.strip()
    except (OSError, subprocess.SubprocessError) as exc:
        rc, err = -1, str(exc)
    if rc == 0:
        return [Check("fetch", GREEN, "origin/main a jour")]
    first = err.splitlines()[0][:160] if err else f"rc={rc}"
    return [
        Check(
            "fetch",
            RED,
            f"git fetch origin main a echoue ({first}) : chaque mesure ci-dessous compare a un "
            "origin/main perime, un vert n'y vaut rien",
            fix="retablir le reseau ou le credential, puis relancer",
        )
    ]


def check_branch(root: Path) -> list[Check]:
    """Sur quelle branche est l'arbre, et de combien est-il en retard sur origin/main ?

    L'organe MESURE (git), le module pur DECIDE (la forme du constat).
    """
    branch = git("rev-parse", "--abbrev-ref", "HEAD", cwd=root) or "(detache)"
    behind = git("rev-list", "--count", "HEAD..origin/main", cwd=root)
    behind_n = int(behind) if behind.isdigit() else -1
    if lib_checks.est_sur_main(branch):
        return lib_checks.branch_findings(
            lib_checks.BranchMesure(branch=branch, behind=behind_n))
    rc_touch, touched_out, err_touch = git_rc(
        "diff", "--name-only", f"origin/main...{branch}", cwd=root)
    touches = touched_out.splitlines() if rc_touch == 0 else []
    rc_stat, delivers, err_stat = 0, "", ""
    if touches:
        rc_stat, delivers, err_stat = git_rc(
            "diff", "--stat", "origin/main", branch, "--", *touches, cwd=root)
        if rc_stat != 0:
            delivers = ""
    has_upstream = bool(git("rev-parse", "--abbrev-ref", "@{u}", cwd=root))
    unpushed = (git("log", "--oneline", "@{u}..HEAD", cwd=root)
                if has_upstream else "jamais poussee")
    return lib_checks.branch_findings(lib_checks.BranchMesure(
        branch=branch,
        behind=behind_n,
        rc_touch=rc_touch,
        touches=touches,
        err_touch=err_touch,
        rc_stat=rc_stat,
        err_stat=err_stat,
        delivers=delivers,
        has_upstream=has_upstream,
        unpushed=unpushed,
    ))


def check_main_hostage(root: Path) -> list[Check]:
    """``main`` detenu par un worktree qui n'est pas l'arbre principal = ``git checkout main`` echoue en silence.

    L'organe MESURE (git, resolution du chemin), le module pur DECIDE.
    """
    raw = git("worktree", "list", "--porcelain", cwd=root)
    entries = lib_checks.worktree_entries(raw)
    principal = Path(entries[0][0]).resolve() if entries else None
    return lib_checks.main_hostage_findings(
        entries, str(principal) if principal else None)


def check_organs(root: Path) -> list[Check]:
    """Un organe qui diverge de origin/main mesure autre chose que ce que la regle designe."""
    checks = []
    for rel in ORGAN_PATHS:
        if not (root / rel).exists():
            continue
        stat = git("diff", "--stat", "origin/main", "--", rel, cwd=root)
        if stat:
            nums = re.search(r"(\d+) insertion.*?(\d+) deletion", stat)
            delta = f"{nums.group(1)}+/{nums.group(2)}-" if nums else "diverge"
            checks.append(
                Check(
                    f"organe:{Path(rel).name}",
                    RED,
                    f"diverge de origin/main ({delta}) — toute mesure publiee avec lui "
                    f"est celle de CETTE branche, pas celle du gate",
                    f'git show origin/main:{rel} > "$SCRATCH/organ/{Path(rel).name}"',
                    {"path": rel, "delta": delta},
                )
            )
        else:
            checks.append(Check(f"organe:{Path(rel).name}", GREEN, "conforme a origin/main"))
    return checks


def check_untracked_secrets(root: Path) -> list[Check]:
    """Fichier non suivi ET non ignore dont le NOM evoque un secret = un `git add -A` du bord."""
    raw = git("status", "--porcelain", "--untracked-files=all", cwd=root)
    hits = []
    for line in raw.splitlines():
        if not line.startswith("?? "):
            continue
        path = line[3:].strip().strip('"')
        if any(p.search(path) for p in SECRET_NAME_PATTERNS):
            hits.append(path)
    if hits:
        return [
            Check(
                "secrets-non-ignores",
                RED,
                f"{len(hits)} fichier(s) non suivi(s) ET non ignore(s) au nom evocateur : "
                + ", ".join(hits[:5]),
                "ajouter le motif manquant a .gitignore (ne PAS supprimer le fichier)",
                {"paths": hits},
            )
        ]
    return [Check("secrets-non-ignores", GREEN, "aucun fichier sensible expose")]


def check_stash(root: Path) -> list[Check]:
    raw = git("stash", "list", cwd=root)
    n = len(raw.splitlines()) if raw else 0
    if n >= 3:
        return [
            Check(
                "stash",
                AMBER,
                f"{n} entrees de stash — du travail y dort peut-etre depuis des semaines",
                "git stash list --date=relative  puis trier",
                {"count": n},
            )
        ]
    return [Check("stash", GREEN, f"{n} entree(s) de stash", data={"count": n})]


def check_entretien_git(root: Path, now: float | None = None) -> list[Check]:
    """L'entretien automatique de git a-t-il encore un effet sur ce depot ?

    L'organe MESURE (le disque, l'horloge), le module pur DECIDE.
    """
    rc, chemin, erreur = git_rc("rev-parse", "--git-path", "objects", cwd=root)
    if rc != 0 or not chemin:
        return [Check("entretien-git", AMBER,
                      f"non mesurable : `git rev-parse` a echoue (rc={rc}) {erreur[:120]}",
                      "rejouer `git rev-parse --git-path objects` dans ce depot")]
    objets = Path(chemin)
    if not objets.is_absolute():
        objets = root / objets
    verrou = objets / "maintenance.lock"
    try:
        age_h = ((time.time() if now is None else now) - verrou.stat().st_mtime) / 3600
    except OSError:
        age_h = None
    packs = sum(1 for _ in (objets / "pack").glob("*.pack"))
    return lib_entretien.entretien_git_findings(lib_entretien.EntretienGitMesure(
        packs=packs, verrou=str(verrou), verrou_age_h=age_h))


def _launcher_repo(launcher: Path) -> Path | None:
    """Siege (--repo) nomme par le lanceur VBS de la tache, ou None s'il n'en nomme pas.

    L'organe LIT le lanceur, le module pur en ANALYSE le texte.
    """
    siege = lib_checks.launcher_repo(
        launcher.read_text(encoding="utf-8", errors="replace"))
    return Path(siege) if siege else None


def _siege_alternatif(nom: str, siege: Path | None) -> Path | None:
    """L'AUTRE siege connu de l'organe, s'il existe sur cette machine.

    Pendant la transition du siege (#34120), le siege nomme par le lanceur
    peut manquer alors que l'autre existe : le siege s'est DEPLACE, il n'a
    pas disparu. L'organe le dit, plutot que de nommer une disparition.
    """
    if siege is None:
        return None
    for candidat in SIEGES_CONNUS.get(nom, ()):
        if str(candidat) == str(siege):
            continue
        if candidat.exists():
            return candidat
    return None


def check_scheduled_organs(local_appdata: Path | None = None, now: float | None = None) -> list[Check]:
    """Vivacite des organes planifies installes sur CETTE machine (#17748).

    L'organe MESURE (lanceur, logs, journal de travail, horloge), le module
    pur DECIDE (la forme du constat).
    """
    if local_appdata is None:
        local_appdata = Path(os.environ.get("LOCALAPPDATA", str(Path.home() / "AppData" / "Local")))
    now = time.time() if now is None else now
    checks = []
    for name, sub, interval in SCHEDULED_ORGANS:
        state = local_appdata / "CoursIA" / sub
        launcher = state / "run_hidden.vbs"
        mesure = lib_checks.ScheduledOrganMesure(name=name, interval=interval, now=now)
        if not launcher.exists():
            checks += lib_checks.scheduled_organ_findings(mesure)
            continue
        mesure.installe = True
        repo = _launcher_repo(launcher)
        mesure.siege = str(repo) if repo is not None else None
        if repo is not None and not repo.exists():
            mesure.siege_absent = True
            # Le siege a peut-etre change de place (transition #34120) :
            # l'autre siege connu est alors nomme dans le verdict.
            alternatif = _siege_alternatif(name, repo)
            mesure.siege_alternatif = str(alternatif) if alternatif else None
            checks += lib_checks.scheduled_organ_findings(mesure)
            continue
        logs = sorted((state / "logs").glob("*.log"), key=lambda f: f.stat().st_mtime)
        last_log = logs[-1] if logs else None
        # Vivacite = la source LA PLUS RECENTE. L'organe n'est muet que si
        # TOUTES ses sources sont muettes : le log de lancement se fige
        # pendant un tir long (sortie bufferisee cote enfant), le journal de
        # travail, lui, avance a chaque verdict.
        sources: list[tuple[str, str, float]] = []
        if last_log is not None:
            sources.append(("log de lancement", str(last_log), last_log.stat().st_mtime))
        nom_journal = JOURNAL_TRAVAIL.get(name)
        if nom_journal:
            journal = state / nom_journal
            if journal.exists():
                sources.append((f"journal de travail ({nom_journal})", str(journal),
                                journal.stat().st_mtime))
        mesure.sources = sources
        mesure.log = str(last_log) if last_log is not None else ""
        mesure.lignes = _journal_tail(last_log) if last_log is not None else []
        checks += lib_checks.scheduled_organ_findings(mesure)
    return checks


# Items que ce script ne PEUT pas mesurer (ils vivent cote MCP). On les rappelle nommement
# plutot que de laisser croire qu'un vert ici vaut hygiene complete.
MANUAL_REMINDERS = [
    ("inbox", 'roosync_messages(action:"inbox", status:"unread")'),
    ("dashboards", 'roosync_dashboard(action:"list") PUIS read section:"all" sur chaque cle pertinente — ENUMERER, jamais une liste apprise'),
    ("memoires", "MEMORY.md + coordinator-handover.md : remplacer ce qui est consomme"),
    ("ledgers", "scripts/coordination/ledger/debt_ledger.py — etat des ledgers partages"),
]


# --- verrou de lane : une session par lane, VISIBLE (incident du 14/11) -----
#
# Mesure du 2026-11-14 : sur myia-po-2027:CoursIA, une seconde session de la
# meme lane a pousse un commit sur la branche d'une PR pendant que la premiere
# y travaillait. `check_lane_claim.py` traite deux sessions d'une meme lane
# comme une reprise legitime (premisse « une lane = un agent actif », #14323)
# : il ne peut pas voir ce cas. Ce verrou rend le second processus VISIBLE,
# sur cette machine, au debut du cycle. Le mecanisme d'apparition des
# doublons n'est pas etabli : l'organe ne suppose pas de cause, il mesure.

#: Le verrou vit sous `.tmp/` (ignore par git) : un fichier par depot, une
#: entree par lane -- une machine peut porter plusieurs lanes.
LANE_LOCK_NAME = ".tmp/lane-session.json"


def _pid_windows(pid: int) -> tuple[bool, float | None]:
    """(vivant, heure de creation epoch s) d'un PID sous Windows.

    Un PID qu'on ne peut pas sonder (erreur 5, processus eleve) est VIVANT :
    on ne declare jamais mort un processus qu'on n'a pas pu interroger.
    L'heure de creation defait la reutilisation de numero : le PID est rendu
    a un autre processus, l'heure de creation ne le suit pas.

    Vivance par l'etat signale du handle (``WaitForSingleObject`` 0 ms) :
    ``GetExitCodeProcess`` seul est ambigu -- STILL_ACTIVE (259) est aussi un
    code de sortie legitime, et un processus termine qui a choisi 259 serait
    classe vivant. WAIT_OBJECT_0 = handle signale = termine ; WAIT_TIMEOUT =
    vivant ; toute autre valeur (dont WAIT_FAILED) reste un vivant
    conservateur.
    """
    import ctypes
    import ctypes.wintypes as wt

    process_query_limited_information = 0x1000
    synchronize = 0x00100000
    wait_object_0 = 0x0
    wait_timeout = 0x102
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    # Signatures explicites : sans restype, ctypes echange un int 32 bits et
    # tronque un HANDLE natif 64 bits -- la cause racine du faux
    # session-double (#27363) etait un handle invalide, non une absence de
    # processus.
    k32.OpenProcess.restype = wt.HANDLE
    k32.OpenProcess.argtypes = (wt.DWORD, wt.BOOL, wt.DWORD)
    k32.WaitForSingleObject.restype = wt.DWORD
    k32.WaitForSingleObject.argtypes = (wt.HANDLE, wt.DWORD)
    k32.GetProcessTimes.restype = wt.BOOL
    k32.GetProcessTimes.argtypes = (wt.HANDLE, ctypes.POINTER(wt.FILETIME),
                                    ctypes.POINTER(wt.FILETIME),
                                    ctypes.POINTER(wt.FILETIME),
                                    ctypes.POINTER(wt.FILETIME))
    k32.CloseHandle.restype = wt.BOOL
    k32.CloseHandle.argtypes = (wt.HANDLE,)

    handle = k32.OpenProcess(process_query_limited_information | synchronize, False, pid)
    if not handle:
        # 5 = acces refuse (il vit, eleve) ; 87 = parametre invalide (absent).
        return (ctypes.get_last_error() == 5, None)
    try:
        # Un objet processus reste ouvrable apres sa terminaison tant qu'un
        # handle le reference. OpenProcess/GetProcessTimes seuls ne mesurent
        # donc PAS la vivance ; seul l'etat signale du handle la mesure.
        etat = k32.WaitForSingleObject(handle, 0)
        if etat not in (wait_object_0, wait_timeout):
            return (True, None)  # sonde incomplete : jamais une preuve de mort
        creation, exit_t, kern, user = (wt.FILETIME() for _ in range(4))
        if not k32.GetProcessTimes(handle, ctypes.byref(creation), ctypes.byref(exit_t),
                                   ctypes.byref(kern), ctypes.byref(user)):
            return (True, None)
        ticks = (creation.dwHighDateTime << 32) | creation.dwLowDateTime
        return (etat == wait_timeout, (ticks - 116444736000000000) / 1e7)
    finally:
        k32.CloseHandle(handle)


def _pid_posix(pid: int) -> tuple[bool, float | None]:
    """(vivant, None) sous POSIX : os.kill(pid, 0) comme sonde, jamais comme signal."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return (False, None)
    except PermissionError:
        return (True, None)
    except OSError:
        return (True, None)  # insondable n'est pas mort
    return (True, None)


def pid_etat(pid: int) -> tuple[bool, float | None]:
    """(vivant, heure de creation epoch s) d'un PID ; robuste a un PID mort."""
    if not isinstance(pid, int) or pid <= 0:
        return (False, None)
    if os.name == "nt":
        try:
            return _pid_windows(pid)
        except OSError:
            return (True, None)  # echec de sonde : pas une preuve de mort
    return _pid_posix(pid)


# --- processus de session : le PID du harnais, pas celui du script ----------
#
# `os.getpid()` designe le processus de CE script, qui vit le temps d'une
# commande : l'enregistrer rend le verrou inerte (review 5908186749, #26634).
# Le porteur d'une lane est le processus de session du harnais
# (`claude.exe`/`claude`, ou le `node` qui l'heberge) : on remonte la chaine
# des parents jusqu'a lui. Aucun ancetre reconnu = mesure impossible, jamais
# un vert (meme doctrine que `check_fetch`).

MAX_ANCETRE_SAUTS = 32
_CLAUDE_NOM = re.compile(r"^claude", re.IGNORECASE)
_NODE_NOM = re.compile(r"^node", re.IGNORECASE)


def _table_processus_windows() -> dict[int, tuple[int, str]]:
    """pid -> (ppid, nom d'image) par `CreateToolhelp32Snapshot` (ctypes seul).

    Aucune dependance externe, aucun sous-processus PowerShell : le harnais
    interdit les deux pour une mesure faite a chaque debut de cycle.
    """
    import ctypes
    import ctypes.wintypes as wt

    th32cs_snapprocess = 0x00000002
    invalid_handle = ctypes.c_void_p(-1).value

    class ProcessEntry32W(ctypes.Structure):
        _fields_ = [
            ("dwSize", wt.DWORD),
            ("cntUsage", wt.DWORD),
            ("th32ProcessID", wt.DWORD),
            ("th32DefaultHeapID", ctypes.c_size_t),
            ("th32ModuleID", wt.DWORD),
            ("cntThreads", wt.DWORD),
            ("th32ParentProcessID", wt.DWORD),
            ("pcPriClassBase", ctypes.c_long),
            ("dwFlags", wt.DWORD),
            ("szExeFile", ctypes.c_wchar * 260),
        ]

    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.CreateToolhelp32Snapshot.argtypes = [wt.DWORD, wt.DWORD]
    k32.CreateToolhelp32Snapshot.restype = wt.HANDLE
    k32.Process32FirstW.argtypes = [wt.HANDLE, ctypes.POINTER(ProcessEntry32W)]
    k32.Process32FirstW.restype = wt.BOOL
    k32.Process32NextW.argtypes = [wt.HANDLE, ctypes.POINTER(ProcessEntry32W)]
    k32.Process32NextW.restype = wt.BOOL
    k32.CloseHandle.argtypes = [wt.HANDLE]
    k32.CloseHandle.restype = wt.BOOL

    snapshot = k32.CreateToolhelp32Snapshot(th32cs_snapprocess, 0)
    if not snapshot or snapshot == invalid_handle:
        return {}
    table: dict[int, tuple[int, str]] = {}
    try:
        entree = ProcessEntry32W()
        entree.dwSize = ctypes.sizeof(ProcessEntry32W)
        if not k32.Process32FirstW(snapshot, ctypes.byref(entree)):
            return {}
        while True:
            table[int(entree.th32ProcessID)] = (
                int(entree.th32ParentProcessID), entree.szExeFile)
            if not k32.Process32NextW(snapshot, ctypes.byref(entree)):
                break
    finally:
        k32.CloseHandle(snapshot)
    return table


def _table_processus_posix() -> dict[int, tuple[int, str]]:
    """pid -> (ppid, nom) lu dans `/proc`, avec `ps -eo pid=,ppid=,comm=` en repli."""
    table: dict[int, tuple[int, str]] = {}
    proc = Path("/proc")
    if proc.is_dir():
        for dossier in proc.iterdir():
            if not dossier.name.isdigit():
                continue
            try:
                brut = (dossier / "stat").read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            try:
                # `comm` peut contenir espaces et parentheses : on prend la
                # DERNIERE parenthese fermante, puis les champs qui suivent.
                gauche = brut.index("(")
                droite = brut.rindex(")")
                pid = int(brut[:gauche])
                nom = brut[gauche + 1:droite]
                champs = brut[droite + 2:].split()
                table[pid] = (int(champs[1]), nom)  # champs[0]=etat, champs[1]=ppid
            except (ValueError, IndexError):
                continue
        if table:
            return table
    try:
        out = subprocess.run(
            ["ps", "-eo", "pid=,ppid=,comm="],
            capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=10,
        )
    except (OSError, subprocess.SubprocessError):
        return {}
    for ligne in out.stdout.splitlines():
        champs = ligne.split(None, 2)
        if len(champs) == 3 and champs[0].isdigit() and champs[1].isdigit():
            table[int(champs[0])] = (int(champs[1]), champs[2].strip())
    return table


def table_processus() -> dict[int, tuple[int, str]]:
    """Table des processus de la machine : pid -> (ppid, nom d'image)."""
    try:
        if os.name == "nt":
            return _table_processus_windows()
        return _table_processus_posix()
    except OSError:
        return {}  # table illisible = mesure impossible, jamais un faux vert


def trouver_ancetre_session(depart: int | None = None,
                            table: dict[int, tuple[int, str]] | None = None,
                            max_sauts: int = MAX_ANCETRE_SAUTS,
                            ) -> tuple[int, str] | None:
    """(pid, nom) du processus de session du harnais, au-dessus de `depart`.

    Remonte la chaine des parents (`ParentProcessId`), bornee (`max_sauts`) et
    protegee contre les cycles. Un ancetre `claude*` l'emporte sur un `node*`
    (le harnais peut tourner sous Node : `node .../claude`). `depart` lui-meme
    n'est jamais candidat : c'est le processus de CE script. Aucun ancetre
    reconnu -> None : l'appelant rend une mesure impossible, pas un vert.
    """
    if table is None:
        table = table_processus()
    pid = os.getpid() if depart is None else depart
    chaine: list[tuple[int, str]] = []
    vus = {pid}
    courant = pid
    for _ in range(max_sauts):
        entree = table.get(courant)
        if entree is None:
            break
        ppid = entree[0]
        if ppid <= 0 or ppid in vus:
            break
        vus.add(ppid)
        parent = table.get(ppid)
        chaine.append((ppid, parent[1] if parent else ""))
        if parent is None:
            break
        courant = ppid
    for motif in (_CLAUDE_NOM, _NODE_NOM):
        for anc_pid, anc_nom in chaine:
            if anc_nom and motif.match(anc_nom):
                return (anc_pid, anc_nom)
    return None


# --- le porteur muet : la session est-elle encore ecrite ? --------------------
#
# Un processus `claude.exe` VIVANT ne prouve pas qu'une session pilote encore
# la lane : l'extension VS Code cree un processus par conversation et ne tue
# pas les anciens. Le verrou designe alors un processus MUET, et la lane se
# gele sans que personne d'autre ne la pilote (#30898).
#
# Le discriminant mesure dans le fil de l'issue : le transcript de la session
# (`~/.claude/projects/<slug>/<session>.jsonl`), par sa DERNIERE ECRITURE.
# Les deux autres candidats mesures sont ecartees par la mesure :
#   - le processeur : les deux processus tournent au ralenti sous l'hote
#     d'extensions (06/12, 18:51Z-19:13Z : +8,3 s et +10,8 s) -- il ne
#     distingue pas ;
#   - le hub : il ne repond que sur le poste qui sert, et un verrou ancien
#     n'enregistre pas sa session -- l'indicateur n'est pas dans le depot.
#
# Mesures de cette machine (09/12) qui fixent la conception :
#   - le transcript NE porte ni le PID, ni l'UUID de session dans son
#     contenu ; le nom du fichier EST l'ID de session ;
#   - la ligne de commande du porteur ne porte pas d'UUID non plus (mesure
#     sur les 8 `claude.exe` de la machine) : l'attribution passe donc par le
#     champ `session` du verrou, qui doit etre REMPLI a la prise ;
#   - `CLAUDE_SESSION_ID` est vide sur ce poste, `CLAUDE_CODE_SESSION_ID`
#     porte l'ID : sans le second, le verrou s'ecrit sans session et le
#     diagnostic du muet devient impossible.

#: Silence au-dela duquel une session est consideree residuelle. Le seuil est
#: exprime en heures ; deux periodes de cron de lane (le seuil du geste
#: provisoire de la decision c0276 du 06/12) tiennent dans cette valeur.
SESSION_MUET_HEURES = 8.0

#: Racine des transcripts de session du harnais.
PROJETS_HARNESS = Path.home() / ".claude" / "projects"


def slug_projet(root: Path) -> str:
    """Slug du repertoire de transcripts associe a un chemin de projet.

    Convention MESUREE sur les repertoires reels (`measure_autoloaded_harness.py`
    : `d:\\Dev\\CoursIA-3` -> `d--Dev-CoursIA-3`) : tout caractere qui n'est ni
    alphanumerique ni `-` devient `-`, le reste du chemin est conserve tel
    quel. `abspath` et non `resolve()` : la lettre du lecteur garde sa casse
    ecrite, `resolve()` la passerait en majuscule et le slug serait introuvable.
    """
    return re.sub(r"[^A-Za-z0-9-]", "-", os.path.abspath(str(root)))


def _session_courante() -> str:
    """L'ID de session du harnais, s'il est mesurable.

    `CLAUDE_SESSION_ID` est la variable nommee par le verrou, mais elle est
    VIDE sur ce poste (mesure du 09/12) ; `CLAUDE_CODE_SESSION_ID` porte
    l'ID reel. Les deux sont lues : le verrou se remplit plutot que de rester
    muet sur l'attribution.
    """
    for nom in ("CLAUDE_SESSION_ID", "CLAUDE_CODE_SESSION_ID"):
        valeur = (os.environ.get(nom) or "").strip()
        if valeur:
            return valeur
    return ""


def _transcript(session_id: str, root: Path) -> Path | None:
    """Le transcript d'une session, s'il existe.

    Cherche dans le repertoire du projet courant, puis dans les autres
    repertoires de `~/.claude/projects` : un worktree a son propre slug, et
    le porteur d'une autre lane peut venir d'un checkout voisin.
    """
    if not session_id:
        return None
    nom = f"{session_id}.jsonl"
    candidats = [PROJETS_HARNESS / slug_projet(root) / nom]
    base = PROJETS_HARNESS
    if base.is_dir():
        candidats += [d / nom for d in sorted(base.iterdir()) if d.is_dir()]
    for candidat in candidats:
        if candidat.is_file():
            return candidat
    return None


def _dernierecriture(path: Path) -> float | None:
    """Epoch de la derniere ecriture d'un fichier, ou None si illisible."""
    try:
        return path.stat().st_mtime
    except OSError:
        return None


def _session_muette(session_id: str, root: Path, maintenant: float) -> tuple[bool, float | None]:
    """(muette, secondes de silence) pour une session.

    Non mesurable = session muette NON prouvee : le verdict reste fail-closed
    (rouge), jamais un vert par defaut. `muette` n'est vrai que sur une preuve :
    le transcript existe et son derniere ecriture date de plus de
    `SESSION_MUET_HEURES`.
    """
    transcript = _transcript(session_id, root)
    if transcript is None:
        return (False, None)
    dernier = _dernierecriture(transcript)
    if dernier is None:
        return (False, None)
    silence = max(0.0, maintenant - dernier)
    return (silence > SESSION_MUET_HEURES * 3600.0, silence)


def _fiche_passation(root: Path, lane: str) -> list[tuple[str, str, float | None]]:
    """Les fiches de passation CANDIDATES pour cette lane : (nom, texte, mtime).

    Convention de nom MESUREE sur les fiches ecrites par `/handover` :
    `memory/handover-<lane>.md`, le `:` de la lane remplace par un `-` (un
    `:` n'est pas un caractere de nom de fichier sous Windows) --
    `handover-myia-ai-01-CoursIA-2.md` pour la lane `myia-ai-01:CoursIA-2`.

    Le prefixe est AMBIGU : `myia-po-2026:CoursIA` et `myia-po-2026:CoursIA-3`
    partagent `handover-myia-po-2026-CoursIA`. La desambiguation se fait donc
    sur le CONTENU (la fiche nomme la lane ET l'ID de session du verrou) et
    elle appartient au module pur : l'organe ne filtre rien, il mesure.
    """
    slug = lane.replace(":", "-")
    candidats: list[tuple[str, str, float | None]] = []
    base = PROJETS_HARNESS
    if not base.is_dir():
        return candidats
    for dossier in sorted(base.iterdir()):
        if not dossier.is_dir():
            continue
        memoire = dossier / "memory"
        if not memoire.is_dir():
            continue
        for fiche in sorted(memoire.glob(f"handover-{slug}*.md")):
            try:
                texte = fiche.read_text(encoding="utf-8", errors="replace")
            except OSError:
                texte = ""
            candidats.append((fiche.name, texte, _dernierecriture(fiche)))
    return candidats


def _transcript_dernier(session_id: str, root: Path) -> float | None:
    """Epoch de la DERNIERE ECRITURE du transcript d'une session (None si absent)."""
    transcript = _transcript(session_id, root)
    if transcript is None:
        return None
    return _dernierecriture(transcript)


def _transcript_debut(session_id: str, root: Path) -> float | None:
    """Epoch du DEBUT d'une session : la creation de son transcript.

    Le harnais ecrit le transcript en APPEND : son `mtime` est la derniere
    ecriture, pas le debut. `st_ctime` vaut la creation sur Windows (le
    poste des lanes) et le dernier changement de metadonnees ailleurs -- dans
    les deux cas une borne inferieure de l'activite de la session, ce qui
    suffit pour la question posee ici : « le porteur a-t-il ecrit depuis que
    la session qui reprend a demarre ? ».
    """
    transcript = _transcript(session_id, root)
    if transcript is None:
        return None
    try:
        return transcript.stat().st_ctime
    except OSError:
        return None


def _prise_verrou(entree: dict) -> float | None:
    """Epoch de la PRISE du verrou : le champ `debut`, en UTC explicite."""
    debut = str(entree.get("debut") or "").strip()
    if not debut:
        return None
    try:
        moment = datetime.strptime(debut, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        return None
    return moment.replace(tzinfo=timezone.utc).timestamp()


def _lire_verrou(path: Path) -> dict:
    """Le verrou lu : dict lane -> entree ; illisible = absent (remplace plus tard)."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def _ecrire_verrou(path: Path, verrous: dict) -> None:
    """Ecriture remplacee atomiquement : deux demarrages simultanes ne se bribent pas."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f"lane-session.{os.getpid()}.new"
    tmp.write_text(json.dumps(verrous, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, path)


def _entree_verrou(pid: int, session_id: str, maintenant: float | None,
                   etat_pid=pid_etat, nom: str = "") -> dict:
    """Une entree de verrou : PID, heure de debut UTC explicite, session, machine."""
    _, creation = etat_pid(pid)
    debut = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(maintenant or time.time()))
    return {"pid": pid, "debut": debut, "debut_proc": creation,
            "session": session_id or _session_courante(),
            "proc": nom,
            "machine": os.environ.get("COMPUTERNAME")
            or os.environ.get("HOSTNAME") or ""}


def _reprendre_verrou_residuel(path: Path, verrous: dict, lane: str, pid: int,
                               session_id: str, maintenant: float | None,
                               etat_pid, nom: str) -> Path | None:
    """Reprise explicite du verrou d'une session RESIDUELLE.

    Le geste provisoire de la decision c0276 : une COPIE du verrou est
    ecrite avant toute modification (preuve de conservation), puis seule
    l'entree de CETTE lane est remplacee par celle de la session qui
    reprend. Les entrees des AUTRES lanes sont preservees.

    Aucun processus n'est arrete : le porteur residuel reste vivant, il
    ne pilote simplement plus la lane.
    """
    stamp = time.strftime("%Y%m%d%H%M%S", time.gmtime(maintenant or time.time()))
    backup = path.parent / f"{path.name}.bak-{stamp}"
    try:
        backup.write_text(json.dumps(verrous, ensure_ascii=False, indent=1),
                          encoding="utf-8")
    except OSError:
        return None  # sans copie verifiee, le verrou original reste intact
    verrous[lane] = _entree_verrou(pid, session_id, maintenant, etat_pid, nom)
    _ecrire_verrou(path, verrous)
    return backup


def check_lane_lock(root: Path, lane: str, pid: int | None = None,
                    session_id: str = "", maintenant: float | None = None,
                    etat_pid=pid_etat,
                    session_proc: Callable[[], tuple[int, str] | None] | None = None,
                    table_proc: Callable[[], dict[int, tuple[int, str]]] | None = table_processus,
                    reprendre: bool = False,
                    ) -> list[Check]:
    """Verrou de lane : un second processus VIVANT sous la meme lane, sur ce depot.

    Pose `<repo>/.tmp/lane-session.json` et le lit d'abord. Le PID enregistre
    est celui du **processus de session du harnais** (`session_proc`, par
    defaut `trouver_ancetre_session`), jamais `os.getpid()` : ce script meurt
    a la fin de sa commande, et un PID de script mort a chaque cycle rendait le
    verrou inerte (review 5908186749, #26634). Un PID de session vivant
    different du mien est un constat **AMBER** nomme `session-double` : une
    session enregistree non vide qui differe de la mienne est dite
    explicitement dans le detail. Aucun
    ancetre de session trouve = AMBER « non mesurable », sans ecriture.

    Deux sessions d'une meme lane sont indiscernables pour le protocole de
    claim (#14323). Depuis #33188, le doublon VIVANT est une INFORMATION : le
    verrou est sauvegarde (copie `.bak-<stamp>`), remplace par l'entree de
    cette session, et la session CONTINUE. Un doute de role ne fait jamais
    supprimer un cron -- le doublon se traite par coordination (`CronList`
    dans la session qui le porte), pas par un gel de la production. Robuste a
    un PID mort (reprise silencieuse du verrou) et, sous
    Windows, a la reutilisation du numero (l'heure de creation ne suit pas le
    numero). Les entrees des AUTRES lanes du depot sont preservees.

    L'organe MESURE (verrou, PID, transcript, horloge) et ECRIT (la pose, la
    reprise) ; le module pur DECIDE (la forme du constat, et l'action a
    faire).
    """
    if pid is not None:
        mon_pid, mon_nom = pid, ""
    else:
        session_proc = session_proc or trouver_ancetre_session
        trouve = session_proc()
        if not trouve:
            # Fail-closed : sans ancetre de session, on ne sait pas QUI porte la
            # lane. Ce n'est pas un vert, et on n'ecrit aucun verrou qui aurait
            # l'air valide.
            return lib_checks.lane_lock_non_mesurable(lane)
        mon_pid, mon_nom = trouve
    ma_session = session_id or _session_courante()
    path = root / LANE_LOCK_NAME
    verrous = _lire_verrou(path)
    entree = verrous.get(lane)
    autre = entree.get("pid") if isinstance(entree, dict) else None

    mesure = lib_checks.LaneLockMesure(
        lane=lane,
        mon_pid=mon_pid,
        mon_nom=mon_nom,
        ma_session=ma_session,
        entree=entree,
        reprendre=reprendre,
        verrous_illisible=path.exists() and not verrous,
    )
    if isinstance(autre, int) and autre > 0 and autre != mon_pid:
        vivant, creation = etat_pid(autre)
        mesure.autre_vivant = vivant
        mesure.autre_creation = creation
        # Numero reutilise : le PID vit mais CE processus a demarre a une autre
        # heure que celui qui a pose le verrou -- le porteur est mort.
        # Heure de creation illisible (handle refuse, erreur 5 -- un processus
        # SYSTEM rend le PID d'un harnais mort) : le nom d'image est le second
        # discriminant (#31193), il ne se lit que dans ce cas.
        if vivant and creation is None and table_proc is not None:
            mesure.nom_vivant = str((table_proc().get(autre) or ("", ""))[1] or "")
        if lib_checks.porteur_vivant(mesure):
            sess_autre = str(entree.get("session") or "").strip()
            muette, silence = _session_muette(sess_autre, root, maintenant or time.time())
            mesure.muette = muette
            mesure.silence_s = silence
            # #33023 : la PASSATION RENDUE. L'organe MESURE (fiches de
            # passation, transcripts, prise du verrou), le module pur DECIDE.
            etablie, raison, fiche = lib_passation.passation_etablie(
                lib_passation.PassationMesure(
                    lane=lane,
                    session_verrou=sess_autre,
                    fiches=_fiche_passation(root, lane),
                    prise=_prise_verrou(entree),
                    transcript_dernier=_transcript_dernier(sess_autre, root),
                    reprise_debut=_transcript_debut(ma_session, root),
                ))
            mesure.passation = etablie
            mesure.passation_raison = raison
            mesure.passation_fiche = fiche
    elif isinstance(entree, dict) and autre == mon_pid:
        _, creation = etat_pid(mon_pid)
        mesure.mon_creation = creation

    checks, action = lib_checks.lane_lock_findings(mesure)
    if action in (lib_checks.REPRENDRE_RESIDUELLE, lib_checks.REPRENDRE_PASSATION,
                  lib_checks.REPRENDRE_DOUBLE):
        # Geste provisoire de la decision c0276 (#33023 pour la passation) :
        # le verrou est RECUPERE, pas supprime -- une copie de sauvegarde est
        # ecrite AVANT.
        # #33188 : le doublon VIVANT passe par le meme geste -- une copie
        # `.bak-<stamp>` conserve l'entree precedente, l'entree de la lane est
        # remplacee par celle de cette session, et la session CONTINUE. Aucun
        # processus n'est arrete, aucun cron n'est supprime.
        nom_constat = ("session-residuelle" if action == lib_checks.REPRENDRE_RESIDUELLE
                       else "session-passation" if action == lib_checks.REPRENDRE_PASSATION
                       else "session-double")
        backup = _reprendre_verrou_residuel(path, verrous, lane, mon_pid,
                                             ma_session, maintenant, etat_pid, mon_nom)
        if backup is None:
            sess_autre = str(entree.get("session") or "").strip()
            heures = (mesure.silence_s or 0.0) / 3600.0
            return lib_checks.lane_lock_sauvegarde_impossible(lane, autre, sess_autre, heures,
                                                             nom=nom_constat)
        for c in checks:
            c.data["sauvegarde"] = str(backup)
        return checks
    if action == lib_checks.ECRIRE_ENTREE:
        verrous[lane] = _entree_verrou(mon_pid, ma_session, maintenant, etat_pid, mon_nom)
        _ecrire_verrou(path, verrous)
    return checks


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", action="store_true", help="sortie structuree")
    ap.add_argument("--quiet", action="store_true", help="n'afficher que RED et AMBER")
    ap.add_argument("--lane", default=None,
                    help="machine:workspace -- pose et verifie le verrou de session "
                         "de lane (debut de cycle)")
    ap.add_argument("--session-id", default=None,
                    help="ID de session du harnais (defaut : $CLAUDE_SESSION_ID)")
    ap.add_argument("--reprendre-verrou", action="store_true",
                    help="reprise explicite du verrou d'une session RESIDUELLE "
                         "(porteur vivant mais muet) ou d'une session qui a RENDU "
                         "LA MAIN (passation etablie, #33023) : le geste provisoire "
                         "de la decision c0276. Un doublon VIVANT, lui, est repris "
                         "sans option (#33188) : le verrou est une information, "
                         "sauvegarde puis remplace, et la session continue")
    args = ap.parse_args(argv)

    root = repo_root()

    checks: list[Check] = check_fetch(root)
    if args.lane:
        # Des le debut du cycle : un doublon vivant invalide tout ce qui suit.
        checks += check_lane_lock(root, args.lane,
                                  session_id=args.session_id or "",
                                  reprendre=args.reprendre_verrou)
    checks += check_branch(root)
    checks += check_main_hostage(root)
    checks += check_organs(root)
    checks += check_untracked_secrets(root)
    checks += check_stash(root)
    checks += check_entretien_git(root)
    checks += check_scheduled_organs()

    reds = [c for c in checks if c.level == RED]
    ambers = [c for c in checks if c.level == AMBER]

    if args.json:
        print(
            json.dumps(
                {
                    "root": str(root),
                    "red": len(reds),
                    "amber": len(ambers),
                    "checks": [
                        {"name": c.name, "level": c.level, "detail": c.detail, "fix": c.fix, **c.data}
                        for c in checks
                    ],
                    "manual": [{"item": k, "command": v} for k, v in MANUAL_REMINDERS],
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 1 if reds else 0

    glyph = {RED: "[RED]  ", AMBER: "[AMBER]", GREEN: "[ok]   "}
    for c in checks:
        if args.quiet and c.level == GREEN:
            continue
        print(f"{glyph[c.level]} {c.name}: {c.detail}")
        if c.fix and c.level != GREEN:
            print(f"          -> {c.fix}")

    print("\nNon mesurable ici — a faire a la main :")
    for item, cmd in MANUAL_REMINDERS:
        print(f"  . {item}: {cmd}")

    if reds:
        print(f"\n{len(reds)} point(s) ROUGE(s). Un vert de ce script ne vaut que pour ce qu'il teste.")
    return 1 if reds else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:  # 1 est reserve a « au moins un ROUGE » : une panne n'est pas un verdict
        print(f"session_hygiene: erreur d'execution {exc!r}", file=sys.stderr)
        sys.exit(2)
