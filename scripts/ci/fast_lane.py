"""Moteur de la VOIE RAPIDE (#11835) -- un checkout, N verdicts nommes.

Contexte et mesures : voir `fast_lane_registry.py`. En deux phrases : dans ce
depot de 2,1 Go, 89 a 99 % du temps d'un workflow de garde est son
`actions/checkout`, et 1 a 5 secondes son analyse. Ce moteur paie le checkout
une fois, enchaine les analyses, et **emet un check-run nomme par garde** via
l'API Checks pour que la PR conserve exactement la meme granularite de
verdicts qu'aujourd'hui.

Deroulement :

  phase 1  gardes non-mutants, sur HEAD
  phase 2  UNE bascule d'arbre vers la base, tous les scans `base` des gardes
           delta, restauration, puis VERIFICATION que l'arbre est propre
  phase 3  comparaisons delta, puis emission des check-runs

Le risque propre a la mutualisation est qu'un garde lise l'arbre bascule par
un autre. Il est traite en phase 2 : bascule unique, restauration verifiee, et
arret net si l'arbre ne revient pas a son etat -- un verdict rendu sur un arbre
inconnu vaut moins que pas de verdict du tout.

MODE OMBRE (defaut). Les check-runs sont emis sous un nom prefixe, donc a cote
des workflows d'origine sans leur voler leur nom ni leur role. On compare les
verdicts sur des PR reelles ; le basculement (retrait des workflows unitaires,
reprise des noms canoniques) est un second geste, separe et reversible.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import os
import platform
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))

# #26932 : la tranche 51 est importee par une ligne a part, et non dans le
# bloc ci-dessous : les tranches voisines sont modifiees par d'autres PRs en
# vol, et un bloc reecrit fusionne moins bien qu'un ajout de ligne eloigne.
from fast_lane_registry import TRANCHE51  # noqa: E402
# #27141 : idem pour la garde des dossiers de premier niveau (liste nommee,
# `TOPLEVEL_SERIES_GUARDS`) -- ligne isolee, comme la precedente, pour que deux
# PRs voisines ne fusionnent pas le meme bloc d'import.
from fast_lane_registry import TOPLEVEL_SERIES_GUARDS  # noqa: E402
from fast_lane_registry import TRANCHE52  # noqa: E402  # #27231, meme motif
from fast_lane_registry import TRANCHE54  # noqa: E402  # #27611, meme motif
from fast_lane_registry import CURRICULUM_PREREQ_GUARDS  # noqa: E402  # #27657, meme motif
from fast_lane_registry import TRANCHE60  # noqa: E402  # #13902, meme motif (renumeree : 55-59 pris sur main)

from fast_lane_registry import (  # noqa: E402
    PILOT, TRANCHE1, TRANCHE2, TRANCHE3, TRANCHE4, TRANCHE5, TRANCHE6,
    TRANCHE7, TRANCHE8, TRANCHE9, TRANCHE10, TRANCHE11, TRANCHE12, TRANCHE13,
    TRANCHE14, TRANCHE15, TRANCHE16, TRANCHE17, TRANCHE18, TRANCHE19,
    TRANCHE20, TRANCHE21, TRANCHE22, TRANCHE23, TRANCHE24, TRANCHE25, TRANCHE26,
    TRANCHE27, TRANCHE28, TRANCHE29, TRANCHE30, TRANCHE31, TRANCHE32,
    TRANCHE33, TRANCHE34, TRANCHE35, TRANCHE36, TRANCHE37, TRANCHE38,
    TRANCHE39, TRANCHE40, TRANCHE41, TRANCHE42, TRANCHE43,
    TRANCHE44, TRANCHE45, TRANCHE46, TRANCHE47, TRANCHE48, TRANCHE49,
    TRANCHE50, RISK_KERNEL_GUARDS, Guard,
)
import advisory_sticky  # noqa: E402  # organe partage (#24514, comme #24441)

# #27098 : la tranche 53 (contrat des carnets Rust) est importee par une ligne
# a part, eloignee du bloc d'import et de la chaine d'agregation -- les
# tranches voisines sont modifiees par d'autres PRs en vol, et une ligne
# isolee fusionne sans conflit.
from fast_lane_registry import TRANCHE53  # noqa: E402
# #27544 : tranche 55 (fraicheur du manifeste des dependances), isolee comme
# la 53 -- meme raison : les tranches voisines sont modifiees par d'autres PRs
# en vol, et une ligne isolee fusionne sans conflit. Renumerotee le 22/11 :
# TRANCHE54 est pris par #27611 sur origin/main.
from fast_lane_registry import TRANCHE55  # noqa: E402
# #27132 : tranche 57 (conformite differentielle des carnets Rust), isolee
# comme les 53 et 55 -- meme raison : les tranches voisines sont modifiees par
# d'autres PRs en vol, et une ligne isolee fusionne sans conflit. 57 et non 56,
# pris par #27676 (cliquet de longueur de chemin) sur origin/main le 23/11.
from fast_lane_registry import TRANCHE57  # noqa: E402

# #27676 : la tranche 56 (cliquet de longueur de chemin) est importee par une
# ligne a part, eloignee du bloc d'import et de la chaine d'agregation -- les
# tranches voisines sont modifiees par d'autres PRs en vol, et une ligne
# isolee fusionne sans conflit. Renumerotee le 23/11 : la 54 est prise par
# #27611 et la 55 par #27544 sur `main` ; sans renumerotation, cet import
# masquait celui de #27544 et son garde sortait de la chaine.
from fast_lane_registry import TRANCHE56  # noqa: E402

# #22209 : tranche 58 (absorption du ratchet source-output), isolee comme les
# 53, 55 et 56 -- meme raison : les tranches voisines sont modifiees par
# d'autres PRs en vol, et une ligne isolee fusionne sans conflit. 58 et non 57,
# pris par #27132 sur origin/main le 27/11.
from fast_lane_registry import TRANCHE58  # noqa: E402
# #29036 : tranche 58 (census des carnets compliques, garde advisory), isolee
# comme les 53, 55, 56 et 57 -- meme raison : les tranches voisines sont
# modifiees par d'autres PRs en vol, et une ligne isolee fusionne sans conflit.
# La 59 et non une autre : 58 est pris par #29593 (source-output-ratchet,
# ouverte avant cette PR) et les 54 a 57 sur origin/main (#27611, #27544,
# #27676, #27132).
from fast_lane_registry import TRANCHE59  # noqa: E402
from fast_lane_registry import TRANCHE61  # noqa: E402  # #25510, meme motif
from fast_lane_registry import TRANCHE63  # noqa: E402  # #22209, meme motif
from fast_lane_registry import TRANCHE64  # noqa: E402  # #22209, meme motif
from fast_lane_registry import TRANCHE65  # noqa: E402  # #22209, meme motif
from fast_lane_registry import TRANCHE66  # noqa: E402  # #34240, meme motif

SHADOW_PREFIX = "fast-lane (ombre): "
GUARD_TIMEOUT_S = 600
# T-H (#25510) : pause avant la SEULE relance d'une publication refusee par
# le quota d'ecriture de l'API Checks.
CHECK_RUN_RETRY_S = 8
OUTPUT_LIMIT = 60000  # marge sous la limite de 65535 de l'API Checks
# #25510 : la phase 1 lance plusieurs gardes de front. Plafond a 3 : les
# runners maison sont bornes en CPU et en memoire, et la chaine la plus longue
# (nav-chain, rendu markdown) borne de toute facon le gain au-dela.
MAX_PHASE1_JOBS = 3


def phase1_jobs() -> int:
    """Nombre de gardes de phase 1 executes de front.

    `FAST_LANE_JOBS` fixe la valeur (1 = execution en serie) ; absente ou
    illisible, c'est le nombre de coeurs, plafonne a `MAX_PHASE1_JOBS`.
    """
    raw = os.environ.get("FAST_LANE_JOBS", "").strip()
    if raw.isdigit() and int(raw) >= 1:
        return int(raw)
    return max(1, min(MAX_PHASE1_JOBS, os.cpu_count() or 1))

# Le nom d'un garde est un NOM DE CHECK-RUN (display string), jamais un nom de
# fichier : il peut porter des caracteres que le systeme de fichiers refuse.
# Mesure fondatrice (etape 3 de #12856) : la garde `readme-ipynb-links-guard`
# porte le nom canonique `Audit README -> .ipynb links` ; le `>` fait echouer
# l'ecriture du temporaire sous Windows (`OSError: [Errno 22] Invalid
# argument`). Le fichier temporaire n'a aucune raison d'etre le nom de check :
# il doit seulement etre unique et valide sur toutes les plateformes.
_UNSAFE_FS_CHARS = re.compile(r'[<>:"/\\|?*\x00-\x1f]')


def tmp_id(name: str) -> str:
    """Identifiant de fichier temporaire, valide sous Windows comme sous Unix.

    Remplace les caracteres interdits et neutralise les espaces/points de fin
    (refuses par Windows). Le nom de garde reste la cle du dictionnaire : seul
    le NOM DE FICHIER est derive ici, et il reste unique pour les six gardes
    delta du registre (aucune collision apres substitution).
    """
    return _UNSAFE_FS_CHARS.sub("_", name).rstrip(" .") or "guard"


# ---------------------------------------------------------------------------
# Selection par chemin
# ---------------------------------------------------------------------------

def path_matches(path: str, pattern: str) -> bool:
    """Semantique des `paths:` GitHub, pour le sous-ensemble qu'on utilise.

    Le piege est le segment `**/` : chez GitHub il matche ZERO ou plus
    repertoire(s), alors que `fnmatch` traite `**` comme un simple `*` et
    exige le separateur. Deux cas concrets du registre : le prefixe racine
    (`**/*.ipynb` couvre `a.ipynb`) et le segment median
    (`MyIA.AI.Notebooks/**/*.ipynb` couvre `MyIA.AI.Notebooks/x.ipynb` --
    GradeBook.ipynb vit exactement la). Un motif qui rate ne leve pas
    d'erreur -- il rend un ensemble de gardes plus petit, donc un CI plus
    vert et plus rapide : le faux negatif exact que ce depot a deja paye
    ailleurs. D'ou le test dedie sur ces cas precis.
    """
    path = path.replace(os.sep, "/")
    if fnmatch.fnmatch(path, pattern):
        return True
    if pattern.startswith("**/"):
        if fnmatch.fnmatch(path, pattern[3:]):
            return True
    if "/**/" in pattern:
        if fnmatch.fnmatch(path, pattern.replace("/**/", "/")):
            return True
    return False


def guard_applies(guard: Guard, changed: list[str]) -> bool:
    if not guard.paths:
        return True
    return any(path_matches(f, p) for f in changed for p in guard.paths)


# -- cache de verdicts (#27012 point 2b) ------------------------------------
# Un verdict n'est reuse que si l'arbre de HEAD et la base sont byte-identiques
# a un passage precedent : la cle est (tree-hash de HEAD, sha resolu de la
# base, empreinte d'environnement, nom de la garde, argv, fichiers iteres).
# Seuls les verdicts PASS (rc == 0) sont mis en cache -- un echec (panne
# reseau, infra, detecteur en rade) doit etre rejoue, jamais persiste. Les
# gardes delta (verdict issue d'une bascule d'arbre) et les gardes a effets de
# bord (verdict publie) ne sont jamais caches. Le cache vit sous `tmp` : en CI
# c'est RUNNER_TEMP, neuf a chaque job (aucun hit, zero changement de
# comportement) ; en local c'est `.tmp/fast-lane/`, persistant d'un passage a
# l'autre -- c'est la ou les 25 min de `--dry-run` repetes se reprennent.
# Le cache n'est jamais bloquant : lecture ou ecriture impossible = cache
# desactive pour le passage, jamais un verdict fabrique.


def _cache_env() -> str:
    return (f"{sys.version_info.major}.{sys.version_info.minor}."
            f"{sys.version_info.micro}|{platform.platform()}")


def _verdict_key(head_tree: str, base_sha: str, guard: Guard,
                 iterated: tuple[str, ...] = ()) -> str:
    return json.dumps([head_tree, base_sha, _cache_env(), guard.name,
                       list(guard.argv or ()), list(iterated)])


def _cache_load(path: Path) -> dict[str, list]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def _cache_save(path: Path, data: dict[str, list]) -> None:
    try:
        path.write_text(json.dumps(data, ensure_ascii=False),
                        encoding="utf-8")
    except OSError:
        pass


def _run_diff(base_ref: str) -> subprocess.CompletedProcess:
    # `core.quotePath=false` : sans lui, un chemin non ASCII sort cite
    # (`Cr\303\251ateur...ipynb`) et l'aiguillage des gardes ne reconnait plus
    # le fichier -- un CI plus vert et plus rapide, exactement le faux negatif
    # que le depot a deja paye (#28809).
    return subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only", f"{base_ref}...HEAD"],
        cwd=REPO_ROOT, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )


def _refetch_base(base_ref: str) -> subprocess.CompletedProcess:
    """Refetch a remote branch into the exact remote-tracking ref used by diff."""
    prefix = "origin/"
    if not base_ref.startswith(prefix) or base_ref == prefix:
        return subprocess.CompletedProcess(
            args=[], returncode=2, stdout="",
            stderr=f"base ref non refetchable: {base_ref!r}",
        )
    branch = base_ref[len(prefix):]
    refspec = f"+refs/heads/{branch}:refs/remotes/origin/{branch}"
    return subprocess.run(
        ["git", "fetch", "--refetch", "--filter=blob:none", "origin",
         refspec],
        cwd=REPO_ROOT, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )


def changed_files(base_ref: str) -> list[str]:
    first = _run_diff(base_ref)
    if first.returncode == 0:
        return [line.strip() for line in first.stdout.splitlines()
                if line.strip()]

    print(
        "[fast-lane][infrastructure] diff initial illisible contre "
        f"{base_ref}; refetch cible de la branche de base",
        file=sys.stderr,
    )
    fetched = _refetch_base(base_ref)
    second = _run_diff(base_ref) if fetched.returncode == 0 else None
    if second is not None and second.returncode == 0:
        print(
            "[fast-lane][infrastructure] base reparee; diff relu apres "
            "refetch cible",
            file=sys.stderr,
        )
        return [line.strip() for line in second.stdout.splitlines()
                if line.strip()]

    fetch_error = fetched.stderr.strip() or f"exit {fetched.returncode}"
    retry_error = (
        second.stderr.strip() if second is not None
        else "diff non retente car le refetch a echoue"
    )
    raise SystemExit(
        "[fast-lane][infrastructure][fail-closed] diff illisible; aucun "
        "verdict de garde n'a ete calcule. "
        f"base={base_ref}; erreur initiale={first.stderr.strip()}; "
        f"refetch={fetch_error}; nouvelle lecture={retry_error}"
    )


# ---------------------------------------------------------------------------
# Execution d'un garde
# ---------------------------------------------------------------------------

def substitute(argv: list[str], ctx: dict[str, str]) -> list[str]:
    """Remplace les seuls placeholders connus, en laissant les autres accolades.

    Volontairement PAS `str.format` : celui-ci traite toute accolade du token
    comme un champ de format, donc un garde dont la commande porte un filtre
    `jq`, un quantificateur de regex `{2,3}` ou un litteral JSON leverait un
    `KeyError` a l'execution -- une panne d'infrastructure indiscernable, dans
    le log, d'un verdict de garde. Le registre pilote n'en contient aucun ; a
    trente gardes il y en aura. On substitue donc par cle nommee et rien
    d'autre.
    """
    out = []
    for token in argv:
        for key, value in ctx.items():
            token = token.replace("{" + key + "}", value)
        out.append(token)
    # Un placeholder peut designer une valeur ABSENTE (pas de corps de PR
    # dans ce job, pas de `base_sha` hors CI) : `--body-file ""` ferait
    # echouer le detecteur sur une valeur vide. La compaction retire le
    # jeton vide ET son drapeau precedent -- c'est ce que fait deja le
    # workflow d'origine, qui construit sa ligne de commande en deux temps.
    return drop_empty_pairs(out)


def _utf8_child_env() -> dict[str, str]:
    """Environnement d'un enfant Python dont on lit le stdout en UTF-8.

    ``encoding="utf-8"`` cote parent ne dit que comment le parent DECODE ; un
    enfant ``python`` dont stdout est un tube encode avec la page locale
    (cp1252 sur un Windows francais) et meurt sur le premier caractere hors
    page. Mesure du 2026-12-03 (fast lane locale, PR #30179) : deux gardes
    delta rendus **rouges** alors que leur delta valait zero --
    ``exercise_leak_delta.py`` imprime ``\\u0394`` et ``audit_pip_install_cells``
    un ``\\u2713`` venu d'un apercu de cellule. Le garde rendait un
    ``UnicodeEncodeError`` la ou il devait rendre un verdict, et la lane lisait
    un defaut de contenu qui n'existait pas.

    Meme patron que ``pick_idle_grain.py::_utf8_child_env`` :
    ``PYTHONIOENCODING`` est la seule variable qui traverse la frontiere de
    process. Les organes gardent en plus leur propre ``reconfigure`` pour
    l'invocation directe (cf ``check_lane_claim.py`` main) ; ici on couvre la
    classe entiere -- tous les gardes du registre, dont les producteurs qui
    ecrivent du francais accentue.
    """
    return {**os.environ, "PYTHONIOENCODING": "utf-8"}


def run_argv(argv: list[str], ctx: dict[str, str]) -> tuple[int, str]:
    cmd = substitute(argv, ctx)
    started = time.time()
    try:
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True,
                              env=_utf8_child_env(),
                              text=True, encoding="utf-8", errors="replace", timeout=GUARD_TIMEOUT_S)
    except subprocess.TimeoutExpired:
        joined = " ".join(cmd)
        return 124, f"[fast-lane] delai depasse ({GUARD_TIMEOUT_S}s) : {joined}"
    elapsed = time.time() - started
    body = (proc.stdout or "")
    if proc.stderr:
        body = body + "\n" + proc.stderr
    header = " ".join(cmd)
    return proc.returncode, (
        f"$ {header}\n(exit {proc.returncode}, {elapsed:.1f}s)\n\n{body}"
    )


def expand_paths_token(argv: list[str], paths: list[str]) -> list[str]:
    """Remplace `{changed_paths}` par un chemin a la fois ; les autres
    tokens restent inchanges. Si le placeholder n'est pas present, c'est
    un no-op (la fonction rend l'argv inchange)."""
    if "{changed_paths}" not in argv:
        return argv
    out: list[str] = []
    for token in argv:
        if token == "{changed_paths}":
            out.extend(paths)
        else:
            out.append(token)
    return out


def run_iter(argv_template: list[str], paths: list[str],
             ctx: dict[str, str],
             warn_rc: tuple[int, ...] = (),
             fail_on_all_warn: bool = False) -> tuple[int, str]:
    """Execute un garde Pattern 1 (boucle par chemin) en aggregeant un rc
    = max(rc_par_iteration) et une log concatenee. Si `paths` est vide,
    rend un rc=0 no-op (log explicite) -- un CI sans chemin est un vert
    silencieux, pas un garde qui a travaille. Les rc listes dans `warn_rc`
    comptent comme succes : les detecteurs de la serie figure/texte rendent
    rc=2 sur fichier illisible, et leur workflow d'origine l'affiche en
    warning -- l'agreger en echec rendrait la lane plus stricte que ce
    qu'elle absorbe.

    `fail_on_all_warn` rend l'anti-auto-desarmement AGREGE des workflows qui
    le portent (md-content-loss-gate, clause #8655/#8656) : si CHAQUE fichier
    examine a rendu un rc de `warn_rc`, le garde n'a RIEN analyse et rend 1
    (fail loud) au lieu d'un quitus vert -- un detecteur casse ne doit pas
    produire la bonne conclusion par silence."""
    if not paths:
        return 0, "[fast-lane] iterates_paths vide : aucun fichier a examiner"
    rc_agg = 0
    warned = 0
    chunks: list[str] = []
    for path in paths:
        local_ctx = dict(ctx, changed_paths=path)
        rc, log = run_argv(argv_template, local_ctx)
        if rc in warn_rc:
            rc = 0
            warned += 1
        chunks.append(f"--- {path} ---\n{log}")
        if rc > rc_agg:
            rc_agg = rc
    if fail_on_all_warn and warned > 0 and warned == len(paths):
        return 1, (
            "[fast-lane] TOUS les fichiers examines etaient illisibles "
            f"(rc {warn_rc}) : le garde n'a rien analyse et ne peut pas "
            "certifier -- fail loud (anti-auto-desarmement, #8655/#8656)\n\n"
            + "\n\n".join(chunks))
    return rc_agg, "\n\n".join(chunks)


def payload_of(log: str) -> str:
    """Sortie standard seule, sans l'en-tete ajoute par `run_argv`."""
    parts = log.split("\n\n", 1)
    return parts[1] if len(parts) == 2 else ""


def git(*args: str) -> subprocess.CompletedProcess:
    # Le drapeau est ici, pour la famille entiere : `git("diff", "--name-only",
    # ...)` et `git("diff", "--name-status", ...)` emettent des chemins, et un
    # chemin cite n'existe pas sur le disque (#28809).
    return subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=REPO_ROOT,
                          capture_output=True, text=True, encoding="utf-8", errors="replace")


def tree_is_clean(paths: list[str]) -> tuple[bool, str]:
    proc = git("status", "--porcelain", "--", *paths) if paths \
        else git("status", "--porcelain")
    return (proc.stdout.strip() == ""), proc.stdout.strip()


def stale_added_paths(porcelain: str) -> list[str]:
    """Chemins en addition staged (``A ``) d'un `git status --porcelain`.

    Apres `git checkout <base> -- <dir>` puis `git checkout HEAD -- <dir>`,
    les fichiers presents a la base mais renommes (donc absents) dans HEAD
    survivent : `git checkout <tree> -- <path>` ecrit les fichiers de
    <tree>, il ne supprime JAMAIS ceux qui n'y sont pas. Ces fantomes sont
    staged comme additions ; les purger restaure l'arbre exact de HEAD.
    Les untracked (``??``) ne sont PAS purges : un garde qui ecrit dans le
    repo doit continuer de declencher l'arret net.
    """
    out = []
    for line in porcelain.splitlines():
        if not line.startswith("A "):
            continue
        path = line[3:].strip()
        if path.startswith('"') and path.endswith('"'):
            path = path[1:-1]
        if path:
            out.append(path)
    return out


# ---------------------------------------------------------------------------
# Emission des check-runs
# ---------------------------------------------------------------------------

def emit_check_run(repo: str, head_sha: str, name: str, conclusion: str,
                   title: str, summary: str, dry_run: bool,
                   details_url: str | None = None,
                   etat: dict[str, bool] | None = None) -> bool:
    """Emet un check-run sur une tete. Renvoie `True` si le check-run est parti.

    Le retour est **additif** (l'appelant d'origine ignore la valeur) : il
    permet a un autre organe — le lot quotidien en ombre, P3 tranche 2 — de
    reutiliser cette fonction au lieu de reimplementer le POST, et de
    consigner le resultat de la publication dans son propre journal.
    `details_url` est egalement additif : il pointe le run qui a produit le
    verdict (l'API Checks l'accepte, il est optionnel).

    `etat` est l'etat de quota partage dans l'execution (par defaut,
    l'etat de module). Il porte une seule information : le quota est
    epuise, donc on ne relancera plus une publication.
    """
    if etat is None:
        etat = _QUOTA_ETAT
    payload = {
        "name": name,
        "head_sha": head_sha,
        "status": "completed",
        "conclusion": conclusion,
        "output": {
            "title": title[:255],
            "summary": summary[:OUTPUT_LIMIT],
        },
    }
    if details_url:
        payload["details_url"] = details_url
    if dry_run:
        print(f"[fast-lane][a-blanc] check-run {name!r} -> {conclusion} ({title})")
        return True
    # T-H (#25510) : le quota d'ecriture de l'API Checks est consomme PAR
    # POST. Une voie rapide qui emet un check-run par garde en consomme
    # ~80 par execution, et la voie rapide peut revenir sur la MEME tete
    # (re-ouverture d'une PR, rejeu d'un job, dispatch de la voie ombre) :
    # republier un verdict identique coute une ecriture pour rien.
    #
    # La RELANCE est reservee au refus de QUOTA SECONDAIRE, le seul qui se
    # retablit en quelques secondes. Le refus de limite PRIMAIRE (le
    # message mesure : `HTTP 403: API rate limit exceeded for
    # installation`, 29 refus sur un meme run) ne se retablit PAS en 8 s :
    # relancer dessus paie 29 x 8 s ~= 4 min sur le run mesure, et
    # ~74 x 8 s ~= 10 min si tous les gardes sont refuses (timeout du job
    # : 40 min, mesure #32933). Apres le premier refus non relancable, ou apres une
    # relance elle-meme refusee, on ne RELANCE plus : le POST continue
    # (il peut reussir si la limite est par minute), la pause non.
    for attempt in (1, 2):
        proc = subprocess.run(
            ["gh", "api", "-X", "POST", f"repos/{repo}/check-runs", "--input", "-"],
            input=json.dumps(payload), capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if proc.returncode == 0:
            print(f"[fast-lane] check-run publie : {name} -> {conclusion}")
            return True
        err = proc.stderr.strip()
        if (attempt == 1 and not etat["relance_bloquee"]
                and is_secondary_rate_refusal(err)):
            print(f"[fast-lane] publication REFUSEE par le quota SECONDAIRE "
                  f"pour {name!r} : {err} -- nouvelle tentative dans "
                  f"{CHECK_RUN_RETRY_S}s", file=sys.stderr)
            time.sleep(CHECK_RUN_RETRY_S)
            continue
        if is_quota_refusal(err):
            # Le quota ne se retablit pas en 8 s : on ne relancera plus
            # pour les publications suivantes de cette execution.
            if not etat["relance_bloquee"]:
                etat["relance_bloquee"] = True
                print(f"[fast-lane] quota epuise ({err}) -- plus de relance "
                      "pour les publications suivantes de cette execution",
                      file=sys.stderr)
        # Ne pas faire echouer le job entier : un verdict non publie doit
        # rester visible dans le log plutot que de masquer les autres.
        print(f"[fast-lane] ECHEC de publication du check-run {name!r} : "
              f"{err}", file=sys.stderr)
        return False
    return False


# Les marqueurs d'un refus de QUOTA, et eux seuls. Un 403 de DROIT
# ("Resource not accessible by integration") porte le meme code que le
# refus de quota : le code ne suffit donc pas a distinguer les deux.
# (`remarque du coordinateur sur #26270`, 2026-11-13)
QUOTA_MARKERS: tuple[str, ...] = (
    "rate limit",
    "secondary rate",
    "too many requests",
    "quota",
)

# Les marqueurs du refus de QUOTA SECONDAIRE -- le SEUL qui se retablit
# en quelques secondes, et donc le SEUL qui merite une relance.
#
# Le refus de limite PRIMAIRE ne se retablit PAS en 8 s. Message mesure
# (2026-11-12) : `HTTP 403: API rate limit exceeded for installation`,
# 29 refus sur un meme run. Relancer dessus paie 29 x 8 s ~= 4 min sur
# ce run, et ~74 x 8 s ~= 10 min si tous les gardes sont refuses
# (timeout du job : 40 min, mesure #32933).
#
# (`remarque du coordinateur sur #26270`, 2026-11-13)
SECONDARY_RATE_MARKERS: tuple[str, ...] = (
    "secondary rate",
)

#: Etat de quota d'une execution. Une seule information : le quota est
#: epuise, donc on ne relancera plus de publication. Le POST continue
#: (il peut reussir si la limite est par minute) ; la pause, non.
_QUOTA_ETAT: dict[str, bool] = {"relance_bloquee": False}


def reset_quota_state() -> None:
    """Remet l'etat de quota a zero : une execution = un etat."""
    _QUOTA_ETAT["relance_bloquee"] = False


def is_secondary_rate_refusal(stderr: str) -> bool:
    """Le refus est-il un refus de QUOTA SECONDAIRE (donc relancable) ?

    C'est le SEUL refus qui se retablit en quelques secondes. Le refus de
    limite primaire (`API rate limit exceeded for installation`) ne se
    retablit pas en 8 s : le relancer coute des minutes de job pour rien.
    """
    lowered = (stderr or "").lower()
    return any(marker in lowered for marker in SECONDARY_RATE_MARKERS)


def is_quota_refusal(stderr: str) -> bool:
    """Le POST a-t-il ete refuse PAR LE QUOTA (et non par un autre defaut) ?

    Une reponse de quota parle de `rate limit`, `secondary rate`, `too many
    requests` ou `quota` ; elle porte souvent 403, mais un 403 de DROIT
    (`Resource not accessible by integration`) porte le meme code : le code
    seul ne distingue pas les deux, et une relance sur un refus de droit
    republierait indefiniment une publication qui echouera toujours.

    Une autre erreur (droit, nom invalide, payload refuse) doit etre
    signalee telle quelle, sans nouvelle tentative.
    """
    lowered = (stderr or "").lower()
    return any(marker in lowered for marker in QUOTA_MARKERS)


def latest_check_runs(repo: str, head_sha: str) -> dict[str, tuple[str, str]]:
    """Rend le check-run le PLUS RECENT de chaque nom, pour une tete.

    L'API rend les entrees **du plus recent au plus ancien** (mesure du
    2026-11-12 : ids decroissants sur 214 entrees), mais elle ne
    **documente** pas cet ordre. Le plus recent est donc designe par son
    **identifiant** (`id`), pas par sa position : un tri par id rend le
    resultat independant de l'ordre dans lequel l'API repond -- sinon un
    ordre inverse ferait retenir un verdict perime
    (`remarque du coordinateur sur #26270`, 2026-11-13).

    La valeur est le couple `(conclusion, title)`. Une jambe `skipped` n'est
    **pas** retenue : une jambe sautee n'a rien mesure et ne peut pas
    remplacer un verdict reel (regle du repli, cf #26255).

    Rend `{}` si la lecture echoue : l'appelant ne saute alors AUCUNE
    publication. L'optimisation ne doit jamais fabriquer un verdict -- au
    pire, elle disparait.

    `filter=all` est demande explicitement : l'API applique `filter=latest`
    par defaut, et la branche qui ecarte une jambe `skipped` (une jambe
    sautee n'a rien mesure) n'aurait alors aucun effet. Le defaut etant
    change un jour, le comportement resterait le meme -- c'est le sens
    sur, le POST repart.
    (`remarque du coordinateur sur #26270`, 2026-11-13)
    """
    proc = subprocess.run(
        ["gh", "api", "--paginate", "--slurp",
         f"repos/{repo}/commits/{head_sha}/check-runs?per_page=100&filter=all"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        print(f"[fast-lane] lecture des check-runs existants impossible : "
              f"{proc.stderr.strip()[:300]} -- aucune publication ne sera "
              f"sautee", file=sys.stderr)
        return {}
    try:
        payload = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError:
        print("[fast-lane] lecture des check-runs existants illisible -- "
              "aucune publication ne sera sautee", file=sys.stderr)
        return {}
    pages = payload if isinstance(payload, list) else [payload]
    latest: dict[str, tuple[str, str]] = {}
    seen_id: dict[str, int] = {}
    for page in pages:
        if not isinstance(page, dict):
            continue
        for run in page.get("check_runs") or []:
            name = run.get("name")
            if not name:
                continue
            run_id = run.get("id")
            run_id = run_id if isinstance(run_id, int) else 0
            known_id = seen_id.get(name)
            if known_id is not None and known_id >= run_id:
                # Un check-run plus recent existe deja pour ce nom.
                continue
            if (run.get("status") == "completed"
                    and run.get("conclusion") == "skipped"):
                # Une jambe sautee ne remplace pas un verdict reel : son id
                # n'est donc pas retenu, pour qu'un verdict reel plus ancien
                # reste eligible.
                continue
            output = run.get("output") or {}
            seen_id[name] = run_id
            latest[name] = (run.get("conclusion") or "",
                            output.get("title") or "")
    return latest


# ---------------------------------------------------------------------------
# Effets de bord PR : advisory partage et artefacts (#22209 tranche 1b, #24514)
# ---------------------------------------------------------------------------
#
# Les gardes de cette tranche ne rendent pas leur verdict par un check-run
# seul : ils ECRIVENT sur la PR et, pour l'un d'eux, deposent un artefact
# JSON. L'ecriture est isolee dans ce module et n'est atteinte que par
# `--effects`, executee par le SEUL job qui porte `pull-requests: write` +
# `issues: write` (`Always-on commenters`). Le job principal
# (`Always-on guards`) n'a pas ce drapeau : un defaut dans le code d'un garde
# ne peut donc pas ecrire sur une PR.
#
# Depuis #24514 (famille #15511), l'ecriture passe par l'organe partage
# `advisory_sticky.py` -- le meme branchement que #24441 pour les six
# workflows unitaires : UNE section par organe dans un commentaire unique,
# retiree quand le signal redevient vert, et RIEN d'ecrit quand le succes
# n'a rien a signaler. Le verrou d'ecriture par label, la verification apres
# ecriture et le dedoublonnage id-max sont delegues a l'organe.
#
# Le marqueur marocchino ci-dessous ne sert plus a poser des commentaires :
# il ne reconnait plus que les stickies poses par l'ANCIEN mecanisme sur les
# PRs ouvertes avant le branchement, pour les perimer (renvoi `forwarded`,
# forme que reconnait le parseur du dossier de prevalidation -- les deux
# formes restent lues par `check_adjoint_prevalidation.py`).

STICKY_MARKER = "<!-- Sticky Pull Request Comment{h} -->"


def sticky_marker(header: str) -> str:
    return STICKY_MARKER.format(h=header)


def artifact_root() -> Path:
    raw = os.environ.get("FAST_LANE_ARTIFACT_DIR") or ""
    if raw:
        return Path(raw)
    tmp = Path(os.environ.get("RUNNER_TEMP") or (REPO_ROOT / ".fast-lane-tmp"))
    return tmp / "fast-lane-artifacts"


def write_artifact(name: str, filename: str, payload: str) -> str:
    dest = artifact_root() / name / filename
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(payload, encoding="utf-8")
    return str(dest)


def _gh_api(paginate: bool, *args: str, stdin: str | None = None):
    cmd = ["gh", "api"]
    if paginate:
        cmd += ["--paginate", "--slurp"]
    cmd += list(args)
    if stdin is not None:
        cmd += ["--input", "-"]
    return subprocess.run(cmd, cwd=REPO_ROOT, input=stdin, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")


def _existing_sticky(repo: str, pr: str, marker: str) -> str:
    """Id du commentaire dont le corps se termine par `marker`, sinon ""."""
    proc = _gh_api(True, f"repos/{repo}/issues/{pr}/comments?per_page=100")
    if proc.returncode != 0:
        print(f"[fast-lane][effets] lecture des commentaires impossible : "
              f"{proc.stderr.strip()}", file=sys.stderr)
        return ""
    try:
        pages = json.loads(proc.stdout or "[]")
    except ValueError:
        print("[fast-lane][effets] reponse de commentaires illisible",
              file=sys.stderr)
        return ""
    for page in pages if isinstance(pages, list) else []:
        for comment in page or []:
            body = (comment.get("body") or "").rstrip()
            # Un sticky dont le pied a ete deplace par une edition manuelle
            # n'est plus reconnu : il sera repose, pas duplique dans le corps
            # du precedent. C'est le comportement de l'action source.
            if body.endswith(marker) and comment.get("id") is not None:
                return str(comment["id"])
    return ""


def publish_advisory_section(repo: str, pr: str, header: str, body: str,
                             dry_run: bool) -> str:
    """Publie -- ou retire -- la section `header` de l'advisory partage.

    #24514 (famille #15511) : le succes ne parle pas. Un corps VIDE n'ecrit
    rien ; il RETIRE la section d'un signal passe (l'organe rend ``silent``
    s'il n'existe aucun commentaire porteur : aucun commentaire n'est cree
    pour un succes). Un corps porteur ecrit la section -- un seul commentaire
    par PR, verrou d'ecriture par label, verification apres ecriture et
    dedoublonnage delegates a ``advisory_sticky`` (#24441 fait le meme
    branchement pour les six workflows unitaires).

    Rend l'action effectuee ; l'echec reste COSMETIQUE : le verdict de ces
    gardes vit dans leurs check-runs nommes, le commentaire n'est qu'un
    resume. Une erreur d'API (quota, 5xx) ne rougit donc pas le job -- le
    signal est re-tente au run suivant sur le meme push.
    """
    if not pr:
        print("[fast-lane][effets] pas de numero de PR : advisory non publie",
              file=sys.stderr)
        return "skipped"
    if dry_run:
        action = "clear" if not body.strip() else "upsert"
        print(f"[fast-lane][a-blanc] advisory {header!r} -> {action} "
              f"({len(body)} caracteres)")
        return "dry-run"
    try:
        if body.strip():
            out = advisory_sticky.upsert_section(header, body, int(pr), repo)
        else:
            out = advisory_sticky.clear_section(header, int(pr), repo)
    except Exception as exc:  # noqa: BLE001 -- publication cosmetique (#24441)
        print(f"[fast-lane][effets] ECHEC de publication advisory {header!r} :"
              f" {exc}", file=sys.stderr)
        return "error"
    action = str(out.get("action", "done"))
    verified = " (constate)" if out.get("verified") else ""
    print(f"[fast-lane][effets] advisory {header!r} : {action}{verified}")
    return action


def retire_legacy_sticky(repo: str, pr: str, header: str,
                         dry_run: bool) -> str:
    """Perime le sticky marocchino d'un header migre vers l'organe partage.

    Les PRs ouvertes avant le branchement portent encore le commentaire
    ``<!-- Sticky Pull Request Comment<header> -->`` pose par l'ancien
    mecanisme : les phrases de succes y resteraient lisibles indefiniment.
    Sa reecriture EN PLACE en forme de renvoi (prefixe ``forwarded`` de
    l'organe partage, reconnu par le dossier de prevalidation au meme titre
    que le marqueur d'origine) fait descendre la mesure de bruit au fil des
    runs. Rien n'est supprime (#15372) et l'operation est idempotente : un
    corps deja reecrit ne se termine plus par le marqueur d'origine, donc
    n'est plus retrouve.

    N'est appelee qu'apres une publication advisory REUSSIE : si la section
    n'a pas pu etre ecrite, perimer l'ancien support effacerait le seul
    endroit ou le signal vit encore.
    """
    if not pr or dry_run:
        return "skipped"
    marker = sticky_marker(header)
    cid = _existing_sticky(repo, pr, marker)
    if not cid:
        return "noop"
    text = (
        f"{advisory_sticky.FORWARD_MARKER}\n\n"
        f"*Cet advisory vit desormais dans le commentaire consultatif unique "
        f"de la PR : une section par organe, retiree quand le signal "
        f"redevient vert. Rien n'est efface.*"
    )
    payload = json.dumps({"body": text})
    proc = _gh_api(False, "-X", "PATCH",
                   f"repos/{repo}/issues/comments/{cid}", stdin=payload)
    if proc.returncode != 0:
        # Cosmetique aussi : l'ancien commentaire reste valide (marqueur
        # d'origine, reconnu par les lecteurs), il sera perime au run suivant.
        print(f"[fast-lane][effets] ECHEC du perimage legacy {header!r} : "
              f"{proc.stderr.strip()}", file=sys.stderr)
        return "error"
    print(f"[fast-lane][effets] sticky legacy {header!r} : perime "
          f"(commentaire {cid})")
    return "retired"


def drop_empty_pairs(cmd: list[str]) -> list[str]:
    """Retire un token devenu vide ET son drapeau `--xxx` immediatement avant.

    Les placeholders d'un garde peuvent designer une valeur absente (pas de
    `base_sha` sur un `workflow_dispatch`) : passer `--reference-base ""`
    ferait echouer le detecteur sur une valeur vide. Les workflows d'origine
    construisent leur ligne de commande en deux temps pour cette raison ; ici
    la substitution est uniforme, donc la compaction l'est aussi.
    """
    out: list[str] = []
    for token in cmd:
        if token == "":
            if out and out[-1].startswith("--"):
                out.pop()
            continue
        out.append(token)
    return out


def commenter_paths(patterns: list[str], merge_base: str,
                    limit: int) -> tuple[list[str], int]:
    """Fichiers passes au detecteur, et nombre total avant la borne.

    Reproduit la selection des workflows sources : `--diff-filter=MR -M50%`
    (seuls les fichiers MODIFIES ou RENOMMES portent une prose a verifier ;
    un carnet ajoute n'a pas d'output commite a confronter) et `head -50`
    avec un compte de couverture honnete (#18503).
    """
    if not patterns or not merge_base:
        return [], 0
    proc = git("diff", "--name-only", "--diff-filter=MR", "-M50%",
               merge_base, "HEAD", "--", *patterns)
    if proc.returncode != 0:
        print(f"[fast-lane][effets] diff illisible : {proc.stderr.strip()}",
              file=sys.stderr)
        return [], 0
    total = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    kept = [p for p in total if (REPO_ROOT / p).is_file()]
    if limit:
        kept = kept[:limit]
    return kept, len(total)


def trunc_note(total: int, kept: int) -> str:
    if total <= kept:
        return ""
    return (f"Couverture partielle: {total} notebooks changed, only the "
            f"first {kept} were scanned.")


def run_effects(guard: Guard, ctx: dict[str, str],
                dry_run: bool) -> tuple[int, str, list[str]]:
    """Execute les `commenters` d'un garde. Rend (rc agrege, log, pannes).

    `pannes` porte les rc declares `fatal_rc` : ce sont des detecteurs casses,
    pas des constats, et le job doit rougir pour eux comme le faisait le
    workflow d'origine. Un constat (rc=1 d'un detecteur de prose, rc=2 du
    drift) ne rougit rien : il s'ecrit dans le commentaire.
    """
    rc_agg = 0
    chunks: list[str] = []
    failures: list[str] = []
    for commenter in guard.commenters:
        local = dict(ctx, trunc_note="")

        def _post(commenter=commenter, text=""):
            # #24514 : publier TOUJOURS. Un corps vide RETIRE la section d'un
            # signal passe (et ne cree rien sur une PR saine) ; un corps
            # porteur ecrit la section. Le perimage du sticky marocchino
            # legacy ne suit qu'une publication reussie : sans elle, l'ancien
            # commentaire reste le seul endroit ou le signal vit.
            action = publish_advisory_section(ctx["repo"], ctx["pr_number"],
                                              commenter.header, text, dry_run)
            if action not in ("error", "skipped", "dry-run"):
                retire_legacy_sticky(ctx["repo"], ctx["pr_number"],
                                     commenter.header, dry_run)

        # Les abstentions passent AVANT la selection de chemins. Une base
        # introuvable rend sinon « aucun fichier a scanner », donc un quitus
        # vert -- exactement la confusion que les workflows sources
        # interdisent (#11754 : « rien regarde » != « rien trouve »).
        if commenter.paths and not local.get("merge_base"):
            _post(text=commenter.body(1, "", dict(local, merge_base="")))
            chunks.append(f"--- {commenter.header} ---\n"
                          "(merge-base introuvable : abstention)")
            continue
        if commenter.needs_pr_body and not local.get("pr_body_file"):
            # Pas de corps de PR : juger sur un corps vide inventerait un
            # verdict. On s'abstient, et on le DIT.
            _post(text=commenter.body(1, "ABSTAIN", dict(local, merge_base="")))
            chunks.append(f"--- {commenter.header} ---\n"
                          "(corps de PR absent : abstention)")
            continue
        merged = commenter.argv
        if commenter.paths:
            kept, total = commenter_paths(commenter.paths,
                                          local["merge_base"],
                                          commenter.max_paths)
            local["trunc_note"] = trunc_note(total, len(kept))
            merged = expand_paths_token(merged, kept)
            if not kept:
                # Rien a scanner : vert, donc silence (#24514) -- le corps
                # vide de body(0) RETIRE une section posee par un push
                # precedent qui, lui, avait des fichiers a scanner.
                _post(text=commenter.body(0, "", local))
                chunks.append(f"--- {commenter.header} ---\n"
                              "(aucun fichier modifie a scanner)")
                continue
        rc, log = run_argv(merged, local)
        payload = payload_of(log)
        chunks.append(f"--- {commenter.header} ---\n{log}")
        if commenter.artifact_name and commenter.artifact_file:
            try:
                path = write_artifact(commenter.artifact_name,
                                      commenter.artifact_file, payload)
                print(f"[fast-lane][effets] artefact {commenter.artifact_name}"
                      f" -> {path}")
            except OSError as exc:
                print(f"[fast-lane][effets] artefact non ecrit : {exc}",
                      file=sys.stderr)
        if rc in commenter.fatal_rc:
            failures.append(f"{commenter.header} (exit {rc})")
            rc_agg = rc or 1
        _post(text=commenter.body(rc, payload, local))
    return rc_agg, "\n\n".join(chunks), failures


def conclusion_for(guard: Guard, rc: int, shadow: bool = False) -> str:
    if rc in guard.warn_rc:
        rc = 0
    if rc == 0:
        return "success"
    if shadow:
        # La phase ombre se declare observationnelle : elle ne doit donc pas
        # pouvoir bloquer une PR. Or `pr_gate` ne traite en advisory que les
        # check-runs dont le NOM contient `advisory` -- le prefixe ombre n'en
        # contient pas, donc un `failure` ombre entrait dans `bad` et rendait
        # le gate REQUIS rouge. Mesure du 2026-08-25 : 2 PR ouvertes (#12791,
        # #12820) avaient pour SEUL rouge un check ombre, sur 125 PR portant
        # un check ombre. Le verdict reste visible dans le titre et le resume
        # du check-run ; seule sa capacite a bloquer est retiree.
        return "neutral"
    return "failure" if guard.blocking else "neutral"


# ---------------------------------------------------------------------------
# Orchestration
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    # Une execution = un etat de quota : la relance est bloquee des le
    # premier refus non relancable (cf `emit_check_run`).
    reset_quota_state()
    parser = argparse.ArgumentParser(description="Voie rapide CI (#11835)")
    parser.add_argument("--base-ref",
                        default=os.environ.get("FAST_LANE_BASE", "origin/main"))
    parser.add_argument("--base-sha",
                        default=os.environ.get("FAST_LANE_BASE_SHA", ""))
    parser.add_argument("--head-sha",
                        default=os.environ.get("FAST_LANE_HEAD_SHA", ""))
    parser.add_argument("--pr-number",
                        default=os.environ.get("FAST_LANE_PR", ""))
    parser.add_argument("--repo",
                        default=os.environ.get("GITHUB_REPOSITORY",
                                               "jsboige/CoursIA"))
    parser.add_argument("--shadow", action="store_true", default=True,
                        help="prefixer les noms de check-run (defaut pilote)")
    parser.add_argument("--no-shadow", dest="shadow", action="store_false")
    parser.add_argument("--dry-run", action="store_true",
                        help="ne rien publier ; afficher les verdicts")
    parser.add_argument("--only", default="",
                        help="ne lancer qu'un garde, par nom")
    parser.add_argument("--paths", default="",
                        help="restreindre le perimetre aux fichiers modifies "
                             "repondant aux motifs (separes par des virgules) ; "
                             "semantique path_matches du moteur (#27012 point 2b)")
    parser.add_argument("--no-cache", dest="cache", action="store_false",
                        help="desactiver le cache de verdicts (#27012 point 2b)")
    parser.set_defaults(cache=True)
    # Separation des privileges (#22209 tranche 1b) : par DEFAUT le moteur
    # n'ecrit rien sur la PR -- il emet des check-runs, rien de plus. Les
    # gardes a `commenters` sont donc EXCLUS sans ce drapeau, et n'ont qu'un
    # seul emetteur : le job qui le passe.
    parser.add_argument("--effects", dest="effects", action="store_true",
                        help="ne lancer que les gardes a effets de bord PR "
                             "(stickies + artefacts)")
    parser.add_argument("--no-effects", dest="effects", action="store_false",
                        help="exclure les gardes a effets de bord (defaut)")
    parser.set_defaults(effects=False)
    # Gardes lies au CORPS de la PR (#25510) : lances par le job qui ecoute
    # `edited`, et par lui seul -- un nom de check-run, un emetteur.
    parser.add_argument("--body-lane", action="store_true",
                        help="ne lancer que les gardes dont le verdict depend "
                             "du corps de la PR")
    args = parser.parse_args(argv)
    if args.body_lane:
        # La cle du cache est (arbre, base) : elle ne voit pas le corps. Un
        # vert memorise survivrait a une edition qui le contredit.
        args.cache = False

    changed = changed_files(args.base_ref)
    print(f"[fast-lane] {len(changed)} fichier(s) modifie(s) "
          f"contre {args.base_ref}")

    if args.paths:
        patterns = [p.strip() for p in args.paths.split(",") if p.strip()]
        before = len(changed)
        changed = [f for f in changed
                   if any(path_matches(f, p) for p in patterns)]
        print(f"[fast-lane] --paths : {before} -> {len(changed)} "
              f"fichier(s) dans le perimetre")

    guards = [g for g in PILOT + TRANCHE51 + TRANCHE52
              # #27098 : tranche 53 ajoutee sur la meme ligne que la 51 (ligne
              # isolee de la chaine ci-dessous, qui est modifiee par d'autres
              # PRs en vol).
              + TRANCHE53
              # #27544 : tranche 55 (fraicheur du manifeste des dependances) --
              # renumerotee le 22/11, TRANCHE54 etant pris par #27611 sur main.
              # #27611 : tranche 54 ajoutee sur la meme ligne que la 51 (ligne
              # isolee de la chaine ci-dessous, qui est modifiee par d'autres
              # PRs en vol).
              + TRANCHE55
              + TRANCHE54
              # #27676 : tranche 56 (cliquet de longueur de chemin) -- meme
              # motif que la 53, ligne isolee de la chaine ci-dessous.
              # Renumerotee le 23/11 : TRANCHE55 est pris par #27544 sur main.
              + TRANCHE56
              # #27132 : tranche 57 (conformite differentielle des carnets
              # Rust) -- renumerotee le 27/11, TRANCHE56 etant pris par #27676
              # sur main ; ligne isolee, meme motif que les 53 a 56.
              + TRANCHE57
              # #22209 : tranche 58 (absorption du ratchet source-output) --
              # ligne isolee, meme motif que les 53 a 57.
              + TRANCHE58
              # #29036 : tranche 59 (census des carnets compliques, garde
              # advisory) -- renumerotee, TRANCHE58 etant pris par #29593 ;
              # ligne isolee, meme motif que les 53 a 57.
              + TRANCHE59
              # #13902 : tranche 60 (orphelins d'extraction, base vs PR) --
              # renumerotee au merge du 02/12 : TRANCHE55-59 pris sur main
              # (#27544, #27676, #27132, #29593, #29036) ; ligne isolee,
              # meme motif.
              + TRANCHE60
              # #25510 : tranche 61 (absorption de la fournee des workflows
              # unitaires restants) -- ligne isolee, meme motif.
              + TRANCHE61
              # #22209 : tranche 63 (deux charges autonomes absorbees : le
              # detecteur du census Pyodide et la parite des hooks) -- ligne
              # isolee, meme motif.
              + TRANCHE63
              # #22209 : tranche 64 (trois advisories de label absorbées :
              # longueur des paragraphes, alignement des jumeaux, liens des
              # README de série) -- ligne isolée, même motif.
              + TRANCHE64
              # #22209 : tranche 65 (visibilite des declarations Lean) -- ligne
              # isolee, meme motif.
              + TRANCHE65
              # #34240 : tranche 66 (cliquet du registre des jumeaux Rust) --
              # ligne isolee, meme motif que les 53 a 65.
              + TRANCHE66
              + TRANCHE1 + TRANCHE2 + TRANCHE3 + TRANCHE4
              + TRANCHE5 + TRANCHE6 + TRANCHE7 + TRANCHE8 + TRANCHE9
              + TRANCHE10 + TRANCHE11 + TRANCHE12 + TRANCHE13 + TRANCHE14
              + TRANCHE15 + TRANCHE16 + TRANCHE17 + TRANCHE18 + TRANCHE19
              + TRANCHE20 + TRANCHE21 + TRANCHE22 + TRANCHE23 + TRANCHE24 + TRANCHE25
              + TRANCHE26 + TRANCHE27 + TRANCHE28 + TRANCHE29 + TRANCHE30
              + TRANCHE31 + TRANCHE32 + TRANCHE33 + TRANCHE34 + TRANCHE35
              + TRANCHE36 + TRANCHE37 + TRANCHE38 + TRANCHE39 + TRANCHE40 + TRANCHE41
              + TRANCHE42 + TRANCHE43 + TRANCHE44 + TRANCHE45 + TRANCHE46 + TRANCHE47
              + TRANCHE48 + TRANCHE49 + TRANCHE50
              + RISK_KERNEL_GUARDS + TOPLEVEL_SERIES_GUARDS
              + CURRICULUM_PREREQ_GUARDS
              if not args.only or g.name == args.only]
    if args.body_lane:
        guards = [g for g in guards if g.body_lane]
        print(f"[fast-lane] job du corps : {len(guards)} garde(s) dont le "
              "verdict depend du corps de la PR")
    else:
        for g in guards:
            if g.body_lane:
                print(f"[fast-lane] hors de ce job (corps de la PR, "
                      f"`--body-lane` seulement) : {g.name}")
        guards = [g for g in guards if not g.body_lane]
    if args.effects:
        guards = [g for g in guards if g.commenters]
        print(f"[fast-lane] job effets de bord : {len(guards)} garde(s) a "
              "commentaires")
    else:
        excluded = [g for g in guards if g.commenters]
        guards = [g for g in guards if not g.commenters]
        for g in excluded:
            print(f"[fast-lane] hors de ce job (effets de bord PR, "
                  f"`--effects` seulement) : {g.name}")
    selected = [g for g in guards if guard_applies(g, changed)]
    for guard in guards:
        if guard not in selected:
            print(f"[fast-lane] hors perimetre (filtre paths) : {guard.name}")

    ctx = {
        "base_ref": args.base_ref,
        "base_sha": args.base_sha,
        "head_sha": args.head_sha,
        "pr_number": args.pr_number,
        "repo": args.repo,
        "base_json": "",
        "head_json": "",
        "merge_base": "",
        "pr_body_file": "",
        "name_status_file": "",
    }
    results: dict[str, tuple[int, str]] = {}
    head_json: dict[str, str] = {}
    # Repli hors CI : ecrire sous `.tmp/` (deja ignore par le motif `*.tmp`) et
    # non a la racine du depot. Un dossier racine non ignore salit `git status`
    # de tous les worktrees d'une machine et fait REFUSER la purge du worktree
    # une fois sa PR mergee (`.tmp/` est tolere par prune_merged_worktrees).
    tmp = Path(os.environ.get("RUNNER_TEMP") or (REPO_ROOT / ".tmp" / "fast-lane"))
    tmp.mkdir(parents=True, exist_ok=True)

    cache_path = tmp / "verdict_cache.json"
    cache: dict[str, list] = _cache_load(cache_path) if args.cache else {}
    # Cle de cache : tree-hash de HEAD + sha resolu de la base. Si l'un ou
    # l'autre est illisible, le cache est desactive pour ce passage (jamais
    # de cle partielle -- un verdict fabrique sur une cle partielle serait
    # pire qu'un passage entier).
    head_tree = base_sha_resolved = ""
    if args.cache:
        ht = git("rev-parse", "HEAD^{tree}")
        if ht.returncode == 0:
            head_tree = ht.stdout.strip()
        bs = git("rev-parse", args.base_sha or args.base_ref)
        if bs.returncode == 0:
            base_sha_resolved = bs.stdout.strip()
    cache_active = bool(head_tree and base_sha_resolved)
    if args.cache and not cache_active:
        print("[fast-lane] cache desactive : tree-hash ou base illisible",
              file=sys.stderr)

    effect_failures: list[str] = []
    # Le CORPS de la PR est un canal de la voie rapide (#22209, tranche 58).
    # Deux sources, un seul etat :
    #   - `FAST_LANE_PR_BODY` : pose par le job `Always-on commenters` ;
    #   - `PR_BODY` : exporte par le bootstrap "Body live" du job
    #     `Always-on guards` (lecture LIVE par API, #15697).
    # Un garde NON-commentaire doit pouvoir le lire : c'est ce qui permet
    # d'absorber un workflow dont le detecteur applique des exemptions
    # par-cellules ecrites dans le corps de la PR (porte d'escape du
    # ratchet source-output). Le corps est ECRIT DANS UN FICHIER et passe par
    # chemin : c'est du texte non fiable (du repo), jamais inline dans une
    # ligne de commande.
    body_raw = os.environ.get("FAST_LANE_PR_BODY")
    if body_raw is None:
        body_raw = os.environ.get("PR_BODY")
    if body_raw:
        body_path = tmp / "pr_body.txt"
        body_path.write_text(body_raw, encoding="utf-8")
        ctx["pr_body_file"] = str(body_path)
    # Le merge-base est rempli dans TOUS les modes (#25510, tranche 61) : un
    # garde qui mesure l'apport de la PR contre sa souche le prend dans son argv
    # (`{merge_base}`), il n'est pas reserve aux detecteurs a effets de bord. Il
    # part de la tete de la PR : sur la ref de fusion, la souche de `HEAD` est la
    # base elle-meme, et l'avance de la base serait imputee a la PR. Les
    # detecteurs a effets gardent `HEAD`, la forme de leurs workflows sources.
    merged = git("merge-base", args.base_ref,
                 "HEAD" if args.effects else (args.head_sha or "HEAD"))
    ctx["merge_base"] = merged.stdout.strip() if merged.returncode == 0 else ""
    if args.effects:
        # Contexte des detecteurs a effets de bord, construit UNE fois. La
        # base est le merge-base (ce que les workflows sources utilisent),
        # pas `base_sha` : une PR basee sur un main ancien doit etre jugee
        # sur son apport, et `base_sha` sert de reference de re-scan.
        if not ctx["merge_base"]:
            print("[fast-lane][effets] merge-base introuvable : les "
                  "detecteurs s'abstiennent, aucun verdict n'est fabrique",
                  file=sys.stderr)
        if args.base_sha:
            ns = git("diff", "-M", "--name-status",
                     f"{args.base_sha}...{args.head_sha or 'HEAD'}",
                     "--", "MyIA.AI.Notebooks/")
            ns_path = tmp / "name_status.txt"
            ns_path.write_text(ns.stdout, encoding="utf-8")
            ctx["name_status_file"] = str(ns_path)

    # -- phase 1 : HEAD, aucun garde ne mute l'arbre -------------------------
    def scan_head(guard: Guard) -> tuple[int, str, str, str | None]:
        """Un garde de phase 1 -> (rc, log, ligne de journal, cle a memoriser).

        Appelee depuis plusieurs fils (#25510) : elle ne lit que des donnees
        figees (`ctx`, `changed`, `cache`) et n'ecrit rien de partage. Resultats,
        cache et journal sont ecrits par le fil principal, dans l'ordre du
        registre.
        """
        if guard.pre_argv:
            # Pre-controle (self-test du detecteur, #11685) : un rc non nul
            # EST le verdict du garde et le scan n'est pas execute -- un
            # detecteur qui ne prouve pas qu'il tire ne doit pas rendre vert.
            rc, log = run_argv(guard.pre_argv, ctx)
            if rc != 0:
                return rc, log, (f"[fast-lane] pre-contrôle {guard.name} : "
                                 f"exit {rc} -- garde non execute"), None
        if guard.iterates_paths:
            # Fidelite aux boucles d'origine : les workflows iteratifs
            # sautent les fichiers SUPPRIMES par la PR (`[ -f "$nb" ] ||
            # continue`). Un chemin absent passe au detecteur rendrait son
            # code "illisible" (rc=2), qui sans ce filtre deviendrait un
            # faux verdict sur un fichier que l'original n'examinait pas.
            # `iterate_paths` (si renseigne) restreint l'ITERATION au glob
            # d'actifs, distinct du declencheur `paths` -- sans lui, le
            # detecteur/workflow present dans `paths` serait passe au
            # detecteur de notebooks -> rc=2 -> faux echec (incident
            # #13220 : la PR qui ajoute la garde echouait dessus).
            iter_patterns = guard.iterate_paths or guard.paths
            arg_paths = sorted({f for f in changed
                                for p in iter_patterns
                                if path_matches(f, p)
                                and (REPO_ROOT / f).is_file()})
            key = None
            if cache_active:
                key = _verdict_key(head_tree, base_sha_resolved, guard,
                                   tuple(arg_paths))
                hit = cache.get(key)
                if hit is not None and hit[0] == 0:
                    return 0, hit[1], (
                        f"[fast-lane] cache {guard.name} : exit 0 "
                        f"({len(arg_paths)} fichier(s), verdict reutilise)"
                    ), None
            rc, log = run_iter(guard.argv, arg_paths, ctx,
                               warn_rc=guard.warn_rc,
                               fail_on_all_warn=guard.fail_on_all_warn)
            return rc, log, (f"[fast-lane] phase 1 {guard.name} (iter sur "
                             f"{len(arg_paths)} fichier(s)) : exit {rc}"), key
        key = None
        if cache_active and not guard.delta_argv:
            key = _verdict_key(head_tree, base_sha_resolved, guard)
            hit = cache.get(key)
            if hit is not None and hit[0] == 0:
                return 0, hit[1], (f"[fast-lane] cache {guard.name} : exit 0 "
                                   "(verdict reutilise)"), None
        rc, log = run_argv(guard.argv, ctx)
        if guard.delta_argv:
            dest = tmp / f"{tmp_id(guard.name)}.head.json"
            dest.write_text(payload_of(log), encoding="utf-8")
            return rc, log, (f"[fast-lane] phase 1 (HEAD) {guard.name} : "
                             "scan capture"), None
        return rc, log, f"[fast-lane] phase 1 {guard.name} : exit {rc}", key

    # Les detecteurs a effets de bord (`commenters`) ecrivent sur la PR : ils
    # restent en serie, a leur rang, dans le fil principal.
    jobs = phase1_jobs()
    pool = ThreadPoolExecutor(max_workers=jobs) if jobs > 1 else None
    try:
        pending = {g.name: pool.submit(scan_head, g)
                   for g in selected if pool and not g.commenters}
        for guard in selected:
            if guard.commenters:
                rc, log, failures = run_effects(guard, ctx, args.dry_run)
                effect_failures.extend(f"{guard.name} / {f}" for f in failures)
                results[guard.name] = (rc, log)
                print(f"[fast-lane] effets {guard.name} : exit {rc}"
                      f"{' (detecteur en panne)' if failures else ''}")
                continue
            rc, log, line, key = (pending[guard.name].result() if pool
                                  else scan_head(guard))
            print(line)
            head = tmp / f"{tmp_id(guard.name)}.head.json"
            if guard.delta_argv and line.endswith("scan capture"):
                head_json[guard.name] = str(head)
                continue
            results[guard.name] = (rc, log)
            if key is not None and rc == 0:
                cache[key] = [rc, log]
    finally:
        if pool:
            pool.shutdown(wait=True, cancel_futures=True)

    if args.cache:
        _cache_save(cache_path, cache)

    # -- phase 2 : UNE bascule pour tous les gardes delta --------------------
    delta_guards = [g for g in selected if g.delta_argv]
    base_json: dict[str, str] = {}
    if delta_guards:
        swap = sorted({p for g in delta_guards for p in g.swap_paths})
        if not args.base_sha:
            print("[fast-lane] pas de base-sha : phase delta ignoree",
                  file=sys.stderr)
        else:
            print(f"[fast-lane] phase 2 : bascule de {swap} "
                  f"vers {args.base_sha[:12]}")
            swapped = git("checkout", args.base_sha, "--", *swap)
            if swapped.returncode != 0:
                raise SystemExit("[fast-lane] bascule impossible : "
                                 f"{swapped.stderr.strip()}")
            try:
                for guard in delta_guards:
                    _, log = run_argv(guard.argv, ctx)
                    dest = tmp / f"{tmp_id(guard.name)}.base.json"
                    dest.write_text(payload_of(log), encoding="utf-8")
                    base_json[guard.name] = str(dest)
            finally:
                git("checkout", "HEAD", "--", *swap)
                # git checkout <tree> -- <path> ne supprime pas les fichiers
                # absents de <tree> : les renames base->HEAD laissent des
                # additions fantomes qu'on purge avant l'attestation.
                st = git("status", "--porcelain", "--", *swap)
                stale = stale_added_paths(st.stdout)
                if stale:
                    git("rm", "-fq", "--", *stale)
            clean, dirt = tree_is_clean(swap)
            if not clean:
                # Arret net : les verdicts suivants porteraient sur un arbre
                # dont on ne sait plus ce qu'il contient. On ne publie RIEN,
                # dans les DEUX modes -- c'est la partie fail-closed, et
                # elle ne bouge pas.
                msg = ("[fast-lane] l'arbre n'est PAS revenu a son etat "
                       "apres la bascule -- aucun verdict ne sera publie."
                       "\n" + dirt)
                if args.shadow:
                    # ... mais en OMBRE le job ne doit pas rougir pour
                    # autant. Le check du job s'appelle `Fast lane (ombre)
                    # -- N gardes, 1 checkout` : il ne contient pas
                    # `advisory`, donc `pr_gate` le compte comme un defaut
                    # et BLOQUE la PR. Une panne de la voie ombre bloque
                    # alors une PR saine -- exactement ce que la phase
                    # pilote promet de ne pas faire. Mesure du 2026-08-25 :
                    # #12820 etait retenue par ce chemin (run 32774643069)
                    # sans porter aucun defaut propre.
                    print(msg, file=sys.stderr)
                    print("[fast-lane] mode ombre : panne interne signalee,"
                          " job non bloquant (exit 0).", file=sys.stderr)
                    return 0
                raise SystemExit(msg)
            print("[fast-lane] phase 2 : arbre restaure et verifie")

    # -- phase 3 : comparaisons delta ---------------------------------------
    for guard in delta_guards:
        if guard.name not in base_json:
            results[guard.name] = (
                0, "[fast-lane] phase delta non executee (pas de base)")
            continue
        local = dict(ctx, base_json=base_json[guard.name],
                     head_json=head_json[guard.name])
        rc, log = run_argv(guard.delta_argv, local)
        results[guard.name] = (rc, log)
        print(f"[fast-lane] phase 3 {guard.name} : exit {rc}")

    # -- emission ------------------------------------------------------------
    # Mode MIXTE (#12567, tranche 1 d'absorption) : un garde `absorbed` rend
    # son verdict SOUS SON NOM CANONIQUE avec une conclusion REELLE meme quand
    # la lane tourne en ombre -- c'est le basculement annonce par le pilote,
    # applique garde par garde. Les gardes du pilote conservent le prefixe
    # ombre et la neutralisation jusqu'a la conclusion de la comparaison.
    head_sha = args.head_sha or git("rev-parse", "HEAD").stdout.strip()
    blocking_failed = False
    # T-H (#25510) : la publication est **idempotente**. Un verdict deja
    # publie sur CETTE tete, avec le meme nom, la meme conclusion et le meme
    # titre, n'est pas republie : le POST coute une ecriture de quota.
    #
    # Ce qui ramene la voie rapide sur la MEME tete (mesure sur les
    # appelants, 2026-11-13) :
    #   - `reopened` -- une PR fermee puis rouverte garde son head sha
    #     (`always-on-guards.yml`, `always-on-commenters.yml:48` :
    #     `[ opened, synchronize, reopened ]`) ;
    #   - `ready_for_review` (`always-on-guards.yml`, #25510) -- une PR
    #     brouillon marquee prete garde son head sha ;
    #   - le rejeu d'un job sur le meme run (`gh run rerun <run> --job
    #     <job>`) ;
    #   - le `workflow_dispatch` de la voie ombre (`fast-lane-shadow.yml`),
    #     qui ne change pas la ref.
    #
    # Le declencheur `edited` n'est PLUS declare par aucun appelant : il a
    # ete retire volontairement (#22331 -- une edition de body annulait le
    # run de contenu en file et le renvoyait en fin de file, 113/268
    # re-declenchements a tete egale). C'etait justement la source de
    # re-declenchements a tete egale ; les causes restantes sont ci-dessus.
    # Le verdict reste visible (il est deja dans l'API) et son `started_at`
    # ne bouge pas -- c'est le comportement voulu d'un verdict stable.
    existing: dict[str, tuple[str, str]] = {}
    if not args.dry_run and selected:
        existing = latest_check_runs(args.repo, head_sha)
        if existing:
            print(f"[fast-lane] {len(existing)} verdict(s) deja presents sur "
                  f"la tete -- publication identique non republiee")
    published = 0
    skipped = 0
    refused = 0
    for guard in selected:
        rc, log = results.get(guard.name, (0, "(aucune sortie)"))
        # #17941 : un rc de warn_rc arriving ici est un incident du GARDE
        # (Pattern 0 : gh/git en echec avant toute analyse) -- ni une faute
        # de la PR ni un quitus vert. Les gardes Pattern 1 ont deja absorbe
        # leurs warn_rc fichier-par-fichier dans run_iter (skip de fichier,
        # ils n'atteignent pas ce point avec un rc warn). Emission en neutral
        # -- pr_gate compte neutral comme vert (CONCLUSION_OK), le check-run
        # porte donc un etat DISTINCT et lisible sans bloquer la PR.
        incident = rc != 0 and rc in guard.warn_rc
        if incident:
            rc = 0  # meme mapping que conclusion_for : un seul verdict
        effective_shadow = args.shadow and not guard.absorbed
        conclusion = conclusion_for(guard, rc, shadow=effective_shadow)
        if incident:
            conclusion = "neutral"
            title = ("verdict inconnu -- incident du garde, rien n'a ete analyse")
        elif rc == 0:
            title = "OK"
        elif guard.blocking:
            title = ("echec (ombre : non bloquant)" if effective_shadow
                     else "echec")
        else:
            title = "signale (advisory)"
        name = ((SHADOW_PREFIX + guard.name) if effective_shadow
                else guard.name)
        check_title = f"{guard.name} -- {title}"
        if existing.get(name) == (conclusion, check_title):
            skipped += 1
            print(f"[fast-lane] verdict identique deja publie : {name}")
        elif emit_check_run(
            args.repo, head_sha, name, conclusion,
            check_title,
            f"Source : `{guard.source}`\n\n```\n{log}\n```",
            args.dry_run,
        ):
            published += 1
        else:
            refused += 1
        if guard.blocking and rc != 0 and not effective_shadow:
            blocking_failed = True

    verdict = ("au moins un bloquant en echec" if blocking_failed
               else "aucun bloquant en echec")
    print(f"[fast-lane] {len(selected)} garde(s) evalue(s), {verdict}")
    # T-H (#25510) : le COMPTE des publications est dans le journal du job.
    # C'est la seule mesure qui rend le quota lisible sans l'instrumenter :
    # avant, une publication refusee disparaitait dans le stderr d'un garde.
    print(f"[fast-lane] publications : {published} publiee(s), "
          f"{skipped} identique(s) non republiee(s), {refused} refusee(s)")

    # En mode ombre le job ne rougit jamais : il observe, il ne juge pas
    # encore. Les verdicts vivent dans les check-runs. En mode MIXTE
    # (#12567), `blocking_failed` ne compte deja que les gardes reels
    # (absorbes, ou lane --no-shadow) : si l'un d'eux echoue, le job DOIT
    # rougir, meme si le reste de la lane observe.
    if effect_failures:
        # Une panne de detecteur a effets de bord rougit le job MEME en ombre :
        # ce n'est pas un verdict sur la PR, c'est un organe casse, et les
        # workflows d'origine rougissaient sur ces codes.
        print("[fast-lane][effets] panne(s) de detecteur : "
              + ", ".join(effect_failures), file=sys.stderr)
        return 1
    if args.shadow and not blocking_failed:
        return 0
    return 1 if blocking_failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
