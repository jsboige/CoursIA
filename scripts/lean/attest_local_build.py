#!/usr/bin/env python3
r"""Atteste un `lake build` **local** d'une PR qui touche du Lean (#24989).

Pourquoi cet organe existe
--------------------------
La regle HARD `lean-merge-discipline.md` §1 exige un `lake build` local par
ai-01 avant tout merge d'une PR Lean : le vert de la CI ne le remplace pas
(incident #866, revert #885). Depuis le retrait du dossier (2026-11-05),
l'APPROVE du coordinateur est la seule porte de `merge_ready` -- la regle ne
tenait plus que par sa vigilance. La garde
`scripts/coordination/merge_ready.py` (`lean:no-local-build-attestation`)
exige desormais une **preuve** ; cet organe la produit.

Il n'ecrit jamais l'attestation a la main : le format est partage avec la
garde via `scripts/lean/lean_build_attestation.py` (un seul lecteur du
format).

Ce que fait l'organe, dans cet ordre
------------------------------------
1. verifie que le login gh courant est `myia-ai-01` -- l'attestation est un
   acte du **coordinateur** ; une lane ne s'atteste pas elle-meme ;
2. resout les lakes touches par le diff (manifeste `scripts/lean/ci_lakes.json`,
   dispatcher `lake_matrix_dispatch.py`) ;
3. cree un **worktree detache** a la tete de la PR ;
4. pour chaque lake : verifie que `lean-toolchain` est identique a celui du
   cache chaud et que `lake-manifest.json` decrit le **meme graphe** de
   dependances (comparaison par graphe depuis #25370 : le `name` racine et
   les `inputRev` ne decrivent pas le graphe), puis **jonctionne**
   `.lake/packages` sur le cache (le cache est deja chaud : un
   `lake exe cache get` borne a 60 s suffirait a le remplacer, cf. incident
   2026-07-24/29) ;
5. lance `lake build` via `scripts/lean/lean_exec.py` -- l'organe de build
   borne (admission machine-wide, Job Object kill-on-close, budget, controle
   d'orphelins). L'organe **ne reimplementait** pas la discipline de build ;
   depuis #26699, le build est **cible** (`--modules auto`) : les modules
   touches, leurs jumeaux `_en` et leurs dependants, et le `.lake/build` du
   projet est **conserve** entre deux essais ;
6. nettoie : jonction **seule** (`cmd /c rmdir`, qui ne touche jamais la
   cible), puis `.lake`, puis `git worktree remove` **sans `--force`** ;
7. **sur SUCCESS seulement**, poste sous `myia-ai-01` un commentaire dont la
   premiere ligne est `[ACTION] lake build local` et qui cite le SHA complet
   de la tete, les lakes et le nombre de jobs.

Sur echec (build en echec, timeout, orphelins, cache incompatible), l'organe
ne poste **rien** : une attestation absente vaut mieux qu'une attestation
fausse. Le refus est explicite dans la sortie et dans le code de retour.

Budget et parallélisme
----------------------
`lean_exec` distingue deux grandeurs qu'il ne faut pas confondre : le
**budget** (les places reservees dans le cap machine-wide, qui compte des
PROCESSUS) et la **parallelisme accordee** (les compilations concurrentes,
qui borne `LEAN_NUM_THREADS` -- le seul levier mesure qui agit sur la
concurrence reelle, cf. #26480). Ses defauts se contredisent : `budget = 2`
places reservees, `jobs = cpu // 4` (8 sur un hote a 32 coeurs). L'organe
passe donc les deux explicitement et les aligne : le budget couvre les
compilations **et** le scheduler `lake`, sinon il sous-compte l'occupation
reelle et la supervision tue un run qui utilise exactement le parallélisme
qu'on lui a accorde.

Usage
-----
    python scripts/lean/attest_local_build.py <PR> [--repo jsboige/CoursIA]
                                              [--dry-run] [--json]
                                              [--jobs N] [--budget N]
                                              [--modules auto|all]
                                              [--cache-root DIR]
                                              [--pivots-root DIR]

Racine des pivots et MAX_PATH (Windows)
--------------------------------------
Le cache chaud des lakes vit dans un **pivot** hors du clone de travail ; la
racine qui les porte est surchargeable par `COURSIA_LEAN_PIVOT_ROOT` ou par
`--pivots-root` (meme effet : la variable est lue a chaque appel de
`pivot_root()`).

Par defaut, cette racine est `<clone principal>/.tmp/pivots` : le clone
principal est resolu par git (`--git-common-dir`), et le scratch partage
est le SEUL endroit ou un organe ecrit depuis le 23/12 (la racine des
disques des machines est tenue propre). Un dossier ancien deja populate
(pose a cote du depot, donc a la racine du disque) reste utilise tant que
le nouveau n'existe pas : un cache chaud se reconstruit en heures, et rien
n'est deplace ni supprime.

La surcharge n'est pas un caprice : sur Windows, `lean.exe` (elan) n'est pas
`longPathAware` -- son executable reste plafonne (mesure du 2026-12-15 :
aucune occurrence de `longPathAware` en ASCII ni en UTF-16LE dans les
toolchains v4.11.0 et v4.25.0 ; `LongPathsEnabled=1` et
`core.longpaths=true` ne changent rien). Le plafond **reel** est plus bas que
`MAX_PATH` : sur ce siege (toolchain v4.33.1), un artefact dont le chemin
absolu fait 249 caracteres s'ecrit, **250 echoue** en `failed to write` --
alors que la meme chaine est creee sans erreur par `CreateFileW` (267
caracteres et plus). Le seuil est donc celui de la **couche d'ecriture de
Lean**, pas celui du systeme de fichiers ; la lecture, elle, tolere 258
caracteres (echec a 265). Un message qui ne dit rien du chemin.

Deux consequences, mesurees :
- le chemin le plus long **deja present** dans le cache n'est pas le bon
  temoin (des `.patch` sans rapport le dominent) ; c'est le chemin du
  `.olean` que Lean doit ecrire qui compte -- `measure_artifact_depth` le
  **predit** a partir des sources, avant le build ;
- sur la racine par defaut, l'artefact le plus long predit mesure 297
  caracteres : le build ne peut pas ecrire ses modules les plus profonds.
  **Le lecteur de substitution n'est pas le remede** : `subst L: <dossier-
  du-lac>` raccourcit le chemin *typee*, mais Lean et Lake resorbent la
  racine reelle avant d'ecrire l'artefact -- le chemin passe a `lean.exe`
  reste la forme physique. Mesure du 15/12 (build reel sous `L:`) : la
  forme typee annoncait 212 caracteres (marge +37), l'artefact reellement
  ecrit mesurait **280** (marge -31), et le build echouait en `failed to
  write` sur un module ecrit a 255 caracteres. Les mesures de profondeur se
  font donc sur la forme **physique** (`physical_root`), et le remede qui
  passe est un lac **physiquement** court (deplace sur une racine courte du
  disque) ou le backend WSL.

`--pivots-root` permet donc de rejouer un build sur une racine courte sans
deplacer le depot ni modifier le cache chaud.

Portee du build (#26699)
------------------------
`--modules auto` (defaut) ne construit que les modules **touches** par le
diff, leurs **jumeaux `_en`** et leurs **dependants** dans le lac ; le lac
entier (`--modules all`) reste disponible. Le `.lake/build` du projet est
**conserve** entre deux essais (`--cache-root`, par defaut sous le
scratch du clone principal) : un timeout ne jette plus une heure de
compilation.

Sortie : JSON sur stdout avec le verdict, les lakes, les cibles construites,
la duree, le SHA atteste et l'identifiant du commentaire poste (vide si rien
n'a ete poste).
"""

from __future__ import annotations

import argparse
import base64
import fnmatch
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
LEAN_DIR = SCRIPTS_DIR / "lean"
for _dossier in (SCRIPTS_DIR / "ci", LEAN_DIR):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import lake_matrix_dispatch  # noqa: E402
import lean_build_attestation as attestation  # noqa: E402

import attest_build_targets  # noqa: E402
import guest_root as guest  # noqa: E402
from prune_merged_worktrees import is_link_like  # noqa: E402

DEFAULT_REPO = "jsboige/CoursIA"
MANIFEST_PATH = LEAN_DIR / "ci_lakes.json"
LEAN_EXEC = LEAN_DIR / "lean_exec.py"

# --------------------------------------------------------------------------
# #26630 -- le cache chaud se RESOUT par toolchain, il n'est plus fige.
#
# Un seul pivot (`JeuDeLaVie/conway_lean`, toolchain v4.33.0) rendait trois lakes
# INMERGEABLES PAR CONSTRUCTION : `formal_logic` (v4.33.1),
# `socialchoicepeters` (v4.32.1) et `conwaycgt` (v4.33.0-rc1) ne peuvent pas
# emprunter le cache d'une autre toolchain -- le build est produit par la
# toolchain du lake. Instance : #25236, dont `formal_logic` etait refuse
# AVANT tout build, alors que les trois autres lakes de la meme PR etaient
# verts en local.
#
# Le pivot n'est donc plus un CHEMIN FIGE : c'est le lac du clone courant dont
# le `lean-toolchain` porte la toolchain du lake atteste ET dont le
# `.lake/packages` est chaud. La table se resout a l'EXECUTION : un lake
# prechauffe devient pivot de sa toolchain, sans table a maintenir.
#
# Un lake dont la toolchain n'a aucun cache chaud n'est pas un echec de build :
# l'organe sort avec le motif distinct `no-warm-cache-for-toolchain` et la
# commande de prechauffage.
# --------------------------------------------------------------------------

#: Motif distinct quand la toolchain du lake n'a aucun cache chaud.
NO_WARM_CACHE = "no-warm-cache-for-toolchain"
#: Motif distinct quand les caches chauds existent mais sont incompatibles.
NO_COMPATIBLE_WARM_CACHE = "no-compatible-warm-cache"
LAKE_NOT_IN_CLONE = "lake-absent-du-clone"

#: Sous-dossier qui porte le checkout Mathlib chaud (cible de la junction).
WARM_PACKAGES = Path(".lake") / "packages"

#: Variable d'environnement qui designates la RACINE des pivots prechauffes
#: hors clone principal.
PIVOT_ROOT_ENV = "COURSIA_LEAN_PIVOT_ROOT"

#: Plafond de fichiers parcourus par `measure_pivot_depth` (borne de temps).
MAX_SCANNED_FILES = 400_000

#: Plafond de chemin DOS sur Windows (`MAX_PATH`) : contexte, pas le seuil
#: operatoire. Un executable qui n'est pas `longPathAware` s'y heurte.
WINDOWS_MAX_PATH = 260

#: Plafond **reel d'ecriture** de `lean.exe`, mesure le 2026-12-15 sur ce
#: siege (toolchain elan v4.33.1) : un chemin absolu de 249 caracteres
#: s'ecrit, un chemin de 250 echoue en `failed to write` — alors que la
#: meme chaine est creee sans erreur par `CreateFileW` (267 caracteres et
#: plus, sondes dans le repertoire du module fautif). Le seuil est donc celui
#: de la couche d'ecriture de Lean, pas celui du systeme de fichiers.
LEAN_WRITE_MAX_PATH = 249

#: Nom du manifeste des lakes, DANS un depot (il sert aussi a decrire les
#: lakes d'un pivot : un worktree detache est un depot, donc il porte le
#: meme manifeste).
LAKES_MANIFEST_RELATIVE = Path("scripts") / "lean" / "ci_lakes.json"

#: Timeout du build, en secondes. Deux modules a cache chaud prennent ~90 s
#: (mesure du coordinateur) ; le budget laisse une marge large sans devenir
#: une attente non bornee.
DEFAULT_TIMEOUT = 1800.0

#: Timeout du `lake build` par lake.
DEFAULT_LAKE_TIMEOUT = 900.0

#: Timeout **par lake**, en secondes. Un lake dont le build complet depasse
#: le defaut general a besoin d'un budget propre : coupe a 900 s, il rend
#: `exit 124` **sans** que le code soit en faute, et l'attestation echoue
#: alors qu'aucune compilation n'a echoue.
#:
#: Mesure du 15/11 (dispatch du coordinateur, sur ai-01) :
#:
#: - #25585 : `exit 124` a **904 s**, 8 752 / 8 802 modules construits ;
#: - #26282 : `exit 124` a **903 s**, 8 773 / 8 804 modules construits.
#:
#: Les deux lakes concernes sont `conway` (celui de `JeuDeLaVie/conway_lean`,
#: dont le build entraine Mathlib). Le budget porte a 2 400 s laisse la
#: marge mesuree (le build complet deborde de ~1 100 modules, soit ~10 % du
#: budget restant) sans devenir une attente non bornee. Tous les autres
#: lakes gardent le defaut general.
LAKE_TIMEOUTS: dict[str, float] = {
    "conway": 2400.0,
}

#: Parallélisme accordé a `lake build` : nombre de compilations concurrentes.
#: La valeur implicite de `lean_exec` est `cpu // 4` (8 sur un hote a 32
#: coeurs), ce qui contredit son budget implicite (2 places) : les deux
#: grandeurs sont passees explicitement par l'organe (#26480).
DEFAULT_BUILD_JOBS = 3

#: Places reservees dans le cap machine-wide. Le cap compte des PROCESSUS :
#: un run qui heberge `jobs` compilations concurrentes heberge en plus le
#: scheduler `lake`. Le budget doit donc couvrir les deux, sans quoi il
#: sous-compte l'occupation reelle (#26480).
DEFAULT_BUILD_BUDGET = DEFAULT_BUILD_JOBS + 1

#: Les backends d'execution confinee que `lean_exec.py` accepte. Le defaut
#: est `native` -- **inchange**. Le backend `wsl` est un **remede mesure**
#: (le chemin d'ecriture de l'artefact depasse la limite de 249 caracteres
#: sur la forme physique Windows, cf. #32283) : il se pose **explicitement**,
#: jamais par defaut.
BACKENDS = ("native", "wsl")

# --------------------------------------------------------------------------
# #26699 -- le build CIBLE, et le cache de build du projet conserve.
#
# L'organe construisait le lac ENTIER : sur `conway`, 8 802 cibles et
# plusieurs heures (trois essais du coordinateur le 15/11, tous expires),
# pour une PR qui ne touchait que trois fichiers `.lean`. La cause est la
# PORTEE du build, pas le parallélisme.
#
# Deux leviers, donc deux modes :
#   `auto` -- le build se limite aux modules touches, a leurs jumeaux `_en`
#             et a leurs dependants dans le lac (`attest_build_targets`) ;
#   `all`  -- le lac entier, comme avant (le mode historique reste
#             disponible, et le repli quand la resolution echoue).
#
# Le cache de build du PROJET (`.lake/build`, les oleans du lac lui-meme --
# ceux de Mathlib vivent dans `.lake/packages`, hors de ce cache) est
# conserve entre deux essais : un timeout ne jette plus une heure de
# compilation. Le chemin du worktree est DETERMINISTE (par PR) pour que les
# traces de lake restent valides d'un essai a l'autre.
# --------------------------------------------------------------------------

#: Mode de resolution des cibles : `auto` (cible) ou `all` (lac entier).
MODULES_AUTO = "auto"
MODULES_ALL = "all"

# --------------------------------------------------------------------------
# #34120 -- plus AUCUN dossier a la RACINE d'un disque.
#
# Depuis le 23/12, la racine des disques des machines est tenue propre : tout
# ce qu'un organe ecrit passe par `<clone principal>/.tmp/`. Trois
# emplacements de cet organe vivaient A COTE du depot -- donc a la racine du
# disque quand le clone y est pose (`D:\coursia-lean-pivots`,
# `D:\attest-lean-cache`, `D:\attest-lean-wt-pr-42`).
#
# La racine par defaut devient `<clone principal>/.tmp/...`, ou le clone
# principal est resolu par GIT et non par `REPO_ROOT.parent` : dans un
# worktree lie, `REPO_ROOT.parent` est le dossier du worktree ; dans le
# clone principal pose a la racine du disque, c'est la racine DU DISQUE.
# `git rev-parse --path-format=absolute --git-common-dir` rend le depot
# COMMUN : son parent est le clone principal, dans les deux cas.
#
# Les noms restent COURT, deliberement : `lean.exe` n'est pas `longPathAware`
# et le plafond d'ECRITURE mesure vaut 249 caracteres (`LEAN_WRITE_MAX_PATH`)
# -- un chemin par defaut plus long que l'ancien rendrait chaque build un
# peu moins viable. Mesure sur le siege d'ai-01 :
# `D:\CoursIA\.tmp\pivots` (21 caracteres) contre `D:\coursia-lean-pivots`
# (22) ; `D:\CoursIA\.tmp\at-<PR>` (22) contre `D:\attest-lean-wt-pr-<PR>`
# (24). Aucun defaut n'est plus long que l'ancien.
# --------------------------------------------------------------------------

#: Dossier de scratch du clone principal : le seul ou l'on ecrit depuis le
#: 23/12 (les lanes y posent leurs worktrees).
SCRATCH_DIRNAME = ".tmp"

#: Racine des pivots prechauffes, sous le scratch du clone principal.
PIVOT_DIRNAME = "pivots"

#: Nom ANCIEN de la racine des pivots, pose A COTE du depot -- donc a la
#: racine du disque quand le clone y est pose. Il reste lu : un cache
#: chaud deja populate est trouve la ou il est, plutot que reconstruit.
OLD_PIVOT_DIRNAME = "coursia-lean-pivots"

#: Repertoire du cache de build du projet, sous le scratch du clone
#: principal : meme volume que les worktrees (le deplacement du cache est
#: alors un renommage, pas une copie). Le dossier est IGNORE par git : un
#: cache n'est jamais commite.
CACHE_DIRNAME = "cache"

#: Nom ANCIEN du cache de build, pose A COTE du depot. Il reste lu, pour la
#: meme raison que `OLD_PIVOT_DIRNAME`.
OLD_CACHE_DIRNAME = "attest-lean-cache"

#: Prefixe du worktree d'attestation, sous le scratch du clone principal.
#: Pas `wt-` : c'est le nom que les lanes donnent a la main a leurs
#: worktrees, et l'organe retire ce qu'il trouve a son propre chemin.
WORKTREE_PREFIX = "at-"

#: Racines dont le choix a ete annonce (une ligne par racine et par
#: processus : l'organe appelle ces resolveurs plusieurs fois par tour).
_RACINES_ANNONCEES: set[str] = set()


class OrganError(RuntimeError):
    """L'organe n'a pas pu produire d'attestation."""


def _run(cmd: list[str], *, cwd: Path | None = None, timeout: float | None = None,
         env: dict[str, str] | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        env=env,
    )


def raison_alignement_budget(jobs: int, budget: int) -> str:
    """Raison pour laquelle le couple (jobs, budget) est incoherent.

    Vide = couple aligne. Deux fautes distinctes sont nommees :

    - **budget < jobs + 1** : le cap machine-wide compte des processus, et un
      run qui heberge `jobs` compilations heberge en plus le scheduler
      `lake`. Un budget inferieur sous-compte l'occupation reelle -- et la
      supervision compare le seuil a la **parallelisme accordee**
      (`effective_granted`), pas au budget : un budget trop petit tue le run
      qui utilise exactement le parallélisme qu'on lui a accorde (#26480) ;
    - **budget > jobs + 1** : le cap reserve des places que le run
      n'occupera pas, ce qui refuse des runs a tort sous un cap serre.

    Fonction **pure** : elle se teste sans Windows, sans Lake, sans
    toolchain.
    """
    if jobs < 1:
        return "parallélisme accordé {} : il doit valoir au moins 1".format(jobs)
    if budget < jobs + 1:
        return (
            "budget {} : il doit couvrir les {} compilations ET le scheduler "
            "`lake` (soit au moins {})".format(budget, jobs, jobs + 1)
        )
    if budget > jobs + 1:
        return (
            "budget {} : il reserve {} places pour un run qui n'occupe que "
            "{} compilations et un scheduler (soit {})".format(
                budget, budget, jobs, jobs + 1
            )
        )
    return ""


def lake_timeout(lake: dict | str, timeout: float | None = None) -> float:
    """Timeout effectif du build d'un lake, en secondes.

    `timeout` non nul est une **surcharge explicite** (ligne de commande) :
    elle prime toujours, y compris sur le budget propre du lake. Sinon le
    defaut general s'applique, sauf pour les lakes de `LAKE_TIMEOUTS` dont le
    build complet le depasse.

    Fonction **pure** : elle se teste sans Windows, sans Lake, sans
    toolchain.
    """
    if timeout is not None:
        return float(timeout)
    nom = lake if isinstance(lake, str) else (lake or {}).get("lake", "")
    return float(LAKE_TIMEOUTS.get(nom, DEFAULT_LAKE_TIMEOUT))


def build_failure_reason(payload: dict, violation: str | None = None) -> str:
    """Raison de l'echec d'un build de lake.

    Un **timeout** n'est pas un **echec de compilation**. Les deux se
    lisaient jusqu'ici de la meme facon ("lake build a echoue (exit_code=)"),
    alors que `builds[].status` dit bien `timeout` : le diagnostic
    renvoyait a une faute de code la ou le defaut etait un **budget de
    temps** (mesure du 15/11 : #25585 `exit 124` a 904 s, 8 752 / 8 802
    modules construits ; #26282 `exit 124` a 903 s, 8 773 / 8 804).

    Fonction **pure** : elle se teste sans Windows, sans Lake, sans
    toolchain.
    """
    if violation:
        return "violation du budget de concurrence : {}".format(violation)
    exit_code = payload.get("exit_code")
    if (payload.get("status") or "").lower() == "timeout":
        return "timeout du lake build (exit_code={})".format(exit_code)
    return "lake build a echoue (exit_code={})".format(exit_code)


def is_pure_timeout(build: dict) -> bool:
    """Vrai si un build est un **timeout pur**.

    Un timeout pur est un build **tue au minuteur** (`status == "timeout"`),
    **sans** violation du budget de concurrence et **sans** erreur de
    compilation nommee : c'est un depassement du **budget de temps**, pas une
    faute de code. La CI compile le meme lac en vert (cache Lake chaud), donc
    un timeout pur ne refuse pas la PR : il est atteste comme deferral CI
    (#27516 volet 3).

    Les deux exclusions sont portees par des champs DISTINCTS du status :
    une violation de budget de concurrence (`budget_violation`) est une
    cause de depassement qui se re-essaye (pas un timeout pur), et une
    erreur de compilation nommee (`errors`) est une faute de code, jamais un
    timeout. Fonction **pure** : elle se teste sans Windows ni Lake.
    """
    if (build.get("status") or "").lower() != "timeout":
        return False
    if build.get("budget_violation"):
        return False
    if build.get("errors"):
        return False
    return True


def gh_json(repo: str, path: str) -> object:
    """Lecture REST via ``gh`` (le jeton du processus courant)."""
    proc = _run(["gh", "api", path])
    if proc.returncode != 0:
        raise OrganError(
            "gh api {} a echoue (rc={}) : {}".format(
                path, proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
            )
        )
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise OrganError("gh api {} : reponse non-JSON".format(path)) from exc


def current_login() -> str:
    """Login gh actif (l'attestation n'est valable que sous le coordinateur)."""
    proc = _run(["gh", "api", "user", "--jq", ".login"])
    if proc.returncode != 0:
        raise OrganError(
            "gh api user a echoue (rc={}) : {}".format(
                proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
            )
        )
    return (proc.stdout or "").strip()


def pr_files(repo: str, pr: int) -> list[str]:
    """Chemins du diff de la PR (lecture paginee)."""
    files: list[str] = []
    for page in range(1, 31):
        payload = gh_json(
            repo, "repos/{}/pulls/{}/files?per_page=100&page={}".format(repo, pr, page)
        )
        if not isinstance(payload, list):
            raise OrganError("liste de fichiers illisible pour #{}".format(pr))
        for row in payload:
            if not isinstance(row, dict) or not isinstance(row.get("filename"), str) or not row["filename"]:
                raise OrganError("fichier sans filename pour #{}".format(pr))
            files.append(row["filename"])
            previous = row.get("previous_filename")
            if row.get("status") == "renamed":
                if not isinstance(previous, str) or not previous:
                    raise OrganError("renommage sans previous_filename pour #{}".format(pr))
                files.append(previous)
        if len(payload) < 100:
            return files
    raise OrganError("liste de fichiers potentiellement tronquee pour #{}".format(pr))


def pr_head(repo: str, pr: int) -> str:
    payload = gh_json(repo, "repos/{}/pulls/{}".format(repo, pr))
    if not isinstance(payload, dict):
        raise OrganError("PR #{} illisible".format(pr))
    head = ((payload.get("head") or {}).get("sha")) or ""
    if not head:
        raise OrganError("PR #{} : tete absente".format(pr))
    return str(head)


def lakes_for(files: list[str]) -> list[dict]:
    """Lakes touches par le diff, selon le manifeste de la matrice CI.

    Un diff qui touche un `.lean` hors lake connu n'est pas ignore : il est
    signale par l'appelant (la garde le bloque de toute facon) ; ici, on ne
    construit que ce que le manifeste sait construire.
    """
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    return lake_matrix_dispatch.changed_lakes(files, manifest)


def _read_if_present(path: Path) -> str | None:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None


def _same_file(a: Path, b: Path) -> bool:
    """Deux fichiers d'outillage identiques au sens du contenu."""
    left = _read_if_present(a)
    right = _read_if_present(b)
    if left is None or right is None:
        return False
    return left.strip() == right.strip()


def _toolchain_of(lake_dir: Path) -> str | None:
    """Toolchain d'un lake (contenu de `lean-toolchain`), ou `None`."""
    raw = _read_if_present(lake_dir / "lean-toolchain")
    return raw.strip() if raw is not None else None


def cache_pivot_candidates(manifest: dict) -> list[Path]:
    """Repertoires du clone courant susceptibles de porter un cache chaud.

    Tous les lakes du manifeste sont candidats : la table de pivots se resout
    a l'EXECUTION, un lake prechauffe devient pivot de sa toolchain sans
    qu'une table soit a maintenir dans le code (#26630).

    S'y ajoutent les pivots **prechauffes hors clone** (#26889) : le plan de
    prechauffage travaille dans un worktree detache, donc HORS du clone
    principal, et le resolveur ne regardait que le clone -- un prechauffage
    fait comme le plan le prescrit n'etait jamais vu, et le lake continuait
    de rendre `no-warm-cache-for-toolchain`.
    """
    out: list[Path] = []
    for entry in manifest.get("lakes") or []:
        if not isinstance(entry, dict):
            continue
        project_path = entry.get("project-path")
        if isinstance(project_path, str) and project_path:
            out.append(REPO_ROOT / project_path)
    vus = {p.resolve() for p in out if p.exists()}
    for extra in prewarmed_pivot_candidates():
        if extra.resolve() not in vus:
            vus.add(extra.resolve())
            out.append(extra)
    return out


#: Clone principal resolu, par `REPO_ROOT` (le depot courant ne change pas
#: au cours d'un tour ; la table est donc un memo, pas un etat). Une
#: resolution IMPOSSIBLE n'est pas memorisee : un appel plus tard, dans un
#: contexte sain, doit pouvoir reussir.
_CLONE_PRINCIPAL: dict[str, Path] = {}

#: Variables GIT_* qui peuvent faire porter un appel git sur un AUTRE depot
#: que celui demande (redirection) ou en casser le resultat (configuration
#: injectee). Meme liste que `scripts/ci/measure_checkout_volume.py` : le
#: tri natif existe deja.
_GIT_ENV_DROP = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_COMMON_DIR",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_QUARANTINE_PATH",
    "GIT_NAMESPACE",
    "GIT_CONFIG_COUNT",
)


def main_clone_root() -> Path:
    """RACINE du clone principal, resolue par git.

    `git rev-parse --path-format=absolute --git-common-dir` rend le depot
    COMMUN : dans un worktree lie, c'est le `.git` du clone principal, et
    son parent est donc le clone principal. `REPO_ROOT.parent` ne peut pas
    servir : dans un worktree lie, c'est le dossier du worktree ; dans le
    clone principal pose a la racine du disque, c'est la RACINE DU DISQUE.

    Repli : `REPO_ROOT` (le depot courant) -- jamais la racine du disque.
    """
    cle = str(REPO_ROOT)
    if cle in _CLONE_PRINCIPAL:
        return _CLONE_PRINCIPAL[cle]
    racine = _resout_clone_principal()
    if racine is None:
        return REPO_ROOT
    _CLONE_PRINCIPAL[cle] = racine
    return racine


def _resout_clone_principal() -> Path | None:
    """Resout le clone principal par git (lecture seule), ou `None`.

    L'appel est DIRECT (`subprocess.run`) et non le helper `_run` de
    l'organe : la resolution doit etre la MEME quel que soit le contexte.
    Un `_run` remplace (par un test, par exemple), une redirection `GIT_DIR`
    dans l'environnement, ou un repertoire courant disparu ne doivent pas
    pouvoir la faire echouer -- ni la faire reussir sur le MAUVAIS depot.
    """
    env = {k: v for k, v in os.environ.items() if k not in _GIT_ENV_DROP}
    env["GIT_TERMINAL_PROMPT"] = "0"
    try:
        proc = subprocess.run(
            [
                "git",
                "-C",
                str(REPO_ROOT),
                "rev-parse",
                "--path-format=absolute",
                "--git-common-dir",
            ],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if proc.returncode != 0:
        return None
    raw = (proc.stdout or "").strip()
    if not raw:
        return None
    parent = Path(raw).resolve().parent
    # Le parent du depot commun doit etre un ARBRE de travail : un depot a
    # git separe (`--separate-git-dir`) ne l'est pas.
    if parent.is_dir() and ((parent / ".git").exists() or parent == REPO_ROOT):
        return parent
    return None


def scratch_root() -> Path:
    """Racine de scratch du clone principal : `<clone principal>/.tmp`.

    C'est le SEUL endroit ou cet organe ecrit par defaut : depuis le 23/12,
    la racine des disques des machines est tenue propre.
    """
    return main_clone_root() / SCRATCH_DIRNAME


def _anciennes_racines(nom: str) -> list[Path]:
    """Les emplacements ANCIENS d'un dossier ecrit A COTE du depot.

    L'ancien defaut etait `REPO_ROOT.parent / <nom>` : pose a la racine du
    disque (`D:/CoursIA`), c'etait `D:/<nom>`. Un worktree lie, ou un clone
    de production, a un autre pere -- les deux emplacements sont donc
    regardes. Aucun n'est jamais ecrit par cette fonction.
    """
    out: list[Path] = []
    for base in (REPO_ROOT.parent, main_clone_root().parent):
        candidat = base / nom
        if candidat not in out:
            out.append(candidat)
    return out


def _dire_racine(libelle: str, choisi: Path, nouveau: Path,
                 anciens: list[Path]) -> None:
    """Annonce (UNE ligne, sur stderr) la racine employee.

    `stdout` porte le JSON de l'organe : l'annonce passe donc par `stderr`.
    Elle n'est emise qu'une fois par racine et par processus.
    """
    if libelle in _RACINES_ANNONCEES:
        return
    _RACINES_ANNONCEES.add(libelle)
    if choisi == nouveau:
        print(
            "[ATTEST] racine {} : {} (l'ancien dossier {} existe encore ; "
            "rien n'est deplace)".format(
                libelle, choisi, ", ".join(str(a) for a in anciens)
            ),
            file=sys.stderr,
        )
    else:
        print(
            "[ATTEST] racine {} : ancien dossier {} -- le nouveau {} n'existe "
            "pas encore ; rien n'est deplace".format(libelle, choisi, nouveau),
            file=sys.stderr,
        )


def _racine_avec_repli(nouveau: Path, anciens: list[Path], libelle: str) -> Path:
    """Racine employee : la nouvelle, sinon un ancien dossier deja en place.

    Aucun deplace, aucun supprime. Un dossier ancien deja **popule** doit
    rester TROUVE : un cache chaud se reconstruit en heures. Si le nouveau
    n'existe pas encore et qu'un ancien existe, c'est l'ancien qui sert, et
    une ligne le dit.
    """
    presents = [a for a in anciens if a.exists()]
    if not presents:
        return nouveau
    choisi = nouveau if nouveau.exists() else presents[0]
    _dire_racine(libelle, choisi, nouveau, presents)
    return choisi


def pivot_root() -> Path:
    """RACINE des pivots prechauffes, hors du clone principal.

    Le plan de prechauffage travaille dans un worktree detache : le cache
    chaud atterrit HORS du clone de travail, ce qui evite que `lake`
    re-resolve et lance git dans le depot englobant (#26630). Il faut donc
    une racine **conventionnelle** : le resolveur doit pouvoir retrouver
    les pivots sans qu'on les declare a la main.

    La racine est surchargeable par `COURSIA_LEAN_PIVOT_ROOT` (les clones
    de travail et les clones de production ne sont pas forcement voisins).
    Par defaut, c'est `<clone principal>/.tmp/pivots` (#34120) : le scratch
    partage, jamais la racine d'un disque. Un dossier ancien deja populate
    (`a cote du depot`) reste utilise tant que le nouveau n'existe pas.
    """
    raw = os.environ.get(PIVOT_ROOT_ENV, "").strip()
    if raw:
        return Path(raw).expanduser()
    return _racine_avec_repli(
        scratch_root() / PIVOT_DIRNAME,
        _anciennes_racines(OLD_PIVOT_DIRNAME),
        "racine des pivots",
    )


def physical_root(base: Path) -> Path:
    """Racine **physique** d'une racine declaree.

    Un lecteur `subst` (`L:` -> `D:\\lp\\...`) est une forme courte *typee* :
    Lean et Lake resorbent la racine reelle avant d'ecrire l'artefact, si
    bien que le chemin passe a `lean.exe` est la forme physique.

    Mesurer la profondeur sur la forme typee est donc un **faux vert**.
    Mesure du 15/12 (PR #32239, build sous `L:`) : la forme typee annoncait
    212 caracteres (marge +37) alors que l'artefact reellement ecrit mesurait
    **280** caracteres (marge -31) et le build echouait en `failed to write`
    (module ecrit a 255 caracteres).

    On mesure donc toujours contre la forme physique, et on rend les deux :
    la racine declaree (`root`) et la racine physique (`physical_root`).
    """
    try:
        return Path(os.path.realpath(str(base)))
    except OSError:  # pragma: no cover - racine inaccessible
        return Path(base)


def measure_pivot_depth(root: Path | None = None) -> dict:
    """Mesure la profondeur des chemins **absolus** du cache chaud.

    Sur Windows, `lean.exe` n'est pas `longPathAware` : un chemin absolu de
    plus de 260 caracteres echoue en `failed to write`, sans nommer le chemin
    (`lean-merge-discipline` §3 : "coupe-circuit", pas un verdict Lean).
    Cette mesure rend le defaut **diagnostique** au lieu d'etre devine.

    Elle parcourt l'arbre des pivots (`--measure-paths`) et rend :
    `root`, `longest` (longueur du chemin le plus long), `path` (le chemin
    lui-meme) et `files` (fichiers parcourus). Le parcours est borne : il
    s'arrete au bout de `MAX_SCANNED_FILES` entrees et ignore `.git`.

    Cette grandeur decrit le contenu **deja present** ; elle ne dit pas ce que
    Lean devra ecrire. C'est `measure_artifact_depth` qui repond a la
    question utile (le build reussira-t-il a ecrire ses artefacts ?).
    """
    base = root if root is not None else pivot_root()
    phys = physical_root(base)
    result = {
        "root": str(base),
        "physical_root": str(phys),
        "longest": 0,
        "path": "",
        "files": 0,
        "truncated": False,
    }
    if not base.is_dir():
        return result
    longest = 0
    longest_path = ""
    scanned = 0
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = [d for d in dirnames if d != ".git"]
        physique = phys / Path(os.path.relpath(dirpath, str(base)))
        for name in filenames:
            scanned += 1
            if scanned > MAX_SCANNED_FILES:
                result["truncated"] = True
                break
            chemin = os.path.join(str(physique), name)
            length = len(chemin)
            if length > longest:
                longest = length
                longest_path = chemin
        if result["truncated"]:
            break
    result["longest"] = longest
    result["path"] = longest_path
    result["files"] = min(scanned, MAX_SCANNED_FILES)
    return result


def _lake_package_roots(base: Path) -> list[Path]:
    """Racines des packages lake sous `base` (dossier portant un `lakefile`).

    Les dependances d'un lake vivent sous `<lake>/.lake/packages/<dep>` :
    chacune est un package a part entiere, avec ses propres artefacts.
    """
    roots: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(base):
        dirnames[:] = [
            name
            for name in dirnames
            if name != ".git" and not (name == "build" and os.path.basename(dirpath) == ".lake")
        ]
        if "lakefile.lean" in filenames or "lakefile.toml" in filenames:
            roots.append(Path(dirpath))
    return roots


def measure_artifact_depth(root: Path | None = None) -> dict:
    """Chemin **le plus long que Lean devra ecrire** sous la racine des pivots.

    Chaque source `X.lean` d'un package lake produit un artefact `.olean`
    place dans `<package>/.lake/build/lib/lean/<relatif>.olean`. C'est ce
    chemin — et lui seul — que Lean doit creer : au-dela de
    `LEAN_WRITE_MAX_PATH` caracteres, l'ecriture echoue en `failed to write`
    alors meme que le systeme de fichiers accepte la chaine.

    La mesure porte sur les **sources**, donc elle est predictive : elle
    annonce l'echec avant le build au lieu de le constater apres. Elle rend
    `root`, `longest`, `path` (l'artefact predicts), `source` (la source qui
    le produit), `packages`, `files`, `limit` et `headroom` (characters
    disponibles avant le plafond).
    """
    base = root if root is not None else pivot_root()
    phys = physical_root(base)
    result = {
        "root": str(base),
        "physical_root": str(phys),
        "longest": 0,
        "path": "",
        "source": "",
        "packages": 0,
        "files": 0,
        "truncated": False,
        "limit": LEAN_WRITE_MAX_PATH,
        "headroom": LEAN_WRITE_MAX_PATH,
    }
    if not base.is_dir():
        return result
    packages = _lake_package_roots(base)
    result["packages"] = len(packages)
    longest = 0
    longest_path = ""
    longest_source = ""
    scanned = 0
    for package in packages:
        package_physique = phys / Path(os.path.relpath(str(package), str(base)))
        build_root = package_physique / ".lake" / "build" / "lib" / "lean"
        for dirpath, dirnames, filenames in os.walk(package):
            dirnames[:] = [name for name in dirnames if name not in (".git", ".lake")]
            dir_physique = package_physique / Path(
                os.path.relpath(str(Path(dirpath)), str(package))
            )
            for name in filenames:
                if not name.endswith(".lean"):
                    continue
                scanned += 1
                if scanned > MAX_SCANNED_FILES:
                    result["truncated"] = True
                    break
                source = dir_physique / name
                artifact = build_root / source.relative_to(package_physique).with_suffix(
                    ".olean"
                )
                length = len(str(artifact))
                if length > longest:
                    longest = length
                    longest_path = str(artifact)
                    longest_source = str(source)
            if result["truncated"]:
                break
        if result["truncated"]:
            break
    result["longest"] = longest
    result["path"] = longest_path
    result["source"] = longest_source
    result["files"] = scanned
    result["headroom"] = LEAN_WRITE_MAX_PATH - longest
    return result


def prewarmed_pivot_candidates(root: Path | None = None) -> list[Path]:
    """Lakes prechauffes **hors clone**, decouverts dans la racine des pivots.

    Un pivot est un WORKTREE detache (un depot) ; les lakes qu'il porte sont
    ceux de son manifeste (`scripts/lean/ci_lakes.json`), a la tete qui a
    ete prechauffee. Seuls sont retenus les lakes qui portent DEJA un
    `.lake/packages` : les autres n'ont pas ete prechauffes, et les lister
    comme candidats ne ferait que bruire dans les motifs de rejet.
    """
    base = root if root is not None else pivot_root()
    if not base.is_dir():
        return []
    out: list[Path] = []
    for worktree in sorted(base.iterdir()):
        if not worktree.is_dir():
            continue
        manifest_path = worktree / LAKES_MANIFEST_RELATIVE
        if not manifest_path.is_file():
            continue
        try:
            payload = json.loads(manifest_path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(payload, dict):
            continue
        for entry in payload.get("lakes") or []:
            if not isinstance(entry, dict):
                continue
            project_path = entry.get("project-path")
            if not isinstance(project_path, str) or not project_path:
                continue
            lake_dir = worktree / project_path
            if (lake_dir / WARM_PACKAGES).is_dir():
                out.append(lake_dir)
    return out


def _toolchain_at_head(repo: str, head: str, project_path: str) -> str:
    """Toolchain du lake TELLE QU'ELLE EST a la tete de la PR.

    Un lake AJOUTE par la PR n'existe pas dans le clone courant : sa
    toolchain se lit sur le contenu de la tete (le fichier
    `lean-toolchain` est un chemin declare par le manifeste).
    """
    try:
        payload = gh_json(
            repo,
            "repos/{}/contents/{}/lean-toolchain?ref={}".format(repo, project_path, head),
        )
    except OrganError:
        # Contenu illisible : la toolchain reste INCONNUE, l'appelant decide.
        return ""
    if not isinstance(payload, dict):
        return ""
    content = payload.get("content")
    if not isinstance(content, str):
        return ""
    try:
        return base64.b64decode(content).decode("utf-8").strip()
    except (ValueError, UnicodeDecodeError):
        return ""


def _pivot_candidates(base_manifest: dict, head_manifest: dict | None) -> list[Path]:
    """Candidats-pivot : les lakes de `main` PLUS ceux declares par la tete.

    Un lake AJOUTE par la PR peut avoir ete prechauffe dans le clone courant
    ; il est alors un pivot legitime pour sa toolchain. Le candidat qui n'a
    pas de repertoire dans le clone est ignore a la resolution (pas de
    `lean-toolchain` lisible).
    """
    out = list(cache_pivot_candidates(base_manifest))
    vus = {p.resolve() for p in out if p.exists()}
    for extra in cache_pivot_candidates(head_manifest or {}):
        if extra.exists() and extra.resolve() not in vus:
            vus.add(extra.resolve())
            out.append(extra)
    return out


#: Type de paquet lake qui vit a SON `dir` : il ne se materialise jamais
#: sous `.lake/packages/<nom>`, donc l'exiger la rendra toujours absent.
#:
#: Mesure du 22/11 sur ai-01, lac `busybeaver_lean` : le manifeste declare
#: `Foundation` en `type: path`, `dir: .lake/packages/pa196/PA196/vendor/Foundation`
#: (paquet herite du `git` `pa196`). Le repertoire EXISTE dans le pivot
#: prechauffe, mais `_packages_absent` le cherchait sous
#: `.lake/packages/Foundation` -- absent -- et le lac entier etait ecarte avec
#: le motif `packages incomplets : Foundation absent`. Instance : issue
#: #27923 (bloque #27658 puis #27587).
PATH_PACKAGE_TYPE = "path"


def _declared_packages(lake_dir: Path) -> list[dict]:
    """Paquets declares par le `lake-manifest.json` d'un lake.

    Chaque entree porte `name`, `type` et `dir` (`dir` vaut `None` pour un
    paquet de type `git`).

    Manifeste absent, illisible ou sans tableau `packages` : la liste est
    VIDE. L'exigence porte alors sur le critere general (`.lake/packages`
    non vide) -- on n'invente pas de paquet a exiger.
    """
    manifest = lake_dir / "lake-manifest.json"
    try:
        payload = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    if not isinstance(payload, dict):
        return []
    packages = payload.get("packages")
    if not isinstance(packages, list):
        return []
    entries: list[dict] = []
    for entry in packages:
        if not isinstance(entry, dict):
            continue
        name = entry.get("name")
        if not isinstance(name, str) or not name:
            continue
        ptype = entry.get("type")
        pdir = entry.get("dir")
        entries.append({
            "name": name,
            "type": ptype if isinstance(ptype, str) and ptype else "git",
            "dir": pdir if isinstance(pdir, str) and pdir else None,
        })
    return entries


#: Lake ecrit un nom de paquet entre guillemets quand le nom nu n'est pas
#: ecritable dans le DSL (un tiret, par exemple) : `«axiom-audit»`. Le
#: REPERTOIRE, sous `.lake/packages/`, porte le nom NU.
#:
#: Comparer les deux chaines sans normaliser rend le verdict de completude
#: structurellement faux : un cache chaud COMPLET est declare absent, puis
#: le lac entier est refuse avec le motif `no-warm-cache-for-toolchain`.
#: Mesure du 20/11 sur ai-01, lac `formal_logic` (toolchain `v4.33.1`) :
#: `axiom-audit` et `doc-gen4` etaient presents ET resolus dans le pivot
#: (`.git`, sources, `.lake` pour le second), et le pivot a quand meme ete
#: ecarte -- motif : « packages incomplets : «axiom-audit» absent,
#: «doc-gen4» absent ». Instance : PR #25236.
QUOTE_GUILLEMETS = ("«", "»")


def _package_dir_name(name: str) -> str:
    """Nom du REPERTOIRE du paquet, sans la citation de lake.

    `«axiom-audit»` -> `axiom-audit`. Un nom sans guillemets est rendu tel
    quel : la normalisation n'introduit aucune hypothese.
    """
    raw = name.strip()
    if (
        len(raw) >= 2
        and raw.startswith(QUOTE_GUILLEMETS[0])
        and raw.endswith(QUOTE_GUILLEMETS[1])
    ):
        raw = raw[1:-1].strip()
    return raw


def _package_is_resolved(package_dir: Path, name: str) -> bool:
    """Le paquet `name` est-il reellement RESOLU sous `.lake/packages/` ?

    Un repertoire vide traine (lac ouvert puis abandonne, `cache get`
    interrompu, paquet supprime) : lake le voit comme un paquet et va le
    re-resoudre -- donc le re-telecharger, donc lancer git DANS le depot
    englobant. C'est l'incident mesure le 14/11 sur ai-01 (fetch et checkout
    tentes dans `D:/CoursIA`).

    La preuve de resolution :
    - un paquet `git` a son `.git` (le checkout) ou son `lakefile.*` ;
    - Mathlib se COMPILE : le build deja fait se lit a
      `.lake/packages/mathlib/.lake/build`. Sans lui, le paquet est present
      mais incomplet -- et c'est precisement lui qu'il faut recompiler.
    """
    if not package_dir.is_dir():
        return False
    if name == "mathlib":
        return (package_dir / ".lake" / "build").is_dir()
    if (package_dir / ".git").exists():
        return True
    return any(package_dir.glob("lakefile.*"))


def _path_package_served(owner: Path, packages_dir: Path, dir_rel: str) -> Path:
    """Repertoire EFFECTIVEMENT servi pour un paquet de type `path`.

    Un paquet `path` vit a son `dir`, relatif au lake qui le declare -- il
    ne se materialise JAMAIS sous `.lake/packages/<nom>`. Deux cas :

    - `dir` SOUS `.lake/packages` : le contenu servi est celui du cache
      chaud, parce que la jonction `<lake>/.lake/packages` ->
      `<pivot>/.lake/packages` sert exactement ce repertoire -> on regarde
      dans `packages_dir` ;
    - `dir` AILLEURS (paquet frere dans l'arbre du depot) : le contenu
      servi est celui du proprietaire lui-meme -> on regarde dans `owner`.
    """
    rel = Path(dir_rel.replace("\\", "/"))
    try:
        under = rel.relative_to(WARM_PACKAGES)
    except ValueError:
        return owner / rel
    return packages_dir / under


def _packages_absent(manifest_owner: Path, packages_dir: Path) -> list[str]:
    """Paquets declares par `manifest_owner` et NON materialises dans
    `packages_dir`.

    Le manifeste peut venir d'un lake et le dossier de paquets d'un autre :
    c'est la question qui compte -- « le pivot sait-il servir les paquets
    que le lake demande ? ». Liste VIDE = rien ne manque.

    Un paquet de type `path` se verifie a SON `dir` (relatif au lake qui le
    declare), pas sous `.lake/packages/<nom>` : exiger la materialisation
    d'un paquet `path` la declare TOUJOURS absent, quel que soit son
    prechauffage (#27923).
    """
    missing: list[str] = []
    for entry in _declared_packages(manifest_owner):
        name = entry["name"]
        if entry["type"] == PATH_PACKAGE_TYPE and entry["dir"]:
            served = _path_package_served(manifest_owner, packages_dir, entry["dir"])
            if not served.is_dir():
                missing.append("{} absent (dir {})".format(name, entry["dir"]))
            continue
        dir_name = _package_dir_name(name)
        package_dir = packages_dir / dir_name
        if not package_dir.is_dir():
            missing.append("{} absent".format(name))
        elif not _package_is_resolved(package_dir, dir_name):
            missing.append("{} incomplet".format(name))
    return missing


def _pivot_is_warm(candidate: Path, lake_dir: Path) -> tuple[bool, str]:
    """Le cache du candidat est-il chaud ET complet ?

    Renvoie (ok, motif). Le motif nomme le paquet qui manque : sans lui, un
    verdict « aucun cache chaud » ne dit pas POURQUOI aucun pivot n'a ete
    retenu.
    """
    packages_dir = candidate / WARM_PACKAGES
    if not packages_dir.is_dir():
        return False, ".lake/packages absent"
    materialises = [
        p for p in packages_dir.iterdir()
        if p.is_dir() and not p.name.startswith(".")
    ]
    if not materialises:
        return False, "packages vides"
    # Ce que le CANDIDAT declare doit etre la, resolu.
    missing = _packages_absent(candidate, packages_dir)
    if missing:
        return False, "packages incomplets : {}".format(", ".join(missing))
    # Ce que le LAKE DEMANDE doit etre la aussi : sinon lake va chercher
    # le paquet manquant -- et l'ecrire dans le repertoire vers lequel la
    # junction pointe, c'est-a-dire DANS le clone principal.
    missing = _packages_absent(lake_dir, packages_dir)
    if missing:
        return False, "packages du lake non servis : {}".format(", ".join(missing))
    return True, ""


def resolve_cache_pivot(lake_dir: Path, candidates: list[Path]) -> dict:
    """Pivot de cache chaud applicable a `lake_dir`, resolu a l'execution.

    Un pivot vaut si sa toolchain est la MEME que celle du lake ET si son
    `.lake/packages` est chaud **et complet** dans le clone courant. La
    comparaison du GRAPHE (#25370) est aussi faite ici par
    `check_cache_compatibility` : la toolchain et le graphe doivent tous
    deux correspondre pour qu'un candidat soit retenu.

    « Chaud » se MESURE : un `.lake/packages` vide ou partiel passe pour
    un cache chaud, et lake va alors re-resoudre les paquets manquants --
    donc lancer git dans le depot englobant et ecrire dans le clone
    principal a travers la junction (incident mesure le 14/11 sur ai-01).
    Un candidat incomplet est donc ECARTE, avec son motif.

    Un lake sans pivot applicable n'est pas un echec de build : un cache
    absent produit `no-warm-cache-for-toolchain`, tandis que des caches
    chauds incompatibles produisent `no-compatible-warm-cache`. Dans les
    deux cas, l'appelant propose un prechauffage (#26630).
    """
    toolchain = _toolchain_of(lake_dir)
    if not toolchain:
        return {"ok": False, "reason": "lean-toolchain absent du lake"}
    if not _declared_packages(lake_dir):
        return {
            "ok": True,
            "pivot": None,
            "toolchain": toolchain,
            "cache": "not-needed",
            "pivots": [],
            "rejects": [],
        }
    warm = []
    rejects: list[str] = []
    for candidate in candidates:
        if candidate == lake_dir:
            continue
        if _toolchain_of(candidate) != toolchain:
            continue
        ok, why = _pivot_is_warm(candidate, lake_dir)
        if not ok:
            rejects.append("{} ecarte : {}".format(candidate.name, why))
            continue
        warm.append(candidate)
    if not warm:
        return {
            "ok": False,
            "reason": NO_WARM_CACHE,
            "toolchain": toolchain,
            "detail": "aucun cache chaud pour la toolchain {} dans le clone courant{}".format(
                toolchain,
                " ; " + " | ".join(rejects) if rejects else "",
            ),
            "rejects": rejects,
        }
    # Parmi les pivots chauds de la meme toolchain, ne retenir que ceux
    # dont le graphe correspond au lake cible. Un cache chaud mais
    # incompatible ne peut pas servir de pivot.
    compatibility = {
        p: check_cache_compatibility(lake_dir, p) for p in warm
    }
    compatibles = [p for p in warm if compatibility[p].get("ok")]
    if not compatibles:
        incompatibilities = [
            "{} ecarte : {}".format(
                p.name, compatibility[p].get("reason", "incompatible")
            )
            for p in warm
        ]
        return {
            "ok": False,
            "reason": NO_COMPATIBLE_WARM_CACHE,
            "toolchain": toolchain,
            "detail": "aucun cache chaud compatible avec le graphe du lake : {}".format(
                " | ".join(incompatibilities)
            ),
            "rejects": rejects + incompatibilities,
        }
    return {
        "ok": True,
        "pivot": str(compatibles[0]),
        "toolchain": toolchain,
        "pivots": [str(p) for p in compatibles],
        "rejects": rejects,
    }


def prewarm_plan(lake: dict, *, head: str, timeout: float,
                  backend: str = "native") -> dict:
    """Commande de prechauffage du cache chaud d'un lake (#26630).

    Le prechauffage se fait dans un WORKTREE DETACHE a la tete de la PR : sur
    un lac au paquet vide, `lake` re-resout et lance git dans le depot
    ENCLOSANT -- dans le clone principal, le geste polluerait le clone de
    travail de la lane et concurrence les autres gestes de la machine.

    Les commandes passent par `lean_exec.py` (budget machine-wide, une lake a
    la fois, plafond memoire) : ce fichier ne lance aucun processus lake lui
    meme. Les marqueurs `<stdout>` / `<stderr>` sont a remplacer par des
    chemins reels.

    Le worktree est cree dans la RACINE DES PIVOTS (`pivot_root()`), pas
    dans un `<worktree-detache>` sans adresse : c'est cette racine que le
    resolveur de pivot parcourt (#26889). Un prechauffage fait dans un
    worktree hors de cette racine produirait un cache chaud que le
    resolveur ne voit pas -- l'echec etait muet (le lake rendait
    `no-warm-cache-for-toolchain` apres un prechauffage pourtant fait).
    """
    worktree = str(pivot_root() / (lake.get("lake") or "pivot"))
    lake_dir = "{}/{}".format(worktree, lake.get("project-path") or "")

    def _cmd(payload: list[str]) -> list[str]:
        return _lean_exec_argv(
            payload,
            lake_dir=Path(lake_dir),
            timeout=timeout,
            stdout_file=Path("<stdout>"),
            stderr_file=Path("<stderr>"),
            backend=backend,
        )

    return {
        "pivot_root": str(pivot_root()),
        "prepare": ["mkdir", "-p", str(pivot_root())],
        "worktree": [
            "git",
            "-C",
            str(REPO_ROOT),
            "worktree",
            "add",
            "--detach",
            worktree,
            head,
        ],
        "cache_get": _cmd(["lake", "exe", "cache", "get"]),
        "build": _cmd(["lake", "build"]),
        "note": (
            "prechauffage dans un worktree DETACHE sous la racine des pivots "
            "({}), via lean_exec.py ; sur un lac au paquet vide, lake "
            "re-resout et lance git dans le depot englobant ; le resolveur "
            "retrouve ce pivot dans la meme racine"
        ).format(pivot_root()),
    }


def manifest_at_head(repo: str, head: str) -> dict | None:
    """Manifeste `ci_lakes.json` tel qu'il est a la TETE de la PR.

    Le manifeste lu doit etre celui de la tete : une PR qui AJOUTE un lake
    (#26399) ne l'atteste jamais si l'organe lit celui de `main` -- le lake
    neuf est precisement le seul que la PR construit (#26630). `None` si le
    manifeste est absent ou illisible a la tete : l'appelant refute.
    """
    payload = gh_json(
        repo,
        "repos/{}/contents/scripts/lean/ci_lakes.json?ref={}".format(repo, head),
    )
    # Le decodage de la payload REST est PORTÉ par le module partage
    # (`lean_build_attestation`) : la garde lit le meme manifeste par le meme
    # decodeur -- une seule definition du "contenu illisible".
    return attestation.manifest_from_api_payload(payload)


def select_lakes(files: list[str], head_manifest: dict, base_manifest: dict | None) -> list[dict]:
    """Lakes a attester : ceux que la PR touche, plus ceux qu'elle AJOUTE.

    Deux corrections par rapport a `lake_matrix_dispatch.changed_lakes` :

    1. le manifeste est celui de la TETE -- un lake ajoute par la PR y est
       declare ;
    2. l'expansion « un fichier du gate -> TOUS les lakes » du dispatcher CI
       ne s'applique PAS a l'attestation : toucher `ci_lakes.json` ou le
       workflow doit attester les lakes TOUCHES et les lakes AJOUTES, pas les
       36 lakes du manifeste. Mesure : dry-run de #26399, qui echouait sur
       onze lakes que la PR ne touche pas, faute de cache (#26630).
    """
    entries = [e for e in (head_manifest.get("lakes") or []) if isinstance(e, dict)]
    base_names = set()
    for entry in (base_manifest or {}).get("lakes") or []:
        if isinstance(entry, dict) and entry.get("lake"):
            base_names.add(str(entry["lake"]))
    selected: dict[str, dict] = {}
    for entry in entries:
        name = str(entry.get("lake") or "")
        for pattern in entry.get("paths") or []:
            if any(fnmatch.fnmatch(f, pattern) for f in files):
                if name:
                    selected[name] = entry
                break
    for entry in entries:
        name = str(entry.get("lake") or "")
        if name and name not in base_names:
            selected[name] = entry
    return [e for e in entries if str(e.get("lake")) in selected]


# --------------------------------------------------------------------------
# #25370 -- le cache chaud se juge PAR GRAPHE, pas octet pour octet.
#
# Deux manifestes de lakes differents decrivent le meme graphe de
# dependances alors que le fichier differe sur deux champs qui ne le
# decrivent pas :
#
# - le `name` racine : il differe PAR CONSTRUCTION d'un lake a l'autre
#   (`"conway"` contre `"decision_theory_lean"`) ;
# - l'`inputRev` d'un paquet : c'est la revision DEMANDEE (le tag
#   `v4.33.0`), pas le commit resolu (`rev`). Deux lakes qui demandent le
#   tag et le SHA qui le resout decrivent le meme graphe.
#
# Comparer le fichier octet pour octet rendait donc le cache chaud
# inapplicable a tout lake hors du pivot, et bloquait toute PR `.lean`
# qui ne touche pas le pivot (#24894, #25262, #25359).
# --------------------------------------------------------------------------

#: Champs du manifeste qui decrivent le graphe lui-meme.
_MANIFEST_GRAPH_FIELDS = ("version", "packagesDir")

#: Champs d'un paquet qui decrivent le graphe lui-meme. `inputRev` en est
#: volontairement exclu : c'est la revision demandee, pas le commit resolu.
_MANIFEST_PACKAGE_FIELDS = ("url", "rev", "subDir")


def _read_manifest(path: Path) -> dict | None:
    """Lit un `lake-manifest.json` ; `None` s'il est absent ou illisible.

    `None` n'est jamais un accord : l'appelant doit refuser (fail-closed).
    """
    raw = _read_if_present(path)
    if raw is None:
        return None
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError:
        return None
    return payload if isinstance(payload, dict) else None


def _manifest_packages(manifest: dict) -> dict[str, dict]:
    """Les paquets d'un manifeste, indexes par nom.

    Une entree malformee (pas un objet, sans nom) est ignoree : elle ne
    decrit aucun paquet identifiable, et le refus doit nommer un paquet.
    """
    packages = manifest.get("packages")
    if not isinstance(packages, list):
        return {}
    out: dict[str, dict] = {}
    for entry in packages:
        if not isinstance(entry, dict):
            continue
        name = str(entry.get("name") or "")
        if name:
            out[name] = entry
    return out


def manifest_graph_difference(mine: dict, theirs: dict) -> str | None:
    """Raison du refus, ou `None` quand les deux manifestes decrivent le
    meme graphe de dependances.

    Compare `version`, `packagesDir`, puis l'ensemble des paquets par
    `(name, url, rev, subDir)`. Le `name` racine et les `inputRev` sont
    ignores : ils ne decrivent pas le graphe (cf. le commentaire de bloc
    ci-dessus). Le refus nomme le paquet et les deux valeurs divergentes.
    """
    for field in _MANIFEST_GRAPH_FIELDS:
        left = str(mine.get(field) or "")
        right = str(theirs.get(field) or "")
        if left != right:
            return "{} different -- lake={!r}, cache={!r}".format(field, left, right)
    mine_packages = _manifest_packages(mine)
    cache_packages = _manifest_packages(theirs)
    absent = sorted(set(mine_packages) - set(cache_packages))
    if absent:
        return "paquet(s) absent(s) du cache chaud : {}".format(", ".join(absent))
    surplus = sorted(set(cache_packages) - set(mine_packages))
    if surplus:
        return "paquet(s) present(s) dans le cache chaud et absent(s) du lake : {}".format(
            ", ".join(surplus)
        )
    for name in sorted(mine_packages):
        left = mine_packages[name]
        right = cache_packages[name]
        for field in _MANIFEST_PACKAGE_FIELDS:
            left_value = str(left.get(field) or "")
            right_value = str(right.get(field) or "")
            if left_value != right_value:
                return "paquet {} : {} different -- lake={!r}, cache={!r}".format(
                    name, field, left_value, right_value
                )
    return None


def check_cache_compatibility(lake_dir: Path, cache_root: Path) -> dict:
    """Le cache chaud s'applique-t-il a ce lake ? Verdict, SANS mutation.

    Aucun fichier n'est touche ici : la jonction est posee par
    `prepare_lake`, apres ce verdict. Ce decoupage permet au mode
    `--dry-run` de rendre le verdict de cache sans construire ni
    modifier quoi que ce soit.
    """
    for name in ("lean-toolchain", "lake-manifest.json"):
        if not (lake_dir / name).is_file():
            return {"ok": False, "reason": "{} absent du lake".format(name)}
        if not (cache_root / name).is_file():
            return {"ok": False, "reason": "{} absent du cache".format(name)}

    # `lean-toolchain` : comparaison au CONTENU. La toolchain est le
    # contenu du build ; elle doit etre la meme, au caractere pres.
    if not _same_file(lake_dir / "lean-toolchain", cache_root / "lean-toolchain"):
        return {
            "ok": False,
            "reason": "lean-toolchain different du cache -- cache chaud non applicable",
        }

    # `lake-manifest.json` : comparaison PAR GRAPHE (#25370).
    mine = _read_manifest(lake_dir / "lake-manifest.json")
    if mine is None:
        return {
            "ok": False,
            "reason": "lake-manifest.json illisible (JSON invalide) -- cache chaud non applicable",
        }
    theirs = _read_manifest(cache_root / "lake-manifest.json")
    if theirs is None:
        return {
            "ok": False,
            "reason": "lake-manifest.json du cache illisible (JSON invalide)",
        }
    difference = manifest_graph_difference(mine, theirs)
    if difference is not None:
        return {
            "ok": False,
            "reason": "lake-manifest.json different du cache -- {} -- "
            "cache chaud non applicable".format(difference),
        }

    return {"ok": True, "checks": ["lean-toolchain", "lake-manifest.json"]}


def _is_junction(path: Path) -> bool:
    """Vrai si `path` est un lien : jonction NTFS ou lien symbolique.

    `os.path.islink` est Faux sur une jonction, et comparer
    `os.path.realpath` a `Path.resolve` ne la revele pas non plus : les deux
    la suivent. Seul l'attribut du chemin lui-meme repond (#20007).
    """
    return is_link_like(path)


def _make_junction(link: Path, target: Path) -> None:
    """Jonction NTFS vers `target` (pas de privilege admin requis)."""
    link.parent.mkdir(parents=True, exist_ok=True)
    if os.name == "nt":
        proc = _run(["cmd", "/c", "mklink", "/J", str(link), str(target)])
        if proc.returncode != 0:
            raise OrganError(
                "mklink /J a echoue (rc={}) : {}".format(
                    proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
                )
            )
        return
    link.symlink_to(target, target_is_directory=True)


def _remove_junction(link: Path) -> None:
    """Retire le lien seul (`rmdir` sur une junction ne touche pas la cible)."""
    if os.name == "nt":
        proc = _run(["cmd", "/c", "rmdir", str(link)])
        if proc.returncode != 0:
            raise OrganError(
                "rmdir de la jonction a echoue (rc={}) : {}".format(
                    proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
                )
            )
        return
    if link.is_symlink():
        link.unlink()


def _unlink_links(root: Path) -> list[str]:
    """Detache tous les liens poses sous `root`, sans en traverser aucun.

    `git worktree remove` SUIT une jonction NTFS et vide sa cible, sans le
    dire (#29365). Le 31/12 il a ainsi vide le cache Mathlib partage, a
    travers un `.lake/packages` relie. Tout retrait passe donc d'abord ici.

    Un dossier illisible fait echouer le retrait : il peut cacher
    exactement la jonction que l'on cherche.
    """
    detaches: list[str] = []
    a_lire = [root]
    while a_lire:
        dossier = a_lire.pop()
        try:
            with os.scandir(dossier) as entrees:
                chemins = [Path(entree.path) for entree in entrees]
        except OSError as exc:
            raise OrganError(
                "retrait refuse : dossier illisible {} ({})".format(dossier, exc)
            ) from exc
        for chemin in chemins:
            if is_link_like(chemin):
                _remove_junction(chemin)
                detaches.append(str(chemin))
            elif chemin.is_dir():
                a_lire.append(chemin)
    return detaches


def prepare_lake(lake_dir: Path, cache_root: Path) -> dict:
    """Prepare le cache chaud d'un lake : verifie l'outillage, junctionne.

    Refuse (fail-closed) si la toolchain differe du cache, ou si le
    manifeste decrit un graphe de dependances different : le cache chaud ne
    vaut que pour la meme toolchain et le meme graphe (cf.
    `setup_shared_mathlib.ps1` : le build a travers la junction est un pur
    replay a cette condition). Le manifeste est compare PAR GRAPHE depuis
    #25370 -- le `name` racine et les `inputRev` ne decrivent pas le graphe.

    Un lake sans paquet n'a rien a recevoir du cache : il le construit tel
    quel, sans jonction. Le cache ne peut pas ameliorer un graphe vide, et un
    pivot contenant Mathlib ou tout autre paquet serait necessairement
    incompatible.
    """
    declared = _declared_packages(lake_dir)
    if not declared:
        return {
            "ok": True,
            "checks": ["lean-toolchain", "lake-manifest.json", "no-dependencies"],
            "junction": False,
            "cache": "not-needed",
        }

    verdict = check_cache_compatibility(lake_dir, cache_root)
    if not verdict["ok"]:
        return verdict
    checks = verdict["checks"]

    packages = lake_dir / ".lake" / "packages"
    if packages.exists() or os.path.lexists(str(packages)):
        # Un `.lake/packages` deja present (checkout reel) : on ne le remplace
        # pas, on ne mesure pas -- le lake sera construit tel quel.
        return {"ok": True, "checks": checks, "junction": False}

    target = cache_root / ".lake" / "packages"
    if not target.is_dir():
        return {"ok": False, "reason": "cache chaud absent : {}".format(target)}
    _make_junction(packages, target)
    return {"ok": True, "checks": checks, "junction": True}


def _lean_exec_argv(payload: list[str], *, lake_dir: Path, timeout: float,
                    stdout_file: Path, stderr_file: Path,
                    budget: int = DEFAULT_BUILD_BUDGET,
                    backend: str = "native",
                    guest_cwd: str | None = None) -> list[str]:
    """Charge de l'organe canonique `lean_exec.py`, avec la commande en payload.

    Le `payload` est ce que l'ORGANE lancera sous le budget commun
    (admission machine-wide, Job Object kill-on-close) : ce fichier ne lance
    aucun processus lake lui-meme. C'est precisement la distinction que fait
    le garde `check_lake_direct_invocation.py` -- un conducteur de l'organe
    peut nommer sa commande de charge dans un payload, jamais dans un argv
    qu'il execute.

    Le `budget` (places reservees dans le cap machine-wide) est passe
    EXPLICITEMENT : la valeur implicite de `lean_exec` (2) ne couvre pas le
    parallélisme qu'il accorde par defaut (`cpu // 4`), et c'est cette
    contradiction qui a fait tuer des lake builds multi-modules (#26480).

    `guest_cwd` = lac RESIDENT dans l'invite : la racine POSIX remplace le
    `--cwd` hote, et l'organe y pose la cle d'epinglage sur la FORME POSIX
    (d'ou l'absence de bascule : ni `--repin`, ni purge -- #32283).
    """
    organ = "lean_exec.py"
    cwd_args = (
        ["--guest-cwd", str(guest_cwd)] if guest_cwd
        else ["--cwd", str(lake_dir)]
    )
    return [
        sys.executable,
        str(LEAN_DIR / organ),
        "run",
        "--backend",
        backend,
        "--timeout",
        str(timeout),
        "--budget",
        str(budget),
        "--caller",
        "attest_local_build",
    ] + cwd_args + [
        "--stdout-file",
        str(stdout_file),
        "--stderr-file",
        str(stderr_file),
        "--json",
        "--",
    ] + list(payload)


#: Une ligne d'erreur Lean (`error: 'x' has type ...`).
ERROR_MARKER = "error:"
#: Nombre de lignes de contexte conservees apres chaque ligne d'erreur : le
#: detail du diagnostic Lean est sur les lignes SUIVANTES, pas sur la ligne
#: `error:` elle-meme.
ERROR_CONTEXT_LINES = 3
#: Plafond du nombre d'erreurs extraites (une sortie de build peut en contenir
#: des centaines ; le champ doit rester lisible).
ERROR_MAX = 50


def extract_errors(text: str, *, context_lines: int = ERROR_CONTEXT_LINES,
                   limit: int = ERROR_MAX) -> list[dict]:
    """Les lignes d'erreur d'une sortie de build, avec leur contexte.

    `lake build` ecrit ses diagnostics sur stderr, et l'organe ne capture
    qu'une QUEUE de 4000 caracteres : une erreur nommee y etait noyee, et
    l'organe ne pouvait dire QUE « le build a echoue ». Ici chaque ligne
    `error:` est extraite avec les lignes qui la completent, et le champ
    `errors[]` porte la liste.

    L'extraction est une LECTURE : le texte n'est jamais reecrit.
    """
    lines = (text or "").splitlines()
    found: list[dict] = []
    for index, line in enumerate(lines):
        if ERROR_MARKER not in line:
            continue
        found.append({
            "text": line.strip(),
            "line_number": index + 1,
            "context": [item.rstrip() for item in
                        lines[index + 1: index + 1 + context_lines]],
        })
        if len(found) >= limit:
            break
    return found


def run_lake_build(lake_dir: Path, timeout: float,
                   jobs: int = DEFAULT_BUILD_JOBS,
                   budget: int = DEFAULT_BUILD_BUDGET,
                   targets: list[str] | None = None,
                   backend: str = "native",
                   guest_cwd: str | None = None) -> dict:
    """`lake build` borne via `lean_exec.py` (l'organe de build existant).

    Le payload `lake build` est un **PAYLOAD** : il est passe a l'organe
    canonique, qui le lance sous le budget commun. Ce fichier ne lance
    aucun processus lake lui-meme.

    `targets` limite la construction aux modules nommes (#26699) ; une liste
    vide ou `None` construit le lac entier (mode `all`).

    Le parallélisme demande (`LEAN_EXEC_JOBS`) est pose dans l'environnement
    de l'enfant : `lean_exec` le lit de la, et sa valeur implicite
    (`cpu // 4`) contredit son budget implicite (2). `lean_exec` reborne
    encore ce parallelisme par les ressources mesurees (RAM, commit, CPU) :
    la valeur demandee ici est un plafond, pas une consommation forcee.
    """
    with tempfile.TemporaryDirectory(prefix="attest-lean-") as tmp:
        stdout_file = Path(tmp) / "stdout.txt"
        stderr_file = Path(tmp) / "stderr.txt"
        cmd = _lean_exec_argv(
            # PAYLOAD remis a l'organe : la commande est decrite ICI, au
            # point de la remise, jamais dans une liste de commande posee
            # ailleurs (le garde `check_lake_direct_invocation.py` refuse
            # qu'un argv de lake existe hors de la main de l'organe).
            ["lake", "build"] + list(targets or []),
            lake_dir=lake_dir,
            timeout=timeout,
            stdout_file=stdout_file,
            stderr_file=stderr_file,
            budget=budget,
            backend=backend,
            guest_cwd=guest_cwd,
        )
        env = {**os.environ, "LEAN_EXEC_JOBS": str(jobs)}
        proc = _run(cmd, timeout=timeout + 120.0, env=env)
        # Review #25002 (Hermes, 2026-11-06, prouve par execution) : les deux
        # fichiers doivent etre lus DANS le bloc `with` -- _read_if_present en
        # dehors lisait un dossier temporaire deja detruit et rendait des
        # queues vides a chaque appel, y compris sur echec de build, la ou le
        # JSON est la seule trace diagnostique. result["ok"] restait gouverne
        # par exit_code : defaut de diagnostic, pas de verdict.
        stdout_text = _read_if_present(stdout_file) or ""
        stderr_text = _read_if_present(stderr_file) or ""
    payload = {}
    try:
        payload = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError:
        payload = {}
    payload["stdout_tail"] = stdout_text[-4000:]
    payload["stderr_tail"] = stderr_text[-4000:]
    # Les erreurs nommees, hors de la queue : c'est ce que l'organe peut
    # dire du build qui a echoue, au-dela de « le build a echoue ».
    payload["errors"] = (
        extract_errors(stdout_text) + extract_errors(stderr_text)
    )[:ERROR_MAX]
    payload["organ_rc"] = proc.returncode
    return payload


# --------------------------------------------------------------------------
# #26699 -- le cache de build du PROJET, conserve entre deux essais.
#
# Ce qui est conserve est le `.lake/build` du lac -- les oleans des modules
# DU LAC. Les oleans de Mathlib vivent dans `.lake/packages` (la jonction
# vers le cache chaud), donc hors de ce cache : ce que l'on conserve, c'est
# exactement le travail que le lac a produit et qu'un timeout aurait jete.
#
# Le cache est invalide si la toolchain ou le graphe de dependances change :
# il est alors **ecrase**, jamais reutilise (fail-closed).
# --------------------------------------------------------------------------


def build_cache_root(explicit: Path | None = None) -> Path:
    """Repertoire du cache de build. Hors du depot, par defaut.

    Il est place sous le scratch du clone principal (`<clone>/.tmp/cache`) :
    meme volume que les worktrees (le deplacement du cache est alors un
    renommage, pas une copie), et jamais a la racine d'un disque (#34120).
    L'ancien dossier, pose a cote du depot, reste utilise s'il est deja
    populate et que le nouveau n'existe pas encore.
    """
    if explicit is not None:
        return explicit
    return _racine_avec_repli(
        scratch_root() / CACHE_DIRNAME,
        _anciennes_racines(OLD_CACHE_DIRNAME),
        "cache de build",
    )


def build_cache_dir(root: Path, pr: int, lake: str) -> Path:
    """Repertoire du cache pour le couple (PR, lake)."""
    return root / ("pr-%d" % pr) / lake


def _cache_fingerprint(lake_dir: Path) -> dict:
    """Empreinte du contexte de build : toolchain + manifeste du lake."""
    toolchain = _toolchain_of(lake_dir) or ""
    manifest = _read_if_present(lake_dir / "lake-manifest.json") or ""
    return {
        "toolchain": toolchain,
        "manifest_sha256": hashlib.sha256(manifest.encode("utf-8")).hexdigest(),
    }


def restore_project_build(cache_dir: Path, lake_dir: Path) -> dict:
    """Remet le `.lake/build` du cache dans le worktree -- si le cache vaut."""
    build = cache_dir / "build"
    if not build.is_dir():
        return {"restored": False, "reason": "aucun cache de build conserve"}
    try:
        meta = json.loads((cache_dir / "meta.json").read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        meta = {}
    if meta != _cache_fingerprint(lake_dir):
        shutil.rmtree(cache_dir, ignore_errors=True)
        return {
            "restored": False,
            "reason": "cache ecrase (toolchain ou manifeste different du build)",
        }
    target = lake_dir / ".lake" / "build"
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        shutil.rmtree(target, ignore_errors=True)
    shutil.move(str(build), str(target))
    return {"restored": True, "reason": "cache de build du projet restaure"}


def seed_project_build_from_pivot(pivot_dir: Path, lake_dir: Path) -> dict:
    """Reseme le `.lake/build` du lac depuis le pivot prechauffe (#27516).

    Le pivot est deja valide par `prepare_lake` (meme toolchain, meme graphe
    de dependances) : ses oleans des modules du projet sont le point d'appui
    que la CI tire de son cache Actions. Sans ce semis, la premiere
    attestation d'une PR repart de zero sur les modules herites de `main` --
    dont `Knots.AlexanderTrivial_en` (olean de 95,7 Mo, elaboration au-dela
    du budget local, mesure #27516) -- et se fait tuer au minuteur.

    COPIE, jamais deplacement ni jonction : le pivot garde son build pour
    les PRs suivantes, et `preserve_project_build` (qui DEPLACE le
    `.lake/build` du worktree vers le cache par-PR) n'arrache jamais rien au
    pivot. Les traces Lake font le reste : seuls les modules dont la source
    differe a la tete de la PR sont re-elabores.
    """
    source = pivot_dir / ".lake" / "build"
    if not source.is_dir():
        return {"seeded": False, "reason": "aucun build de projet dans le pivot"}
    target = lake_dir / ".lake" / "build"
    if target.exists():
        return {"seeded": False, "reason": "build deja present dans le worktree"}
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(source, target)
    return {"seeded": True, "reason": "build du projet reseme depuis le pivot"}


def preserve_project_build(cache_dir: Path, lake_dir: Path) -> dict:
    """Conserve le `.lake/build` du worktree dans le cache du projet.

    Appele meme sur un build en echec : c'est precisement le cas qu'un
    timeout rend cher (une heure de compilation jetee pour rien).
    """
    build = lake_dir / ".lake" / "build"
    if not build.is_dir():
        return {"preserved": False, "reason": "aucun build a conserver"}
    cache_dir.mkdir(parents=True, exist_ok=True)
    meta = _cache_fingerprint(lake_dir)
    (cache_dir / "meta.json").write_text(
        json.dumps(meta, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    target = cache_dir / "build"
    if target.exists():
        shutil.rmtree(target, ignore_errors=True)
    shutil.move(str(build), str(target))
    return {"preserved": True, "reason": "cache de build du projet conserve"}


def build_lake(lake: dict, worktree: Path, cache_root: Path, timeout: float,
               jobs: int = DEFAULT_BUILD_JOBS,
               budget: int = DEFAULT_BUILD_BUDGET,
               targets: list[str] | None = None,
               project_cache_dir: Path | None = None,
               backend: str = "native") -> dict:
    """Prepare + build d'un lake dans le worktree. Ne leve pas : le verdict
    est rendu dans le resultat.

    `targets` limite la construction aux modules nommes (#26699) ; `None`
    construit le lac entier.

    `project_cache_dir` est le repertoire du cache de build du PROJET pour ce
    lake : le `.lake/build` est **remis** dans le worktree avant le build et
    **reconserve** apres -- un timeout ne jette plus la compilation deja
    faite. Quand ce cache par-PR n'a rien restaure (premier essai de la
    PR), le `.lake/build` du pivot `cache_root` -- deja valide par
    `prepare_lake` -- est **reseme par copie** : meme point d'appui que le
    cache Lake d'Actions en CI (#27516).
    """
    lake_dir = worktree / lake["project-path"]
    if not lake_dir.is_dir():
        return {"lake": lake["lake"], "ok": False, "reason": "lake absent du worktree"}
    prepared = prepare_lake(lake_dir, cache_root)
    if not prepared["ok"]:
        return {"lake": lake["lake"], "ok": False, "reason": prepared["reason"]}
    result = {
        "lake": lake["lake"],
        "ok": False,
        "targets": list(targets or []),
        "cache": prepared.get("cache", "warm"),
        "junction": bool(prepared.get("junction", False)),
    }
    cache_state: dict = {"restored": False, "preserved": False}
    if prepared.get("cache") == "not-needed":
        cache_state["reason"] = "cache non requis : lac sans dependance"
    elif project_cache_dir is not None:
        cache_state.update(restore_project_build(project_cache_dir, lake_dir))
    if not cache_state.get("restored") and prepared.get("cache") != "not-needed":
        # #27516 : premier essai de la PR (cache par-PR vide ou ecrase). Le
        # pivot -- cache_root, deja valide par prepare_lake (meme toolchain,
        # meme graphe de dependances) -- fournit le point d'appui que la CI
        # tire de son cache Actions. Sans lui, chaque premiere attestation
        # re-elabore les modules herites de main et se fait tuer au minuteur.
        cache_state.update(seed_project_build_from_pivot(cache_root, lake_dir))
    try:
        payload = run_lake_build(lake_dir, timeout, jobs=jobs, budget=budget,
                                          targets=targets, backend=backend)
    finally:
        if prepared.get("junction"):
            try:
                _remove_junction(lake_dir / ".lake" / "packages")
            except OrganError:
                pass
        if project_cache_dir is not None and prepared.get("cache") != "not-needed":
            cache_state.update(preserve_project_build(project_cache_dir, lake_dir))
    result["cache_state"] = cache_state
    result.update(
        {
            "exit_code": payload.get("exit_code"),
            "status": payload.get("status"),
            "jobs": payload.get("jobs"),
            "duration_s": payload.get("duration_s"),
            "orphans": payload.get("orphans") or [],
            "stdout_tail": payload.get("stdout_tail", "")[-2000:],
            "stderr_tail": payload.get("stderr_tail", "")[-2000:],
            # Les erreurs nommees du build (3a du dispatch) : elles voyagent
            # avec le verdict du lake, pas seulement avec la queue.
            "errors": payload.get("errors") or [],
            # La violation de budget est la **cause** d'un echec que
            # `lean_exec` presente comme un `timeout` : la propager, sinon le
            # diagnostic se perd et l'echec se lit comme un probleme de
            # temps (#26480, dispatch coordinateur du 14/11).
            "budget_violation": payload.get("budget_violation"),
            "granted_jobs": payload.get("granted_jobs"),
            "budget": payload.get("budget"),
            # Le BACKEND tranche par `lean_exec` et son motif de refus : un
            # refus d'admission (epinglage non conforme, cache non purge)
            # porte son CAUSE dans `reason`/`backend_detail`. Sans les
            # propager, le verdict se lit « build en echec : <lake> » et le
            # motif d'admission se perd (#32283, dispatch du 15/12).
            "lean_backend": payload.get("lean_backend"),
            "backend_detail": payload.get("backend_detail"),
        }
    )
    result["ok"] = payload.get("exit_code") == 0
    violation = payload.get("budget_violation")
    if violation:
        result["reason"] = build_failure_reason(payload, violation)
    elif payload.get("status") == "refused":
        # Le build n'a meme pas commence : le motif du refus EST le
        # diagnostic. `build_failure_reason` lirait un echec de compilation
        # qui n'a pas eu lieu.
        result["reason"] = (
            payload.get("reason")
            or payload.get("backend_detail")
            or "refus d'admission sans motif"
        )
        result["refused"] = True
    elif not result["ok"]:
        result["reason"] = build_failure_reason(payload)
    return result


def build_guest_lake(lake: dict, guest_root: str, head: str, timeout: float,
                     jobs: int = DEFAULT_BUILD_JOBS,
                     budget: int = DEFAULT_BUILD_BUDGET,
                     targets: list[str] | None = None,
                     backend: str = "wsl") -> dict:
    """Construit le lake DANS l'invite, sur une racine RESIDENTE (#32283).

    Le contrat tient en quatre gestes, tous portes par
    `scripts/lean/guest_root.py` :

    1. la SONDE de la racine (lac, toolchain, cache chaud) ;
    2. la SYNCHRONISATION des sources trackees de la tete -- sans elle,
       l'organe attesterait un arbre residue, pas le code de la PR ;
    3. la MESURE, dans l'invite, du chemin d'ecriture le plus long : c'est
       la forme physique qui decide du plafond mesure ;
    4. le BUILD, par l'organe (`lean_exec.py run --guest-cwd`).

    Les pivots NATIFS ne sont ni lus ni ecrits : le cache chaud est celui
    de l'invite, et l'epinglage est pose sur la forme POSIX de la racine
    (d'ou l'absence de `--repin` et de purge).
    """
    try:
        root = guest.normalize_guest_root(guest_root)
    except guest.GuestRootError as exc:
        return {
            "lake": lake["lake"], "ok": False,
            "reason": "racine invite refusee : {}".format(exc),
        }
    result: dict = {
        "lake": lake["lake"],
        "ok": False,
        "targets": list(targets or []),
        "cache": "guest",
        "guest_root": root,
    }
    probe = guest.probe_guest_root(root)
    result["guest_probe"] = probe
    if not probe.get("ok"):
        result["reason"] = probe.get("reason") or "racine invite inutilisable"
        return result
    sync = guest.sync_guest_sources(
        REPO_ROOT, head, lake["project-path"], root)
    result["guest_sync"] = {k: v for k, v in sync.items() if k != "data"}
    if not sync.get("ok"):
        result["reason"] = sync.get("reason") or "synchronisation impossible"
        return result
    mesure = guest.measure_guest_write_path(root)
    result["guest_write_path"] = mesure
    if not mesure.get("within_limit"):
        result["reason"] = (
            "chemin d'ecriture mesure dans l'invite : {} caracteres "
            "(plafond {}) -- cette racine n'est pas assez courte".format(
                mesure.get("longest"), LEAN_WRITE_MAX_PATH)
        )
        return result
    payload = run_lake_build(Path(), timeout, jobs=jobs, budget=budget,
                             targets=targets, backend=backend,
                             guest_cwd=root)
    result.update(
        {
            "exit_code": payload.get("exit_code"),
            "status": payload.get("status"),
            "jobs": payload.get("jobs"),
            "duration_s": payload.get("duration_s"),
            "orphans": payload.get("orphans") or [],
            "stdout_tail": payload.get("stdout_tail", "")[-2000:],
            "stderr_tail": payload.get("stderr_tail", "")[-2000:],
            "errors": payload.get("errors") or [],
            "budget_violation": payload.get("budget_violation"),
            "granted_jobs": payload.get("granted_jobs"),
            "budget": payload.get("budget"),
        }
    )
    result["ok"] = payload.get("exit_code") == 0
    violation = payload.get("budget_violation")
    if violation:
        result["reason"] = build_failure_reason(payload, violation)
    elif not result["ok"]:
        result["reason"] = build_failure_reason(payload)
    return result


def post_attestation(repo: str, pr: int, body: str) -> str:
    """Poste le commentaire d'attestation. Retourne son identifiant.

    Le corps part par `--input -` (JSON `{"body": ...}`) et non par
    `-f body=@fichier` : avec `-f`, GitHub recoit le litteral `@...`
    (cf. `gh-posting-hygiene`). Le corps passe par stdin, jamais par une
    chaine shell : un backtick y serait interprete.
    """
    payload = json.dumps({"body": body}, ensure_ascii=False)
    proc = subprocess.run(
        [
            "gh",
            "api",
            "repos/{}/issues/{}/comments".format(repo, pr),
            "--method",
            "POST",
            "--input",
            "-",
        ],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120.0,
    )
    if proc.returncode != 0:
        raise OrganError(
            "posting de l'attestation a echoue (rc={}) : {}".format(
                proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
            )
        )
    try:
        data = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError:
        data = {}
    return str((data or {}).get("id") or "")


def cleanup_worktree(worktree: Path) -> None:
    """Retire le worktree **sans** `--force` : un worktree sale est un
    signal, jamais une raison de forcer. Ses liens sont detaches d'abord."""
    _unlink_links(worktree)
    proc = _run(["git", "-C", str(REPO_ROOT), "worktree", "remove", str(worktree)])
    if proc.returncode != 0:
        proc = _run(
            ["git", "-C", str(REPO_ROOT), "worktree", "remove", str(worktree)]
        )
        if proc.returncode != 0:
            raise OrganError(
                "git worktree remove a echoue (rc={}) : {}".format(
                    proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
                )
            )


def _attestation_extra(
    builds: list[dict], modules_mode: str, pure_timeouts: list[dict] | None = None
) -> str:
    """La partie libre du corps d'attestation : ce qui a ete CONSTRUIT.

    Un build cible n'atteste que ce qu'il a construit : les cibles sont donc
    nommees, et les agregateurs ecartes aussi (une borne invisible est une
    attestation quiSUR-declare sa portee).

    Quand un ou plusieurs builds sont des **timeouts purs** (#27516 volet 3),
    le texte est honnete : le build local n'a PAS acheve (budget de temps),
    ce n'est ni un echec de compilation ni une preuve de vert local ;
    l'autorite de compilation est la CI (cache chaud). Le texte ne dit plus
    alors « reussi ».
    """
    timed_lakes = {b.get("lake") for b in (pure_timeouts or [])}
    if timed_lakes:
        lines = [
            "`lake build` local **non acheve** sur le worktree detache a la "
            "tete citee : timeout du budget local pour {} -- ce n'est ni un "
            "echec de compilation ni une preuve de vert local. L'autorite de "
            "compilation est la CI (cache Lake chaud), qui compile le meme lac "
            "(#27516).".format(
                ", ".join("`{}`".format(l) for l in sorted(timed_lakes))
            )
        ]
    else:
        lines = [
            "`lake build` local reussi sur le worktree detache a la tete citee "
            "(cache Mathlib chaud par jonction). "
            "Preuve : sortie de `scripts/lean/lean_exec.py`."
        ]
    for build in builds:
        lake = build.get("lake")
        if lake in timed_lakes:
            lines.append(
                "Lake `{}` : **timeout du budget local** (exit 124) -- "
                "deferral CI.".format(lake)
            )
            continue
        guest_build = build.get("guest_root")
        if guest_build:
            # Le build a ete fait DANS l'invite, sur une racine
            # RESIDENTE : le dire, c'est nommer ce qui a ete prouve (et
            # le chemin d'ecriture mesure, qui est la raison d'etre).
            mesure = build.get("guest_write_path") or {}
            lines.append(
                "Lake `{}` : build dans l'invite, racine **residente** `{}` "
                "-- chemin d'ecriture mesure {} caracteres (plafond {}), "
                "sources synchronisees a la tete citee.".format(
                    lake, guest_build, mesure.get("longest"),
                    LEAN_WRITE_MAX_PATH,
                )
            )
        targets = build.get("targets") or []
        scope = build.get("scope") or {}
        if not targets:
            lines.append(
                "Lake `{}` : **lac entier** (mode `{}`, aucune cible resolue).".format(
                    lake, modules_mode
                )
            )
            continue
        lines.append(
            "Lake `{}` : **build cible**, {} module(s) : {}.".format(
                lake, len(targets), ", ".join("`{}`".format(t) for t in targets)
            )
        )
        dependents = scope.get("dependents") or []
        if dependents:
            lines.append(
                "Dependants inclus : {}.".format(
                    ", ".join("`{}`".format(d) for d in dependents)
                )
            )
        skipped = scope.get("skipped_aggregators") or []
        if skipped:
            lines.append(
                "Agregateurs ecartes (imports seuls, sans commande) : {}.".format(
                    ", ".join("`{}`".format(s) for s in skipped)
                )
            )
    return "\n".join(lines)


def _worktree_path(pr: int) -> Path:
    """Chemin DETERMINISTE du worktree d'attestation, par PR.

    Le determinisme n'est pas un caprice : les traces de `lake` sont
    attachees aux chemins absolus des sources. Reconstruire le worktree
    ailleurs invaliderait le cache de build conserve, et l'on retomberait
    dans le piege que #26699 veut lever (une compilation jetee a chaque
    essai).

    Il vit sous le scratch du clone principal (`<clone>/.tmp/at-<PR>`),
    jamais a la racine d'un disque (#34120). Le nom est court : `lean.exe`
    n'est pas `longPathAware` et le chemin de l'artefact ecrit compte
    (plafond mesure : 249 caracteres).

    Le DEPLACEMENT du chemin (l'ancien etait `a cote du depot`) coute une
    re-elaboration par PR en cours : le cache de build conserve porte des
    traces attachees a l'ancien chemin absolu. C'est un cout, pas une panne.
    """
    return scratch_root() / ("%s%d" % (WORKTREE_PREFIX, pr))


def _worktree_path_backend(pr: int, backend: str) -> Path:
    """Chemin du worktree d'attestation pour le backend demande.

    Le backend WSL a son **propre** worktree, et la raison est de fond : le
    registre `backends.json` epingle le backend **par racine de lake**, et
    cette racine est le chemin du worktree d'attestation. Un worktree deja
    epingle `native` refuse donc `wsl` pour toujours ("backend
    epingle=native, demande=wsl : changer exige --repin ET un cache
    purge"). Un worktree distinct rend la racine **inconnue** de
    l'epinglage : le backend demande est alors pose en **premier-ecrivain**
    (`explicit-first-writer`), et les pivots natifs -- leur cache, leur
    epinglage -- ne sont pas touche. Ni `--repin`, ni purge d'un cache
    natif : c'est le remede du critere 2 de #32283.

    Le chemin natif reste celui de `_worktree_path`.
    """
    if not backend or backend == "native":
        return _worktree_path(pr)
    return scratch_root() / ("%s%d-%s" % (WORKTREE_PREFIX, pr, backend))


def _clear_stale_worktree(worktree: Path) -> None:
    """Retire un worktree d'un essai precedent, s'il en reste un.

    L'organe ne retire que ce qu'il a pu creer : un worktree detache, sans
    modification suivie. Une branche ou un changement non commite est le
    travail de quelqu'un ; l'organe s'arrete alors et nomme le chemin.

    Les liens sont detaches avant tout retrait (`_unlink_links`). Le retrait
    se fait **sans** `--force` ; ce que git laisse sur le disque (chemin trop
    long, enregistrement deja perdu) est efface ensuite.
    """
    if not worktree.exists():
        return
    if not (worktree / ".git").is_file():
        raise OrganError(
            "chemin de worktree occupe par autre chose : {}".format(worktree)
        )
    etat = _run(["git", "-C", str(worktree), "status", "--porcelain"])
    if etat.returncode == 0:
        branche = _run(["git", "-C", str(worktree), "symbolic-ref", "-q", "HEAD"])
        if branche.returncode == 0 or (etat.stdout or "").strip():
            raise OrganError(
                "{} porte un travail en cours ({}) : le deplacer ou le "
                "retirer a la main".format(
                    worktree,
                    (branche.stdout or "").strip() or "modifications non commitees",
                )
            )
    _unlink_links(worktree)
    proc = _run(["git", "-C", str(REPO_ROOT), "worktree", "remove", str(worktree)])
    if proc.returncode != 0:
        _run(["git", "-C", str(REPO_ROOT), "worktree", "prune"])
    if worktree.exists():
        shutil.rmtree(worktree, ignore_errors=True)


def attest(pr: int, repo: str, timeout: float | None, dry_run: bool,
            jobs: int = DEFAULT_BUILD_JOBS,
            budget: int = DEFAULT_BUILD_BUDGET,
            modules_mode: str = MODULES_AUTO,
            cache_root: Path | None = None,
            backend: str = "native",
            guest_root: str | None = None,
            guest_base: str | None = None) -> dict:
    """Certifie la PR : worktree, builds bornes, attestation postee sur
    SUCCESS.

    `guest_root` = lac RESIDENT dans l'invite (forme POSIX). Ce chemin ne
    touche ni les pivots natifs ni le cache chaud de l'hote : le build se
    fait dans l'invite, sur une racine dont le chemin d'ecriture est sous
    le plafond mesure (#32283). `guest_base` joint chaque `project-path` a
    une base commune, pour une PR qui touche plusieurs lacs."""
    started = time.time()
    login = current_login()
    if login != attestation.ATTESTATION_AUTHOR:
        raise OrganError(
            "l'attestation n'est valable que sous {} (login courant : {})".format(
                attestation.ATTESTATION_AUTHOR, login
            )
        )
    # Couple (jobs, budget) aligne AVANT toute construction : le budget
    # reserve doit couvrir le parallelisme accorde et le scheduler `lake`
    # (#26480). Un couple incoherent est refuse, pas corrige en silence.
    incoherence = raison_alignement_budget(jobs, budget)
    if incoherence:
        raise OrganError(
            "couple (jobs={}, budget={}) incoherent : {}".format(
                jobs, budget, incoherence
            )
        )
    if guest_root and guest_base:
        raise OrganError(
            "`--guest-root` et `--guest-base` sont exclusifs : choisir une "
            "racine de lac, ou une base dont chaque `project-path` est joint"
        )
    if (guest_root or guest_base) and backend != "wsl":
        # Une racine invite n'existe que dans l'invite : seul `wsl` la
        # rejoint. Le refus est explicite, jamais un repli natif qui
        # viserait le cache du mauvais backend.
        raise OrganError(
            "racine invite ({}) : le backend `{}` ne la rejoint pas -- "
            "relancer avec `--backend wsl`".format(guest_root or guest_base, backend)
        )
    head = pr_head(repo, pr)
    files = pr_files(repo, pr)
    # Le manifeste de BASE est celui du clone (main) ; le manifeste de la PR
    # est celui de sa TETE : c'est lui qui declare les lakes ajoutes (#26630).
    base_manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    head_manifest = manifest_at_head(repo, head)
    manifest_source = "tete"
    if head_manifest is None:
        head_manifest = base_manifest
        manifest_source = "clone"
    lakes = select_lakes(files, head_manifest, base_manifest)
    try:
        guest_roots = ({lake["lake"]: guest.guest_lake_root(guest_base, lake)
                        for lake in lakes} if guest_base else
                       {lake["lake"]: guest.normalize_guest_root(guest_root)
                        for lake in lakes} if guest_root else {})
    except guest.GuestRootError as exc:
        raise OrganError("racine invite refusee : {}".format(exc)) from exc
    result = {
        "pr": pr,
        "repo": repo,
        "head": head,
        "files": len(files),
        "manifest_source": manifest_source,
        "lakes": [lake["lake"] for lake in lakes],
        "posted": False,
        "comment_id": "",
        "jobs": jobs,
        "budget": budget,
        "modules_mode": modules_mode,
        "guest_root": guest_root,
        "guest_base": guest_base,
        "guest_roots": guest_roots,
        # Le budget de temps applique a CHAQUE lake : le verdict doit dire
        # quel temps a ete accorde, pas seulement que le build a echoue.
        "lake_timeouts": {
            lake["lake"]: lake_timeout(lake, timeout) for lake in lakes
        },
    }
    if not lakes:
        # #27875 : le cas frequent est un lake INTRODUIT par la PR et non
        # declare au manifeste (l'entree arrive dans une PR empilee). Le
        # message nomme le lake et le geste : sans cela, le blocage rendu
        # par la garde est muet.
        undeclared = attestation.undeclared_lakes(files, head_manifest)
        if undeclared:
            raise OrganError(
                "le diff de #{} INTRODUIT le lake {} mais le manifeste "
                "`scripts/lean/ci_lakes.json` ne le declare pas a la tete : "
                "declarez-le (dans cette PR, ou dans une PR empilee mergee "
                "d'abord), puis relancez l'attestation -- aucune attestation "
                "ne peut couvrir un lake non declare.".format(
                    pr, ", ".join(undeclared)
                )
            )
        raise OrganError(
            "aucun lake connu n'est touche par le diff de #{} -- rien a "
            "construire ; la garde Lean attend une attestation, qui ne peut "
            "pas etre produite tant qu'aucun lake declare ne porte le "
            "diff".format(pr)
        )
    if dry_run:
        result["dry_run"] = True
        # Les CIBLES du build (#26699) : le dry-run les rend SANS rien
        # construire. C'est le moyen de verifier la portee avant de lancer
        # une heure de compilation, et de nommer ce qui ne sera pas construit.
        result["scope"] = []
        for lake in lakes:
            lake_dir = REPO_ROOT / lake["project-path"]
            scope = attest_build_targets.resolve_targets(
                lake_dir,
                files,
                lake_prefix=str(lake["project-path"]).replace("\\", "/").rstrip("/") + "/",
            )
            entry = {"lake": lake["lake"]}
            entry.update(scope)
            result["scope"].append(entry)
        if guest_base:
            # Une ligne de sonde et une mesure PAR LAC : un manque n'est
            # ni partage ni masque par le premier lac sonde.
            verdict = guest.check_guest_roots(guest_roots, LEAN_WRITE_MAX_PATH)
            result.update(verdict)
            if result["ok"]:
                result["reason"] = (
                    "racines invitees pretes, chemins d'ecriture mesures "
                    "sous le plafond de {} caracteres".format(LEAN_WRITE_MAX_PATH)
                )
            return result
        if guest_root:
            # Verdict de RACINE INVITE : la sonde de l'invite et la mesure
            # du chemin d'ecriture qu'elle porte. Ni pivot natif, ni cache
            # hote : le cache chaud est celui de l'invite.
            probe = guest.probe_guest_root(guest_root)
            mesure = guest.measure_guest_write_path(guest_root)
            result["cache_check"] = [{
                "lake": lake["lake"],
                "ok": bool(probe.get("ok")),
                "reason": probe.get("reason", ""),
                "checks": ["invite:racine", "invite:lakefile",
                           "invite:lean-toolchain", "invite:packages"],
                "pivot": None,
                "guest_root": probe.get("root"),
                "toolchain": probe.get("toolchain_version", ""),
            } for lake in lakes]
            result["guest_write_path"] = mesure
            result["ok"] = bool(probe.get("ok")) and bool(
                mesure.get("within_limit"))
            if result["ok"]:
                result["reason"] = (
                    "racine invite prete, chemin d'ecriture mesure {} "
                    "caracteres (plafond {})".format(
                        mesure.get("longest"), LEAN_WRITE_MAX_PATH)
                )
            else:
                result["reason"] = probe.get("reason") or (
                    "chemin d'ecriture mesure dans l'invite : {} caracteres "
                    "(plafond {})".format(
                        mesure.get("longest"), LEAN_WRITE_MAX_PATH)
                )
            return result
        # Le dry-run rend le verdict de cache SANS construire ni modifier
        # quoi que ce soit : c'est ce qui prouve, avant meme le build, que
        # le cache chaud s'applique a ce lake (ou nomme le paquet fautif).
        # Il lit les lakes du CHECKPOINT COURANT (le cache chaud est un
        # etat de la machine, pas de la PR) ; le MANIFESTE, lui, est celui
        # de la tete de la PR (#26630).
        result["cache_check"] = []
        candidates = _pivot_candidates(base_manifest, head_manifest)
        for lake in lakes:
            lake_dir = REPO_ROOT / lake["project-path"]
            pivot = resolve_cache_pivot(lake_dir, candidates)
            if pivot.get("ok") and pivot.get("cache") == "not-needed":
                result["cache_check"].append({
                    "lake": lake["lake"],
                    "ok": True,
                    "reason": "aucun paquet : build direct, aucune jonction",
                    "checks": ["lean-toolchain", "lake-manifest.json", "no-dependencies"],
                    "pivot": None,
                    "toolchain": pivot.get("toolchain", ""),
                    "cache": "not-needed",
                })
                continue
            if not pivot.get("ok"):
                reason = pivot.get("reason", "")
                entry = {
                    "lake": lake["lake"],
                    "ok": False,
                    "reason": reason,
                    "checks": [],
                }
                if pivot.get("detail"):
                    entry["detail"] = pivot["detail"]
                if pivot.get("rejects"):
                    entry["rejects"] = pivot["rejects"]
                if reason in (NO_WARM_CACHE, NO_COMPATIBLE_WARM_CACHE):
                    entry["toolchain"] = pivot.get("toolchain", "")
                    entry["prewarm"] = prewarm_plan(
                        lake, head=head, timeout=lake_timeout(lake, timeout),
                        backend=backend,
                    )
                elif not lake_dir.is_dir() and "lean-toolchain absent" in reason:
                    # Lake AJOUTE par la PR : il n'existe pas dans le clone
                    # courant. Le verdict de cache ne peut pas etre rendu
                    # ici -- il le sera sur le worktree de la tete, ou le
                    # lake existe. On le dit distinctement, avec la commande
                    # de prechauffage (#26630).
                    entry["reason"] = LAKE_NOT_IN_CLONE
                    entry["toolchain"] = _toolchain_at_head(
                        repo, head, lake.get("project-path") or ""
                    )
                    entry["detail"] = (
                        "le lake est declare par la PR et n'existe pas dans le "
                        "clone courant : le verdict de cache se rendra sur le "
                        "worktree de la tete"
                    )
                    entry["prewarm"] = prewarm_plan(
                        lake, head=head, timeout=lake_timeout(lake, timeout),
                        backend=backend,
                    )
                result["cache_check"].append(entry)
                continue
            verdict = check_cache_compatibility(lake_dir, Path(pivot["pivot"]))
            result["cache_check"].append(
                {
                    "lake": lake["lake"],
                    "ok": bool(verdict.get("ok")),
                    "reason": verdict.get("reason", ""),
                    "checks": verdict.get("checks", []),
                    "pivot": pivot["pivot"],
                    "toolchain": pivot.get("toolchain", ""),
                }
            )
        # Le verdict est explicite : `ok` et `reason` sont TOUJOURS poses.
        # Sans eux, `main()` ne pouvait qu'afficher « raison inconnue » et
        # rendre rc=1 -- un dry-run reussi se lisait comme un echec
        # (dispatch coordinateur du 14/11).
        mauvais = [c for c in result["cache_check"] if not c["ok"]]
        if mauvais:
            result["ok"] = False
            sans_cache = [
                c for c in mauvais
                if c.get("reason") in (
                    NO_WARM_CACHE, NO_COMPATIBLE_WARM_CACHE, LAKE_NOT_IN_CLONE
                )
            ]
            if sans_cache:
                # Aucun cache chaud applicable : absence ou graphe incompatible.
                # L'organe ne conclut pas, il donne la commande de
                # prechauffage (#26630).
                result["reason"] = "cache chaud utilisable indisponible : {}".format(
                    ", ".join(
                        "{} ({}){}".format(
                            c["lake"],
                            c.get("toolchain") or "?",
                            ": {}".format(c["detail"]) if c.get("detail") else "",
                        )
                        for c in sans_cache
                    )
                )
                result["prewarm"] = [c["prewarm"] for c in sans_cache if c.get("prewarm")]
            else:
                result["reason"] = "cache chaud non applicable : {}".format(
                    ", ".join(
                        "{} ({})".format(c["lake"], c["reason"] or "raison non nommee")
                        for c in mauvais
                    )
                )
        else:
            result["ok"] = True
            result["reason"] = "cache chaud applicable : {}".format(
                ", ".join(c["lake"] for c in result["cache_check"])
            )
        return result

    worktree = _worktree_path_backend(pr, backend)
    _clear_stale_worktree(worktree)
    created = False
    try:
        proc = _run(
            [
                "git",
                "-C",
                str(REPO_ROOT),
                "worktree",
                "add",
                "--detach",
                str(worktree),
                head,
            ],
            timeout=600.0,
        )
        if proc.returncode != 0:
            raise OrganError(
                "git worktree add a echoue (rc={}) : {}".format(
                    proc.returncode, (proc.stderr or proc.stdout or "").strip()[:200]
                )
            )
        created = True
        builds = []
        candidates = _pivot_candidates(base_manifest, head_manifest)
        cache_root_dir = build_cache_root(cache_root)
        # Les racines employees, dans la charge : l'organe ecrit la ou il
        # dit qu'il ecrit (#34120).
        result["worktree"] = str(worktree)
        result["cache_root"] = str(cache_root_dir)
        result["pivot_root"] = str(pivot_root())
        for lake in lakes:
            lake_dir = worktree / lake["project-path"]
            if guest_roots:
                # Lac RESIDENT dans l'invite : ni pivot natif, ni jonction
                # de cache -- le cache chaud est celui de l'invite, et
                # l'epinglage est pose sur la forme POSIX de la racine.
                # Les CIBLES sont resolues sur le worktree de la tete,
                # comme dans le chemin natif : c'est la tete qui est
                # attestee.
                targets: list[str] | None = None
                scope = {}
                if modules_mode == MODULES_AUTO:
                    scope = attest_build_targets.resolve_targets(
                        lake_dir,
                        files,
                        lake_prefix=str(lake["project-path"]).replace("\\", "/").rstrip("/") + "/",
                    )
                    if scope.get("ok"):
                        targets = list(scope.get("targets") or [])
                    else:
                        targets = None
                        scope = {"ok": False, "reason": scope.get("reason", "")}
                guest_build = build_guest_lake(
                    lake,
                    guest_roots[lake["lake"]],
                    head,
                    lake_timeout(lake, timeout),
                    jobs=jobs,
                    budget=budget,
                    targets=targets,
                    backend=backend,
                )
                guest_build["scope"] = scope
                builds.append(guest_build)
                continue
            if not _declared_packages(lake_dir):
                direct = build_lake(
                    lake,
                    worktree,
                    Path(),
                    lake_timeout(lake, timeout),
                    jobs=jobs,
                    budget=budget,
                    targets=None,
                    backend=backend,
                    project_cache_dir=build_cache_dir(
                        cache_root_dir, pr, lake["lake"]
                    ),
                )
                direct["cache"] = "not-needed"
                direct["junction"] = False
                direct["scope"] = {
                    "ok": True,
                    "reason": "aucun paquet : construction directe du lac",
                }
                builds.append(direct)
                continue
            pivot = resolve_cache_pivot(lake_dir, candidates)
            if not pivot.get("ok"):
                entry = {
                    "lake": lake["lake"],
                    "ok": False,
                    "reason": pivot.get("reason", ""),
                    "errors": [],
                }
                if pivot.get("detail"):
                    entry["detail"] = pivot["detail"]
                if pivot.get("rejects"):
                    entry["rejects"] = pivot["rejects"]
                if pivot.get("reason") in (NO_WARM_CACHE, NO_COMPATIBLE_WARM_CACHE):
                    entry["toolchain"] = pivot.get("toolchain", "")
                    entry["prewarm"] = prewarm_plan(
                        lake, head=head, timeout=lake_timeout(lake, timeout),
                        backend=backend,
                    )
                builds.append(entry)
                continue
            # Les cibles du build (#26699) : les modules touches, leurs
            # jumeaux `_en` et leurs dependants dans le lake. La resolution
            # se fait sur le lake de la TETE (le worktree), pas sur celui du
            # clone : c'est la tete qui est attestee.
            targets: list[str] | None = None
            scope = {}
            if modules_mode == MODULES_AUTO:
                scope = attest_build_targets.resolve_targets(
                    lake_dir,
                    files,
                    lake_prefix=str(lake["project-path"]).replace("\\", "/").rstrip("/") + "/",
                )
                if scope.get("ok"):
                    targets = list(scope.get("targets") or [])
                else:
                    # Repli explicite : le lac entier. La raison est rendue
                    # dans le verdict -- jamais un build restreint en silence.
                    targets = None
                    scope = {"ok": False, "reason": scope.get("reason", "")}
            builds.append(
                build_lake(
                    lake,
                    worktree,
                    Path(pivot["pivot"]),
                    lake_timeout(lake, timeout),
                    jobs=jobs,
                    budget=budget,
                    targets=targets,
                    backend=backend,
                    project_cache_dir=build_cache_dir(
                        cache_root_dir, pr, lake["lake"]
                    ),
                )
            )
            builds[-1]["scope"] = scope
        result["builds"] = builds
        # Les erreurs nommees de tous les builds : le diagnostic du build
        # qui a echoue, hors de la queue de 4000 caracteres.
        result["errors"] = [e for b in builds for e in (b.get("errors") or [])]
        failed = [b for b in builds if not b.get("ok")]
        # #27516 volet 3 : un timeout pur (tue au minuteur, sans violation du
        # budget de concurrence ni erreur de compilation) n'est PAS un echec
        # de build : la CI compile le meme lac en vert (cache chaud). Il ne
        # refuse pas la PR ; il est atteste comme deferral CI. Seuls les
        # echecs qui ne sont PAS des timeouts purs bloquent le merge.
        pure_timeouts = [b for b in failed if is_pure_timeout(b)]
        blocking = [b for b in failed if not is_pure_timeout(b)]
        if blocking:
            result["ok"] = False
            failed = blocking
            sans_cache = [
                b for b in failed
                if b.get("reason") in (
                    NO_WARM_CACHE, NO_COMPATIBLE_WARM_CACHE, LAKE_NOT_IN_CLONE
                )
            ]
            if sans_cache:
                # Aucun cache chaud applicable : absence ou graphe incompatible.
                # L'organe ne conclut pas, il nomme la commande de prechauffage
                # (#26630).
                result["reason"] = "cache chaud utilisable indisponible : {}".format(
                    ", ".join(
                        "{} ({}){}".format(
                            b.get("lake"),
                            b.get("toolchain") or "?",
                            ": {}".format(b["detail"]) if b.get("detail") else "",
                        )
                        for b in sans_cache
                    )
                )
                result["prewarm"] = [b["prewarm"] for b in sans_cache if b.get("prewarm")]
                return result
            violations = [
                "{} : {}".format(b.get("lake"), b.get("budget_violation"))
                for b in failed
                if b.get("budget_violation")
            ]
            if violations:
                # La cause est un depassement de concurrence, pas un
                # depassement de temps : le nommer evite qu'un diagnostic
                # conclue « lent » (#26480).
                result["reason"] = "violation du budget de concurrence : {}".format(
                    " ; ".join(violations)
                )
            else:
                # La raison nomme la PREMIERE erreur : « le build a echoue »
                # sans elle ne dit pas quoi corriger.
                first = (result["errors"] or [{}])[0].get("text", "")
                result["reason"] = "build en echec : {}{}".format(
                    ", ".join(str(b.get("lake")) for b in failed),
                    " -- {}".format(first[:160]) if first else "",
                )
            return result
        jobs = 0
        for build in builds:
            try:
                jobs += int(build.get("jobs") or 0)
            except (TypeError, ValueError):
                pass
        # Aucun echec bloquant : attestation. Les timeouts purs (le cas
        # knot_lean, #27516) y sont marques `timeout: defer` -- l'attestation
        # est honnete (build local non acheve) mais ne bloque pas la PR : la
        # garde merge_ready la lit par la tete, comme toute attestation.
        body = attestation.render_attestation(
            sha=head,
            lakes=[lake["lake"] for lake in lakes],
            jobs=jobs or None,
            pr=pr,
            duration_s=time.time() - started,
            extra=_attestation_extra(builds, modules_mode, pure_timeouts),
            timeout=bool(pure_timeouts),
        )
        comment_id = post_attestation(repo, pr, body)
        result["ok"] = True
        result["posted"] = True
        result["comment_id"] = comment_id
        result["jobs"] = jobs
    finally:
        if created:
            # Nettoyage : jonction(s) deja retirees par build_lake ; `.lake`
            # puis worktree, dans cet ordre.
            shutil.rmtree(worktree / ".lake", ignore_errors=True)
            for lake in lakes:
                lake_dir = worktree / lake["project-path"]
                if lake_dir.is_dir():
                    # La jonction `.lake/packages` est retiree ICI aussi :
                    # un `shutil.rmtree` sur un repertoire qui contient une
                    # jonction peut detruire la CIBLE (le cache Mathlib
                    # partage). Le retrait se fait par `rmdir`, qui ne
                    # touche que le lien.
                    packages = lake_dir / ".lake" / "packages"
                    if _is_junction(packages):
                        try:
                            _remove_junction(packages)
                        except OrganError:
                            pass
                    shutil.rmtree(lake_dir / ".lake", ignore_errors=True)
            try:
                cleanup_worktree(worktree)
            except OrganError as exc:
                result["cleanup_error"] = str(exc)
    result["duration_s"] = round(time.time() - started, 2)
    return result


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("pr", type=int, help="numero de la PR")
    ap.add_argument("--repo", default=DEFAULT_REPO)
    ap.add_argument(
        "--timeout",
        type=float,
        default=None,
        help=(
            "timeout du lake build, en secondes (defaut : {} ; conway : {}) "
            "-- une valeur explicite prime sur le budget propre du lake".format(
                int(DEFAULT_LAKE_TIMEOUT),
                int(LAKE_TIMEOUTS.get("conway", DEFAULT_LAKE_TIMEOUT)),
            )
        ),
    )
    ap.add_argument("--dry-run", action="store_true", help="ne construit rien")
    ap.add_argument(
        "--jobs",
        type=int,
        default=DEFAULT_BUILD_JOBS,
        help="parallélisme accordé à lake build (compilations concurrentes)",
    )
    ap.add_argument(
        "--budget",
        type=int,
        default=DEFAULT_BUILD_BUDGET,
        help="places réservées dans le cap machine-wide (jobs + scheduler lake)",
    )
    ap.add_argument("--json", action="store_true", help="sortie JSON")
    ap.add_argument(
        "--modules",
        choices=[MODULES_AUTO, MODULES_ALL],
        default=MODULES_AUTO,
        help=(
            "portee du build : `auto` construit les modules touches, leurs "
            "jumeaux `_en` et leurs dependants dans le lac ; `all` construit "
            "le lac entier"
        ),
    )
    ap.add_argument(
        "--backend",
        choices=list(BACKENDS),
        default="native",
        help=(
            "backend d'execution confine du build : `native` (defaut, "
            "inchange) ou `wsl` (build dans la VM Linux -- remede mesure "
            "contre la longueur du chemin d'ecriture Windows, cf. #32283)"
        ),
    )
    ap.add_argument(
        "--cache-root",
        default=None,
        help=(
            "repertoire du cache de build du projet (defaut : sous le "
            "scratch du clone principal, `<clone>/.tmp/cache`). Le cache est "
            "conserve entre deux essais."
        ),
    )
    ap.add_argument(
        "--pivots-root",
        default=None,
        help=(
            "racine des pivots prechauffes (defaut : sous le scratch du "
            "clone principal, `<clone>/.tmp/pivots`, surchargeable aussi "
            "par {}). Une racine COURTE est le recours "
            "au plafond d'ecriture de `lean.exe` ({} caracteres mesures) : "
            "`lean.exe` n'est pas `longPathAware`. La courture doit etre "
            "**physique** : un lecteur de substitution est resolu par Lean "
            "avant l'ecriture de l'artefact.".format(
                PIVOT_ROOT_ENV, LEAN_WRITE_MAX_PATH
            )
        ),
    )
    ap.add_argument(
        "--guest-root",
        default=None,
        help=(
            "racine du lac RESIDENTE dans l'invite (forme POSIX, "
            "/home/<user>/<dir>). Le build s'y fait, avec un chemin "
            "d'ecriture sous le plafond mesure ({} caracteres) ; la cle "
            "d'epinglage est cette forme POSIX, donc ni `--repin` ni purge, "
            "et les pivots natifs restent intouches. Impose `--backend "
            "wsl`.".format(LEAN_WRITE_MAX_PATH)
        ),
    )
    ap.add_argument(
        "--guest-base",
        default=None,
        help=(
            "base POSIX des lacs residents dans l'invite : la racine de "
            "chaque lac vaut <base>/<project-path>. Exclusif de "
            "`--guest-root` ; impose `--backend wsl`. Les sondes et mesures "
            "sont rendues pour chaque lac."
        ),
    )
    ap.add_argument(
        "--measure-paths",
        action="store_true",
        help=(
            "mesure la profondeur des chemins du cache chaud sous la racine "
            "des pivots et predit le chemin d'artefact le plus long que Lean "
            "devra ecrire (plafond mesure : {} caracteres)".format(
                LEAN_WRITE_MAX_PATH
            )
        ),
    )
    args = ap.parse_args(argv)

    if args.pivots_root:
        # La surcharge passe par la variable d'environnement : c'est elle
        # que `pivot_root()` lit (et elle reste lisible par un tiers).
        os.environ[PIVOT_ROOT_ENV] = str(Path(args.pivots_root).expanduser())

    try:
        result = attest(
            args.pr,
            args.repo,
            args.timeout,
            args.dry_run,
            jobs=args.jobs,
            budget=args.budget,
            modules_mode=args.modules,
            cache_root=Path(args.cache_root) if args.cache_root else None,
            backend=args.backend,
            guest_root=args.guest_root,
            guest_base=args.guest_base,
        )
    except OrganError as exc:
        payload = {"pr": args.pr, "ok": False, "posted": False, "reason": str(exc)}
        if args.measure_paths and not args.guest_base:
            payload["pivot_depth"] = measure_pivot_depth()
            payload["artifact_depth"] = measure_artifact_depth()
        if args.json:
            json.dump(payload, sys.stdout, ensure_ascii=False)
            sys.stdout.write("\n")
        else:
            print("[ATTEST] refus : {}".format(exc))
        return 2
    if args.measure_paths and args.guest_base:
        # Une ligne PAR LAC : les pivots natifs ne servent pas dans ce
        # mode, la grandeur utile est le chemin d'ecriture que chaque
        # racine invite porte dans l'invite.
        mesures = guest.guest_measurements(result)
        result["guest_measure_paths"] = mesures
        for mesure in mesures:
            sys.stderr.write(guest.render_guest_measure(mesure) + "\n")
    elif args.measure_paths:
        depth = measure_pivot_depth()
        result["pivot_depth"] = depth
        artifacts = measure_artifact_depth()
        result["artifact_depth"] = artifacts
        if artifacts.get("longest", 0) > LEAN_WRITE_MAX_PATH:
            sys.stderr.write(
                "[ATTEST] ATTENTION : artefact le plus long = {} caracteres "
                "(> {}). `lean.exe` echoue en `failed to write` au-dela de "
                "{} : relancer sur une racine courte (--pivots-root), "
                "il manque {} caracteres.\n  {}\n".format(
                    artifacts.get("longest"),
                    LEAN_WRITE_MAX_PATH,
                    LEAN_WRITE_MAX_PATH,
                    -artifacts.get("headroom", 0),
                    artifacts.get("path", ""),
                )
            )
        elif depth.get("longest", 0) > WINDOWS_MAX_PATH:
            sys.stderr.write(
                "[ATTEST] ATTENTION : chemin le plus long du cache chaud = "
                "{} caracteres (> {}). `lean.exe` n'est pas `longPathAware` : "
                "relancer sur une racine courte (--pivots-root).\n".format(
                    depth.get("longest"), WINDOWS_MAX_PATH
                )
            )
    if args.json:
        json.dump(result, sys.stdout, ensure_ascii=False, indent=1)
        sys.stdout.write("\n")
    else:
        if result.get("dry_run"):
            print(
                "[ATTEST] #{} dry-run (rien n'a ete construit) : {}".format(
                    result["pr"], result.get("reason", "verdict non rendu")
                )
            )
        elif result.get("posted"):
            print(
                "[ATTEST] #{} atteste (tete {}) -- lakes {} -- jobs {}".format(
                    result["pr"],
                    result["head"][:12],
                    ", ".join(result.get("lakes") or []),
                    result.get("jobs"),
                )
            )
        else:
            print(
                "[ATTEST] #{} non atteste : {}".format(
                    result["pr"], result.get("reason", "raison inconnue")
                )
            )
        # Le DIAGNOSTIC par build : un refus d'admission doit nommer sa
        # cause (backend epingle non conforme, cache non purge), pas
        # seulement « build en echec » (#32283, dispatch du 15/12).
        for build in result.get("builds") or []:
            if build.get("ok"):
                continue
            print(
                "[ATTEST] build {} : status={} exit={} — {}".format(
                    build.get("lake", "?"),
                    build.get("status", "?"),
                    build.get("exit_code", "?"),
                    build.get("reason") or "raison inconnue",
                )
            )
            detail = build.get("backend_detail") or ""
            if detail and detail != build.get("reason"):
                print("  backend : {}".format(detail))
        # La commande de prechauffage est PARTIE du verdict : un motif
        # « pas de cache chaud » sans la commande qui le remedie laisse
        # l'interlocuteur sans geste (#26630).
        for plan in result.get("prewarm") or []:
            print("[ATTEST] prechauffage : {}".format(plan.get("note", "")))
            for cle in ("worktree", "cache_get", "build"):
                argv = plan.get(cle) or []
                if argv:
                    print("  {} : {}".format(cle, " ".join(str(a) for a in argv)))
    return 0 if result.get("ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
