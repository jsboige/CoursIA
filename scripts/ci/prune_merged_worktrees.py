#!/usr/bin/env python3
r"""prune_merged_worktrees.py -- retire les worktrees de PRs mergées/fermées (#14195, dette #8924).

## Why this exists

`po-2026:Maintenance` mesure le 2026-09-02T01:20Z : **265 worktrees recréés en 36 h**
(178 CoursIA + 87 CoursIA-2, contre ~0 le 31/08). Cause première nommée par
l'auteur de la mesure : **chaque review de PR notebook / build Lean crée un
worktree ; rien ne les retire quand la PR est mergée.**

#8924 avait écrit le mécanisme (CLOSED le 2026-08-05 après un nettoyage
manuel, 131 worktrees retirés). Le nettoyage était bon ; l'organe n'a jamais
été construit. La classe est revenue, à quatre fois l'échelle, vingt-huit
jours plus tard. C'est le motif « une règle non appliquée demande un organe,
pas plus de vigilance ».

Ce script est cet organe.

## What it does

  $ python scripts/ci/prune_merged_worktrees.py
  # dry-run (default) : affiche les retraits prévus + les refus motivés
  WOULD REMOVE  <path>  branch=fix/X  pr=#14427(MERGED)
  REFUSE       <path>  branch=fix/Y  reason=pr_open    pr=#14433
  REFUSE       <path>  branch=fix/Z  reason=unpushed_commits  ahead=2
  REFUSE       <path>  branch=fix/W  reason=untolerated_untracked:1
                                                     ignored=.env
  REFUSE       <path>  branch=fix/V  reason=contains_submodules
  ---
  total=5  removable=1  refused=4

  $ python scripts/ci/prune_merged_worktrees.py --apply
  # applique les retraits ; les refus restent dans le rapport (exit 0,
  # cf #3895 : un refus est une decision de l'outil, pas une panne)

  $ python scripts/ci/prune_merged_worktrees.py --apply --max-removals 20
  # borne la passe a 20 retraits : les verdicts REMOVE au-dela restent en
  # place, signales DEFERRED / max-removals-reached:20 (la campagne de purge
  # devient bornable en CLI -- protocole "lot <= 20", #DISK 28/11)

  $ python scripts/ci/prune_merged_worktrees.py --json
  {"scanned": 4, "removable": 1, "refused": 3, "actions": [...]}

  $ python scripts/ci/prune_merged_worktrees.py --path /c/dev/CoursIA-X
  # ne considere qu'un worktree (test)

  $ python scripts/ci/prune_merged_worktrees.py --warn-threshold 20
  # emet sur stderr une ligne [WARN][prune-task] prete a poster sur le
  # dashboard workspace des que refused > 20 (desactive par defaut)

Critères de retrait (cf issue #14195 acceptance) :

1. **Worktree avec commits non poussés** (avance vs le ref distant homonyme
   `refs/remotes/origin/<branche>`, repli `@{u}` hors `*/main` -- #20009) :
   REFUSE. Exception : si HEAD est un ancêtre de `origin/main`, l'avance est
   un artefact de bookkeeping (branche soeur en `@{u}`, aucun commit propre)
   et le flot normal tranche. Aucune branche n'est mergee alors qu'elle a du
   travail non publie.
2. **Worktree avec une PR OPEN** : REFUSE. Le retrait casserait l'iteration
   en cours.
3. **Worktree avec une PR MERGED ou CLOSED (non-merged)** : REMOVE.
4. **Worktree sans branche (HEAD détaché)** : verdict par contenu. Si
   `git log origin/main --grep "<branch_topic>"` trouve un commit dont le
   sujet correspond (le squash a efface l'ascendance) : REMOVE ; sinon REFUSE.
   Un HEAD détaché **ancêtre de `origin/main`** n'a aucun commit propre,
   donc aucune PR : REFUSE (`reason=detached_on_main`, #17684). Seuls les
   sujets de `origin/main..HEAD` sont lus pour attribuer une PR.
5. **Worktree avec residu untracked non tolere** : REFUSE, cause nommee
   (`reason=untolerated_untracked:<n>`, #14619 point 2). Pouvoir de refus
   git (#14509) : `git worktree remove` sans `--force` refuse TOUT
   non-suivi au moment du retrait. Les artefacts toleres (bg_logs/, logs
   lake, tokens #8924) ne bloquent pas : l'apply les NETTOIE d'abord
   (`clean_tolerated_artifacts`), le remove s'execute ensuite sur un
   worktree que git acceptera. Tout residu hors liste toleree reste
   REFUSE -- c'est le complement fail-closed du couple
   classification/execution. Les fichiers SOURCE untracked non toleres
   et les tracked modifies refusent en amont
   (`reason=uncommitted_source_changes`).
6. **Worktree que git refusera à cause des sous-modules** : REFUSE
   (`reason=contains_submodules`). `git worktree remove` refuse
   structurellement ces worktrees ("working trees containing submodules
   cannot be moved or removed") : le prononcer REFUSE evite un FAILED a
   chaque passe --apply. Deux états comptent, et le second est invisible
   dans `git submodule status` : le sous-module **initialisé** (peuplé, ou
   `git submodule status` le montre sans préfixe '-') et le sous-module
   **enregistré mais désinitialisé** (son gitdir reste dans
   `<gitdir-du-worktree>/modules/` après un `git submodule deinit --all`).
   Mesuré sur #21710 : le second état manquait au prédicat, et 18
   worktrees étaient annoncés REMOVE au dry-run puis refusés à l'apply.
   Les gitignorés **non-cache** (`.env` laissé, ...)
   sont signalés (`ignored=...`) sans bloquer le retrait.
7. **Fenetre « agent vivant » sur content_on_main (#18494)** : le retrait
   par contenu deja integre (`HEAD` ancetre de `origin/main`, predicat 5
   de l'issue #17771) est un critere de CONTENU, pas d'ACTIVITE. Un agent
   vivant en phase de lecture (worktree propre, branche sans commit propre,
   avant sa premiere edition) y est indiscernable d'un worktree abandonne.
   Un marqueur d'activite recent -- mtime de `.lane-owner`, a defaut mtime
   du dossier -- plus jeune que la fenetre (`--activity-window-h`, defaut
   6 h) fait REFUSER le retrait (`reason=recent_activity:<age>h`). Des que
   le marqueur depasse la fenetre, le worktree redevient retirable : le
   refus protege la phase de travail, il ne conserve rien indefiniment.
8. **Contenu deja integre par PATCH-ID (#20067)** : la garde de contenu a
   deux jambes, et elles ne sont pas equivalentes. La jambe **ascendance**
   (predicat 5) exige que `HEAD` soit ancetre de `origin/main` ; la jambe
   **patch-id** (`git cherry origin/main HEAD`) compare les patchs et voit
   le cas que la premiere rate *par construction* : un **squash-merge**
   dont la **branche distante a ete supprimee**. La tete n'est alors
   atteignable depuis aucun ref, donc la resolution de PR rend `None` et
   l'ascendance est fausse -- alors que le contenu, lui, est bien sur
   `main`. Meme fenetre « agent vivant » qu'au point 7, meme forme
   fail-closed : `minus > 0` (il y a un commit a comparer) **et**
   `plus == 0` (aucun patch hors amont -- un seul `+` disqualifie), et une
   lecture git en echec refuse. Le champ `content_on_main_by`
   (`"ancestor"` / `"patch_id"` / `"branch_patch_id"`) porte la jambe dans
   le rapport, pour qu'un squash-merge ne se lise pas comme une ascendance.
   La jambe patch-id ne voit qu'un squash **d'un seul commit** (le
   patch-id se calcule sur le diff d'un commit, reserve Hermes 09/10) ;
   le cas **multi-commit** releve de la jambe elargie
   `content_delivered_by_branch_patch_id`, qui fabrique le commit que le
   squash aurait produit (`git commit-tree HEAD^{tree} -p <merge-base>`)
   et le donne a `git cherry` -- patch-id du patch de branche entiere,
   calcule par la machinerie git, sans scan `git log -p`. Elle n'est
   tentee que quand la jambe per-commit ne tranche pas deja.
9. **Contenu deja preserve par la BRANCHE DISTANTE (#26805)** : le contenu
   n'est pas forcement sur `main` -- il peut etre sur la **branche
   distante**. Une branche entierement poussee, dont le tip distant est
   exactement la tete locale, n'a plus rien a preserver dans le worktree :
   `git worktree remove` ne supprime ni la branche locale ni la branche
   distante. La classe `no_pr_match` confondait ce cas avec une branche
   jamais poussee (la seule copie du travail) et le refusait a perpetuite
   (mesure po-2024 : 33 refus `no_pr_match` sur 92 worktrees).
   Les **cinq conditions** sont exigees toutes les cinq, sinon le refus
   terminal est conserve : (a) la branche existe sur le distant, mesuree
   **en direct** par la voie REST deja utilisee par l'organe (#23330) --
   jamais sur la seule ref de tracking locale, qui peut etre perimee ;
   (b) le tip distant est **egal** a la tete locale (ni en avance, ni en
   retard, ni divergent) ; (c) la ref de tracking locale existe et
   designe la tete locale (temoin d'un fetch effectif) ; (d) le worktree
   est propre (les predicats 2a/2b ont deja rendu REFUSE en amont) ;
   (e) aucune activite dans la fenetre « agent vivant » et le worktree
   n'est pas le courant. Le champ jumeau `content_preserved_by` porte
   `"origin_branch"` : le contenu n'est **pas** sur main dans ce cas, et
   `content_on_main_by` reste donc intact.

Ancre PR : REST `pulls?state=all&head=<owner>:<branche>` (seau `core`), avec
repli `gh pr list --state all --search "head:<branch>"` (GraphQL) pour les
branches de fork -- cf #23636 pour la mesure qui a fait basculer l'ancre
sur le seau `core`. Ancre autoritative, cf matrice a 4 ancres de
`.claude/rules/git-workflow.md` §orphan-branch-scan.
Ni `--is-ancestor` seul ni `commits/<oid>/pulls` ne suffisent : le premier
rate les squash-merges, le second a des faux negatifs mesures. C'est
exactement ce trou que la seconde jambe du point 8 ferme, par le contenu
plutot que par un ref.

## Observabilite des refus (#3895, roo-extensions)

Mesure fondatrice (3 machines, 27/09/2026) : **86-100 % des worktrees vus
sont REFUSE** -- les worktrees de cycle naissent HEAD-detaches ou avec des
modifications non commitees par construction, le predicat « PR MERGED et
arbre propre » est insatisfaisable pour eux (po-2023 a sature ses deux
disques dessus). Les refus sont donc un RAPPORT, pas un echec :

- la sortie porte le decompte par classe de refus (`refusals: ...` en
  texte, `refusal_reasons` en JSON) ;
- quand un marqueur `.lane-owner` vit a la racine du worktree (une
  ligne : le nom de la lane proprietaire, posee par le spawn -- convention
  #3895), les refus sont attribues par lane (`lane=...` en texte,
  `lane_refusals` en JSON) ;
- `--warn-threshold N` emet sur stderr une ligne `[WARN][prune-task]`
  prete pour le dashboard workspace des que `refused > N`. La tache
  planifiee (`install_prune_task.py`, N=20 par defaut) la journalise
  chaque nuit ; le RELAIS dashboard reste aux agents de lane -- une
  tache planifiee n'a pas d'acces MCP (pattern heartbeat_sweep_emit,
  #12588).
- `--progress` emet sur stderr une ligne par worktree, PENDANT la passe
  (#23636) : sur un parc de ~98 worktrees (~15 min mesures), une passe
  silencieuse est indistinguable d'une passe bloquee. OPT-IN, comme
  `--warn-threshold` : le defaut muet est le contrat de #3895.

## Design rules that matter

1. **Dry-run par defaut, --apply explicite.** Jamais de retrait silencieux.
2. **Journal de refus obligatoire.** Un outil de purge qui ne dit pas ce
   qu'il épargne est indiscernable d'un outil qui ne regarde pas.
3. **`--force` reserve aux enregistrements morts, jamais general.** Le
   retrait est `git worktree remove` sans --force ; si git refuse (worktree
   sale), on log la cause et on continue. C'est ce refus qui reste le
   dernier garde-fou quand la classification s'est trompee : le rendre
   inoperant par un --force inconditionnel oterait au dispositif sa seule
   verification externe. Depuis #14619 : avant le retrait, l'apply supprime
   exactement les artefacts untracked toleres (et eux seuls --
   clean_tolerated_artifacts), sinon git refuse sur tout non-suivi et un
   worktree classe REMOVE pour artefacts seulement ne part jamais. Un residu
   hors liste tolerree est classe REFUSE (untolerated_untracked), pas REMOVE,
   et un worktree a sous-modules REFUSE (contains_submodules).
   **Unique exception (#14195)** : un enregistrement dont le CHECKOUT a
   disparu (`dead_registration`, predicat 1bis) est retire avec --force --
   sans lui git refuse un arbre absent ("contains modified or untracked
   files") et l'organe annoncerait un REMOVE qu'il ne peut pas executer. Le
   drapeau est calcule par deux conditions conjonctives (toute modification
   est une suppression ET >= DEAD_TREE_RATIO de l'index a disparu), et
   `test_no_unconditional_force` pinne que le --force reste sous ce test.
4. **Mode `--json` parallele au mode texte.** Mêmes chiffres, même ordre ;
   le recipient downstream (dashboard sweep, DM ai-01) parse le JSON sans
   réinventer le rendu.
5. **Exit code : 0 si la passe s'est deroulee sans erreur (dry-run ou
   apply reussi), 2 si erreur gh/git infra ou echec d'application.** Un
   REFUS n'est plus un echec : a 86-100 % de refus (mesure #3895 sur 3
   machines), le « 1 si refus observe » d'avant rendait la tache planifiee
   rouge (LastResult 0x1) toutes les nuits en reussissant -- un vrai
   echec gh y etait indissociable du bruit. Depuis #3895, `1` n'est
   plus emis (reserve, non contractuel) ; le detail des refus vit dans
   le rapport, pas dans le code de sortie.
6. **Pas d'auto-retry.** Si `gh` echoue (auth, rate-limit, network), exit 2
   sans fallback silencieux.
7. **Worktree courant exclu.** On ne tente jamais `git worktree remove` sur
   le worktree depuis lequel le script est lance -- un retrait du repertoire
   de travail serait fatal.
8. **`--max-removals N` borne une passe `--apply`.** Sans ce drapeau,
   `--apply` retire TOUS les verdicts REMOVE d'un coup ; la borne limite la
   passe a N retraits (les N premiers dans l'ordre du rapport) et laisse les
   autres en place, signales `max-removals-reached:N` (DEFERRED dans le rendu
   texte, `max_removals_deferred` dans le JSON). C'est ce qui rend la campagne
   de purge bornable en CLI (protocole "lot <= 20") sans manipulation interne.
   Defaut None = comportement inchange.

## Run locally

    python scripts/ci/prune_merged_worktrees.py
    python scripts/ci/prune_merged_worktrees.py --apply
    python scripts/ci/prune_merged_worktrees.py --json
    python scripts/ci/prune_merged_worktrees.py --path /c/dev/CoursIA-X

Exit codes:
    0  OK (passe saine, refus compris -- un refus est une decision, pas un echec)
    1  Plus jamais emis (avant #3895 : « refus observes » ; rendait la tache
       planifiee rouge chaque nuit. Reserve, non contractuel)
    2  Erreur gh/git infra ou echec d'application (auth, rate-limit, etc.)

## Coupling with #14195 et #8924

#8924 est le precedent CLOSED : mecanisme nomme, organe non construit.
#14195 demande cet organe. Ce script ferme la dette.

## Acceptance criteria (depuis #14195)

- [x] `scripts/ci/prune_merged_worktrees.py` livre, dry-run par defaut,
      `--apply` explicite
- [x] Tests d'affaiblissement : commits non pousses refuses, PR open
      refusee, arbre sale edition source refuse, branche squash-mergee
      retiree (controle positif du predicat d'ascendance)
- [x] Journal nomme chaque refus avec sa cause
- [x] Ligne dans `.claude/rules/git-workflow.md` : commande canonique en
      fin de cycle
- [x] Mesure avant/apres sur machine reelle, posee en commentaire issue

## Acceptance criteria (depuis #14509, composes avec #14619 au merge)

- [x] Le predicat de salete rebranche sur la politique git reelle : les
      toleres sont NETTOYES a l'apply puis le remove s'execute sans
      --force (le REMOVE annonce reussit) ; tout residu non tolere ->
      REFUSE `untolerated_untracked:<n>` ; fichier source untracked non
      tolere ou tracked modifie -> REFUSE `uncommitted_source_changes`
- [x] Worktrees a submodules initialises classes REFUSE
      `contains_submodules` (git ne les retirera jamais)
- [x] Gitignores non-cache signales dans la sortie (`ignored=...`) sans
      bloquer le retrait (registre `ignored_extra`, passe porcelain
      `--ignored=matching`)
- [x] Registre `blocking_untracked` (untracked non-ignores NON toleres)
      expose sur chaque verdict pour la decision humaine

## Acceptance criteria (depuis #20067, jambe patch-id du contenu sur main)

- [x] `git cherry` comme second temoin de contenu, fail-closed
      (`minus > 0` **et** `plus == 0`, lecture en echec -> REFUSE)
- [x] Meme fenetre « agent vivant » que le predicat d'ascendance (#18494)
- [x] Jambe exposee dans le rapport (`content_on_main(ancestor|patch_id|branch_patch_id)`)
- [x] Mesure avant cablage sur ferme reelle : 31 refuses de la classe,
      6 franchissables, 25 restes refuses (2026-10-09, po-2025)
"""
from __future__ import annotations

import argparse
import csv
import dataclasses
import errno
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import traceback
import time
from pathlib import Path
from typing import Optional


# Categories d'artefacts (cf commentaire final de #8924). Depuis #14509
# elles ne servent PLUS a tolerer des untracked : `git worktree remove`
# (sans --force) refuse TOUT untracked non-ignore, quelle que soit son
# extension ou son absence d'extension (mesure 2026-09-04 : `bg_logs/`,
# `lake_7012.log.relaunch`, et un `node_modules/` non-ignore declenchent
# tous l'echec git). Ces tokens servent uniquement a NOYER le bruit de
# cache parmi les gitignores recenses (`!!`) : un gitignore qui matche un
# token n'est pas signale en `ignored_extra`.
# Tokens a matcher dans le chemin. Le matching est "contient" apres
# normalisation des separateurs Windows -> /. Cela permet de capturer
# `scripts/results/foo.json` (debut relatif) aussi bien que
# `foo/scripts/results/x.json` (interne). Pour eviter les faux positifs
# sur des fichiers source qui contiennent `scripts/results` dans leur nom
# (improbable mais prudent), chaque token est precede ou suivi d'un /
# virtuel par la logique de matching.
UNTRACKED_ARTIFACT_TOKENS = (
    "slides/images",
    "slides/pptx-reference",
    "scripts/results",
    ".claude/agent-memory",
    "_output.ipynb",
    "node_modules",
    ".cache",
    ".pytest_cache",
    "__pycache__",
    "_measurements",
    ".mypy_cache",
    ".ruff_cache",
    "/dist/",
    "/build/",
    ".eggs",
    ".tox",
    # #14619 : residus BG-prover constates sur les machines (un fichier de
    # log chacun bloquait le retrait de worktrees mergees).
    "bg_logs",
    ".log.relaunch",
    # #3895 : marqueur de propriete pose par le spawn (une ligne : nom de
    # lane). Tolere pour ne pas transformer l'attribution en blocage -- un
    # worktree refuse pour son propre marqueur ne serait jamais retire.
    ".lane-owner",
)

# Extensions/editions source : si du contenu untracked touche un fichier
# de ce type, c'est une edition de source non poussee, REFUSE obligatoire.
SOURCE_EXTENSIONS = (
    ".py", ".ipynb", ".md", ".cs", ".yml", ".yaml", ".json", ".toml",
    ".ini", ".cfg", ".sh", ".ps1", ".bat", ".txt", ".html", ".css", ".js",
    ".ts", ".tsx", ".jsx", ".lean", ".pyi",
)


@dataclasses.dataclass
class WorktreeStatus:
    """Résultat du diagnostic d'un worktree."""

    path: str
    branch: Optional[str]
    is_current: bool
    pr_state: Optional[str]      # "OPEN" / "MERGED" / "CLOSED" / None
    pr_number: Optional[int]
    pr_url: Optional[str]
    ahead_count: int             # commits non poussés
    has_source_dirty: bool       # untracked bloquant OU tracked modifie
    untracked_paths: list        # chemins untracked (info seulement)
    decision: str                # "REMOVE" / "REFUSE" / "SKIP_CURRENT"
    refusal_reason: Optional[str]
    # Champs #14509 (additifs, compat JSON amont) :
    has_submodules: bool = False          # submodule initialise present
    blocking_untracked: list = dataclasses.field(default_factory=list)
    ignored_extra: list = dataclasses.field(default_factory=list)
    # Champ #29365 (additif) : les gitignores NOYES dans le bruit de cache
    # (`node_modules/`, `.cache/`...), que le rapport ne affiche pas. Ils
    # ne bloquent pas la decision, mais une JONCTION parmi eux est SUIVIE
    # par `git worktree remove` et vide sa cible -- il faut donc les
    # conaitre pour detacher le lien avant le retrait.
    ignored_cache: list = dataclasses.field(default_factory=list)
    # Champ #14195 (additif) : checkout disparu, enregistrement orphelin.
    # Porte la decision REMOVE *et* le passage a `--force` a l'apply.
    dead_registration: bool = False
    # Champ #17771 (additif) : REMOVE motive par contenu deja integre a
    # main (tete ancetre de origin/main), sans PR rattachable.
    content_on_main: bool = False
    # Champ #20067 (additif) : *quelle jambe* a etabli `content_on_main`.
    # "ancestor" = le predicat 5 (#17771, ascendance) ; "patch_id" = le
    # predicat 6 (#20067, `git cherry` per-commit) ; "branch_patch_id" =
    # la jambe elargie (squash multi-commit, reserve Hermes 09/10). Trois
    # preuves differentes, et le rapport doit dire laquelle a tire -- un
    # squash-merge n'est pas une ascendance, et confondre les deux rend
    # la classe `no_pr_match` indiscernable d'une garde qui n'aurait rien
    # franchi.
    content_on_main_by: Optional[str] = None
    # Champ #14195 (additif) : seuil d'age applique a la voie opt-in
    # `detached_optin`. Il voyage avec le statut plutot qu'avec un argument
    # d'apply : la relecture de preuve, au moment du retrait, doit utiliser
    # le SEUIL qui a produit la decision.
    detached_min_age_days: float = 3.0
    # Champ #26805 (additif) : *ou* le contenu est preserve quand la
    # preservation ne vient PAS de main mais de la BRANCHE DISTANTE
    # (predicat 7). "origin_branch" = la branche distante porte exactement
    # la tete locale. Champ jumeau de `content_on_main_by`, et non alias :
    # le contenu n'est PAS sur main dans ce cas, et le pretendre serait
    # faux -- un lecteur qui confond les deux lit une branche distante
    # comme une ascendance de main.
    content_preserved_by: Optional[str] = None
    # Champ #3895 (additif) : lane proprietaire lue dans le marqueur
    # `.lane-owner` a la racine du worktree (None si absent). Attribue les
    # refus pour le rapport -- jamais une autorite de decision.
    lane_owner: Optional[str] = None
    # Champs v1.3 (protocole Maintenance #113, dae338b, arbitrage 19/10) :
    # verrou `git worktree lock`. `locked_reason` = raison brute lue au
    # porcelain (None = pas de verrou, "" = verrou sans raison) ;
    # `lock_class` = "agent" (forme PURE `claude agent agent-<hex> (pid N)`)
    # ou "optout" (raison libre, honoree indefiniment) ou "unclassified"
    # (verrou nu sans raison : REFUSE, F2 de la revue #21503) ; `lock_pid` =
    # pid capture pour un lock d'agent. `dead_lock_unlocked` porte la
    # decision v1.3 : lock d'agent a pid MORT sur un worktree REMOVE-ready --
    # l'apply execute `git worktree unlock` puis `remove` (jamais -f -f).
    locked_reason: Optional[str] = None
    lock_class: Optional[str] = None
    lock_pid: Optional[int] = None
    dead_lock_unlocked: bool = False
    # Champ --max-pr-open-days (additif, #DISK Maintenance 26/11) : worktree a
    # PR OPEN dont l'age (created_at) depasse le seuil -- le retrait est
    # autorise MAIS seulement apres archivage de HEAD (bundle + MANIFEST) dans
    # la quarantaine. `pr_open_archived` porte la decision, `pr_open_age_days`
    # l'age mesure pour le rapport. Sans le seuil (flag non passe), le
    # predicat 3 reste REFUSE comme avant : comportement par defaut inchange.
    pr_open_archived: bool = False
    pr_open_age_days: Optional[int] = None

    def to_dict(self) -> dict:
        return dataclasses.asdict(self)


def run_git(cwd: str, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    """Lance une commande git avec capture stricte. cwd doit être un worktree."""
    return subprocess.run(
        ["git", "-C", cwd, *args],
        capture_output=True,
        text=True,
        check=check,
        encoding="utf-8",
        errors="replace",
    )


def _ancestor_repo_root(start: Path) -> str | None:
    """Plus proche ancetre de `start` qui ressemble a un depot git.

    Rend None si aucun ancetre ne porte `.gitmodules` ni `.git/` (le
    repertoire est hors de tout depot). Pur filesystem : aucun appel git,
    donc utilisable sans cout dans les resolutions chaudes.
    """
    p = start.resolve()
    while p != p.parent:
        if (p / ".gitmodules").is_file() or (p / ".git").exists():
            return str(p)
        p = p.parent
    return None


# Cible explicite posee par main() depuis --path (Maintenance#64, contrat
# #18219 : le cwd de l'ANALYSE redirige le scan). None = pas de cible.
_SCAN_ROOT_OVERRIDE: str | None = None


def current_repo_root() -> str:
    """Racine du repo VISE PAR LE SCAN, en trois priorites (Maintenance#64).

    1. `--path` : la cible explicite de l'analyse, posee par main(). C'est
       le contrat documente de --path depuis #18219 (« le cwd de l'analyse
       redirige le scan ») -- contrat que la resolution par `__file__` seule
       ne tenait pas : un wrapper multi-fermes invoquant une seule copie du
       script scannait N fois sa ferme d'origine.
    2. le repo contenant le cwd du processus, s'il existe (invocation
       `cd <ferme> ; python <script>`, l'autre style du wrapper fleet).
       Non memoise : depend du cwd courant.
    3. le repo hebergeant ce script (tache planifiee #14473 : cwd System32
       hors de tout repo ; #17904). Cache au premier appel.

    L'ordre restaure la visée multi-fermes (priorites 1-2) SANS regresser
    la robustesse schtasks (priorite 3) : un cwd hors repo tombe toujours
    sur le repo du script.
    """
    if _SCAN_ROOT_OVERRIDE is not None:
        return _SCAN_ROOT_OVERRIDE
    cwd_root = _ancestor_repo_root(Path.cwd())
    if cwd_root is not None:
        return cwd_root
    cache_attr = "_coursia_root_cache"
    cached = getattr(current_repo_root, cache_attr, None)
    if cached is not None:
        return cached
    script_root = _ancestor_repo_root(Path(__file__).resolve().parent)
    root = script_root if script_root is not None else os.getcwd()
    setattr(current_repo_root, cache_attr, root)
    return root


def _repo_root_for_worktree(wt_path: str) -> str:
    """Racine du repo hebergeant le worktree `wt_path`.

    `git worktree remove <wt_path>` opere sur le repo qui contient ce
    worktree -- pas forcement le repo de ce script. Avant ce helper,
    `apply_removal` passait `current_repo_root()` systematiquement, ce
    qui marchait pour les worktrees du repo CoursIA (relatifs, sous
    `..`) mais cassait les tests hermetiques qui creent un repo
    ephemere dans `/tmp/pytest-...` et y ajoutent un worktree : `git
    -C <CoursIA-root> worktree remove /tmp/.../wt-feature` repond
    `is not a working tree` parce que ce chemin n'est pas un worktree
    du repo CoursIA.

    Resolution : `git rev-parse --path-format=absolute --git-common-dir`
    sur `wt_path` rend le common-dir (le `.git` du depot HOTE, pas du
    worktree). Son parent est la racine du depot hebergeur -- invariant
    qu'aucune marche d'ancetre sur `.git` ne peut garantir (un worktree
    lie porte lui-meme un fichier `.git`/gitdir-pointeur, premier match
    dans la marche, et le helper rendait alors le worktree lui-meme :
    `git -C <wt> worktree remove <wt>` -> Permission denied sur Windows
    parce que git tente de supprimer le cwd de la sous-commande).

    Repli : si la commande echoue ou si `wt_path` n'est pas un worktree,
    `current_repo_root()`. Pour les chemins relatifs (cas System32 du
    cron #14473 ou chemin nu passe par l'appelant), le worktree est
    forcement sous le repo hebergeur -- `current_repo_root()` suffit.
    """
    p = Path(wt_path)
    if not p.is_absolute():
        return current_repo_root()
    p = p.resolve()
    # Interroger git sur le worktree : --git-common-dir remonte au
    # `.git` du depot HOTE, distinct du `.git` du worktree (pointeur).
    proc = run_git(str(p), "rev-parse", "--path-format=absolute",
                   "--git-common-dir", check=False)
    if proc.returncode == 0:
        common = Path(proc.stdout.strip())
        if common.is_absolute():
            return str(common.parent)
    return current_repo_root()


GH_TIMEOUT_SECONDS = 30


def run_gh(*args: str, check: bool = True) -> subprocess.CompletedProcess:
    """Lance une commande gh avec capture stricte. cwd = CWD courant.

    #21753 : borne a GH_TIMEOUT_SECONDS. Un gh muet (quota epuise au point
    de ne plus repondre, reseau mort, binaires bloques) devenait une passe
    interminable et silencieuse -- mesure 21/10 : `--apply` pendu ~2 h, 0
    octet de sortie. Un timeout devient un echec DETECTE (rc=124, stderr
    explicite), jamais une attente infinie : l'appelant tranche.
    """
    try:
        return subprocess.run(
            ["gh", *args],
            capture_output=True,
            text=True,
            check=check,
            encoding="utf-8",
            errors="replace",
            timeout=GH_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired:
        # CompletedProcess manuel : on ne veut PAS lever (check n'a plus de
        # sens sur un timeout), on veut un echec nomme que les appelants
        # check=False traduisent deja en degradation / RuntimeError.
        return subprocess.CompletedProcess(
            args=list(args),
            returncode=124,
            stdout="",
            stderr=(
                f"gh timeout after {GH_TIMEOUT_SECONDS}s: gh "
                + " ".join(str(a) for a in args)
            ),
        )


def probe_gh_availability() -> Optional[str]:
    """Sonde d'identite gh locale (#21753). Rend None si gh est pret.

    `gh auth token` est purement local (lecture de hosts.yml) : pas de
    reseau, pas de quota, ~50 ms. Rend une RAISON lisible sinon. Le stdout
    de la sonde est un JETON : il est jete sans jamais etre affiche ni
    logge -- le detail ne vient que du stderr (derniere ligne, 120 chars).
    """
    try:
        proc = subprocess.run(
            ["gh", "auth", "token"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=GH_TIMEOUT_SECONDS,
        )
    except FileNotFoundError:
        return "gh introuvable sur ce siege"
    except subprocess.TimeoutExpired:
        return f"gh auth token muet apres {GH_TIMEOUT_SECONDS}s"
    except OSError as e:
        return f"gh auth token injoignable ({e.__class__.__name__})"
    if proc.returncode != 0:
        stderr_lines = (proc.stderr or "").strip().splitlines()
        detail = (
            stderr_lines[-1][:120] if stderr_lines
            else f"rc={proc.returncode}"
        )
        return f"gh auth token rc={proc.returncode} ({detail})"
    if not (proc.stdout or "").strip():
        return "gh auth token vide (aucun jeton actif)"
    return None


def is_untracked_artifact(path: str) -> bool:
    """True si le chemin untracke correspond a un artefact tolere."""
    p = path.replace("\\", "/")
    # Encadre le chemin de / virtuels pour matcher correctement les tokens
    # qui peuvent apparaitre en debut (relatif) ou en milieu (interne).
    wrapped = f"/{p}"
    for token in UNTRACKED_ARTIFACT_TOKENS:
        if token in wrapped:
            return True
    return False


def parse_porcelain(stdout: str) -> dict:
    """Parse `git status --porcelain --ignored=matching` (#14509).

    Separe les untracked (`??`), les gitignores (`!!`) et les tracks
    modifies (tout autre XY non vide). TOUT untracked non-ignore est
    bloquant : `git worktree remove` (sans --force) refuse n'importe quel
    untracked non-ignore, quelle que soit son extension -- la politique
    git ignore nos categories d'artefact (mesure 2026-09-04 : `bg_logs/`,
    `lake_7012.log.relaunch`, et meme un `node_modules/` non-ignore
    declenchent l'echec chez git alors que l'ancien predicat decidait
    REMOVE). Les artefacts allowlistes (UNTRACKED_ARTIFACT_TOKENS) ne
    survivent donc QUE sous leur forme gitignoree (ils sortent en `!!`,
    jamais bloquants). Les gitignores qui matchent un token d'artefact de
    cache (node_modules, .cache, ...) sont NOYES dans le bruit de cache et
    non signales -- ils sont malgre tout collectes dans `ignored_cache` ;
    les autres (`.env` laisse, outputs de build) sont
    exposes en `ignored_extra` pour que la decision de retrait soit prise
    en les voyant.

    PREMISSE CORRECTEE (#29365) : un gitignore n'empeche PAS git de
    retirer un worktree -- son arbre y est « propre », la sortie de git est
    vide. Vrai pour le REFUS de git, faux pour sa SUPPRESSION : le
    retrait efface le repertoire RECURSIVEMENT, et un LIEN (jonction NTFS)
    parmi les ignores est SUIVI -- sa CIBLE est alors videe, en silence
    (mesure : rc 0, stderr vide, cible a 0 entree apres le retrait). Un
    gitignore n'est donc plus « l'information seule » : un lien ignore
    doit etre DETACHE avant `apply_removal` (`unlink_ignored_links`).
    """
    untracked: list[str] = []
    blocking: list[str] = []
    ignored_extra: list[str] = []
    ignored_cache: list[str] = []
    tracked_modified: list[str] = []
    tracked_deleted: list[str] = []
    for line in stdout.splitlines():
        # Format porcelain : XY path (XY = 2 chars index/worktree)
        if len(line) < 4:
            continue
        xy = line[:2]
        path = line[3:].strip()
        # Renames : "R  old -> new" -> on prend la cible
        if " -> " in path:
            path = path.split(" -> ", 1)[1]
        if "??" in xy:
            # Tout untracked non-ignore bloque git worktree remove.
            untracked.append(path)
            blocking.append(path)
        elif "!!" in xy:
            # Gitignore : jamais bloquant pour la DECISION ; signale
            # seulement si non-artefact de cache connu. Les artefacts de
            # cache sont malgre tout collectes : une JONCTION parmi eux
            # est SUIVIE par `git worktree remove` et vide sa cible
            # (#29365) -- ils ne peuvent pas rester invisibles.
            if not is_untracked_artifact(path):
                ignored_extra.append(path)
            else:
                ignored_cache.append(path)
        elif any(c != " " for c in xy):
            # Modification tracked non commitee = source sale
            tracked_modified.append(path)
            # Suppression cote arbre de travail (colonne worktree = 'D').
            # Comptee a part : un arbre ENTIEREMENT supprime n'est pas du
            # travail en cours, c'est un checkout disparu (cf #14195,
            # predicat `dead_registration`).
            if len(xy) > 1 and xy[1] == "D":
                tracked_deleted.append(path)
    return {
        "untracked": untracked,
        "blocking_untracked": blocking,
        "ignored_extra": ignored_extra,
        "ignored_cache": ignored_cache,
        "tracked_modified": tracked_modified,
        "tracked_deleted": tracked_deleted,
    }


def worktree_has_initialized_submodules(wt_path: str) -> bool:
    """True si le worktree contient un submodule initialise (#14509).

    Detecte via `git submodule status` : une entree non vide qui ne commence
    pas par '-' denote un submodule dont le .git embarque existe (initialise,
    eventuellement a un sha different de l'index, marque '+').

    Predicat INCOMPLET pour la question "git retirera-t-il ce worktree ?" :
    un sous-module peut etre ENREGISTRE dans le worktree tout en etant
    affiche '-' par `git submodule status` (voir
    `worktree_has_registered_submodules`). L'union des deux etats est
    `worktree_blocks_removal_for_submodules`.
    """
    proc = run_git(wt_path, "submodule", "status", check=False)
    if proc.returncode != 0:
        # Worktree illisible : pas de preuve de submodule initialise, on
        # ne REFUSE pas sur un etat qu'on ne peut pas lire ; le pire cas
        # est un FAILED git, etat d'avant-fix non regresse.
        return False
    return has_initialized_submodule(proc.stdout)


def worktree_has_registered_submodules(wt_path: str) -> bool:
    """True si des sous-modules sont ENREGISTRES dans ce worktree (#21710).

    `git worktree remove` refuse un worktree des que son repertoire admin
    porte un `modules/` : le gitdir du sous-module enregistre dans CE
    worktree. L'etat PERSISTE apres un `git submodule deinit --all` -- le
    deinit vide la copie de travail et desenregistre le sous-module, mais
    laisse le gitdir enregistre -- et il ne se voit PAS dans
    `git submodule status`, qui signale alors le sous-module par une ligne
    prefixee par '-' ("non initialise").

    C'est l'etat que le seul predicat `git submodule status` manquait, et
    l'origine mesuree de la divergence dry-run/apply de #21710 : 18
    worktrees annonces REMOVE au dry-run, refuses a l'apply par
    "fatal: working trees containing submodules cannot be moved or removed".

    Protocole de mesure (git 2.50.1, etats controles sur un depot jetable,
    sous-module local ; chaque etat = un worktree distinct) :

    | etat du worktree                            | `git worktree remove` |
    |---------------------------------------------|-----------------------|
    | `modules/` absent (jamais initialise)       | accepte               |
    | `modules/` present                          | refuse                |
    | apres `deinit --all` (`status` = '-')        | refuse                |
    | apres `git rm --cached <gitlink>`            | refuse                |
    | apres deplacement de `modules/`              | accepte               |

    Le discriminant est le repertoire `modules/` du worktree -- ni l'index
    (le gitlink retire ne change rien) ni le statut affiche.
    """
    proc = run_git(wt_path, "rev-parse", "--absolute-git-dir", check=False)
    if proc.returncode != 0:
        # Worktree illisible : pas de preuve, on ne REFUSE pas sur un etat
        # qu'on ne peut pas lire.
        return False
    git_dir = proc.stdout.strip()
    if not git_dir:
        return False
    return (Path(git_dir) / "modules").is_dir()


def worktree_blocks_removal_for_submodules(wt_path: str) -> bool:
    """True si `git worktree remove` REFUSERA ce worktree (sous-modules).

    Union des deux etats que git refuse, que `git submodule status` ne
    confond pas :

    - sous-module initialise (popule) : `git submodule status` le montre
      sans prefixe '-' ;
    - sous-module ENREGISTRE mais deinitialise : `git submodule status` le
      montre avec un prefixe '-', mais le gitdir reste enregistre dans le
      repertoire admin du worktree -- et git refuse quand meme le retrait.

    Le predicat doit couvrir les DEUX : annoncer REMOVE ce que git refuse
    produit un FAILED a chaque passe --apply et un rapport qui ment sur ce
    qui a quitte le disque (#14619 point 4, #21710).
    """
    return (worktree_has_initialized_submodules(wt_path)
            or worktree_has_registered_submodules(wt_path))


# ----------------------------------------------------------------------------
# Decontamination par quarantaine (#21743)
# ----------------------------------------------------------------------------
# `git worktree remove` refuse structurellement un worktree dont le gitdir
# porte `modules/` (le gitdir du sous-module enregistre DANS ce worktree).
# La voie simple -- `git worktree remove --force` -- est interdite par
# #14619 point 4 : le gitdir d'un sous-module de worktree lie n'a pas
# `objects/info/alternates`, donc supprimer l'admin dir detruit des objets
# git uniques.
#
# La voie decontamination : DEPLACER `<gitdir-du-worktree>/modules/` vers un
# repertoire de quarantaine (deplacement, pas suppression). Le garde de git
# est leve, et les objets sont preserves a l'emplacement de quarantaine.
#
# Quatre conditions (issues #21743) :
#   1. PREUVE de preservation : apres le deplacement, les objets du
#      sous-module sont encore lisibles. La mesure de depart est « pas
#      d'objects/info/alternates » : la quarantaine est VERIFIEE, pas
#      supposee suffisante.
#   2. PERIMETRE : uniquement sur un worktree classe REMOVE (PR MERGED ou
#      CLOSED), jamais sur un worktree vivant.
#   3. EMPLACEMENT : hors du depot et hors du worktree retire.
#   4. OPT-IN : un drapeau dedie -- jamais un effet de bord du `--apply`.

#: Marqueur ecrit dans la racine de quarantaine : une purge refuse une
#: racine qui ne le porte pas (une racine pas a nous n'est pas a purger).
#: Il est aussi la SEULE preuve de propriete d'une racine d'archives de HEAD
#: (`quarantine_root_ownership_refusal`).
QUARANTINE_MARKER = ".prune-quarantine"

#: Contenu du marqueur pose par la voie archives de HEAD.
QUARANTINE_MARKER_TEXT = "racine de quarantaine du pruneur de worktrees\n"

# Sous-repertoire des archives de HEAD `--max-pr-open-days` (#DISK Maintenance
# 26/11). Il vit DANS la racine de quarantaine mais n'appartient PAS a son
# registre : les entrees de la quarantaine de sous-modules s'achevent par
# `-{wt.name}` et sont purgees par `--purge-quarantine` ; une archive de HEAD
# est la seule copie d'une tete de PR encore OUVERTE, la purge ne la touche
# pas (elle la NOMME dans `preserved`).
PR_OPEN_ARCHIVE_SUBDIR = "pr_open_archive"

# Base d'un bundle d'archive : `git bundle create` SANS plage de revisions
# embarque tout l'historique joignable depuis la ref (mesure sur ce depot :
# 33,16 Gio d'objets au 26/11 -- une archive plus grosse que le worktree
# qu'elle libere). On n'archive donc que ce que `main` ne porte pas deja.
PR_OPEN_ARCHIVE_BASIS = "origin/main"


def default_quarantine_root() -> Path:
    """Racine de quarantaine par defaut : hors du depot, hors du worktree.

    `%LOCALAPPDATA%/CoursIA/prune_quarantine` -- le meme emplacement que le
    journal de `merge_ready` et la tache de purge des worktrees, donc hors
    des arbres de travail (les worktrees vivent dans `D:/`).
    """
    base = os.environ.get("LOCALAPPDATA")
    if base:
        return Path(base) / "CoursIA" / "prune_quarantine"
    return Path.home() / ".local" / "share" / "CoursIA" / "prune_quarantine"


def worktree_gitdir(wt_path: str) -> Optional[Path]:
    """Le gitdir administratif d'un worktree, ou None s'il est illisible."""
    proc = run_git(wt_path, "rev-parse", "--absolute-git-dir", check=False)
    if proc.returncode != 0:
        return None
    out = proc.stdout.strip()
    return Path(out) if out else None


def quarantine_root_refusal(root: Path, repo_root: Optional[str],
                            wt_path: Optional[str] = None) -> Optional[str]:
    """Motif de refus de la racine de quarantaine, ou None si elle convient.

    Fail-closed : une racine qui vit DANS le depot hebergeur ou DANS le
    worktree retire rangerait les modules dans un arbre qu'on supprime --
    la decontamination perdrait les objets qu'elle pretend preserver.
    """
    try:
        resolved = root.resolve()
    except OSError as exc:
        return f"quarantine-root-unreadable:{exc}"
    for label, other in (("repo", repo_root), ("worktree", wt_path)):
        if not other:
            continue
        try:
            other_resolved = Path(other).resolve()
        except OSError:
            continue
        if resolved == other_resolved or other_resolved in resolved.parents:
            return f"quarantine-root-inside-{label}"
    return None


def quarantine_root_ownership_refusal(root: Path) -> Optional[str]:
    """Motif de refus quand la racine n'est PAS une racine de l'organe.

    Le marqueur `.prune-quarantine` est la SEULE preuve de propriete : la
    purge est fail-closed dessus (une racine qui ne le porte pas n'est
    jamais purgee). ADOPTER une racine preexistante -- y ecrire le marqueur
    -- la declarerait purgeable, et une purge ulterieure retirerait alors
    SES enfants, qui ne sont pas les notres.

    Fail-closed : TOUTE racine qui existe SANS marqueur est refusee, quel
    que soit son contenu -- vide, ne portant que le NOM de notre propre
    sous-repertoire d'archives (dossier ou fichier), ou une archive
    anterieure. Un nom d'enfant ne prouve rien. Le controle de chemin
    (`quarantine_root_refusal`) ne voit que l'imbrication ; la propriete,
    c'est ce controle-ci, et il n'a qu'un temoin : le marqueur. Un lien
    symbolique pendant compte pour existant : autre chose que l'organe l'a
    pose.

    Seules deux racines conviennent : une racine ABSENTE, que l'organe cree
    elle-meme marqueur en premier (`claim_quarantine_root`), et une racine
    qui porte deja le marqueur. Le refus est rendu AVANT toute ecriture :
    ni marqueur, ni sous-repertoire, et le contenu existant reste intact.
    Une racine refusee n'a pas de repli : elle se deplace a la main, apres
    inspection.
    """
    try:
        if not os.path.lexists(root):
            return None
        if (root / QUARANTINE_MARKER).exists():
            return None
    except OSError as exc:
        return f"quarantine-root-unreadable:{exc}"
    return f"quarantine-root-not-ours:{root}"


def claim_quarantine_root(root: Path) -> Optional[str]:
    """Rend la racine de quarantaine propre a l'organe, ou un motif de refus.

    None si la racine porte le marqueur (elle l'etait deja) ou si cet appel
    l'a creee ET marquee. `exist_ok=False` : la creation est elle-meme un
    controle -- une racine qui existe deja, nee entre le controle de
    propriete et cet appel, n'a pas ete creee par cet appel et n'est pas
    adoptee ; le refus porte le meme nom que celui du controle.

    Le marqueur se pose AVANT tout contenu. Une racine de l'organe ne doit
    jamais se distinguer d'une racine etrangere par un arret entre deux
    ecritures : la regle de `quarantine_root_ownership_refusal` ferait
    sinon refuser a la passe suivante ce que celle-ci vient de laisser. Si
    la pose echoue, la racine que CET appel vient de creer est retiree :
    `rmdir` ne prend qu'un dossier VIDE, donc rien ne disparait qui ne
    soit ne ici.
    """
    marker = root / QUARANTINE_MARKER
    try:
        if marker.exists():
            return None
        root.mkdir(parents=True, exist_ok=False)
    except FileExistsError:
        # Sous Windows, un ANCETRE qui est un fichier remonte aussi en
        # FileExistsError : le refus de propriete exige la racine elle-meme.
        if os.path.lexists(root):
            return f"quarantine-root-not-ours:{root}"
        return f"archive-dir-failed:{root} : racine non creable"
    except OSError as exc:
        return f"archive-dir-failed:{exc}"
    try:
        marker.write_text(QUARANTINE_MARKER_TEXT, encoding="utf-8")
    except OSError as exc:
        try:
            root.rmdir()
        except OSError:
            pass
        return f"archive-dir-failed:{exc}"
    return None


def _submodule_gitdirs(modules_dir: Path) -> list[Path]:
    """Les gitdirs de sous-modules contenus dans `modules/`.

    La disposition reelle est IMBRIQUEE : un worktree enregistre ses
    sous-modules sous `modules/<chemin-du-sous-module>`, par exemple
    `modules/MyIA.AI.Notebooks/SymbolicAI/SMT/Z3.Linq` (mesure,
    #25838). Un seul niveau de profondeur ne voyait que
    `MyIA.AI.Notebooks`, qui n'est pas un gitdir -- la preuve de
    preservation concluait alors `objects-absent` sur la disposition
    reelle, meme apres un deplacement reussi. On descend donc jusqu'aux
    repertoires qui portent un magasin d'objets (et un `HEAD`).
    """
    if not modules_dir.is_dir():
        return []
    found: list[Path] = []
    stack: list[Path] = [modules_dir]
    while stack:
        current = stack.pop()
        try:
            children = sorted(p for p in current.iterdir() if p.is_dir())
        except OSError:
            continue
        for child in children:
            if child.name == "objects":
                continue
            if (child / "objects").is_dir() and (child / "HEAD").is_file():
                found.append(child)
                # Un gitdir peut en contenir un autre (sous-module
                # imbrique) : on descend aussi, mais jamais dans son
                # magasin d'objets.
                try:
                    stack.extend(
                        p for p in child.iterdir()
                        if p.is_dir() and p.name != "objects"
                    )
                except OSError:
                    pass
                continue
            stack.append(child)
    return sorted(found)


def _gitdir_object_count(gitdir: Path) -> int | None:
    """Nombre d'objets du magasin (`in_pack + loose`), ou `None` si le
    comptage est impossible (pas de `objects/`, alternates, ou
    `count-objects` en erreur).

    Sert au RELEVE AVANT deplacement : le compte apres deplacement ne
    prouve un perte que s'il est compare a un compte d'avant (#28755).
    `None` = « on ne sait pas » : l'appelant garde alors le contrat
    strict (pas de comparaison possible, pas de faux positif de perte).
    """
    if not (gitdir / "objects").is_dir():
        return None
    if (gitdir / "objects" / "info" / "alternates").exists():
        return None
    env = dict(os.environ)
    env["GIT_WORK_TREE"] = str(gitdir)
    proc = subprocess.run(
        ["git", "--git-dir", str(gitdir), "count-objects", "-v"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        env=env,
    )
    if proc.returncode != 0:
        return None
    in_pack = 0
    loose = 0
    for line in proc.stdout.splitlines():
        if line.startswith("in-pack:"):
            in_pack = int(line.split(":", 1)[1].strip() or 0)
        elif line.startswith("count:"):
            loose = int(line.split(":", 1)[1].strip() or 0)
    return in_pack + loose


def _gitdir_is_readable(gitdir: Path, before: int | None = None) -> tuple[bool, str]:
    """Le depot de/gitdir est-il lisible, et porte-t-il des objets ?

    `count-objects -v` ouvre le magasin d'objets : c'est la lecture la plus
    directe de « les objets sont encore lisibles ». Un magasin vide (0
    objet) n'est pas une preservation : la deplacement aurait vide la
    copie, c'est exactement ce qu'on cherche a empecher.

    `before` est le nombre d'objets releve AVANT le deplacement (par
    `quarantine_worktree_modules`). AVEC `before`, le test n'est plus
    « le magasin est-il vide » -- qui refute aussi un magasin deja vide
    AVANT le deplacement, d'ou la recopie de ~2 Gio a chaque passe
    (#28755) -- mais « le deplacement a-t-il RETRECI le magasin » :
      - `avant == apres == 0` : le magasin etait deja vide, rien n'est
        perdu ; on accepte, nomme `already-empty-before-move` ;
      - `apres < avant` : des objets ont disparu dans le mouvement ;
        on refuse, `objects-shrank` ;
      - `apres >= avant` : tout est la ; on accepte.
    SANS `before` (aucun rele), le contrat strict historique tient : un
    magasin vide reste un refus `objects-empty` (on ne peut pas distinguer
    « deja vide » de « vide par le deplacement »).

    `GIT_WORK_TREE` est impose au gitdir lui-meme : le `core.worktree`
    d'un gitdir de sous-module est un chemin RELATIF vers l'arborescence
    de travail d'origine, qui ne resout plus une fois le gitdir deplace
    en quarantaine -- `count-objects` echouait alors sur `fatal: cannot
    chdir` (mesure, #25838) et la preuve devenait impossible a produire.
    On ne MODIFIE donc pas la charge utile : on neutralise le pointeur
    par l'environnement.
    """
    if not (gitdir / "objects").is_dir():
        return False, "objects-absent"
    # Un gitdir qui EMPRUNTE ses objets (alternates) ne survit pas a un
    # deplacement : sa chaine de resolution pointe ailleurs. On refuse.
    if (gitdir / "objects" / "info" / "alternates").exists():
        return False, "objects-alternates"
    env = dict(os.environ)
    env["GIT_WORK_TREE"] = str(gitdir)
    proc = subprocess.run(
        ["git", "--git-dir", str(gitdir), "count-objects", "-v"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        env=env,
    )
    if proc.returncode != 0:
        return False, f"count-objects-rc{proc.returncode}"
    in_pack = 0
    loose = 0
    for line in proc.stdout.splitlines():
        if line.startswith("in-pack:"):
            in_pack = int(line.split(":", 1)[1].strip() or 0)
        elif line.startswith("count:"):
            loose = int(line.split(":", 1)[1].strip() or 0)
    after = in_pack + loose
    if before is None:
        # Contrat strict historique : sans rele avant, un magasin vide est
        # un refus (on ne sait pas s'il l'etait deja).
        if after == 0:
            return False, "objects-empty"
        return True, ""
    # Avec rele avant : le deplacement est un MOUVEMENT, pas une creation.
    # On refuse seulement s'il a RETRECI le magasin ; un magasin deja vide
    # avant le deplacement n'a perdu rien -- on l'accepte et on le nomme,
    # au lieu de le refuser a chaque passe (#28755).
    if after < before:
        return False, "objects-shrank"
    if before == 0 and after == 0:
        return True, "already-empty-before-move"
    return True, ""


def _make_parent_writable(target) -> None:
    """Rend ecrivant le repertoire qui contient `target` (best effort).

    Sous POSIX, l'unlink d'un fichier en lecture seule (444) **reussit** :
    c'est le mode du **repertoire parent** qui decide. La simulation
    d'un depot git en lecture seule rend donc les deux, et une
    correction qui rend ecrivant le seul fichier ne change rien sous
    Linux : l'echec est `PermissionError [Errno 13]` sur l'entree, avec
    le message du FICHIER alors que le bloqueur est son repertoire
    (mesure : 4 tests en echec sur le runner Linux du 14/11, PR #26561).
    Sous Windows, c'est l'inverse : l'attribut du fichier bloque, le
    mode du repertoire ne compte pas.
    """
    parent = os.path.dirname(os.fspath(target))
    if not parent:
        return
    try:
        mode = os.stat(parent).st_mode
        os.chmod(parent, mode | stat.S_IWRITE | stat.S_IXUSR)
    except OSError:
        # Le repertoire parent peut disparaitre entre-temps : ce n'est
        # pas une raison d'abandonner, l'appelant reessaiera.
        pass


def _rmtree_readonly_tolerant(path: Path) -> None:
    """Supprime un arbre en supportant les fichiers en lecture seule.

    Les objets git sont ecrits en lecture seule (mode 444). Les
    supprimer tels quels echoue en `[WinError 5] Acces refuse`
    (mesure, #25838) : la charge utile de la quarantaine ne peut ni
    etre remplie ni etre purgee. On rend l'attribut ecrivant, puis on
    reessaye l'operation qui avait echoue.

    Sous POSIX, il faut en outre rendre ecrivant le **repertoire**
    qui contient l'entree (voir `_make_parent_writable`) : c'est lui,
    et non le mode du fichier, qui bloque l'unlink.
    """
    def _repair(func, target, exc_info):
        try:
            # On AJOUTE le bit ecrivant au lieu de le poser seul : poser
            # `S_IWRITE` seul retirerait le bit d'execution d'un
            # repertoire, que rmtree doit pouvoir parcourir ensuite.
            os.chmod(target, os.stat(target).st_mode | stat.S_IWRITE)
        except OSError:
            raise exc_info[1]
        _make_parent_writable(target)
        func(target)

    if sys.version_info >= (3, 12):
        shutil.rmtree(path, onexc=_repair)
    else:
        shutil.rmtree(path, onerror=_repair)


def _unlink_readonly_tolerant(path: Path) -> None:
    """Supprime un fichier, meme en lecture seule.

    Le message d'erreur qui remonte alors Designne le FICHIER, mais le
    bloqueur peut etre son repertoire parent (POSIX) : on traite les
    deux, sinon la purge de la quarantaine echoue sur Linux la ou elle
    reussit sous Windows.
    """
    try:
        path.unlink()
    except PermissionError:
        os.chmod(path, os.stat(path).st_mode | stat.S_IWRITE)
        try:
            path.unlink()
        except PermissionError:
            _make_parent_writable(path)
            path.unlink()


def _move_tree_readonly_safe(src: Path, dst: Path) -> None:
    """Deplace un repertoire, y compris entre deux volumes distincts.

    `shutil.move` tente d'abord un renommage, puis retombe sur
    `copytree` + `rmtree` quand les volumes different (`EXDEV`). Le
    `rmtree` echoue alors sur les objets git en lecture seule
    (`[WinError 5]`) : la copie aboutit, la source reste, et chaque
    passe duplique la charge utile en quarantaine (4,8 Go mesures sur
    deux passes, #25838). On fait donc le renommage nous-memes --
    atomique si le volume est le meme -- et, entre volumes, une copie
    suivie d'une suppression qui tolere le lecture-seule.
    """
    try:
        os.replace(src, dst)
        return
    except OSError as exc:
        cross_volume = (
            exc.errno == errno.EXDEV
            or getattr(exc, "winerror", None) == 17
        )
        if not cross_volume:
            raise
    shutil.copytree(src, dst, symlinks=True)
    _rmtree_readonly_tolerant(src)


def _restore_modules_from_quarantine(
    dest_root: Path,
    modules_dir: Path,
) -> tuple[bool, str]:
    """Remet le `modules/` deplace a sa place, apres un refus post-deplacement.

    Un refus qui laisse le `modules/` en quarantaine casse la chaine de
    surete : une passe suivante, meme SANS le drapeau, ne verrait plus le
    garde `contains_submodules` (le gitdir n'a plus de `modules/`),
    retirerait le worktree -- et `--purge-quarantine` detruirait alors les
    seuls objets restants. Le refus doit rendre le depot dans l'etat ou
    la passe l'a trouve. Retourne (ok, message).
    """
    dest_modules = dest_root / "modules"
    if not dest_modules.is_dir():
        return False, "restore-source-absent"
    if modules_dir.exists():
        return False, "restore-target-exists"
    try:
        _move_tree_readonly_safe(dest_modules, modules_dir)
    except (OSError, shutil.Error) as exc:
        return False, f"restore-move-failed:{exc}"
    # Deplacement inverse VERIFIE : le repertoire est de retour et rien ne
    # reste cote quarantaine.
    if not modules_dir.is_dir() or dest_modules.exists():
        return False, "restore-unverified"
    try:
        dest_root.rmdir()
    except OSError:
        pass  # la racine porte le marqueur ; le reste eventuel se purge par la voie nommee
    return True, ""


class DecontaminationFailed(Exception):
    """Le marqueur d'un sous-module n'a pas pu etre deplace en quarantaine.

    Fail-closed : le retrait du worktree ne peut pas avoir lieu tant que le
    marqueur y est encore present (git lit ce marqueur, et refuse de
    supprimer un worktree dont il croit les sous-modules peuple). L'organe
    signale un motif NOMME plutot que de laisser git echouer de facon
    cryptique ("not a git repository", "working trees containing
    submodules...").
    """

    def __init__(self, rel: Path, reason: str):
        super().__init__(f"decontamination-failed:{rel}:{reason}")
        self.rel = str(rel)
        self.reason = reason


def _decontaminate_marker(marker: Path, dest_root: Path, rel: Path) -> bool:
    """Deplace le marqueur `.git` d'un sous-module hors du worktree.

    Le marqueur est le FICHIER `.git` du sous-module (un *gitfile* : une
    ligne `gitdir: <chemin>`) -- ou, si le sous-module a absorbe son
    gitdir, le REPERTOIRE `.git` lui-meme. Il est DEPLACE en quarantaine,
    jamais supprime : son contenu est conserve, et son chemin d'origine
    se deduit du chemin relatif du sous-module (`gitfiles/<rel>/.git`).

    La decontamination est la VOIE qui leve le garde de git : c'est la
    presence de ce marqueur dans le worktree qui indique a git qu'un
    sous-module y est POPULE, et c'est ce "popule" que git refuse de
    supprimer ("working trees containing submodules cannot be moved or
    removed"). Deplace, le retrait aboutit SANS `--force` (mesure : depot
    scratch, etat de production replique -- marqueur repointe = refus,
    marqueur pendant = "not a git repository", marqueur deplace = retrait
    reussi).

    Deux proprietes du deplacement (#28755) :
      - un marqueur REPERTOIRE (packs en lecture seule) ne passe pas par
        `shutil.move`, qui echoue sur le changement de volume (EXDEV) puis
        sur les fichiers en lecture seule ; il passe par
        `_move_tree_readonly_safe`, le meme deplaceur que `modules/` ;
      - le reessai CONVERGE : si le marqueur n'est plus la mais que la
        destination porte deja ce qui a ete deplace par une passe
        precedente, le geste est deja fait -- on renvoie `True` au lieu de
        recopier la charge utile (~2,4 Gio) a chaque passe.
    """
    dest = dest_root / "gitfiles" / rel / ".git"
    # Convergence du reessai : le marqueur est deja absent ET la destination
    # porte deja ce qui a ete deplace -> le geste est fait, on ne recopie
    # pas la charge utile a chaque passe (#28755).
    if not marker.exists():
        return dest.exists()
    if dest.exists():
        # Deux sources vers la meme destination : on ne devine pas, on
        # refuse avec un motif nomme (fail-closed).
        raise DecontaminationFailed(rel, "destination-exists")
    try:
        dest.parent.mkdir(parents=True, exist_ok=True)
        if marker.is_dir():
            # Marqueur REPERTOIRE : deplaceur resistant a la lecture seule
            # et au changement de volume, comme pour `modules/` (#28755).
            _move_tree_readonly_safe(marker, dest)
        else:
            shutil.move(str(marker), str(dest))
    except (OSError, shutil.Error) as exc:
        raise DecontaminationFailed(rel, str(exc))
    return True


def _decontaminate_submodule_gitfiles(wt_path: str, dest_root: Path) -> list[str]:
    """Decontamine les sous-modules de ce worktree (marqueurs `.git`).

    Apres le deplacement du `modules/` du gitdir en quarantaine, chaque
    sous-module a un gitdir preserve (`<dest>/modules/<rel>`) et un
    marqueur `.git` dans le worktree (`<wt>/<rel>/.git`). C'est ce
    marqueur que git voit pour savoir que le sous-module est peuple, et
    c'est lui qui fait refuser le retrait.

    Mesure (depot scratch, etat de production replique) :
      - marqueur REPOINTE vers un gitdir valide -> refus ;
      - marqueur PENDANT (gitdir deja deplace)  -> "fatal: not a git
        repository" ;
      - marqueur DEPLACE hors du worktree      -> le retrait SANS `--force`
        aboutit.
    Le marqueur est donc deplace en quarantaine : rien n'est perdu.

    Retourne la liste des chemins de sous-modules decontamines. Leve
    `DecontaminationFailed` si un marqueur n'a pas pu etre deplace : le
    retrait ne peut alors pas avoir lieu.
    """
    modules = dest_root / "modules"
    decontaminated: list[str] = []
    for sub in _submodule_gitdirs(modules):
        try:
            rel = sub.relative_to(modules)
        except ValueError:
            continue
        marker = Path(wt_path) / rel / ".git"
        if _decontaminate_marker(marker, dest_root, rel):
            decontaminated.append(str(rel))
    return decontaminated


def _decontaminate_dangling_gitfiles(wt_path: str,
                                     quarantine_root: Path) -> list[str]:
    """Decontamine les marqueurs deja pendants (passe precedente).

    Cas d'une passe precedente : les `modules/` ont deja ete deplaces en
    quarantaine, le marqueur `.git` du sous-module pointe donc vers un
    chemin disparu et `git worktree remove` echoue (`fatal: not a git
    repository`). On retrouve le gitdir en quarantaine -- une entree par
    worktree, nommee `<horodatage>-<pid>-<nom-du-worktree>` -- et on y
    deplace le marqueur.

    Meme geste que la voie directe : rien n'est supprime, le marqueur est
    deplace, et le retrait peut alors avoir lieu SANS `--force`. Leve
    `DecontaminationFailed` si un marqueur n'a pas pu etre deplace.
    """
    if not quarantine_root.is_dir():
        return []
    wt = Path(wt_path)
    entries = sorted(
        (d for d in quarantine_root.iterdir()
         if d.is_dir() and d.name.endswith(f"-{wt.name}")),
        key=lambda d: d.name, reverse=True,
    )
    if not entries:
        return []
    decontaminated: list[str] = []
    for entry in entries:
        modules = entry / "modules"
        if not modules.is_dir():
            continue
        for sub in _submodule_gitdirs(modules):
            try:
                rel = sub.relative_to(modules)
            except ValueError:
                continue
            marker = wt / rel / ".git"
            if not marker.exists():
                continue
            if _decontaminate_marker(marker, entry, rel):
                decontaminated.append(str(rel))
    return decontaminated


def quarantine_worktree_modules(
    wt_path: str,
    quarantine_root: Path,
    dest_name: str,
    repo_root: Optional[str] = None,
) -> tuple[bool, str, Optional[dict]]:
    """Deplace `<gitdir-du-worktree>/modules/` vers la quarantaine.

    Retourne (ok, message, infos). Les infos portent le chemin de
    quarantaine et la preuve de preservation par sous-module. En cas
    d'echec, AUCUN retrait ne doit suivre : l'appelant traite l'echec
    comme un refus de retrait. Un echec POST-deplacement (modules vide,
    preuve non tenue) RESTAURE le modules/ au worktree -- un refus laisse
    le depot dans l'etat ou la passe l'a trouve ; seul un echec de cette
    restauration (`quarantine-restore-failed`, etat incoherent) est une
    panne pour l'appelant.
    """
    gitdir = worktree_gitdir(wt_path)
    if gitdir is None:
        return False, "gitdir-unreadable", None
    modules_dir = gitdir / "modules"
    if not modules_dir.is_dir():
        # Les `modules/` ont deja ete deplaces par une passe precedente :
        # les objets sont en quarantaine, il reste a decontaminer les
        # marqueurs `.git` pendants qui resteraient dans le worktree --
        # sans quoi `git worktree remove` echoue sur eux.
        try:
            decontaminated = _decontaminate_dangling_gitfiles(
                wt_path, quarantine_root)
        except DecontaminationFailed as exc:
            # Le marqueur est reste dans le worktree : le retrait echouerait
            # sur lui. On refuse avec un motif NOMME.
            return False, str(exc), None
        return True, "", {"quarantine": None, "modules": [],
                          "decontaminated": decontaminated,
                          "preserved": True}

    refusal = quarantine_root_refusal(quarantine_root, repo_root, wt_path)
    if refusal is not None:
        return False, refusal, None

    # La propriete de la racine se prouve AVANT toute ecriture. Cette voie
    # creait la racine, puis posait le marqueur s'il manquait : une racine
    # preexistante sans marqueur etait donc ADOPTEE, et `purge_quarantine`
    # (fail-closed sur ce seul temoin) aurait ensuite retire ses enfants,
    # qui ne sont pas ceux de l'organe. La voie archives de HEAD porte ce
    # controle depuis #28687 ; celle-ci le portait pas (#28833).
    ownership = quarantine_root_ownership_refusal(quarantine_root)
    if ownership is not None:
        return False, ownership, None
    # `claim_quarantine_root` cree la racine marqueur en premier, et
    # n'adopte pas une racine nee entre le controle et cet appel.
    claimed = claim_quarantine_root(quarantine_root)
    if claimed is not None:
        return False, claimed, None

    dest_root = quarantine_root / dest_name
    try:
        if dest_root.exists():
            return False, "quarantine-destination-exists", None
        dest_root.mkdir(parents=True)
    except OSError as exc:
        return False, f"quarantine-create-failed:{exc}", None

    # Deplacement (pas de copie, pas de suppression) : c'est ce qui leve le
    # garde de git ET preserve les objets. Le deplacement tolere le
    # lecture-seule ET le changement de volume (#25838).
    dest_modules = dest_root / "modules"
    # Releve AVANT le deplacement : le comptage APRES ne prouve rien si le
    # magasin etait deja vide -- deplacer un magasin vide ne vide rien. On
    # releve l'etat de chaque gitdir de sous-module AVANT, et on ne refusera
    # le deplacement que s'il a RETRECI un magasin (#28755). Cle = chemin
    # RELATIF du gitdir (l'absolu change avec le deplacement).
    before_counts: dict[str, int] = {}
    for sub in _submodule_gitdirs(modules_dir):
        try:
            rel = sub.relative_to(modules_dir)
        except ValueError:
            continue
        count = _gitdir_object_count(sub)
        if count is not None:
            before_counts[str(rel)] = count
    try:
        _move_tree_readonly_safe(modules_dir, dest_modules)
    except (OSError, shutil.Error) as exc:
        # Un deplacement echoue peut laisser une copie partielle en
        # quarantaine : si le modules/ source n'est plus la, on rend ce qui
        # a bouge avant de refuser.
        if dest_modules.is_dir() and not modules_dir.exists():
            restored, r_why = _restore_modules_from_quarantine(
                dest_root, modules_dir)
            if not restored:
                return False, f"quarantine-restore-failed:{r_why}", None
        return False, f"quarantine-move-failed:{exc}", None

    # Preuve de preservation, sous-module par sous-module.
    moved = _submodule_gitdirs(dest_modules)
    if not moved:
        # Le modules/ etait vide : rien a preserver, on le signale plutot
        # que de pretendre avoir preserve des objets. Le deplacement est
        # ANNULE : un refus laisse le depot dans l'etat ou la passe l'a trouve.
        restored, r_why = _restore_modules_from_quarantine(
            dest_root, modules_dir)
        if not restored:
            return False, f"quarantine-restore-failed:{r_why}", None
        return False, "quarantine-empty-modules", {
            "quarantine": None, "modules": [], "preserved": False,
            "restored": True,
        }
    proofs: list[dict] = []
    for sub in moved:
        try:
            rel = sub.relative_to(dest_modules)
        except ValueError:
            rel = None
        before = before_counts.get(str(rel)) if rel is not None else None
        ok, why = _gitdir_is_readable(sub, before)
        proofs.append({"gitdir": str(sub), "readable": ok, "reason": why})
        if not ok:
            # Preuve non tenue : le retrait n'aura pas lieu ET le modules/
            # retourne au worktree (sinon une passe ulterieure sans le
            # drapeau retirerait le worktree puis la purge perdrait les objets).
            restored, r_why = _restore_modules_from_quarantine(
                dest_root, modules_dir)
            if not restored:
                return False, f"quarantine-restore-failed:{r_why}", None
            return False, f"quarantine-unreadable:{why}", {
                "quarantine": None,
                "modules": proofs,
                "preserved": False,
                "restored": True,
            }
    # Les marqueurs `.git` des sous-modules pointaient vers le gitdir du
    # worktree : deplace, il ne resolvent plus et `git worktree remove`
    # echoue (`fatal: not a git repository`). ET, meme repointe, le marqueur
    # fait dire a git que le sous-module est peuple -- et c'est ce que git
    # refuse de supprimer ("working trees containing submodules cannot be
    # moved or removed"). On decontamine donc : le marqueur est DEPLACE en
    # quarantaine (rien n'est supprime) et le retrait peut alors avoir lieu
    # SANS `--force`.
    try:
        decontaminated = _decontaminate_submodule_gitfiles(wt_path, dest_root)
    except DecontaminationFailed as exc:
        # Le marqueur est reste dans le worktree : `git worktree remove`
        # echouerait sur lui. On refuse avec un motif NOMME -- et comme le
        # `modules/` est deja en quarantaine, la passe suivante saura
        # retrouver les objets (voie des marqueurs pendants).
        return False, str(exc), {
            "quarantine": str(dest_root),
            "modules": proofs,
            "decontaminated": [],
            "preserved": True,
        }

    return True, "", {
        "quarantine": str(dest_root),
        "modules": proofs,
        "decontaminated": decontaminated,
        "preserved": True,
    }


def purge_quarantine(root: Path) -> tuple[bool, str, Optional[dict]]:
    """Purge explicite de la quarantaine (voie nommee, issue #21743).

    Fail-closed : une racine qui ne porte pas le marqueur n'est pas purgee
    -- on ne supprime jamais un repertoire qu'on n'a pas cree.

    `pr_open_archive/` N'EST PAS purge (reserve Hermes du 26/11) : la voie
    est nommee pour les modules de sous-modules ; une archive de HEAD y
    serait la seule copie d'une tete de PR encore OUVERTE. Selon l'etat de
    la racine, l'emporter eut ete silencieux -- sur une racine marquee, la
    purge reussissait ; sur une racine neuve, elle refusait. Le sous-repertoire
    survit donc dans les deux cas et est nomme dans `preserved`.
    """
    if not root.exists():
        return True, "", {"root": str(root), "removed": [], "bytes": 0,
                          "preserved": []}
    if not (root / QUARANTINE_MARKER).exists():
        return False, f"quarantine-root-not-ours:{root}", None
    removed: list[str] = []
    preserved: list[str] = []
    total = 0
    try:
        for child in sorted(root.iterdir()):
            if child.name == QUARANTINE_MARKER:
                continue
            if child.name == PR_OPEN_ARCHIVE_SUBDIR and child.is_dir():
                preserved.append(str(child))
                continue
            size = sum(
                f.stat().st_size for f in child.rglob("*") if f.is_file()
            )
            total += size
            removed.append(str(child))
            if child.is_dir():
                _rmtree_readonly_tolerant(child)
            else:
                _unlink_readonly_tolerant(child)
    except OSError as exc:
        return False, f"quarantine-purge-failed:{exc}", {
            "root": str(root), "removed": removed, "bytes": total,
            "preserved": preserved,
        }
    return True, "", {"root": str(root), "removed": removed, "bytes": total,
                      "preserved": preserved}


def is_source_dirty(path: str) -> bool:
    """True si le chemin untracked est une edition source non toleree."""
    p = path.replace("\\", "/")
    if is_untracked_artifact(p):
        return False
    return any(p.endswith(ext) for ext in SOURCE_EXTENSIONS)


def read_lane_owner(wt_path: str) -> Optional[str]:
    """Nom de lane pose par le spawn (#3895), ou None.

    Convention : fichier `.lane-owner` a la racine du worktree, premiere
    ligne non vide = nom de la lane proprietaire (ex. ``machine:workspace``).
    Le spawn qui le pose accepte que l'organe le lise ET le nettoie au
    retrait (token tolere). Absent, vide ou illisible : None, sans erreur --
    l'attribution est une economie de lecture, jamais une autorite : elle ne
    change AUCUNE decision, seulement le rapport.
    """
    try:
        text = (Path(wt_path) / ".lane-owner").read_text(
            encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in text.splitlines():
        stripped = line.strip()
        if stripped:
            return stripped[:64]
    return None


def recent_activity_age_hours(wt_path: str,
                              now: Optional[float] = None) -> float:
    """Age en heures du marqueur d'activite le plus recent du worktree.

    #18494 : un worktree sans commit propre peut etre celui d'un agent
    VIVANT en phase de lecture (spawn lance, pas encore sa premiere
    edition). Deux marqueurs, du plus fiable au moins fiable :

    - mtime de `.lane-owner`, pose par le spawn a la creation ;
    - a defaut, mtime du dossier du worktree lui-meme (les agents
      ecrivent tot : `.ipynb`, caches -- en phase de lecture seule, seule
      la creation du worktree marque le dossier).

    Retourne l'age du plus recent des deux. Chemin illisible : +inf (aucune
    activite prouvable, le worktree n'est pas protege par cette garde).
    """
    now = time.time() if now is None else now
    candidates: list = []
    lane_owner = Path(wt_path) / ".lane-owner"
    try:
        if lane_owner.exists():
            candidates.append(lane_owner.stat().st_mtime)
    except OSError:
        pass
    try:
        candidates.append(Path(wt_path).stat().st_mtime)
    except OSError:
        pass
    if not candidates:
        return float("inf")
    return (now - max(candidates)) / 3600.0


# --- Protocole v1.3 : verrous `git worktree lock` (Maintenance #113, dae338b) ---
#
# Deux classes de verrous, discriminees par la FORME de la raison lue au
# porcelain (`locked <raison>`) :
#
# - **lock d'agent** : raison de la forme `claude agent agent-<hex> (pid N)`.
#   Pose par le harnais d'un agent dont la session est morte ; le pid N est
#   celui du processclaude au moment du lock. Si ce pid a disparu ET que le
#   worktree est REMOVE-ready par tous les autres criteres, le verrou est un
#   cadenas sur une porte ouverte : l'apply execute `git worktree unlock`
#   puis `git worktree remove` -- JAMAIS `remove -f -f` (contourner le
#   verrou par la force est interdit par le protocole ; on l'annule
#   nommement apres avoir prouve la mort du pid).
# - **opt-out de lane** : toute autre raison (libre). Verrouillage humain
#   ou inter-lane, honore INDEFINIMENT : jamais deverrouille, et la
#   presence seule du verrou fait REFUSER le retrait.
#
# Fail-safe dans les deux sens : une raison incomprise est un opt-out (on
# ne deverrouille jamais ce qu'on n'a pas classifie), et un pid
# indeterminable est un pid vivant (on ne deverrouille jamais sur une
# mesure impossible).

AGENT_LOCK_RE = re.compile(r"claude agent \S+ \(pid (\d+)\)")


def classify_worktree_lock(reason: Optional[str]) -> tuple[Optional[str], Optional[int]]:
    """Classe la raison d'un verrou porcelain en (classe, pid).

    Retourne ("agent", pid) pour un lock d'agent reconnu a sa **forme
    pure** (`fullmatch` : `claude agent <nom> (pid N)` et rien d'autre),
    ("optout", None) pour toute autre raison non vide, et
    ("unclassified", None) pour un verrou REEL dont la raison est vide ou
    blanche (`git worktree lock` sans `--reason` : l'invocation par
    defaut). (None, None) uniquement quand il n'y a pas de verrou du tout
    (raison None).

    Deux fail-safes distincts, tous deux mesures en revue (F1/F2, Hermes
    du 2026-10-20 sur #21503) :

    - **F1 -- forme pure exigee** : `search()` laissait passer une raison
      humaine qui *cite* la forme agent, par exemple
      `'claude agent agent-7f3a11 (pid 999999) -- NE PAS TOUCHER'`
      (`git worktree lock --reason` ecrase la raison precedente, donc
      completer une raison d'agent est le geste naturel d'un humain qui
      garde la tracabilite du pid). Un tel lock etait classe `agent` et
      pouvait etre deverrouille : une garde humaine honoree comme un
      cadavre. `fullmatch` rend `optout` des qu'autre chose entoure la
      forme -- incompris = opt-out, jamais deverrouille.
    - **F2 -- verrou nu non confondu avec l'absence de verrou** : rendre
      `(None, None)` pour une raison vide faisait sortir la politique en
      REMOVE, puis `git worktree remove` echouait (`fatal: cannot remove a
      locked working tree`) -- exactement la classe de mensonge corrigee
      en #14693. Une raison vide est une raison qu'on ne comprend pas,
      pas une absence de verrou.
    """
    if reason is None:
        return (None, None)
    stripped = reason.strip()
    if not stripped:
        return ("unclassified", None)
    m = AGENT_LOCK_RE.fullmatch(stripped)
    if m:
        return ("agent", int(m.group(1)))
    return ("optout", None)


def _on_windows() -> bool:
    """True sous Windows.

    Une indirection de module plutot qu'un test `os.name` ecrit au point
    d'appel : patcher `os.name` est une mutation *globale au process*. Tant
    qu'elle est active sur un hote POSIX, tout `Path(...)` leve
    `NotImplementedError: cannot instantiate 'WindowsPath'` -- y compris celui
    que pytest appelle pour formater le rapport d'un test en echec. Le worker
    xdist meurt alors sur un rapport qu'il ne sait pas ecrire, et l'echec reel
    n'est jamais montre (#23353, ou ce patch a coute le diagnostic entier).
    Les tests patchent cette fonction, pas la plateforme.
    """
    return os.name == "nt"


def pid_is_alive(pid: int) -> bool:
    """Le pid est-il vivant ? Fail-safe : indeterminable = vivant.

    Sous Windows, `tasklist /FI "PID eq N" /FO CSV /NH` rend une ligne par
    processus trouve ; un pid mort rend la banniere "INFO: no tasks".
    La reponse se lit par COLONNE (`"Image","PID","Session","#","Mem"`), en
    comparant le champ PID : un test de sous-chaine sur le CSV entier lit
    vivant un pid qui n'apparait que dans une AUTRE colonne (une memoire en
    K, un numero de session), donc sur la ligne d'un autre processus. Sous
    POSIX, `os.kill(pid, 0)` leve ProcessLookupError
    si mort. PermissionError (processus d'un autre utilisateur sous POSIX) et
    tout echec d'execution comptent VIVANT : mieux vaut un worktree
    verrouille un cycle de trop qu'un deverrouillage sur une mesure
    impossible.
    """
    if _on_windows():
        try:
            out = subprocess.run(
                ["tasklist", "/FI", f"PID eq {pid}", "/FO", "CSV", "/NH"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=10,
                check=False,
            )
        except (OSError, subprocess.SubprocessError):
            return True
        if out.returncode != 0:
            return True
        wanted = str(pid)
        for row in csv.reader(out.stdout.splitlines()):
            if len(row) > 1 and row[1].strip() == wanted:
                return True
        return False
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    except OSError:
        return True
    return True


def enforce_lock_policy(status: "WorktreeStatus", locked_reason: Optional[str]) -> "WorktreeStatus":
    """Applique la politique v1.3 sur un statut diagnostique.

    Renseigne d'abord les champs de visibilite (locked_reason, lock_class,
    lock_pid) sur TOUT statut verrouille -- un REFUSE pour lock porte sa
    raison dans le rapport. Puis, decision :

    - pas de verrou : statut intact, rien a faire ;
    - decision != REMOVE : decision inchangee (un verrou ne cree jamais un
      REMOVE ; il n'ajoute qu'un REFUSE sur un statut qui aurait ete
      retirable) ;
    - opt-out : REFUSE "lane_optout_lock", honore indefiniment ;
    - verrou non classifie (raison vide) : REFUSE "unclassified_lock" --
      `git worktree lock` sans `--reason` est l'invocation par defaut, et
      une raison vide est une raison qu'on ne comprend pas (F2 de la revue
      #21503) ;
    - agent + pid vivant : REFUSE "live_agent_lock:<pid>" ;
    - agent + pid mort : le statut reste REMOVE et porte
      dead_lock_unlocked=True -- l'apply deverrouillera puis retirera.

    Le champ `refusal_reason` n'est ecrase que si le statut n'en portait
    pas deja un : un worktree sale ET verrouille refuse sur sa premiere
    cause, le lock est cite dans les champs de visibilite.
    """
    status.locked_reason = locked_reason
    if locked_reason is None:
        return status
    status.lock_class, status.lock_pid = classify_worktree_lock(locked_reason)
    if status.decision != "REMOVE":
        return status
    if status.lock_class == "unclassified":
        status.decision = "REFUSE"
        if not status.refusal_reason:
            status.refusal_reason = "unclassified_lock"
        return status
    if status.lock_class == "optout":
        status.decision = "REFUSE"
        if not status.refusal_reason:
            status.refusal_reason = "lane_optout_lock"
        return status
    # lock_class == "agent" (classify ne rend "agent" que pour une raison matchee)
    if pid_is_alive(status.lock_pid):
        status.decision = "REFUSE"
        if not status.refusal_reason:
            status.refusal_reason = f"live_agent_lock:{status.lock_pid}"
        return status
    status.dead_lock_unlocked = True
    return status


def same_worktree_path(a: str, b: str) -> bool:
    """Deux chemins de worktree designent-ils le meme repertoire ?

    Les deux cotes de la comparaison `is_current` viennent de sources qui
    n'ecrivent PAS les chemins de la meme facon :

    - `git worktree list --porcelain` rend toujours des slash avant
      (`D:/CoursIA/.worktrees/x`), y compris sur Windows ;
    - `Path(cwd).resolve()` rend la forme native, donc a antislash sur
      Windows (`D:` + separateur natif + `CoursIA` + ...).

    Une egalite de chaines entre ces deux formes est donc **toujours fausse
    sur Windows** : `SKIP_CURRENT` etait inatteignable. Mesure du 2026-09-03
    sur ai-01 (64 worktrees) : `skipped=0` meme en lancant le script depuis
    `.worktrees/ai01-gate-current`, dont la PR #14459 est MERGED -- ce
    worktree etait donc programme `WOULD REMOVE`, c'est-a-dire que `--apply`
    aurait tente `git worktree remove` sur le repertoire courant du process.

    Ce garde n'est pas fail-closed : il ne refuse pas trop, il ne refuse
    jamais. La comparaison se fait donc sur les chemins **resolus**, et
    `Path.__eq__` est insensible a la casse sous Windows (ce qui couvre au
    passage `d:/` vs `D:/`).
    """
    try:
        return Path(a).resolve() == Path(b).resolve()
    except OSError:
        # Chemin inaccessible (lecteur demonte, worktree efface a la main) :
        # on retombe sur une normalisation textuelle plutot que de rendre
        # False, qui reintroduirait exactement le defaut ci-dessus.
        return (a.replace("\\", "/").rstrip("/").lower()
                == b.replace("\\", "/").rstrip("/").lower())


def has_initialized_submodule(submodule_status_stdout: str) -> bool:
    """True si au moins un sous-module est INITIALISÉ dans ce worktree.

    `git submodule status` liste tous les sous-modules CONFIGURÉS du repo,
    y compris non-initialisés (préfixe '-') — et ce dans chaque worktree.
    Seuls les initialisés (matérialisés : un .git vit dans le chemin) font
    refuser `git worktree remove`. Mesuré firsthand 2026-09-04 (#14619) :
    ce repo porte des submodules configurés (MetaGeneticSharp…), tous en
    '-' dans les worktrees de feature — git les retire sans protester ;
    matcher sur la sortie brute aurait REFUSE les 55 worktrees d'un coup.
    Préfixes : '-' = non initialisé ; '' = initialisé au sha enregistré ;
    '+' = initialisé à un autre sha ; 'U' = conflit. Tout sauf '-' compte.
    """
    return any(
        line.strip() and not line.strip().startswith("-")
        for line in submodule_status_stdout.splitlines()
    )


# Fraction de l'index qui doit avoir disparu du disque pour qu'un
# enregistrement soit declare mort. 0.9 laisse deliberement de la marge :
# les cadavres mesures rendent 100 % (7355 a 8409 suppressions pour autant
# de fichiers tracks), et aucune suppression volontaire plausible n'atteint
# ce seuil SANS s'accompagner d'au moins une edition (condition (a)).
DEAD_TREE_RATIO = 0.9


def _is_dead_registration(wt_path: str, parsed: dict) -> bool:
    """Le checkout a-t-il disparu, laissant l'enregistrement orphelin ?

    Fail-CLOSED : au moindre doute (index illisible, index vide, une seule
    edition non-suppression), rend False -- le worktree repart alors dans
    les predicats de refus habituels.
    """
    deleted = parsed.get("tracked_deleted") or []
    modified = parsed.get("tracked_modified") or []
    if not deleted or len(deleted) != len(modified):
        # (a) une edition reelle coexiste avec les suppressions : c'est du
        # travail, pas un checkout disparu.
        return False
    ls_proc = run_git(wt_path, "ls-files", check=False)
    if ls_proc.returncode != 0:
        return False
    tracked_total = len([x for x in ls_proc.stdout.splitlines() if x.strip()])
    if tracked_total <= 0:
        return False
    return (len(deleted) / tracked_total) >= DEAD_TREE_RATIO


# ---------------------------------------------------------------------------
# #23330 : le tip distant d'une branche, pour ne pas confondre
# « ref de tracking locale perimee » et « travail non pousse ».
# ---------------------------------------------------------------------------

# Memo de passe : une branche = au plus un appel API, quel que soit le
# nombre de worktrees qui la portent. Vide a chaque passe (reset par
# `reset_remote_tip_memo`, appele avec `reset_pr_resolution`).
_REMOTE_TIP_MEMO: dict = {}

REMOTE_TIP_STATS = {
    "calls": 0,
    "ok": 0,
    "absent": 0,
    "unknown": 0,
    "cleared_equal": 0,
    "cleared_ancestor": 0,
}


def reset_remote_tip_memo() -> None:
    """Tests / nouvelle passe : le memo et les compteurs repartent a zero."""
    _REMOTE_TIP_MEMO.clear()
    for key in REMOTE_TIP_STATS:
        REMOTE_TIP_STATS[key] = 0


def _remote_branch_tip(branch: str) -> tuple:
    """Tip distant de `refs/heads/<branche>` -> (etat, sha).

    Etat :
      "ok"      -- le distant porte la branche, `sha` est son tip ;
      "absent"  -- le distant ne porte PAS cette branche (404) ;
      "unknown" -- indeterminable (reseau, quota, reponse illisible).

    La distinction "absent" / "unknown" porte tout le fail-CLOSED de
    #23330 : une branche absente du distant est un fait mesurable dont on
    peut tirer un decompte vrai, une API muette ne prouve rien.

    Voie REST `repos/{owner}/{repo}/branches/<branche>` : c'est le canal
    deja utilise par l'organe (`_rest_pr_rows_for_branch`), donc aucun
    second canal reseau n'est introduit -- `ls-remote` reste absent du
    fichier, comme le demande l'acceptance de #23330.
    """
    if branch in _REMOTE_TIP_MEMO:
        return _REMOTE_TIP_MEMO[branch]
    from urllib.parse import quote

    REMOTE_TIP_STATS["calls"] += 1
    endpoint = f"repos/{{owner}}/{{repo}}/branches/{quote(branch, safe='')}"
    proc = run_gh("api", endpoint, "--jq", ".commit.sha", check=False)
    if proc.returncode == 0:
        sha = proc.stdout.strip()
        result = ("ok", sha) if sha else ("unknown", None)
    elif "404" in (proc.stderr or "") or "Not Found" in (proc.stderr or ""):
        # La branche n'existe pas cote distant : fait mesure, pas panne.
        result = ("absent", None)
    else:
        result = ("unknown", None)
    REMOTE_TIP_STATS[result[0]] += 1
    _REMOTE_TIP_MEMO[branch] = result
    return result


def _unpushed_vs_remote(wt_path: str, branch: str, head_sha: str,
                        local_ahead: int) -> int:
    """Vrai compte de commits non pousses, mesure contre le DISTANT.

    Remplace le decompte contre une ref de tracking locale perimee
    (#23330 : 16 worktrees sur 18 refuses a tort avec ce motif, dont
    `unpushed_commits:349` pour un HEAD identique au tip distant).

    Fail-CLOSED : toute incertitude rend le compte local, donc le refus
    (on ne retire jamais sur une premisse qu'on n'a pas mesuree).
    """
    if get_pr_resolution().unavailable_reason is not None:
        # #21753 mode degrade : aucun etage gh n'est tente par l'organe,
        # celui-ci compris -- le refus local reste, il n'est pas mesure.
        return local_ahead
    state, tip = _remote_branch_tip(branch)
    if state == "unknown":
        return local_ahead
    if state == "absent":
        # Aucune branche distante ne porte ce nom. Le distant ne peut donc
        # pas disculper le local : fail-CLOSED, exactement comme une API
        # muette (#23330, « si tip est absent -> on conserve le refus »).
        # Ne PAS substituer un decompte `--not --remotes=origin` : il
        # abaisserait le compte et leverait un refus que le distant n'a
        # pas autorise a lever (temoin #20009 `fix/artifact`).
        return local_ahead
    # state == "ok"
    if tip == head_sha:
        REMOTE_TIP_STATS["cleared_equal"] += 1
        return 0
    verified = run_git(
        wt_path, "rev-parse", "--verify", f"{tip}^{{commit}}", check=False
    )
    if verified.returncode == 0:
        ahead_proc = run_git(
            wt_path, "rev-list", "--count", f"{tip}..HEAD", check=False
        )
        if ahead_proc.returncode == 0:
            try:
                count = int(ahead_proc.stdout.strip())
            except ValueError:
                return local_ahead
            if count == 0:
                # HEAD est ancetre du tip distant : le distant porte le local.
                REMOTE_TIP_STATS["cleared_ancestor"] += 1
            return count
        return local_ahead
    # Le tip distant n'est pas dans la base locale : on ne peut pas
    # compter contre lui, donc on ne peut pas non plus disculper le
    # local. Fail-CLOSED sur le compte local.
    return local_ahead


def _local_head_sha(wt_path: str) -> Optional[str]:
    """SHA de HEAD du worktree, ou None si la lecture echoue."""
    proc = run_git(wt_path, "rev-parse", "HEAD", check=False)
    if proc.returncode != 0:
        return None
    sha = proc.stdout.strip()
    return sha or None


def content_preserved_on_origin_branch(
    wt_path: str,
    branch: str,
    head_sha: str,
    gh_unavailable_reason: Optional[str] = None,
) -> Optional[bool]:
    """Le contenu du worktree est-il deja preserve par la BRANCHE DISTANTE ?

    Trois etats, jamais deux :

    - ``True``  -- la branche existe sur le distant ET le tip distant est
      exactement la tete locale ;
    - ``False`` -- la branche n'existe pas sur le distant, ou le tip
      distant differe de la tete locale (en avance, en retard ou
      divergent), ou la ref de tracking locale manque ;
    - ``None``  -- indetermivable (mode degrade gh, API muette) :
      fail-CLOSED, l'appelant REFUSE.

    Pourquoi le DISTANT et pas la seule ref de tracking locale (#26805) :
    une ref locale peut etre **perimee** -- elle dit ce que le distant
    portait au dernier fetch, pas ce qu'il porte maintenant. La ref locale
    n'est donc exigee que comme **temoin** d'un fetch effectif (une
    branche jamais fetchee reste refusee), jamais comme preuve du
    contenu.

    La voie reseau est celle deja utilisee par l'organe (#23330) :
    ``repos/{owner}/{repo}/branches/<b>`` en REST -- aucun second canal
    introduit, et la degradation `gh` reste respectee (#21753).
    """
    if gh_unavailable_reason is not None:
        # Mode degrade : aucun appel gh n'est tente, rien n'est mesure.
        return None

    # Temoin de fetch : la ref de tracking locale doit exister ET designer
    # la tete locale. Une ref absente (branche jamais fetchee) ou perimee
    # ne prouve rien sur le distant -- fail-CLOSED.
    ref_proc = run_git(
        wt_path, "rev-parse", "--verify",
        f"refs/remotes/origin/{branch}", check=False,
    )
    if ref_proc.returncode != 0:
        return False
    local_ref_sha = ref_proc.stdout.strip()
    if not local_ref_sha or local_ref_sha != head_sha:
        return False

    state, tip = _remote_branch_tip(branch)
    if state == "unknown" or tip is None:
        return None
    if state == "absent":
        # Le distant ne porte plus la branche : il ne peut rien preserver.
        return False
    # Egalite stricte : ni en avance, ni en retard, ni divergent.
    return tip == head_sha


def get_worktree_info(wt_path: str, current_path: str) -> dict:
    """Recupere branch + ahead count + dirty status d'un worktree."""
    # Branche (peut etre None si HEAD detaché)
    branch_proc = run_git(wt_path, "rev-parse", "--abbrev-ref", "HEAD", check=False)
    branch_raw = branch_proc.stdout.strip()
    branch = None if branch_raw in ("HEAD", "") else branch_raw

    # Ahead count : commits non pousses. L'instrument #20009 : quand le ref
    # distant homonyme refs/remotes/origin/<branche> existe localement, c'est
    # LUI qui porte le bookkeeping de la branche. @{u} peut pointer une
    # branche soeur (base d'une pile au moment de la creation du worktree) ;
    # `@{u}..HEAD` mesure alors l'ecart a une branche tierce, pas du travail
    # non pousse (mesure po-2024 : 5 worktrees refuses unpushed_commits:210
    # avec 0 commit propre et SHA identique au ref distant homonyme).
    # Repli @{u} historique quand le homonyme est absent : si l'upstream
    # retombe sur origin/main (branche feature sans `set-upstream-to`),
    # comparer la branche feature a main serait un faux positif massif --
    # on considere 0 unpushed et on laisse le verdict PR trancher. Un ref
    # homonyme stale en retard sur-counte (echec vers le refus), jamais
    # l'inverse.
    ahead_count = 0
    if branch:
        base_ref = None
        homonym_proc = run_git(
            wt_path, "rev-parse", "--verify",
            f"refs/remotes/origin/{branch}", check=False,
        )
        if homonym_proc.returncode == 0:
            base_ref = f"refs/remotes/origin/{branch}"
        else:
            upstream_proc = run_git(
                wt_path, "rev-parse", "--abbrev-ref",
                f"{branch}@{{u}}", check=False,
            )
            if upstream_proc.returncode == 0:
                upstream = upstream_proc.stdout.strip()
                if upstream and not upstream.endswith("/main"):
                    base_ref = "@{u}"
        if base_ref:
            ahead_proc = run_git(
                wt_path, "rev-list", "--count", f"{base_ref}..HEAD", check=False
            )
            if ahead_proc.returncode == 0:
                try:
                    ahead_count = int(ahead_proc.stdout.strip())
                except ValueError:
                    ahead_count = 0

    # #23330 : le decompte ci-dessus mesure l'ecart a une ref de tracking
    # LOCALE, qui peut etre en retard sur le distant (branche poussee sans
    # fetch depuis : 16 worktrees refuses a tort sur 18 mesures, dont
    # `unpushed_commits:349` pour un HEAD identique au tip distant). Un
    # motif faux n'est pas seulement bruyant : il fait croire a du travail
    # a sauver, et il fait sous-livrer l'organe. Des qu'un refus se
    # dessine, on CONFRONTE le HEAD au tip distant avant de le retenir.
    if branch and ahead_count > 0:
        head_proc = run_git(wt_path, "rev-parse", "HEAD", check=False)
        head_sha = head_proc.stdout.strip() if head_proc.returncode == 0 else ""
        if head_sha:
            ahead_count = _unpushed_vs_remote(
                wt_path, branch, head_sha, ahead_count
            )

    # Untracked / gitignores / tracked-modifies : une seule passe, avec
    # --ignored=matching pour signaler les gitignores non-cache (#14509).
    status_proc = run_git(
        wt_path, "status", "--porcelain", "--ignored=matching", check=False
    )
    parsed = parse_porcelain(status_proc.stdout)
    # has_source suit la semantique #14619 : seuls les fichiers SOURCE non
    # toleres et les tracked modifies rendent le worktree sale -- les
    # artefacts toleres sont nettoyables a l'apply, ils ne comptent pas.
    has_source = bool(parsed["tracked_modified"]) or any(
        is_source_dirty(p) for p in parsed["blocking_untracked"]
    )
    # Registre actionnable : les untracked non-ignores NON toleres (ce que
    # le nettoyage n'emportera pas). Les toleres restent visibles dans
    # `untracked` pour la decision humaine.
    blocking_untracked = [
        p for p in parsed["blocking_untracked"] if not is_untracked_artifact(p)
    ]

    # Sous-modules : `git worktree remove` les refuse categoriquement
    # ("working trees containing submodules cannot be moved or removed"),
    # meme avec --force sur certains etats. #14619 : l'organe ne doit pas
    # annoncer REMOVE ce que git interdit par construction. Le predicat
    # couvre les DEUX etats que git refuse : le sous-module initialise
    # (popule) ET le sous-module ENREGISTRE mais deinitialise -- ce dernier
    # etant invisible dans `git submodule status` (ligne prefixee par '-'),
    # et a l'origine de la divergence dry-run/apply mesuree sur #21710
    # (18 worktrees annonces REMOVE, refuses a l'apply).
    has_submodules = worktree_blocks_removal_for_submodules(wt_path)

    # Enregistrement mort (#14195) : le checkout a disparu du disque alors
    # que `.git/worktrees/<nom>` subsiste. Cas mesure le 2026-09-05 : 26
    # des 51 worktrees enregistres, TOUS sous `C:\...\Temp`, vides par le
    # nettoyage disque de Windows. Git les voit comme des milliers de
    # fichiers tracks supprimes -- donc `tracked_modified` non vide, donc
    # `uncommitted_source_changes`, donc REFUSE a perpetuite : la preuve de
    # leur mort est exactement ce qui les rendait irreclamables.
    #
    # Le predicat exige les DEUX conditions, pour ne jamais confondre un
    # checkout disparu avec une lane qui supprime volontairement des
    # fichiers : (a) toute modification tracked est une suppression -- une
    # seule edition reelle disqualifie ; (b) la quasi-totalite de l'index
    # a disparu du disque (>= DEAD_TREE_RATIO). Une PR qui supprime 200
    # fichiers sur 9000 echoue (b) ; une PR qui en supprime 8900 et en
    # edite un echoue (a).
    dead_registration = _is_dead_registration(wt_path, parsed)

    # Attribution lane (#3895) : lue dans le marqueur `.lane-owner`, une
    # lecture de fichier par worktree, sans effet sur les decisions.
    lane_owner = read_lane_owner(wt_path)

    return {
        "branch": branch,
        "ahead_count": ahead_count,
        "untracked": parsed["untracked"],
        "blocking_untracked": blocking_untracked,
        "tracked_modified": parsed["tracked_modified"],
        "ignored_extra": parsed["ignored_extra"],
        "ignored_cache": parsed["ignored_cache"],
        "has_source_dirty": has_source,
        "has_submodules": has_submodules,
        "is_current": same_worktree_path(wt_path, current_path),
        "dead_registration": dead_registration,
        "lane_owner": lane_owner,
    }


# ----------------------------------------------------------------------------
# Resolution PR a trois etages (#15369)
# ----------------------------------------------------------------------------
# Mesure fondatrice (rapport fleet po-2023 du 09/09 04:27) : 4 fermes en
# « gh pr list failed » -- quota GraphQL du compte partage epuise, toutes
# les machines tirant en meme temps. La resolution d'ancre coutait UN
# appel search par worktree, sans aucun cache : lineaire en nombre de
# worktrees (265 sur po-2026, 103 sur ai-01), sur un budget horaire
# COMMUN a la flotte. Trois etages, du moins couteux au plus couteux :
#
# 1. cache disque par branche : verdicts MERGED uniquement, gardes par
#    headRefOid (un MERGED est definitif POUR CES commits ; une branche
#    re-poussee/re-PR porte un oid different -> miss -> etage suivant ;
#    CLOSED n'est jamais cache, reopen possible) ;
# 2. lot unique `--limit N` indexe par headRefName : une requete par
#    passe au lieu de N. La fenetre est cappee : une ABSENCE du lot
#    n'est jamais un verdict -- les branches absentes retombent sur
#    l'ancre. Une ERREUR gh au lot degrade aussi vers l'ancre : une
#    optimisation ne doit pas refuser des retraits legitimes ;
# 3. l'ancre : REST `pulls?state=all&head=<owner>:<branche>` (seau `core`),
#    repli `gh pr list --state all --search "head:<branche>"` (GraphQL)
#    pour les branches de fork -- #23636 : le seau `graphql` sature sous
#    le compte partage et l'ancre GraphQL seule avortait toute la passe.
#    Elle reste AUTHORITATIVE par decision ecrite
#    (.claude/rules/git-workflow.md). La remplacer par commits/<oid>/pulls
#    (faux negatifs mesures sur PRs OPEN) serait une regression, pas une
#    optimisation.

PR_VERDICT_CACHE_VERSION = 1
PR_LISTING_WINDOW = 1000


def _pr_cache_path() -> Path:
    """Un fichier de verdicts par depot (cle = sha1 du remote origin)."""
    proc = run_git(current_repo_root(), "remote", "get-url", "origin", check=False)
    url = proc.stdout.strip() if proc.returncode == 0 else "unknown-repo"
    key = hashlib.sha1(url.encode("utf-8")).hexdigest()[:12]
    return Path.home() / ".cache" / "coursia" / "prune_pr_verdicts" / f"{key}.json"


class PrResolution:
    """Resolution PR a trois etages : cache disque -> lot -> ancre."""

    def __init__(self, cache_path: Optional[Path] = None,
                 listing_window: int = PR_LISTING_WINDOW):
        self.cache_path = cache_path
        self.listing_window = listing_window
        self._entries: dict = {}
        self._cache_dirty = False
        self._index: Optional[dict] = None
        # #21753 : pose par main() quand la sonde d'identite gh echoue.
        # Non-None => mode degrade : le cache disque (git-independant)
        # repond encore, tout etage gh est saute.
        self.unavailable_reason: Optional[str] = None
        self.stats = {
            "cache_hits": 0,
            "listing_calls": 0,
            "listing_hits": 0,
            "listing_degraded": 0,
            "anchor_calls": 0,
            "cache_writes": 0,
        }
        if self.cache_path is not None:
            self._load_cache()

    def _load_cache(self) -> None:
        """Le cache est une economie, jamais une autorite : illisible = vide."""
        try:
            data = json.loads(self.cache_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return
        if data.get("version") == PR_VERDICT_CACHE_VERSION:
            self._entries = data.get("entries", {})

    def flush(self) -> None:
        if not self._cache_dirty or self.cache_path is None:
            return
        payload = {
            "version": PR_VERDICT_CACHE_VERSION,
            "entries": self._entries,
        }
        tmp = self.cache_path.with_suffix(".tmp")
        try:
            self.cache_path.parent.mkdir(parents=True, exist_ok=True)
            tmp.write_text(json.dumps(payload), encoding="utf-8")
            os.replace(tmp, self.cache_path)
        except OSError:
            return
        self._cache_dirty = False

    def _cache_get(self, branch: str, head_sha: Optional[str]) -> Optional[dict]:
        entry = self._entries.get(branch)
        if not entry or entry.get("state") != "MERGED":
            return None
        # Garde oid : le verdict MERGED vaut pour ces commits exactement.
        if not head_sha or entry.get("headRefOid") != head_sha:
            return None
        return {
            "number": entry["number"],
            "state": "MERGED",
            "url": entry.get("url"),
            "headRefName": branch,
            "headRefOid": entry.get("headRefOid"),
        }

    def _cache_put(self, row: dict) -> None:
        if row.get("state") != "MERGED" or not row.get("headRefOid"):
            return
        self._entries[row["headRefName"]] = {
            "number": row["number"],
            "state": "MERGED",
            "url": row.get("url"),
            "headRefOid": row["headRefOid"],
        }
        self._cache_dirty = True
        self.stats["cache_writes"] += 1

    def _build_index(self) -> dict:
        if self._index is not None:
            return self._index
        self.stats["listing_calls"] += 1
        proc = run_gh(
            "pr", "list",
            "--state", "all",
            "--json", "number,state,url,headRefName,headRefOid",
            "--limit", str(self.listing_window),
            check=False,
        )
        rows = None
        if proc.returncode == 0:
            try:
                rows = json.loads(proc.stdout)
            except json.JSONDecodeError:
                rows = None
        if rows is None:
            # Echec du lot -> degradation vers l'ancre (comportement
            # d'avant #15369). L'index reste construit-vide : la
            # degradation ne se joue qu'une fois par passe.
            self._index = {}
            self.stats["listing_degraded"] += 1
            return self._index
        index: dict = {}
        for row in rows:
            name = row.get("headRefName")
            if not name:
                continue
            # Plusieurs PRs par nom de branche (close+reopen, re-PR) :
            # garder la plus recente = numero max, meme choix que le
            # rows[0] de l'ancre (retournee par date desc).
            if (name not in index
                    or row.get("number", 0) > index[name].get("number", 0)):
                index[name] = row
        self._index = index
        return index

    def resolve(self, branch: str,
                head_sha: Optional[str] = None) -> Optional[dict]:
        cached = self._cache_get(branch, head_sha)
        if cached is not None:
            self.stats["cache_hits"] += 1
            return cached
        if self.unavailable_reason is not None:
            # #21753 mode degrade : aucun etage gh n'est tente. Le cache
            # disque reste lu (il ne depend pas de gh), le reste rend
            # None -- le fail-CLOSED downstream produit no_gh_unverifiable.
            return None
        index = self._build_index()
        if branch in index:
            row = index[branch]
            self._cache_put(row)
            self.stats["listing_hits"] += 1
            return row
        row = anchor_search_pr_for_branch(branch)
        self.stats["anchor_calls"] += 1
        if row:
            self._cache_put(row)
        return row


_RESOLUTION: Optional[PrResolution] = None


def get_pr_resolution() -> PrResolution:
    """Singleton de passe : une seule requete de lot, un seul flush."""
    global _RESOLUTION
    if _RESOLUTION is None:
        _RESOLUTION = PrResolution(cache_path=_pr_cache_path())
    return _RESOLUTION


def reset_pr_resolution() -> None:
    """Tests : detache le singleton (chaque passe doit reconstruire)."""
    global _RESOLUTION
    _RESOLUTION = None


def _rest_pr_rows_for_branch(branch: str) -> Optional[list]:
    """Lignes REST `pulls?state=all&head=<owner>:<branche>` (seau `core`).

    Le filtre `head` exige le proprietaire du head. Cette voie utilise le
    proprietaire du depot courant : elle ne trouve donc pas une branche de
    fork dont le proprietaire n'est pas connu -- c'est le role du repli
    GraphQL plus bas.

    Le nom de branche est encode (le `/` des noms de branche devient
    `%2F`) : un `head=` mal encode rend un resultat VIDE, c'est-a-dire un
    faux negatif silencieux.

    Le DEUXIEME separateur est encode aussi (`:` -> `%3A`), et c'est
    mesure, pas precaution (#23642, revue Hermes) : `gh api` expanse les
    jetons `owner`, `repo` et `branch` quand ils suivent un `:` litteral
    dans l'endpoint, et il CONSOMME le `:` au passage. Un nom de branche
    qui commence par `owner`, `repo` ou `branch` (cas `branch-x`) voyait
    donc son nom remplace par la branche locale -- et le `:` de
    `head=<owner>:<branche>` disparaitre, ce qui fait IGNORER le filtre
    `head=` par l'API : la reponse devenait alors les 5 PRs les plus
    recentes du depot, sans rapport avec la branche demandee. Encode en
    `%3A`, plus aucun `:` litteral ne suit le nom : le jeton survit et
    le filtre `head=` est respecte (mesure : 0 ligne pour une branche
    inexistante, 1 ligne pour la branche reelle).

    La selection par branche est refaite COTE CODE apres le fetch
    (`_rest_row_to_pr_row`) : le filtre de l'API ne doit pas etre la
    SEULE barriere, un `head=` mal transmis doit rendre un resultat
    VIDE, jamais la PR d'une autre branche.

    `commits/<oid>/pulls` reste interdit (faux negatifs mesures, cf
    orphan-branch-scan dans .claude/rules/git-workflow.md).
    """
    from urllib.parse import quote

    endpoint = (
        "repos/{owner}/{repo}/pulls"
        f"?state=all&head={{owner}}%3A{quote(branch, safe='')}&per_page=5"
    )
    proc = run_gh("api", endpoint, check=False)
    if proc.returncode != 0:
        return None
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not isinstance(payload, list):
        return None
    return payload


def _rest_row_to_pr_row(row: dict, branch: str) -> Optional[dict]:
    """Mappe une entree REST `pulls` vers la forme interne des lignes.

    L'organe consomme `state` en "OPEN" / "MERGED" / "CLOSED" ; REST rend
    "open" / "closed", et ne distingue une PR fusionnee que par
    `merged_at` non nul.

    Deux barrieres COTE CODE, mesurees (#23642) :

    1. `head.ref` doit EQUALER la branche demandee. Le filtre `head=` de
       l'API n'est pas une barriere suffisante : une requete dont le
       separateur `:` a ete consomme rend les 5 PRs les plus recentes du
       depot, et l'ancre pouvait alors retenir la PR d'une AUTRE
       branche. Une ligne qui ne porte pas la branche demandee est
       ecartee -- une reponse non filtrée doit rendre un resultat VIDE,
       jamais un verdict faux.
    2. le `head.repo` doit etre le depot de la PR (`base.repo`). La voie
       REST ne sert que les branches dont le head vit dans le depot
       courant ; une branche de fork est le ressort du repli GraphQL
       plus bas. Un `head.repo` absent (fork supprime) ne permet pas de
       conclure : la ligne est alors acceptee sur le seul critere de la
       branche.
    """
    head = row.get("head") or {}
    ref = head.get("ref")
    number = row.get("number")
    if not ref or number is None:
        return None
    if ref != branch:
        return None
    head_repo = ((head.get("repo") or {}).get("full_name"))
    base_repo = (((row.get("base") or {}).get("repo") or {}).get("full_name"))
    if head_repo and base_repo and head_repo != base_repo:
        return None
    state = row.get("state")
    if state == "open":
        state = "OPEN"
    elif state == "closed":
        state = "MERGED" if row.get("merged_at") else "CLOSED"
    else:
        return None
    return {
        "number": number,
        "state": state,
        "url": row.get("html_url"),
        "headRefName": ref,
        "headRefOid": head.get("sha"),
        # --max-pr-open-days : l'age de la PR se lit sur `created_at` (REST
        # `pulls` le porte par PR). Absent sur la voie GraphQL (forks) -> le
        # calcul d'age rend None et le predicat 3 reste REFUSE (fail-closed).
        "created_at": row.get("created_at"),
    }


def anchor_search_pr_for_branch(branch: str) -> Optional[dict]:
    """Cherche la PR dont le headRefName = branch.

    Ancre a deux voies (#23636) :

    1. REST `pulls?state=all&head=<owner>:<branche>` -- seau `core`
       (5 000/h) ; c'est la voie qui reste saine quand le seau
       `graphql` est epuise ;
    2. repli `gh pr list --state all --search "head:<branch>"` (GraphQL),
       reserve aux branches de fork : leur head appartient a un autre
       proprietaire, donc hors du filtre `head=` de la voie 1.

    Mesure 2026-10-31 (lane myia-po-2028:CoursIA-2, 03hZ, compte `jsboige`
    partage) : `gh pr list --state all --search` rendait "GraphQL: API
    rate limit already exceeded" alors que le meme appel REST rendait la
    PR attendue, sur la meme branche, a la meme seconde. L'ancre levait
    alors ("gh pr list failed") et **avortait toute la passe** (rc=2,
    aucun rapport ecrit) des la premiere branche hors fenetre du lot.

    Aucun des deux echecs ne leve plus : un verdict inconcluant retombe
    sur le contrat fail-CLOSED du script (worktree refuse, jamais retire
    sans preuve). `commits/<oid>/pulls` reste interdit (faux negatifs
    mesures, cf orphan-branch-scan dans .claude/rules/git-workflow.md).
    """
    payload = _rest_pr_rows_for_branch(branch)
    if payload:
        rows = [r for r in (_rest_row_to_pr_row(x, branch) for x in payload) if r]
        if rows:
            # Plusieurs PRs ont partage le meme nom de branche (close +
            # reopen) : on garde la plus recente (numero max), meme choix
            # que le rows[0] de l'ancre GraphQL (date desc).
            rows.sort(key=lambda r: r["number"], reverse=True)
            return rows[0]
    # Repli GraphQL : branche de fork, ou REST muet.
    proc = run_gh(
        "pr", "list",
        "--state", "all",
        "--search", f"head:{branch}",
        "--json", "number,state,url,headRefName,headRefOid",
        "--limit", "5",
        check=False,
    )
    if proc.returncode != 0:
        # Ancre GraphQL indisponible (quota GraphQL epuise) : on ne sait
        # pas decider -> on rend l'inconcluant, on n'avorte pas la passe.
        print(
            f"[prune] ancre GraphQL indisponible pour {branch} : "
            f"{proc.stderr.strip()} -- verdict inconcluant (refus)",
            file=sys.stderr,
        )
        return None
    try:
        rows = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    if not rows:
        return None
    # Meme barriere que la voie REST : la ligne retenue doit porter la
    # branche demandee. `gh pr list --search "head:<branche>"` fait un
    # matching PREFIXE sur le nom de branche : `head:feature/x` rend aussi
    # `feature/x-2` et `feature/xy`. Sans cette confrontation, l'ancre
    # pouvait rendre la PR d'une branche voisine -- et le script retirait
    # alors un worktree actif en le croyant fusionne (#23642).
    rows = [r for r in rows if r.get("headRefName") == branch]
    if not rows:
        return None
    # Si plusieurs PRs ont partage le meme nom de branche (improbable mais
    # possible apres close+reopen), on prend la plus recente en premier
    # (gh retourne deja par date desc).
    return rows[0]


def lookup_pr_for_branch(branch: str,
                         head_sha: Optional[str] = None) -> Optional[dict]:
    """Resolution PR d'une branche via la couche a trois etages (#15369).

    L'ancre (REST `pulls?head=` puis repli GraphQL `--search
    head:<branche>`, cf #23636) reste la source autoritative ; les etages
    cache disque et lot unique ne font que l'EVITER quand le verdict est
    deja etabli (MERGED garde par oid) ou disponible dans la fenetre du
    lot. Une absence ou un echec des etages d'economie retombe TOUJOURS
    sur l'ancre.
    """
    return get_pr_resolution().resolve(branch, head_sha)


# Reference de l'integration : un HEAD detache qui en est ancetre n'a
# aucun commit propre, donc aucune PR attribuable (#17684).
MAIN_REF = "origin/main"


def head_is_ancestor_of_main(wt_path: str) -> bool:
    """Vrai si HEAD (attache ou detache) est un ancetre de ``origin/main``.

    Echec git (ref absente, depot sans remote) -> False : la voie de lookup,
    restreinte a ``origin/main..HEAD``, rend alors None, donc REFUSE.
    """
    proc = run_git(
        wt_path, "merge-base", "--is-ancestor", "HEAD", MAIN_REF, check=False
    )
    return proc.returncode == 0


def content_delivered_by_patch_id(wt_path: str) -> Optional[tuple]:
    """Teste le contenu livre par **patch-id**, pas par ascendance (#20067).

    ``git cherry <main> HEAD`` compare chaque commit propre du worktree a
    l'amont par *patch-id* : ``-`` = le patch est deja en amont, ``+`` = il
    ne l'est pas. C'est la voie qui voit un **squash-merge d'un seul
    commit** suivi de la suppression de la branche -- cas ou plus aucun
    ref distant ne porte la tete, donc ou le predicat d'ascendance
    (#17771) refuse *par construction*, quelle que soit la realite du
    contenu. **Limite mesuree (reserve Hermes 09/10)** : le patch-id se
    calcule sur le diff d'*un* commit, donc un squash de branche a N
    commits produit un patch qui n'egale celui d'aucun commit d'origine --
    cette jambe rend alors ``plus == N`` et ne tire pas. Ce cas
    multi-commit releve de la jambe elargie
    ``content_delivered_by_branch_patch_id``, tentee juste apres.

    Mesure du 2026-10-09 sur la ferme po-2025 (133 worktrees enregistres,
    31 refuses en ``no_pr_match``/``detached_no_match``) : **6 franchissent**
    (``minus>0, plus==0``) et **25 restent refuses** (un seul ``+``
    disqualifie). La classe est donc franchissable *et* la garde reste
    fail-closed.

    Retourne ``(minus, plus)``, ou None si git echoue : l'appelant REFUSE
    alors (echec de lecture = jamais un feu vert).
    """
    proc = run_git(wt_path, "cherry", MAIN_REF, "HEAD", check=False)
    if proc.returncode != 0:
        return None
    minus = plus = 0
    for line in proc.stdout.splitlines():
        if line.startswith("-"):
            minus += 1
        elif line.startswith("+"):
            plus += 1
    return minus, plus


def content_delivered_by_branch_patch_id(wt_path: str) -> Optional[tuple]:
    """Voit le squash-merge **multi-commit** (#20067, reserve Hermes 09/10).

    ``content_delivered_by_patch_id`` compare le patch-id d'**un** commit a
    l'amont. Une branche a N commits squashee sur ``main`` produit un commit
    dont le patch est la **concatenation** des N diffs, donc un patch-id qui
    n'egale celui d'aucun commit d'origine : ``git cherry`` rend alors
    ``plus == N`` et refuse un contenu pourtant livre -- le defaut meme que
    #20067 vise. Mesure de la reserve (Hermes, 09/10, depots jetables git
    2.43) : branche a 1 commit -> ``minus=1 plus=0`` (franchit) ; branche a
    2 commits -> ``minus=0 plus=2`` (refuse). Les 6 franchissements de la
    mesure du 09/10 sont **tous** ``minus=1 plus=0`` -- aucun multi-commit.

    Plutot que de recalculer a la main le patch-id du diff de branche puis
    de parcourir les patchs de ``main`` (``git log -p`` sur des centaines de
    commits, capturee en memoire, pour un resultat identique), on **fabrique
    le commit que le squash aurait produit** -- arbre de ``HEAD``, parent =
    merge-base -- et on le donne a la meme machinerie ``git cherry``. Son
    patch-id est exactement celui du patch de branche, et c'est git qui
    compare, avec son propre index de patch-ids.

    Le commit synthetique est **detache** (aucun ref ne le porte) : il est
    collecte par le prochain ``git gc``. Aucune ecriture sur les refs, sur
    l'index ou sur le worktree.

    Cout : trois commandes triviales (``rev-parse``, ``merge-base``,
    ``commit-tree``) plus le meme ``git cherry`` que la jambe precedente.
    L'appelant ne la tente **que** lorsque la jambe per-commit n'a pas
    tranche, donc ce cout ne s'ajoute pas au chemin ou elle decide deja.

    Retourne ``(minus, plus)``, ou None si git echoue : l'appelant REFUSE
    alors (echec de lecture = jamais un feu vert).
    """
    tree = run_git(wt_path, "rev-parse", "HEAD^{tree}", check=False)
    if tree.returncode != 0 or not tree.stdout.strip():
        return None
    base = run_git(wt_path, "merge-base", MAIN_REF, "HEAD", check=False)
    if base.returncode != 0 or not base.stdout.strip():
        return None
    synth = run_git(
        wt_path, "commit-tree", tree.stdout.strip(),
        "-p", base.stdout.strip(), "-m", "squash-probe (#20067)",
        check=False,
    )
    if synth.returncode != 0 or not synth.stdout.strip():
        return None
    proc = run_git(wt_path, "cherry", MAIN_REF, synth.stdout.strip(),
                   check=False)
    if proc.returncode != 0:
        return None
    minus = plus = 0
    for line in proc.stdout.splitlines():
        if line.startswith("-"):
            minus += 1
        elif line.startswith("+"):
            plus += 1
    return minus, plus


def detached_head_is_on_main(wt_path: str) -> bool:
    """Vrai si le HEAD detache est un ancetre de ``origin/main`` (#17684).

    Un tel worktree ne porte aucun commit propre : c'est une extraction de
    main (demeure d'un organe planifie, lecture de review), pas le travail
    d'une PR. Les sujets ``(#N)`` de son historique sont ceux de main, et
    les resoudre attribue au worktree la PR d'un commit ancetre -- mesure :
    la demeure de la tache ``merge_ready`` classee REMOVE sur une PR MERGED
    qui n'avait rien a voir avec elle.
    """
    return head_is_ancestor_of_main(wt_path)


def remote_head_for_head(wt_path: str, branch: str,
                         head_sha: str) -> Optional[str]:
    """Nom court de la branche distante qui porte exactement HEAD (#17771).

    Cas mesure : un worktree branche localement sous un nom different de la
    tete de PR (checkout `pr-123`, renommage local). La resolution par le
    nom local echoue alors que la PR existe. Deux voies, de la plus precise
    a la plus large :

    1. l'upstream explicite ``<branche>@{u}`` (hors ``*/main``) : le lien
       de push est la preuve la plus directe que la branche distante porte
       la meme histoire ;
    2. une branche ``origin/*`` dont le TIP est exactement ``head_sha``
       (scan ``for-each-ref``, ``origin/main`` et ``origin/HEAD`` exclus) :
       apres un checkout detache re-branche, seul le contenu parle encore.

    Retourne None si aucune voie ne resolve : l'appelant retombe sur la
    REFUSE conservatrice (ou le predicat content_on_main).
    """
    upstream_proc = run_git(
        wt_path, "rev-parse", "--abbrev-ref", "--symbolic-full-name",
        f"{branch}@{{u}}", check=False,
    )
    if upstream_proc.returncode == 0:
        upstream = upstream_proc.stdout.strip()
        if upstream and not upstream.endswith("/main"):
            return upstream.split("/", 1)[1] if "/" in upstream else upstream
    refs_proc = run_git(
        wt_path, "for-each-ref", "refs/remotes/origin",
        "--format=%(refname:short) %(objectname)", check=False,
    )
    if refs_proc.returncode != 0:
        return None
    for line in refs_proc.stdout.splitlines():
        parts = line.split()
        if len(parts) != 2:
            continue
        name, tip = parts
        if name in ("origin/main", "origin/HEAD"):
            continue
        if tip == head_sha:
            return name.split("/", 1)[1] if "/" in name else name
    return None


def lookup_pr_for_detached_head(wt_path: str) -> Optional[dict]:
    """Verdict par contenu pour HEAD detaché (#14476) : PR exacte, ou rien.

    Le squash-merge efface l'ascendance, donc `git merge-base --is-ancestor`
    ne marche pas. On cherche un match EXACT entre les sujets de commit du
    HEAD et une PR reelle, en deux voies :

    1. **Resolution directe par numero** : un squash-commit sur ce depot a
       pour sujet ``<titre de la PR> (#N)``. On extrait N via
       ``re.search(r"\\(#(\\d+)\\)\\s*$", subj)`` et on resout la PR par
       ``gh pr view N --json ...`` -- pas de liste, pas d'ambiguite.
       C'est la voie nominale (squash-merge preserve le numero de PR
       dans le sujet du commit, et c'est le seul invariant mesurable).

    2. **Egalite normalisee du sujet** : a defaut de numero extractible,
       le sujet integral (apres normalisation casse + espaces) doit etre
       egal a un titre PR normalise. Toute intersection par jetons est
       un faux positif structurel sur ce depot (notebook, guard,
       training, slides sont des mots partout) et on l'interdit.

    3. **Sinon None** : aucun match = aucun verdict. Le fail-CLOSED est
       deja le bon defaut (REFUSE downstream).

    Les sujets lus sont ceux des commits PROPRES au HEAD
    (``origin/main..HEAD``), jamais son historique entier : les 20 derniers
    sujets de ``HEAD`` traversent main des le premier commit partage, et la
    voie 1 resolvait alors la PR d'un commit ancetre (#17684 -- une branche
    de revert attribuee a la PR qu'elle revertait, MERGED, donc REMOVE,
    alors que sa propre PR etait OPEN).
    """
    log_proc = run_git(
        wt_path, "log", f"{MAIN_REF}..HEAD", "--format=%s", "-n", "20",
        check=False,
    )
    if log_proc.returncode != 0:
        return None
    subjects = [s.strip() for s in log_proc.stdout.splitlines() if s.strip()]
    if not subjects:
        return None

    # Voie 1 : resolution directe par numero extractible du sujet
    # (squash-commit preserve "(#N)" a la fin du sujet).
    pr_num_re = re.compile(r"\(#(\d+)\)\s*$")
    direct_attempted = False
    for subj in subjects:
        m = pr_num_re.search(subj)
        if not m:
            continue
        direct_attempted = True
        pr_num = int(m.group(1))
        view_proc = run_gh(
            "pr", "view", str(pr_num),
            "--json", "number,state,url,title",
            check=False,
        )
        if view_proc.returncode != 0:
            continue
        try:
            data = json.loads(view_proc.stdout)
        except json.JSONDecodeError:
            continue
        if not data or "state" not in data:
            continue
        return data
    # Si des sujets portaient (#N) mais qu'aucun n'a resolu, c'est un
    # defaut d'autorite gh -- on n'invente rien, pas de fallback liste.
    if direct_attempted:
        return None

    # Voie 2 : egalite normalisee du sujet contre titres PR recents.
    # Garde-fou : `limit 50` uniquement pour borner le cout d'appel.
    list_proc = run_gh(
        "pr", "list", "--state", "all", "--limit", "50",
        "--json", "number,state,url,title",
        check=False,
    )
    if list_proc.returncode != 0:
        return None
    try:
        prs = json.loads(list_proc.stdout)
    except json.JSONDecodeError:
        return None

    def _normalize(s: str) -> str:
        # strip + lower + collapse whitespace ; retire ponctuation terminale
        s = s.strip().lower()
        s = re.sub(r"\s+", " ", s)
        return s.rstrip(".!?")

    subj_norm_set = {_normalize(s) for s in subjects}
    for pr in prs:
        if _normalize(pr["title"]) in subj_norm_set:
            return pr
    return None


def _pr_open_age_days(pr: Optional[dict]) -> Optional[int]:
    """Age en jours entiers d'une PR depuis son `created_at` (UTC).

    Rend None si `pr` est vide, `created_at` absent, ou la date illisible :
    un age incalculable ne doit JAMAIS autoriser un retrait d'un worktree a
    PR OPEN -- l'appelant garde alors le REFUSE historique (fail-closed).
    """
    if not pr:
        return None
    created = pr.get("created_at")
    if not created:
        return None
    try:
        from datetime import datetime, timezone
        dt = datetime.fromisoformat(created.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        age = (datetime.now(timezone.utc) - dt).total_seconds() / 86400.0
    except (ValueError, TypeError):
        return None
    return int(age)


def diagnose_worktree(wt_path: str, current_path: str,
                      head_sha: Optional[str] = None,
                      activity_window_h: float = 6.0,
                      gh_unavailable_reason: Optional[str] = None,
                      quarantine_submodules: bool = False,
                      max_pr_open_days: Optional[int] = None,
                      include_detached_on_main: bool = False,
                      min_detached_age_days: float = 3.0) -> WorktreeStatus:
    """Diagnostic complet d'un worktree.

    `head_sha` (fourni par `list_worktrees`, porcelain) sert uniquement a
    la garde oid du cache de verdicts MERGED (#15369) : sans lui, l'etage
    cache est saute, jamais consulte a l'aveugle.

    `activity_window_h` : fenetre de la garde « agent vivant » (#18494),
    appliquee au retrait par contenu deja integre (predicat content_on_main).

    `quarantine_submodules` (#21743) : opt-in. En mode quarantaine, le
    refus `contains_submodules` n'est pas prononce -- le worktree peut etre
    decontamine a l'apply (le `modules/` de son gitdir est deplace en
    quarantaine, ce qui leve le garde de git sans `--force` et sans perte
    d'objets). Le defaut (False) garde le comportement mesure.

    `gh_unavailable_reason` (#21753) : raison de degradation posee par
    main() quand la sonde d'identite gh echoue. Non-None => aucun appel gh
    n'est tente depuis ce diagnostic : la resolution PR rend None (le
    singleton court-circuite aussi), les predicats git-only (ascendance,
    patch-id) decident seuls, et le refus conservateur terminal se nomme
    `no_gh_unverifiable` -- jamais confondu avec « pas de PR ».

    `include_detached_on_main` (#14195) : opt-in. Le refus historique
    `detached_on_main` (#17684) reste le defaut ; ce drapeau autorise le
    retrait d'un worktree **detache**, propre, dont le HEAD est un ancetre
    de `origin/main` et dont l'activite recente est plus vieille que
    `min_detached_age_days`. La preuve est **relue au moment du retrait**
    (cf `apply_removal`), et le retrait reste `git worktree remove` sans
    `--force`.
    """
    info = get_worktree_info(wt_path, current_path)

    # Worktree courant : on ne tente JAMAIS de le retirer
    if info["is_current"]:
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=True,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="SKIP_CURRENT",
            refusal_reason="current_worktree_not_removable",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Branche main : JAMAIS retirer (le worktree de travail principal).
    # Une PR fermee qui pointe sur `main` ne doit pas faire conclure au
    # retrait : main est la branche de travail vivante, pas une feature
    # terminee.
    if info["branch"] in ("main", "master"):
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason="protected_branch:main",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Sous-modules : git interdit le retrait par construction -> REFUSE sans
    # meme annoncer REMOVE (#14619 point 4).
    #
    # #21743 : en mode QUARANTAINE (opt-in, `--quarantine-submodules`), ce
    # refus n'est pas prononce : le worktree peut etre decontamine (le
    # `modules/` de son gitdir est deplace en quarantaine, ce qui leve le
    # garde de git SANS `--force` et SANS perte d'objets). Les autres
    # predicats continuent de decider : seuls les worktrees MERGED/CLOSED
    # qui passent tous les autres gardes finiront RETIRES, apres
    # decontamination.
    if info.get("has_submodules") and not quarantine_submodules:
        return WorktreeStatus(
            path=wt_path,
            has_submodules=True,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason="contains_submodules",
            lane_owner=info.get("lane_owner"),
        )

    # Predicat 1 : commits non poussés -> REFUSE, sauf artefact de
    # bookkeeping #20009 : HEAD ancetre de origin/main = aucun commit
    # propre ici, l'« avance » mesure alors l'ecart a un ref tiers
    # (branche soeur @{u} ou homonyme absent), pas du travail non pousse.
    # On laisse le flot trancher (verdict PR, puis predicat content_on_main
    # et sa fenetre d'activite #18494). Fail-CLOSED : ancetre
    # indeterminable -> refus conserve.
    if (
        info["branch"]
        and info["ahead_count"] > 0
        and not head_is_ancestor_of_main(wt_path)
    ):
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason=f"unpushed_commits:{info['ahead_count']}",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Predicat 1bis : enregistrement mort (#14195). DOIT preceder les
    # predicats de salete : un checkout disparu se presente comme des
    # milliers de fichiers tracks supprimes, donc `has_source_dirty`, donc
    # REFUSE -- c'est ce masquage qui laissait 26 enregistrements morts au
    # registre. L'etat PR n'est pas interroge : il n'y a plus d'arbre a
    # proteger, quel que soit le sort de la branche (que `git worktree
    # remove` ne supprime jamais).
    if info.get("dead_registration"):
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REMOVE",
            refusal_reason=None,
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
            dead_registration=True,
        )

    # Predicat 2a : source sale (fichier source untracked non tolere, ou
    # tracked modifie) -> REFUSE (#14509 : pouvoir de refus git reel ;
    # #14619 : les toleres sont nettoyables a l'apply et ne comptent plus).
    if info["has_source_dirty"]:
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=True,
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason="uncommitted_source_changes",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Predicat 2b : residu untracked NON tolere -> REFUSE (#14619 point 2).
    # `git worktree remove` sans --force refuse sur TOUT fichier non suivi,
    # tolere ou non : un worktree qui porte un residu hors liste toleree ne
    # pourra jamais etre retire, il ne doit donc pas etre compte removable.
    # Le nettoyage a l'apply (clean_tolerated_artifacts) ne touche que la
    # liste toleree -- ce REFUSE est le complement fail-closed du couple
    # classification/execution.
    untolerated = [
        p for p in info["untracked"] if not is_untracked_artifact(p)
    ]
    if untolerated:
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason=f"untolerated_untracked:{len(untolerated)}",
            lane_owner=info.get("lane_owner"),
        )

    # Resolution PR
    # #21753 : en mode degrade, aucune recherche n'est tentée -- le
    # singleton court-circuite aussi (main() lui a pose la raison), ce
    # garde evite l'appel depuis tout diagnose direct.
    pr = None
    if info["branch"]:
        if gh_unavailable_reason is None:
            pr = lookup_pr_for_branch(info["branch"], head_sha=head_sha)
            if pr is None:
                # #17771 predicat 1 : la branche locale porte un nom different
                # de la tete de PR. On resout la PR par la branche distante qui
                # porte exactement HEAD (upstream explicite, puis tip exact
                # origin/*). Pas de PR de ce cote non plus -> on continue.
                remote_head = remote_head_for_head(wt_path, info["branch"], head_sha)
                if remote_head:
                    pr = lookup_pr_for_branch(remote_head, head_sha=head_sha)
    elif detached_head_is_on_main(wt_path):
        # Extraction de main (demeure d'organe, lecture de review) : aucune
        # PR ne la porte, le critere « PR MERGED » ne s'y applique pas.
        #
        # #14195 (opt-in, decide par le coordinateur) : le refus
        # `detached_on_main` (#17684) reste le comportement PAR DEFAUT. Un
        # drapeau explicite (`--include-detached-on-main`) autorise le
        # retrait d'un worktree detache dont le contenu est deja sur main,
        # a trois conditions mesurees et toutes relues au moment du retrait :
        #   1. HEAD est toujours un ancetre de `origin/main` (le contenu est
        #      deja livre -- rien n'est unique dans le worktree) ;
        #   2. l'activite recente (`.lane-owner`, a defaut mtime du
        #      dossier) est plus vieille que `--min-age-days` : un poste de
        #      pair encore actif n'est pas touche ;
        #   3. l'arbre est propre (les gardes en amont ont deja refuse
        #      edition source et untracked non tolere ; on re-verifie ici).
        # Le retrait reste `git worktree remove` SANS `--force` : git
        # reste le juge en dernier ressort.
        if include_detached_on_main:
            age_h = recent_activity_age_hours(wt_path)
            min_age_h = max(0.0, min_detached_age_days) * 24.0
            if age_h < min_age_h:
                return WorktreeStatus(
                    path=wt_path,
                    branch=info["branch"],
                    is_current=False,
                    pr_state=None,
                    pr_number=None,
                    pr_url=None,
                    ahead_count=info["ahead_count"],
                    has_source_dirty=info["has_source_dirty"],
                    untracked_paths=info["untracked"],
                    decision="REFUSE",
                    refusal_reason=f"detached_on_main_young:{age_h:.1f}h",
                    has_submodules=info["has_submodules"],
                    blocking_untracked=info.get("blocking_untracked", []),
                    ignored_extra=info.get("ignored_extra", []),
                    ignored_cache=info.get("ignored_cache", []),
                    lane_owner=info.get("lane_owner"),
                    content_on_main=True,
                    content_on_main_by="detached_optin",
                    detached_min_age_days=min_detached_age_days,
                )
            if (
                info["has_source_dirty"]
                or info.get("blocking_untracked")
                or info.get("has_submodules")
            ):
                # Les gardes en amont ont deja juge ces trois cas ; on ne
                # les contourne pas : la voie opt-in ne dispense d'aucun
                # garde, elle en ajoute un (l'age).
                return WorktreeStatus(
                    path=wt_path,
                    branch=info["branch"],
                    is_current=False,
                    pr_state=None,
                    pr_number=None,
                    pr_url=None,
                    ahead_count=info["ahead_count"],
                    has_source_dirty=info["has_source_dirty"],
                    untracked_paths=info["untracked"],
                    decision="REFUSE",
                    refusal_reason="detached_on_main_dirty",
                    has_submodules=info["has_submodules"],
                    blocking_untracked=info.get("blocking_untracked", []),
                    ignored_extra=info.get("ignored_extra", []),
                    ignored_cache=info.get("ignored_cache", []),
                    lane_owner=info.get("lane_owner"),
                    content_on_main=True,
                    content_on_main_by="detached_optin",
                    detached_min_age_days=min_detached_age_days,
                )
            return WorktreeStatus(
                path=wt_path,
                branch=info["branch"],
                is_current=False,
                pr_state=None,
                pr_number=None,
                pr_url=None,
                ahead_count=info["ahead_count"],
                has_source_dirty=info["has_source_dirty"],
                untracked_paths=info["untracked"],
                decision="REMOVE",
                refusal_reason=None,
                has_submodules=info["has_submodules"],
                blocking_untracked=info.get("blocking_untracked", []),
                ignored_extra=info.get("ignored_extra", []),
                ignored_cache=info.get("ignored_cache", []),
                lane_owner=info.get("lane_owner"),
                content_on_main=True,
                content_on_main_by="detached_optin",
                detached_min_age_days=min_detached_age_days,
            )
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason="detached_on_main",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )
    else:
        # #21753 : en mode degrade, la resolution par sujet de HEAD est
        # gh par construction (voie 1 = pr view, voie 2 = pr list) -- on
        # ne la tente meme pas.
        if gh_unavailable_reason is None:
            pr = lookup_pr_for_detached_head(wt_path)
        else:
            pr = None

    pr_state = pr.get("state") if pr else None
    pr_number = pr.get("number") if pr else None
    pr_url = pr.get("url") if pr else None

    # Predicat 3 : PR OPEN -> REFUSE
    if pr_state == "OPEN":
        # --max-pr-open-days (opt-in, #DISK Maintenance 26/11) : un worktree a
        # PR OPEN dont l'age depasse le seuil est retirable. Les gardes de
        # PROPRETE amont (commits non poussees, source sale, untracked
        # bloquant, sous-modules, worktree courant) ont deja tire AVANT ce
        # point. Le retrait est alors marque `pr_open_archived` : l'apply
        # archive HEAD (bundle + MANIFEST) AVANT `git worktree remove`.
        # Sans le seuil, ou si l'age est incalculable (created_at absent), on
        # garde le REFUSE historique : le defaut ne bouge pas.
        age_days = _pr_open_age_days(pr)
        if (max_pr_open_days is not None and age_days is not None
                and age_days > max_pr_open_days):
            # #18494, fenetre « agent vivant » (reserve Hermes du 26/11) : la
            # liveness n'est PAS un garde de proprete. Une lane en rework
            # travaille plusieurs jours dans le meme worktree de la meme PR
            # -- « PR ancienne + agent actif » est le cas NOMINAL, pas un
            # bord. La fenetre s'applique donc ici comme aux predicats 5 a 7 :
            # un marqueur d'activite recent fait REFUSER, du motif existant.
            age_h = recent_activity_age_hours(wt_path)
            if age_h < activity_window_h:
                return WorktreeStatus(
                    path=wt_path,
                    branch=info["branch"],
                    is_current=False,
                    pr_state=pr_state,
                    pr_number=pr_number,
                    pr_url=pr_url,
                    ahead_count=info["ahead_count"],
                    has_source_dirty=info["has_source_dirty"],
                    untracked_paths=info["untracked"],
                    decision="REFUSE",
                    refusal_reason=f"recent_activity:{age_h:.1f}h",
                    has_submodules=info["has_submodules"],
                    blocking_untracked=info.get("blocking_untracked", []),
                    ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                    lane_owner=info.get("lane_owner"),
                    pr_open_age_days=age_days,
                )
            return WorktreeStatus(
                path=wt_path,
                branch=info["branch"],
                is_current=False,
                pr_state=pr_state,
                pr_number=pr_number,
                pr_url=pr_url,
                ahead_count=info["ahead_count"],
                has_source_dirty=info["has_source_dirty"],
                untracked_paths=info["untracked"],
                decision="REMOVE",
                refusal_reason=None,
                has_submodules=info["has_submodules"],
                blocking_untracked=info.get("blocking_untracked", []),
                ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                lane_owner=info.get("lane_owner"),
                pr_open_archived=True,
                pr_open_age_days=age_days,
            )
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=pr_state,
            pr_number=pr_number,
            pr_url=pr_url,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REFUSE",
            refusal_reason=f"pr_open:#{pr_number}",
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Predicat 4 : PR MERGED ou CLOSED -> REMOVE
    if pr_state in ("MERGED", "CLOSED"):
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=pr_state,
            pr_number=pr_number,
            pr_url=pr_url,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REMOVE",
            refusal_reason=None,
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
        )

    # Predicat 5 (#17771) : contenu deja integre a main. Aucune PR
    # rattachable (ni par nom local, ni par tete distante), mais HEAD est
    # un ancetre de origin/main : chaque commit du worktree est deja sur
    # main. Les gardes en amont garantissent deja les deux autres
    # conditions de l'issue -- 0 commit propre non publie (le predicat 1,
    # ou sa garde ancestor-of-main #20009 quand l'avance est un artefact
    # @{u}) et aucune edition source non
    # committee ni untracked non tolere (sinon ``uncommitted_source_changes``
    # / ``untolerated_untracked`` seraient sortis). Le worktree ne porte
    # plus rien que main ne contienne deja.
    #
    # #18494 -- la fenetre « agent vivant ». `content_on_main` est un
    # critere de CONTENU, pas d'ACTIVITE : un agent vivant traverse
    # necessairement un etat « worktree propre + branche sans commit
    # propre » (sa phase de lecture, avant la premiere edition), et un
    # `--apply` dans cette fenetre detruit son plan de travail en cours.
    # Un marqueur d'activite recent (`.lane-owner` ou mtime du dossier)
    # fait donc REFUSER le retrait ; passe la fenetre, plus rien ne le
    # protege -- le refus couvre la phase de travail, pas la conservation.
    if info["branch"] and head_is_ancestor_of_main(wt_path):
        age_h = recent_activity_age_hours(wt_path)
        if age_h < activity_window_h:
            return WorktreeStatus(
                path=wt_path,
                branch=info["branch"],
                is_current=False,
                pr_state=None,
                pr_number=None,
                pr_url=None,
                ahead_count=info["ahead_count"],
                has_source_dirty=info["has_source_dirty"],
                untracked_paths=info["untracked"],
                decision="REFUSE",
                refusal_reason=f"recent_activity:{age_h:.1f}h",
                has_submodules=info["has_submodules"],
                blocking_untracked=info.get("blocking_untracked", []),
                ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                lane_owner=info.get("lane_owner"),
                content_on_main=True,
                content_on_main_by="ancestor",
            )
        return WorktreeStatus(
            path=wt_path,
            branch=info["branch"],
            is_current=False,
            pr_state=None,
            pr_number=None,
            pr_url=None,
            ahead_count=info["ahead_count"],
            has_source_dirty=info["has_source_dirty"],
            untracked_paths=info["untracked"],
            decision="REMOVE",
            refusal_reason=None,
            has_submodules=info["has_submodules"],
            blocking_untracked=info.get("blocking_untracked", []),
            ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
            lane_owner=info.get("lane_owner"),
            content_on_main=True,
            content_on_main_by="ancestor",
        )

    # Predicat 6 (#20067) : contenu deja integre a main **par patch-id**.
    # Le predicat 5 teste l'ascendance ; il est structurellement aveugle au
    # squash-merge suivi de la suppression de la branche -- la tete n'est
    # alors atteignable depuis aucun ref distant, donc sa jambe
    # « tete atteignable » est fausse par construction, quelle que soit la
    # realite du contenu. `git cherry` compare les *patch-id*, ce qui voit
    # ce cas.
    #
    # Fail-CLOSED, et c'est le point : `minus > 0` garantit qu'il y a un
    # commit a comparer (un worktree vide n'ouvre pas le retrait), et
    # `plus == 0` exige que **tous** les patchs soient en amont -- un seul
    # `+` disqualifie. Mesure du 2026-10-09 : 6 franchissent sur 31 refuses
    # de la classe, 25 restent refuses.
    #
    # Meme fenetre « agent vivant » que le predicat 5 (#18494) : le critere
    # est un critere de CONTENU, pas d'ACTIVITE, et un agent vivant
    # traverse necessairement l'etat « worktree propre, branche sans commit
    # propre ». Comme le predicat 5, ce predicat est **branche-only** : un
    # HEAD detache releve de `detached_head_is_on_main` (#17684).
    if info["branch"]:
        leg = None
        cherry = content_delivered_by_patch_id(wt_path)
        if cherry is not None and cherry[0] > 0 and cherry[1] == 0:
            leg = "patch_id"
        else:
            # Jambe elargie (#20067, reserve Hermes du 09/10) : la precedente
            # ne voit qu'un squash a **un seul** commit, et rend `plus == N`
            # sur une branche a N commits squashee. Elle n'est tentee que
            # lorsqu'il reste quelque chose a trancher, donc son cout ne
            # s'ajoute pas au chemin ou la jambe per-commit decide deja.
            branch_cherry = content_delivered_by_branch_patch_id(wt_path)
            if (branch_cherry is not None
                    and branch_cherry[0] > 0 and branch_cherry[1] == 0):
                leg = "branch_patch_id"
        if leg is not None:
            age_h = recent_activity_age_hours(wt_path)
            if age_h < activity_window_h:
                return WorktreeStatus(
                    path=wt_path,
                    branch=info["branch"],
                    is_current=False,
                    pr_state=None,
                    pr_number=None,
                    pr_url=None,
                    ahead_count=info["ahead_count"],
                    has_source_dirty=info["has_source_dirty"],
                    untracked_paths=info["untracked"],
                    decision="REFUSE",
                    refusal_reason=f"recent_activity:{age_h:.1f}h",
                    has_submodules=info["has_submodules"],
                    blocking_untracked=info.get("blocking_untracked", []),
                    ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                    lane_owner=info.get("lane_owner"),
                    content_on_main=True,
                    content_on_main_by=leg,
                )
            return WorktreeStatus(
                path=wt_path,
                branch=info["branch"],
                is_current=False,
                pr_state=None,
                pr_number=None,
                pr_url=None,
                ahead_count=info["ahead_count"],
                has_source_dirty=info["has_source_dirty"],
                untracked_paths=info["untracked"],
                decision="REMOVE",
                refusal_reason=None,
                has_submodules=info["has_submodules"],
                blocking_untracked=info.get("blocking_untracked", []),
                ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                lane_owner=info.get("lane_owner"),
                content_on_main=True,
                content_on_main_by=leg,
            )

    # Predicat 7 (#26805) : contenu deja preserve par la BRANCHE DISTANTE.
    #
    # Une branche entierement poussee, dont le tip distant est exactement la
    # tete locale, n'a plus rien a preserver dans ce worktree :
    # `git worktree remove` ne supprime NI la branche locale NI la branche
    # distante. La classe `no_pr_match` confondait ce cas avec une branche
    # jamais poussee -- la seule copie du travail -- et refusait la
    # premiere a perpetuite (mesure po-2024 : 33 refus `no_pr_match` sur
    # 92 worktrees, dont beaucoup dans ce cas).
    #
    # Fail-CLOSED : les cinq conditions de l'issue (#26805) sont exigees
    # toutes les cinq -- branche sur le distant, tip distant EQUAL a la tete
    # locale, worktree propre (les predicats 2a/2b ont deja rendu REFUSE
    # au-dessus), aucune activite dans la fenetre, et jamais le worktree
    # courant (traite en SKIP_CURRENT plus haut). Une seule condition
    # manquante -> le refus terminal est conserve.
    if info["branch"] and gh_unavailable_reason is None:
        local_head = _local_head_sha(wt_path)
        if local_head:
            preserved = content_preserved_on_origin_branch(
                wt_path, info["branch"], local_head, gh_unavailable_reason,
            )
            if preserved is True:
                age_h = recent_activity_age_hours(wt_path)
                if age_h < activity_window_h:
                    # Meme fenetre « agent vivant » que les predicats 5 et 6
                    # (#18494) : le critere est un critere de CONTENU, pas
                    # d'ACTIVITE, et un agent vivant traverse necessairement
                    # l'etat « worktree propre, branche sans commit propre ».
                    return WorktreeStatus(
                        path=wt_path,
                        branch=info["branch"],
                        is_current=False,
                        pr_state=None,
                        pr_number=None,
                        pr_url=None,
                        ahead_count=info["ahead_count"],
                        has_source_dirty=info["has_source_dirty"],
                        untracked_paths=info["untracked"],
                        decision="REFUSE",
                        refusal_reason=f"recent_activity:{age_h:.1f}h",
                        has_submodules=info["has_submodules"],
                        blocking_untracked=info.get("blocking_untracked", []),
                        ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                        lane_owner=info.get("lane_owner"),
                        content_preserved_by="origin_branch",
                    )
                return WorktreeStatus(
                    path=wt_path,
                    branch=info["branch"],
                    is_current=False,
                    pr_state=None,
                    pr_number=None,
                    pr_url=None,
                    ahead_count=info["ahead_count"],
                    has_source_dirty=info["has_source_dirty"],
                    untracked_paths=info["untracked"],
                    decision="REMOVE",
                    refusal_reason=None,
                    has_submodules=info["has_submodules"],
                    blocking_untracked=info.get("blocking_untracked", []),
                    ignored_extra=info.get("ignored_extra", []),
            ignored_cache=info.get("ignored_cache", []),
                    lane_owner=info.get("lane_owner"),
                    content_preserved_by="origin_branch",
                )

    # Pas de PR trouvee : HEAD detaché sans correspondance, ou branche
    # non pushée qu'on ne peut pas relier. REFUSE conservatrice.
    # #21753 : en mode degrade, ce refus ne dit pas « pas de PR » (non
    # mesure) mais « non verifiable faute de gh » -- la classe
    # no_gh_unverifiable est aggree comme les autres au breakdown.
    if gh_unavailable_reason is not None:
        final_reason = "no_gh_unverifiable"
    else:
        final_reason = "no_pr_match" if info["branch"] else "detached_no_match"
    return WorktreeStatus(
        path=wt_path,
        branch=info["branch"],
        is_current=False,
        pr_state=None,
        pr_number=None,
        pr_url=None,
        ahead_count=info["ahead_count"],
        has_source_dirty=info["has_source_dirty"],
        untracked_paths=info["untracked"],
        decision="REFUSE",
        refusal_reason=final_reason,
        has_submodules=info["has_submodules"],
        blocking_untracked=info.get("blocking_untracked", []),
        ignored_extra=info.get("ignored_extra", []),
        lane_owner=info.get("lane_owner"),
    )


def organ_identity() -> dict:
    """Identite du code et de la ferme qui ont produit ce rapport (#14195).

    Le rapport JSON portait les DECISIONS (refus, retraits) mais pas
    l'IDENTITE de ce qui les a prises : ni la version du script, ni la ferme
    reellement scannee, ni l'instant de la passe. Une occurrence de
    recycle-rate sur une autre ferme etait donc INDECIDABLE (« quelle
    version a tourne ? », « quelle ferme ? ») : le rapport ne pouvait pas
    repondre, et l'on reconstituait l'histoire depuis le journal d'une
    tache planifiee (nuit du 2026-11-25 sur ai-01 -- 182 worktrees, 102
    verrous, 0 retrait applique, cause non attribuable).

    Purement additif : aucun critere de retrait n'est modifie, aucune
    decision n'est prise sur la base de ces champs. Le sha256 identifie le
    CODE reellement execute (le fichier peut differer du checkout courant
    quand une tache planifiee vise une copie stale).

    `repo_root` est la ferme SCANEE (celle que `current_repo_root()`
    resout), distincte de `script_path` (l'emplacement du code) : une
    copie unique du script scannant plusieurs fermes rend les deux
    distincts -- c'est precisement le cas qui a rendu l'occurrence
    indecidable.
    """
    script_path = Path(__file__).resolve()
    try:
        script_sha256 = hashlib.sha256(script_path.read_bytes()).hexdigest()
    except OSError:
        script_sha256 = None
    try:
        repo_root = current_repo_root()
    except Exception:
        repo_root = None
    return {
        "script_path": str(script_path),
        "script_sha256": script_sha256,
        "repo_root": repo_root,
        "python": sys.version.split()[0],
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }


def locks_summary(statuses: list) -> list[dict]:
    """Les verrous vus pendant le scan, nommes un par un (#14195).

    Un worktree verrouille refuse le retrait ; l'organe ne le dit que
    par le COMPTE de refus, sans nommer le verrouille ni sa forme. Sur la
    ferme d'ai-01, 102 verrous (86 par un pid mort, 15 par un pid vivant)
    n'etaient lisibles que dans le log d'une tache planifiee -- et la
    ligne de log ne portait ni la forme du verrou ni la decision prise.

    Chaque entree nomme : le chemin, la classe du verrou
    (`agent` / `optout` / `unclassified`), le pid capture, la decision
    rendue et le motif de refus. Le champ `reason` porte la raison brute
    lue au porcelain -- c'est elle qui permet de rejouer la
    classification a la main quand une occurrence reste inexpliquee.

    Liste vide = aucun verrou vu. Un champ absent se lirait « non
    mesure » : le bloc est donc TOUJOURS present.
    """
    out: list[dict] = []
    for s in statuses:
        if s.locked_reason is None:
            continue
        out.append({
            "path": s.path,
            "lock_class": s.lock_class,
            "lock_pid": s.lock_pid,
            "decision": s.decision,
            "refusal_reason": s.refusal_reason,
            "dead_lock_unlocked": s.dead_lock_unlocked,
            "reason": s.locked_reason,
        })
    return out


def list_worktrees() -> list[dict]:
    """Retourne les worktrees sous forme [{path, head_sha, locked_reason?}, ...].

    v1.3 : la ligne porcelain `locked <raison>` est captee telle quelle dans
    `locked_reason` (chaine vide pour un verrou sans raison). La
    classification agent/opt-out se fait dans `enforce_lock_policy`, pas ici.
    """
    proc = run_git(current_repo_root(), "worktree", "list", "--porcelain", check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"git worktree list failed: {proc.stderr.strip()}")
    out: list[dict] = []
    cur: dict = {}
    for line in proc.stdout.splitlines():
        if line.startswith("worktree "):
            if cur:
                out.append(cur)
            cur = {"path": line[len("worktree "):].strip()}
        elif line.startswith("HEAD "):
            cur["head_sha"] = line[len("HEAD "):].strip()
        elif line.startswith("branch "):
            cur["branch"] = line[len("branch "):].strip()
        elif line.startswith("locked"):
            cur["locked_reason"] = line[len("locked"):].strip()
    if cur:
        out.append(cur)
    return out


def is_link_like(p: Path) -> bool:
    """True pour un lien symbolique ET pour une jonction Windows (#20007).

    `Path.is_symlink()` ne reconnaît que les liens de type *name surrogate* :
    une jonction NTFS (reparse point `IO_REPARSE_TAG_MOUNT_POINT`, le geste
    courant pour partager un `node_modules` ou un cache entre worktrees) rend
    **False** sur les trois voies (`is_symlink`, `os.path.islink`,
    `S_ISLNK(st_mode)`) alors qu'elle porte bien
    `FILE_ATTRIBUTE_REPARSE_POINT`. Mesuré sur une jonction `mklink /J` :
    `st_file_attributes == 0x410` (reparse point + directory).

    Conséquence de l'aveuglement : la cible tombait dans la branche
    `is_dir()`, où `shutil.rmtree` lève « Cannot call rmtree on a symbolic
    link » — un `OSError` avalé par `ignore_errors=True`. L'artefact n'était
    donc ni retiré ni listé, et le `git worktree remove` qui suit échouait
    sur l'untracked restant : le rapport annonçait REMOVE pour un `--apply`
    qui ne pouvait pas aboutir (#14619, même classe que l'incident jonctions
    po-2023 c.525).

    `os.unlink` retire une jonction sans suivre sa cible (mesuré : la cible
    et son contenu survivent), donc le geste de la branche lien convient aux
    deux formes — seul le prédicat devait changer.

    Le repli `False` couvre les plateformes sans `st_file_attributes`
    (POSIX) et un `lstat` impossible : on retombe alors sur le comportement
    d'avant, jamais sur une suppression.
    """
    if p.is_symlink():
        return True
    try:
        attrs = os.lstat(p).st_file_attributes
    except (OSError, AttributeError):
        return False
    return bool(attrs & stat.FILE_ATTRIBUTE_REPARSE_POINT)


class LienIgnoreRefuse(Exception):
    """Un lien ignore n'a pas pu etre detache sans risque (#29365).

    Motif nomme : `reparse_point:<chemin> -> <cause>`. L'appelant REFUSE
    alors le retrait -- preserver avant de deplacer.
    """

    def __init__(self, motif: str):
        super().__init__(motif)
        self.motif = motif


def _detach_link(target: Path) -> bool:
    """Detache un LIEN (jonction NTFS / lien symbolique) sans sa cible.

    `Path.unlink()` passe par `os.unlink`, qui sur Windows sait retirer un
    reparse point de repertoire (#20007). Le repli `os.rmdir` couvre le
    cas ou `unlink` refuse -- `RemoveDirectory` sur une jonction retire le
    LIEN, jamais la cible : les deux gestes sont equivalents sur ce plan.
    """
    try:
        target.unlink()
        return True
    except OSError:
        pass
    try:
        os.rmdir(target)
        return True
    except OSError:
        return False


def _entrees_de(dossier: Path) -> Optional[int]:
    """Le nombre d'entrees DIRECTES d'un repertoire (None si illisible)."""
    try:
        return len(os.listdir(dossier))
    except OSError:
        return None


def unlink_ignored_links(wt: "WorktreeStatus") -> tuple[list[dict], list[str]]:
    """Detache les liens IGNORES d'un worktree AVANT son retrait (#29365).

    Une jonction NTFS (ou un lien symbolique) **ignoree** n'est PAS un
    chemin non suivi : l'organe la voit dans le porcelain (`!!`) mais la
    laisse en place, et `git worktree remove` -- nu, sans `--force` --
    SUIT le lien en effacant le repertoire recursivement : sa CIBLE est
    alors videe, en silence (mesure : rc 0, stderr vide, cible a 0 entree
    apres le retrait ; issue #29365, mesuree par po-2023 sur la ferme
    `claudish`).

    Le geste est celui de #20007 : `unlink` detache le LIEN, jamais
    `rmtree` -- la cible n'est pas touchee. Apres chaque detachement, la
    cible est VERIFIEE : elle doit exister et n'avoir perdu aucune entree.
    Si elle a disparu ou a change, le retrait est REFUSE (fail-closed,
    motif nomme `reparse_point:<chemin> -> <cible>`) -- preserver avant
    de deplacer.

    Les candidats sont les DEUX registres de gitignores : `ignored_extra`
    (les non-cache, affiches au rapport) et `ignored_cache` (les artefacts
    de cache, `node_modules/` en tete -- invisibles au rapport mais
    precisement ceux qui portent les jonctions en pratique).

    Rend `(liens, refus)` : `liens` liste les liens detaches
    (`{chemin, cible, entrees_avant}`) pour la verification d'apres
    retrait ; `refus` liste les motifs nommes des refus.
    """
    liens: list[dict] = []
    refus: list[str] = []
    root = Path(wt.path)
    candidats = list(wt.ignored_extra) + list(wt.ignored_cache)
    for rel in candidats:
        target = root / rel.rstrip("/\\")
        if not is_link_like(target):
            continue
        try:
            cible = target.resolve()
        except OSError:
            cible = None
        avant = _entrees_de(cible) if cible is not None else None
        if not _detach_link(target):
            refus.append(f"reparse_point:{rel} -> detachement-impossible")
            continue
        # La cible doit SURVIVRE au detachement : c'est elle qu'on protege.
        if cible is None or not cible.exists():
            refus.append(f"reparse_point:{rel} -> cible-absente")
            continue
        apres = _entrees_de(cible)
        if avant is not None and apres is not None and apres < avant:
            refus.append(f"reparse_point:{rel} -> cible-amputee:{avant}->{apres}")
            continue
        liens.append({"chemin": rel, "cible": str(cible), "entrees_avant": avant})
    return liens, refus


def verifier_cible_lien(liens: list[dict]) -> list[str]:
    """Verifie qu'apres le retrait les cibles des liens sont INTACTES.

    Le retrait ne doit avoir touche que le LIEN : si une cible a perdu une
    entree, le geste a suivi le lien et vide la cible -- c'est le defecto
    que #29365 decrit. On le signale par un motif nomme (l'appelant le
    rend visible), jamais par un silence.
    """
    motifs: list[str] = []
    for lien in liens:
        cible = Path(lien["cible"])
        avant = lien.get("entrees_avant")
        if not cible.exists():
            motifs.append(f"reparse_point:{lien['chemin']} -> cible-absente")
            continue
        apres = _entrees_de(cible)
        if avant is not None and apres is not None and apres < avant:
            motifs.append(
                f"reparse_point:{lien['chemin']} -> cible-amputee:{avant}->{apres}"
            )
    return motifs


def clean_tolerated_artifacts(wt: WorktreeStatus) -> list[str]:
    """Supprime les SEULS artefacts tolérés du worktree, avant retrait.

    #14619 : la liste tolérée encode déjà le jugement « ces fichiers ne
    valent rien » (caches, logs BG, résultats). `git worktree remove` sans
    --force refuse sur TOUT fichier non suivi, toléré ou non : sans ce
    nettoyage, un worktree classé REMOVE pour artefacts seulement ne peut
    jamais être retiré (removable n'est alors pas une prévision de applied).

    Garde-fous :
    - seuls les chemins untracked qui matchent la liste tolérée sont visés ;
    - chaque cible doit résoudre DANS le worktree (défense en profondeur
      contre une entrée porcelain inattendue) ;
    - les liens symboliques ET les jonctions Windows partent par `unlink`,
      jamais par `rmtree`, qui lève sur les deux (`is_link_like`, #20007) ;
    - jamais de `--force` : le retrait reste `git worktree remove` nu. Si un
      résidu hors liste survient entre le diagnostic et l'apply, git refuse
      et le statut FAILED rend la cause (fail-closed).

    #29365 : les liens IGNORES sont eux aussi traities ici. Un lien ignore
    (`node_modules/`) n'est pas un untracked : il sort en `!!`, l'organe le
    connait, et le retrait -- `git worktree remove`, nu -- le SUIT en
    effaçant le répertoire récursivement : sa CIBLE part vide, rc 0, aucun
    stderr. Le lien est donc détaché AVANT le retrait, et sa cible est
    vérifiée ; si elle n'est pas intacte, `LienIgnoreRefuse` est levée et
    l'appelant REFUSE le retrait (fail-closed, motif nommé).
    """
    removed: list[str] = []
    root = Path(wt.path)
    try:
        root_resolved = root.resolve()
    except OSError:
        return removed
    for rel in wt.untracked_paths:
        if not is_untracked_artifact(rel):
            continue
        target = root / rel.rstrip("/\\")
        try:
            if not target.resolve().is_relative_to(root_resolved):
                continue
        except OSError:
            continue
        if is_link_like(target):
            # rmtree sur un lien symbolique -- ou sur une jonction Windows --
            # leve OSError ; unlink est le geste correct et ne touche pas la
            # cible (cf is_link_like, #20007).
            try:
                target.unlink()
                removed.append(rel)
            except OSError:
                continue
        elif target.is_dir():
            shutil.rmtree(target, ignore_errors=True)
            if not target.exists():
                removed.append(rel)
        elif target.exists():
            try:
                target.unlink()
                removed.append(rel)
            except OSError:
                continue
    # #29365 : les liens IGNORES, eux, ne passent pas par `untracked_paths`.
    liens, refus = unlink_ignored_links(wt)
    if refus:
        raise LienIgnoreRefuse(refus[0])
    removed.extend(lien["chemin"] for lien in liens)
    return removed


def archive_worktree_head(
    wt: "WorktreeStatus", quarantine_root: Path, dest_name: str,
    repo_root: Optional[str] = None,
    basis: str = PR_OPEN_ARCHIVE_BASIS,
) -> tuple[bool, str, Optional[dict]]:
    """Archive le HEAD d'un worktree a PR OPEN expiree, AVANT son retrait.

    `--max-pr-open-days` retire un worktree dont la PR est encore OPEN : ce
    que `basis` (defaut : `origin/main`) ne porte pas deja de sa tete est
    capture en `git bundle` INCREMENTAL (`basis..<tete>`), plus un MANIFEST
    date, sous `quarantine_root/pr_open_archive/<dest_name>/`. Retourne
    (ok, message, infos) ; un echec est renvoye (False, raison nommee) et
    l'APPLY retire PAS le worktree -- on n'archive pas a demi. Le sous-
    repertoire `pr_open_archive/` est distinct de la quarantaine de
    sous-modules (ses entrees s'achevent par `-{wt.name}`) et la purge ne
    l'emporte pas.

    Fail-closed, dans l'ordre : meme garde de racine que la voie sous-modules
    (`quarantine_root_refusal` -- une racine DANS le depot hebergeur ou DANS
    le worktree retire rangerait l'archive dans un arbre qu'on supprime, et
    dans le worktree rendrait son propre retrait impossible) ; racine qui
    n'est pas une racine de l'organe (`quarantine_root_ownership_refusal` --
    TOUTE racine preexistante SANS marqueur est refusee, vide ou non : y
    poser le marqueur la declarerait purgeable, et une purge ulterieure
    retirerait ses enfants, qui ne sont pas les notres) ; racine que cet
    appel ne peut pas creer lui-meme (`claim_quarantine_root` -- le
    marqueur y est pose EN PREMIER, avant tout contenu, et une racine nee
    entre le controle et la creation n'est pas adoptee) ; base
    irresolvable -> refus (jamais le repli sur un bundle complet) ; tete
    incluse dans la base -> MANIFEST seul, `git bundle` refusant une plage
    vide ; bundle non verifie -> refus, et le residu de la destination est
    retire (il ne contient rien que le worktree ne porte encore).
    """
    refusal = quarantine_root_refusal(quarantine_root, repo_root, wt.path)
    if refusal is not None:
        return False, refusal, None
    ownership = quarantine_root_ownership_refusal(quarantine_root)
    if ownership is not None:
        return False, ownership, None
    claimed = claim_quarantine_root(quarantine_root)
    if claimed is not None:
        return False, claimed, None
    sub_root = quarantine_root / PR_OPEN_ARCHIVE_SUBDIR
    dest = sub_root / dest_name
    try:
        sub_root.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            return False, "archive-destination-exists", None
        dest.mkdir(parents=True)
    except OSError as exc:
        return False, f"archive-dir-failed:{exc}", None
    head_ref = wt.branch if wt.branch else "HEAD"
    head_sha = _local_head_sha(wt.path) or "unknown"

    def _abandon(reason: str) -> tuple[bool, str, None]:
        try:
            _rmtree_readonly_tolerant(dest)
        except OSError as exc:
            return False, f"{reason} (residu: {dest}: {exc})", None
        return False, reason, None

    basis_proc = run_git(
        wt.path, "rev-parse", "--verify", "--quiet", f"{basis}^{{commit}}",
        check=False,
    )
    if basis_proc.returncode != 0:
        return _abandon(f"archive-basis-unresolvable:{basis}")
    basis_sha = basis_proc.stdout.strip()
    count_proc = run_git(
        wt.path, "rev-list", "--count", f"{basis}..{head_ref}", check=False,
    )
    if count_proc.returncode != 0:
        return _abandon(
            f"archive-range-failed:{count_proc.stderr.strip()[:120]}")
    try:
        outside = int(count_proc.stdout.strip() or "0")
    except ValueError:
        return _abandon("archive-range-unreadable")
    bundle: Optional[Path] = None
    if outside > 0:
        bundle = dest / "head.bundle"
        bproc = run_git(
            wt.path, "bundle", "create", str(bundle),
            f"{basis}..{head_ref}", check=False,
        )
        if bproc.returncode != 0:
            return _abandon(f"bundle-failed:{bproc.stderr.strip()[:120]}")
        vproc = run_git(
            wt.path, "bundle", "verify", str(bundle), check=False,
        )
        if vproc.returncode != 0:
            return _abandon(f"bundle-unverified:{vproc.stderr.strip()[:120]}")
    manifest = (
        f"worktree: {wt.path}\n"
        f"branch: {wt.branch}\n"
        f"pr: #{wt.pr_number}\n"
        f"pr_state: {wt.pr_state}\n"
        f"head_sha: {head_sha}\n"
        f"pr_open_age_days: {wt.pr_open_age_days}\n"
        f"basis: {basis}@{basis_sha}\n"
        f"commits_outside_basis: {outside}\n"
        f"bundle: {bundle.name if bundle else 'none (tete incluse dans la base)'}\n"
        f"restore: git bundle list-heads <bundle>, puis git fetch <bundle> "
        f"<ref> (prerequis : {basis})\n"
        f"archived_at: "
        f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\n"
        f"reason: pr_open_expired (--max-pr-open-days)\n"
    )
    try:
        (dest / "MANIFEST.txt").write_text(manifest, encoding="utf-8")
    except OSError as exc:
        # Le bundle est bon : on le GARDE, le MANIFEST manque.
        return False, f"manifest-failed:{exc}", None
    return True, "", {
        "dest": str(dest),
        "bundle": str(bundle) if bundle else None,
        "basis_sha": basis_sha,
        "commits_outside_basis": outside,
    }


def reverify_detached_optin(wt: WorktreeStatus,
                           min_age_days: Optional[float] = None) -> tuple[bool, str]:
    """Relit la preuve d'un retrait `detached_optin` (#14195).

    La classification a etabli qu'un worktree detache, propre, d'activite
    assez ancienne, ne detient rien qui ne soit deja sur `origin/main`.
    Au moment du retrait, la preuve est **relue** : l'etat mesure peut
    avoir change entre le diagnostic et l'apply (un pair a repris le poste,
    une edition est apparue, `origin/main` a recule). Un retrait fondee sur
    une preuve perimee n'est pas un retrait : c'est une perte.

    Trois lectures, toutes locales :
    - le worktree est **toujours detache** (HEAD nominalement attache = une
      branche a ete creee entre-temps : le dossier n'est plus le meme) ;
    - HEAD est **toujours un ancetre** de `origin/main` (le contenu est
      toujours livre) ;
    - l'arbre est **toujours propre** (rien de nouveau n'a ete ecrit) ;
    - l'activite est **toujours plus vieille** que le seuil.

    Retourne (ok, raison) ; `ok=False` empeche le retrait.
    """
    head = run_git(wt.path, "rev-parse", "--abbrev-ref", "HEAD", check=False)
    if head.returncode != 0 or head.stdout.strip() != "HEAD":
        return False, f"HEAD n'est plus detache ({head.stdout.strip() or head.stderr.strip()})"
    if not head_is_ancestor_of_main(wt.path):
        return False, "HEAD n'est plus un ancetre de origin/main"
    status = run_git(wt.path, "status", "--porcelain", check=False)
    if status.returncode != 0:
        return False, f"etat du worktree illisible : {status.stderr.strip()[:200]}"
    if status.stdout.strip():
        return False, "le worktree n'est plus propre"
    age_h = recent_activity_age_hours(wt.path)
    if min_age_days is None:
        min_age_days = wt.detached_min_age_days
    min_age_h = max(0.0, min_age_days) * 24.0
    if age_h < min_age_h:
        return False, f"activite recente ({age_h:.1f}h) sous le seuil"
    return True, ""


def apply_removal(wt: WorktreeStatus) -> tuple[bool, str]:
    """Tente `git worktree remove`. Retourne (success, stderr).

    `--force` est reserve aux enregistrements morts (#14195) : sans lui,
    git refuse de retirer un worktree dont l'arbre a disparu ("contains
    modified or untracked files"), et l'organe annoncerait un REMOVE qu'il
    ne peut pas executer. Pour tout autre worktree, l'absence de `--force`
    reste le garde-fou : c'est git qui refuse en dernier ressort si la
    classification s'est trompee.

    Effet de bord assume d'un `unlock` reussi suivi d'un `remove` echoue :
    le worktree survit deverrouille jusqu'au balayage suivant. On ne le
    re-verrouille pas, parce que le verrou qu'on vient de lever appartenait
    a un agent au pid MORT (`dead_lock_unlocked` n'est jamais vrai
    autrement) -- aucun processus vivant ne perd sa protection -- et parce
    que l'etat laisse est exactement l'entree du retrait legitime : la
    classification suivante le relit REMOVE-ready deverrouille et rejoue le
    `remove`. Re-verrouiller ajouterait un second geste dont l'echec
    laisserait de toute facon le meme etat final.
    """
    if wt.dead_lock_unlocked:
        # v1.3 : lock d'agent a pid mort sur un worktree REMOVE-ready. Le
        # protocole exige l'unlock NOMME -- jamais `remove -f -f` pour
        # forcer le passage. Un unlock qui echoue arrete AVANT le remove :
        # git refuserait de toute facon, autant le dire avec son stderr.
        unlock = run_git(
            _repo_root_for_worktree(wt.path),
            "worktree", "unlock", wt.path, check=False,
        )
        if unlock.returncode != 0:
            return False, unlock.stderr.strip()
    args = ["worktree", "remove"]
    if wt.dead_registration:
        args.append("--force")
    args.append(wt.path)
    if wt.content_on_main_by == "detached_optin":
        # Preuve RELUE juste avant le geste (decision du coordinateur du
        # 2026-12-01) : l'etat mesure au diagnostic peut avoir change.
        ok, why = reverify_detached_optin(wt)
        if not ok:
            return False, f"preuve relue, retrait refuse : {why}"
    proc = run_git(_repo_root_for_worktree(wt.path), *args, check=False)
    if proc.returncode == 0:
        return True, ""
    return False, proc.stderr.strip()


def render_text(
    statuses: list[WorktreeStatus],
    dry_run: bool,
    apply_results: Optional[list[dict]] = None,
    gh_unavailable_reason: Optional[str] = None,
) -> str:
    """Rendu texte canonique (lisible humain) (#14476).

    `apply_results` est la liste exacte retournee par `apply_removal` :
    `[{path, branch, pr_number, applied, stderr}, ...]`. En mode `--apply`,
    on imprime `REMOVED` UNIQUEMENT pour les entrees dont `applied=True`.
    Si `git worktree remove` a echoue (worktree sale par exemple), on
    imprime `FAILED` avec le stderr -- c'est lisible, factuel, et JAMAIS
    mensonger sur ce qui a effectivement quitte le disque.

    `gh_unavailable_reason` (#21753) : quand la sonde d'identite gh a
    echoue, la premiere ligne est une banniere explicite -- une passe
    degradee ne doit JAMAIS se lire comme un constat de PRs ouvertes.
    """
    # Indexation par path pour une reconciliation O(1)
    applied_by_path = {}
    if apply_results is not None:
        for r in apply_results:
            applied_by_path[r["path"]] = r

    lines: list[str] = []
    if gh_unavailable_reason is not None:
        degraded_n = sum(
            1 for s in statuses
            if s.refusal_reason == "no_gh_unverifiable"
        )
        lines.append(
            f"gh unavailable on this seat — PR lookups skipped, "
            f"{degraded_n} worktrees in degraded mode "
            f"({gh_unavailable_reason})"
        )
    counts = {
        "REMOVE": 0, "REFUSE": 0, "SKIP_CURRENT": 0, "FAILED": 0,
        "DEFERRED": 0,
    }
    for s in statuses:
        counts[s.decision] = counts.get(s.decision, 0) + 1
        branch_part = f"branch={s.branch}" if s.branch else "no_branch"
        # Gitignores non-cache signales (#14509) : informatifs, jamais
        # bloquants pour la DECISION (git les ignore aussi lors du retrait).
        # PREMISSE CORRECTEE (#29365) : « git les ignore » est vrai pour le
        # REFUS de git, faux pour sa SUPPRESSION -- le retrait efface le
        # repertoire recursivement et SUIT un lien ignore, vidant sa cible.
        # Un lien ignore est donc detache avant le retrait
        # (`unlink_ignored_links`) ; l'information seule ne suffit plus.
        ignored_part = ""
        if s.ignored_extra:
            shown = ", ".join(s.ignored_extra[:3])
            if len(s.ignored_extra) > 3:
                shown += ", ..."
            ignored_part = f"  ignored={shown}"
        if s.decision == "REMOVE":
            pr_part = (
                f"pr=#{s.pr_number}({s.pr_state})"
                if s.pr_state and s.pr_number else ""
            )
            if not pr_part and s.content_on_main:
                # #20067 : dire *quelle jambe* a franchi la garde. Les deux
                # preuves ne sont pas equivalentes -- une ascendance et un
                # patch-id sont deux faits distincts, et un lecteur qui les
                # confond lit un squash-merge comme une ascendance.
                leg = s.content_on_main_by or "?"
                pr_part = f"content_on_main({leg})"
            if not pr_part and s.content_preserved_by:
                # #26805 : la preservation ne vient pas de main mais de la
                # branche distante. Le dire, c'est distinguer « retire parce
                # que main contient deja le contenu » de « retire parce que
                # origin contient deja le contenu ».
                pr_part = f"preserved_on_origin({s.content_preserved_by})"
            # v1.3 : suffixe de visibilite quand le retrait passera par un
            # deverrouillage (lock d'agent a pid mort).
            lock_part = (
                f"  dead_lock_unlocked(pid={s.lock_pid})"
                if s.dead_lock_unlocked else ""
            )
            # #DISK 26/11 : un retrait de ce type depose une archive de la
            # tete. Le lecteur doit le voir sur la ligne, pas seulement dans
            # le JSON -- c'est ce qui distingue un retrait reversible d'une
            # suppression.
            arch_part = (
                f"  archive=pr_open({s.pr_open_age_days}j)"
                if s.pr_open_archived else ""
            )
            if dry_run:
                lines.append(
                    f"WOULD REMOVE {s.path}  {branch_part}  {pr_part}"
                    f"{arch_part}{ignored_part}{lock_part}".rstrip()
                )
            else:
                # Mode --apply : vraie realite du disque.
                result = applied_by_path.get(s.path)
                if result is None or result.get("applied"):
                    lines.append(
                        f"REMOVED     {s.path}  {branch_part}  {pr_part}"
                        f"{arch_part}{ignored_part}{lock_part}".rstrip()
                    )
                elif (result.get("stderr") or "").startswith(
                        "max-removals-reached:"):
                    # #DISK 28/11 : `--max-removals N` a borne la passe a N
                    # retraits ; ce verdict REMOVE est au-dela de la borne.
                    # Ni retire ni un echec : il reste en place pour la passe
                    # suivante. DEFERRED est une etiquette a part -- le compte
                    # FAILED (echec d'application reel) reste propre.
                    lines.append(
                        f"DEFERRED    {s.path}  {branch_part}  {pr_part}"
                        f"{ignored_part}  max-removals-reached"
                    )
                    counts["DEFERRED"] = counts.get("DEFERRED", 0) + 1
                else:
                    # `git worktree remove` a echoue : on dit FAILED + cause.
                    # Counts['FAILED'] n'est pas une decision de WorktreeStatus,
                    # c'est un evenement d'application ; ne s'ajoute pas a
                    # refused qui reste REFUSE semantique.
                    stderr = result.get("stderr") or "unknown error"
                    lines.append(
                        f"FAILED      {s.path}  {branch_part}  {pr_part}"
                        f"{ignored_part}  apply_error={stderr[:120]}"
                    )
                    counts["FAILED"] = counts.get("FAILED", 0) + 1
        elif s.decision == "REFUSE":
            # Attribution lane (#3895) quand le marqueur .lane-owner existe.
            lane_part = f"  lane={s.lane_owner}" if s.lane_owner else ""
            lines.append(
                f"REFUSE      {s.path}  {branch_part}  reason={s.refusal_reason}"
                f"{lane_part}{ignored_part}"
            )
        elif s.decision == "SKIP_CURRENT":
            lines.append(f"SKIP        {s.path}  reason=current_worktree")
    lines.append("---")
    summary = (
        f"total={len(statuses)}  "
        f"removable={counts.get('REMOVE', 0)}  "
        f"refused={counts.get('REFUSE', 0)}  "
        f"failed={counts.get('FAILED', 0)}  "
        f"skipped={counts.get('SKIP_CURRENT', 0)}"
    )
    # Le terme deferred n'apparait que quand la borne a deferre un verdict :
    # sans `--max-removals`, la ligne de resume est byte-identique a l'avant.
    if counts.get("DEFERRED"):
        summary += f"  deferred={counts['DEFERRED']}"
    lines.append(summary)
    # Decompte par classe de refus (#3895) : la donnee qui rend un taux de
    # refus actionnable (quelle classe domine, par lane attribuee).
    refused_classes = refusal_reason_breakdown(statuses)
    if refused_classes:
        lines.append(
            "refusals: "
            + "  ".join(f"{cls}={n}" for cls, n in refused_classes.items())
        )
    return "\n".join(lines)


# ----------------------------------------------------------------------------
# Observabilite des refus (#3895, roo-extensions)
# ----------------------------------------------------------------------------

def refusal_reason_breakdown(statuses: list) -> dict:
    """Compte les refus par CLASSE de raison (avant le ':' de detail).

    `unpushed_commits:2` et `untolerated_untracked:3` portent un detail
    variable par worktree ; seule la classe s'aggregate. Tri : compte
    decroissant puis cle alphabetique -- rendu texte stable, JSON
    deterministe (un meme etat rend toujours la meme sortie).
    """
    counts: dict = {}
    for s in statuses:
        if s.decision != "REFUSE" or not s.refusal_reason:
            continue
        cls = s.refusal_reason.split(":", 1)[0]
        counts[cls] = counts.get(cls, 0) + 1
    return dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))


def lane_refusal_breakdown(statuses: list) -> dict:
    """Refus attribues par lane (marqueur .lane-owner, #3895), meme tri.

    Les refus sans marqueur tombent dans ``unattributed`` : distinguer
    « lane X refuse 40 worktrees » de « 40 worktrees non revendiques » est
    precisement la question posee par le post-mortem po-2023.
    """
    counts: dict = {}
    for s in statuses:
        if s.decision != "REFUSE" or not s.refusal_reason:
            continue
        key = s.lane_owner or "unattributed"
        counts[key] = counts.get(key, 0) + 1
    return dict(sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))


def build_warn_line(statuses: list,
                    host: Optional[str] = None) -> Optional[str]:
    """Ligne [WARN] prete pour le dashboard workspace (#3895).

    La saturation par worktrees refuses est le signal qui a fait tomber
    po-2023 (27/09) : au-dela du seuil, la ligne agrege totals + classes
    dominantes + attribution lane (quand les marqueurs existent), prete a
    etre relevee telle quelle. Rend None si aucun refus (rien a signaler).

    Emise sur stderr par l'appelant : stdout reste le rapport (en --json il
    doit rester pur pour `json.loads`).
    """
    refused = sum(1 for s in statuses if s.decision == "REFUSE")
    if refused <= 0:
        return None
    host = host or os.environ.get("COMPUTERNAME") or "unknown-host"
    classes = refusal_reason_breakdown(statuses)
    top_classes = " ".join(f"{k}={v}" for k, v in list(classes.items())[:3])
    parts = [
        f"[WARN][prune-task] {host} refused={refused}/{len(statuses)}",
        f"top: {top_classes}",
    ]
    lanes = lane_refusal_breakdown(statuses)
    if lanes:
        top_lanes = " ".join(f"{k}={v}" for k, v in list(lanes.items())[:3])
        parts.append(f"lanes: {top_lanes}")
    return " — ".join(parts)


def _progress(enabled: bool, message: str) -> None:
    """Emet une ligne de progression sur stderr, immediatement (#23636).

    La progression ne passe JAMAIS par stdout : stdout porte le rapport
    JSON (mode `--json`) ou le rapport texte, que des tiers lisent
    programmatiquement. `flush=True` est indispensable -- sans lui, une
    sortie redirigee dans un fichier est bufferisee par blocs, et le
    defaut observe (silence de quart d'heure) revient.

    L'emission est OPT-IN (`--progress`) : le defaut reste muet, parce que
    le contrat de #3895 est « le dry-run interactif reste silencieux »
    (le refus est un rapport, la ligne d'alerte est elle seule opt-in).
    """
    if not enabled:
        return
    print(message, file=sys.stderr, flush=True)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    p.add_argument(
        "--apply",
        action="store_true",
        help="Applique les retraits. Dry-run par defaut.",
    )
    p.add_argument(
        "--json",
        action="store_true",
        help="Sortie JSON structuree (parallele au mode texte).",
    )
    p.add_argument(
        "--progress",
        action="store_true",
        help="Emet la progression au fil de l'eau sur stderr (#23636) : une "
             "ligne par worktree, pendant la passe. OPT-IN : le defaut reste "
             "muet (contrat #3895 -- le dry-run interactif ne parle que si "
             "on le demande). Sur un parc de ~100 worktrees (~15 min "
             "mesures), une passe silencieuse est indistinguable d'une passe "
             "bloquee : c'est ce silence que --progress supprime.",
    )
    p.add_argument(
        "--quiet",
        action="store_true",
        help="Force le silence, meme avec --progress (#23636).",
    )
    p.add_argument(
        "--path",
        default=None,
        help="Cible de l'analyse : cwd ET racine du scan (`git worktree "
             "list` + cle de cache). Doit vivre dans un depot git "
             "(Maintenance#64, multi-fermes). Default = CWD s'il est "
             "dans un repo, sinon le repo de ce script.",
    )
    p.add_argument(
        "--warn-threshold",
        type=int,
        default=None,
        metavar="N",
        help="Emet sur stderr une ligne [WARN][prune-task] prete a poster "
             "sur le dashboard workspace si refused > N (#3895). Desactive "
             "par defaut ; la tache planifiee passe 20.",
    )
    p.add_argument(
        "--activity-window-h",
        type=float,
        default=6.0,
        metavar="H",
        help="Fenetre « agent vivant » (#18494) : un worktree sans commit "
             "propre dont un marqueur d'activite (.lane-owner, a defaut "
             "mtime du dossier) est plus jeune que H heures est REFUSE "
             "(reason=recent_activity:<age>h) au lieu d'etre retire par "
             "content_on_main. Defaut 6.0.",
    )
    p.add_argument(
        "--quarantine-submodules",
        action="store_true",
        help="Decontamination par quarantaine (#21743) : un worktree "
             "MERGED a sous-modules peut etre retire SANS `--force` -- le "
             "`modules/` de son gitdir est deplace en quarantaine (les "
             "objets sont preserves, la preuve est faite au moment du "
             "deplacement). Opt-in : sans ce drapeau, le comportement "
             "mesure (REFUSE contains_submodules) est inchange.",
    )
    p.add_argument(
        "--quarantine-root",
        default=None,
        metavar="PATH",
        help="Racine de la quarantaine (#21743). Defaut = "
             "%%LOCALAPPDATA%%/CoursIA/prune_quarantine. Doit etre hors du "
             "depot et hors du worktree retire ; l'organe refuse sinon.",
    )
    p.add_argument(
        "--purge-quarantine",
        action="store_true",
        help="Purge la quarantaine et sort (#21743). Voie NOMMEE : une "
             "racine qui ne porte pas le marqueur de l'organe n'est pas "
             "purgee. Les archives pr_open_archive/ de --max-pr-open-days "
             "sont conservees et nommees dans `preserved`.",
    )
    p.add_argument(
        "--max-pr-open-days",
        type=int,
        default=None,
        metavar="N",
        help="Seuil d'age (en jours) au-dela duquel un worktree a PR OPEN "
             "sans activite recente est archive (ce que origin/main ne "
             "porte pas de sa tete : bundle incremental + MANIFEST dans la "
             "quarantaine) puis retire (#DISK Maintenance 26/11). Opt-in : "
             "sans ce drapeau, le comportement mesure (REFUSE pr_open) est "
             "inchange. Ne force JAMAIS le retrait et ne supprime JAMAIS la "
             "branche.",
    )
    p.add_argument(
        "--include-detached-on-main",
        action="store_true",
        help="Opt-in (#14195) : autorise le retrait d'un worktree DETACHE "
             "propre dont le HEAD est un ancetre de origin/main -- le "
             "refus historique `detached_on_main` (#17684) reste le "
             "comportement PAR DEFAUT. Exige un age minimal "
             "(`--min-age-days`) et une preuve relue au moment du retrait. "
             "N'ajoute PAS ce drapeau a la tache planifiee : une semaine de "
             "dry-run sans faux positif est un prerequis.",
    )
    p.add_argument(
        "--min-age-days",
        type=float,
        default=3.0,
        metavar="D",
        help="Age minimal (en jours) de l'activite recente d'un worktree "
             "detache pour que `--include-detached-on-main` autorise son "
             "retrait. L'activite est celle du marqueur `.lane-owner`, a "
             "defaut le mtime du dossier. Defaut 3.0.",
    )
    p.add_argument(
        "--max-removals",
        type=int,
        default=None,
        metavar="N",
        help="Borne la passe --apply a N retraits (#DISK Maintenance 28/11) : "
             "les N premiers verdicts REMOVE (dans l'ordre du rapport) sont "
             "retires, les suivants restent en place, signales "
             "max-removals-reached:N (DEFERRED). Rend la campagne de purge "
             "bornable en CLI (protocole 'lot <= 20') sans manipulation "
             "interne. Defaut None = retrait de tous les REMOVE, comportement "
             "inchange.",
    )
    args = p.parse_args()

    # #21743 : la decontamination par quarantaine est OPT-IN (un drapeau
    # dedie), jamais un effet de bord du `--apply`.
    quarantine_root = Path(args.quarantine_root) if args.quarantine_root \
        else default_quarantine_root()

    if args.purge_quarantine:
        # Voie de purge NOMMEE : la quarantaine doit pouvoir etre liberee,
        # sinon elle deplace le probleme de disque au lieu de le traiter.
        ok, msg, info = purge_quarantine(quarantine_root)
        if args.json:
            print(json.dumps({
                "purge_quarantine": {
                    "root": str(quarantine_root),
                    "ok": ok,
                    "message": msg,
                    **(info or {}),
                },
            }, ensure_ascii=False))
        else:
            if ok:
                # Les archives de tete de PR OUVERTE survivent a la purge :
                # les taire ferait lire « quarantaine videe » alors que la
                # seule copie d'une tete non poussee est encore la.
                kept = (info or {}).get("preserved", [])
                kept_part = (f", {len(kept)} archive(s) preservee(s) : "
                             + ", ".join(kept)) if kept else ""
                print(f"quarantine purgee : {quarantine_root} "
                      f"({len((info or {}).get('removed', []))} entree(s), "
                      f"{(info or {}).get('bytes', 0)} octets{kept_part})")
            else:
                print(f"ERROR: purge de la quarantaine refusee : {msg}",
                      file=sys.stderr)
        return 0 if ok else 1

    cwd = args.path or "."

    # Resolution du chemin canonique de l'analyse (pour comparaison is_current).
    # Mesuree AVANT le chdir ci-dessous : un --path relatif se resout contre le
    # cwd d'appel, pas contre lui-meme.
    try:
        current_path = str(Path(cwd).resolve())
    except OSError:
        current_path = cwd

    # `--path` est le cwd de l'ANALYSE ET la cible du scan -- contrat porte
    # par l'en-tete et le help. Les appels `run_git(...)` resolvent leur
    # cible en PREMIER argument, pas via le cwd reel du processus : depuis
    # un autre dossier -- le cas de la tache planifiee (#14473), dont le
    # cwd est System32 -- il fallait que les sites ne s'appuient pas sur
    # `"."`. Resolution adoptee (Maintenance#64) :
    #   - `run_git(current_repo_root(), ...)` pour `worktree list` et la
    #     cle de cache (`remote get-url origin`) : priorite 1 la cible
    #     explicite du `--path` (posee ci-dessous), priorite 2 le repo du
    #     cwd, priorite 3 le repo de CE script ;
    #   - `run_git(_repo_root_for_worktree(wt.path), ...)` pour
    #     `worktree remove` : le depot HEBERGEUR du worktree, pas forcement
    #     le meme (les tests hermetiques vivent dans des repo e phemeres
    #     crees par pytest, distincts de CoursIA).
    # Le garde `os.chdir(current_path)` est conserve pour les appels
    # `run_gh` et la comparaison `is_current` (cwd reel vs `--path`).
    if args.path:
        try:
            os.chdir(current_path)
        except OSError as e:
            print(f"ERROR: --path inutilisable ({args.path}): {e}", file=sys.stderr)
            return 2
        # Maintenance#64 : un --path hors de tout depot git doit echouer
        # TOUT DE SUITE et bruyamment -- le repli silencieux sur le repo de
        # ce script faisait scannera le wrapper fleet N fois sa ferme
        # d'origine en croyant couvrir les autres.
        path_root = _ancestor_repo_root(Path(current_path))
        if path_root is None:
            print(
                f"ERROR: --path hors de tout depot git ({args.path}) -- "
                f"la cible du scan serait retombee sur le repo de ce "
                f"script (Maintenance#64)",
                file=sys.stderr,
            )
            return 2
        global _SCAN_ROOT_OVERRIDE
        _SCAN_ROOT_OVERRIDE = path_root

    try:
        worktrees = list_worktrees()
    except RuntimeError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 2

    # #21753 : sonde d'identite gh AVANT toute resolution PR. Locale et
    # gratuite (~50 ms, pas de quota). Echec => mode degrade declare :
    # banniere en tete du rapport, `degraded: true` dans le JSON, refus
    # terminaux nommes no_gh_unverifiable -- la passe ne se tait jamais.
    gh_unavailable_reason = probe_gh_availability()
    if gh_unavailable_reason is not None:
        get_pr_resolution().unavailable_reason = gh_unavailable_reason

    # #23330 : une passe = un memo neuf, pour que les compteurs du rapport
    # decrivent CETTE passe et pas la somme des appels du process.
    reset_remote_tip_memo()

    # #23636 : la passe peut emettre sa progression AU FIL DE L'EAU
    # (`--progress`). La boucle de diagnostic ne sortait RIEN avant le
    # rapport final : sur un parc de ~98 worktrees (mesure : ~15 min,
    # ~9 s par worktree, l'essentiel dans l'ancre PR), l'exploitant
    # voyait un silence de quart d'heure et ne pouvait distinguer
    # "lent" de "bloque". La progression part sur STDERR -- stdout reste
    # le JSON du rapport, qui doit rester analysable par un tiers (la
    # tache planifiee #14473 y lit le compte de refus). `flush=True` :
    # sans lui, stderr redirige dans un fichier est bufferise par blocs et
    # le defaut revient.
    #
    # L'emission est OPT-IN : le defaut muet est un contrat de #3895 (le
    # dry-run interactif reste silencieux ; seule la ligne d'alerte est
    # opt-in via --warn-threshold). Une progression par defaut cassait ce
    # contrat -- mesure sur PR #26569 : `test_warn_absent_without_flag`
    # exige stderr vide sans --warn-threshold.
    progress_on = bool(args.progress) and not args.quiet
    statuses: list[WorktreeStatus] = []
    total = len(worktrees)
    for index, wt in enumerate(worktrees, start=1):
        _progress(progress_on, f"[{index}/{total}] diagnostic {wt['path']}")
        try:
            status = enforce_lock_policy(
                diagnose_worktree(
                    wt["path"], current_path, head_sha=wt.get("head_sha"),
                    activity_window_h=args.activity_window_h,
                    gh_unavailable_reason=gh_unavailable_reason,
                    quarantine_submodules=args.quarantine_submodules,
                    max_pr_open_days=args.max_pr_open_days,
                    include_detached_on_main=args.include_detached_on_main,
                    min_detached_age_days=args.min_age_days,
                ),
                wt.get("locked_reason"),
            )
        except RuntimeError as e:
            print(f"ERROR diagnosing {wt['path']}: {e}", file=sys.stderr)
            return 2
        statuses.append(status)
        _progress(progress_on, f"[{index}/{total}] {status.decision} {wt['path']}")

    # Les verdicts MERGED etablis pendant la passe survivent a la passe :
    # persistance du cache de verdicts (#15369).
    get_pr_resolution().flush()

    # Application
    apply_results: list[dict] = []
    refused_count = 0
    removal_count = 0
    quarantine_refused_count = 0
    archive_refused_count = 0
    # #29365 : retraits refuses parce qu'un lien ignore n'a pas pu etre
    # detache (ou que sa cible n'etait pas intacte) -- le worktree reste
    # sur disque.
    link_refused_count = 0
    error_count = 0
    max_removals_deferred = 0
    removals_scheduled = 0
    if args.apply:
        for s in statuses:
            if s.decision != "REMOVE":
                if s.decision == "REFUSE":
                    refused_count += 1
                continue
            # #DISK 28/11 : `--max-removals N` borne la passe a N retraits.
            # Les N premiers verdicts REMOVE (dans l'ordre du rapport) sont
            # retires, les suivants restent en place, signales
            # max-removals-reached:N (DEFERRED) -- ni nettoies ni retires.
            # Sans le drapeau (None), le comportement est inchange.
            if (
                args.max_removals is not None
                and removals_scheduled >= args.max_removals
            ):
                apply_results.append({
                    "path": s.path,
                    "branch": s.branch,
                    "pr_number": s.pr_number,
                    "applied": False,
                    "stderr": f"max-removals-reached:{args.max_removals}",
                    "cleaned_artifacts": [],
                    "quarantine": None,
                    "pr_open_archive": None,
                })
                max_removals_deferred += 1
                continue
            removals_scheduled += 1
            # #29365 : detacher les liens IGNORES avant tout retrait. Un lien
            # ignore n'est PAS un untracked : `git worktree remove` le suit
            # et vide sa cible (rc 0, aucun stderr). Le lien part par
            # `unlink` -- la cible est preservee -- et la cible est
            # VERIFIEE ; si elle n'est pas intacte, le retrait est REFUSE
            # (fail-closed, motif nomme).
            liens, refus_liens = unlink_ignored_links(s)
            if refus_liens:
                apply_results.append({
                    "path": s.path,
                    "branch": s.branch,
                    "pr_number": s.pr_number,
                    "applied": False,
                    "stderr": "reparse-point-refused:" + refus_liens[0],
                    "cleaned_artifacts": [],
                    "quarantine": None,
                    "pr_open_archive": None,
                })
                link_refused_count += 1
                continue
            # #14619 : nettoyer exactement les artefacts tolérés AVANT le
            # retrait sans force, sinon git refuse sur tout untracked.
            # `clean_tolerated_artifacts` detache aussi les liens IGNORES
            # (#29365) -- l'appel ci-dessus les a deja detaches, son
            # second passage ne trouve donc plus rien : c'est lui qui
            # porte le refus fail-closed si l'etat a change entre les deux.
            try:
                cleaned = clean_tolerated_artifacts(s)
            except LienIgnoreRefuse as exc:
                apply_results.append({
                    "path": s.path,
                    "branch": s.branch,
                    "pr_number": s.pr_number,
                    "applied": False,
                    "stderr": "reparse-point-refused:" + exc.motif,
                    "cleaned_artifacts": [],
                    "quarantine": None,
                    "pr_open_archive": None,
                })
                link_refused_count += 1
                continue
            # #21743 : decontamination AVANT le retrait. Le `modules/` du
            # gitdir de ce worktree est DEPLACE en quarantaine : le garde
            # de git est leve sans `--force`, et les objets du sous-module
            # sont preserves (la preuve est faite au moment du
            # deplacement). Si la decontamination echoue, le retrait n'a
            # PAS lieu -- on ne retire jamais un worktree dont les objets
            # seraient perdus.
            quarantine_info = None
            if s.has_submodules:
                dest_name = f"{time.strftime('%Y%m%dT%H%M%S')}-{os.getpid()}-" \
                            f"{Path(s.path).name}"
                q_ok, q_msg, quarantine_info = quarantine_worktree_modules(
                    s.path, quarantine_root, dest_name,
                    repo_root=_repo_root_for_worktree(s.path),
                )
                if not q_ok:
                    apply_results.append({
                        "path": s.path,
                        "branch": s.branch,
                        "pr_number": s.pr_number,
                        "applied": False,
                        "stderr": f"quarantine-refused:{q_msg}",
                        "cleaned_artifacts": cleaned,
                        "quarantine": quarantine_info or {"error": q_msg},
                        "pr_open_archive": None,
                    })
                    # Un refus de quarantaine (modules/ rendu au worktree,
                    # retrait annule) est une DECISION de l'organe : exit 0,
                    # avec son decompte -- pas une panne. Deux cas sortent
                    # en 2 : l'echec de la restauration, qui laisse un etat
                    # incoherent (objets en quarantaine, worktree non
                    # decontamine) ; et l'echec de la DECONTAMINATION, ou
                    # le marqueur n'a pas pu quitter le worktree -- l'objet
                    # de l'organe a echoue en cours de route, il ne doit pas
                    # se deguiser en decision.
                    if q_msg.startswith(("quarantine-restore-failed",
                                         "decontamination-failed")):
                        error_count += 1
                    else:
                        quarantine_refused_count += 1
                    continue
            # --max-pr-open-days : un worktree a PR OPEN expiree n'est retirable
            # QUE son HEAD ait d'abord ete archive (bundle + MANIFEST). Un
            # echec d'archivage annule le retrait de ce worktree : c'est une
            # DECISION de l'organe (exit 0), avec son PROPRE decompte -- le
            # compteur de quarantaine de sous-modules ne porte plus deux
            # registres (reserve Hermes du 26/11). Le champ
            # `pr_open_archive` distingue « rien a archiver » (null) de
            # « archive refusee » ({ok: false, reason}).
            pr_open_archive_info: Optional[dict] = None
            if s.pr_open_archived:
                dest_name = f"{time.strftime('%Y%m%dT%H%M%S')}-{os.getpid()}-" \
                            f"{Path(s.path).name}"
                arch_ok, arch_msg, arch_info = archive_worktree_head(
                    s, quarantine_root, dest_name,
                    repo_root=_repo_root_for_worktree(s.path),
                )
                if arch_ok:
                    pr_open_archive_info = {"ok": True, **(arch_info or {})}
                else:
                    pr_open_archive_info = {"ok": False, "reason": arch_msg}
                    archive_refused_count += 1
            if s.pr_open_archived and not pr_open_archive_info["ok"]:
                apply_results.append({
                    "path": s.path,
                    "branch": s.branch,
                    "pr_number": s.pr_number,
                    "applied": False,
                    "stderr": "pr-open-archive-refused:" + (
                        pr_open_archive_info["reason"]),
                    "cleaned_artifacts": cleaned,
                    "quarantine": quarantine_info,
                    "pr_open_archive": pr_open_archive_info,
                })
                continue
            ok, stderr = apply_removal(s)
            if ok:
                # #29365 : apres le retrait, les cibles des liens detaches
                # doivent etre INTACTES. Si le geste les a amputees, le
                # motif est nomme -- jamais un silence.
                casse = verifier_cible_lien(liens)
                if casse:
                    ok = False
                    stderr = (stderr + " | " if stderr else "") + casse[0]
            apply_results.append({
                "path": s.path,
                "branch": s.branch,
                "pr_number": s.pr_number,
                "applied": ok,
                "stderr": stderr,
                "cleaned_artifacts": cleaned,
                "quarantine": quarantine_info,
                "pr_open_archive": pr_open_archive_info,
                "liens_detaches": liens,
            })
            _progress(progress_on, f"[apply] {'retrait' if ok else 'ECHEC'} {s.path}")
            if ok:
                removal_count += 1
            else:
                error_count += 1

    refused_count = sum(1 for s in statuses if s.decision == "REFUSE")

    # Sortie
    if args.json:
        out = {
            "scanned": len(statuses),
            # #127 : un organe qui n'a diagnostique AUCUN worktree (scanned=0)
            # n'atteste PAS une ferme propre -- il est MUET. Le flag rend un
            # silence (`scanned=0`, stdout vide, rc=0) discriminable d'une passe
            # propre ; avant, les deux signatures etaient identiques (classe
            # #86, 8 nuits sur ai-01). Pure observabilite : aucune decision de
            # retrait n'est modifiee, l'ancre `--search head:<b>` est intacte.
            "mute": len(statuses) == 0,
            "removable": sum(1 for s in statuses if s.decision == "REMOVE"),
            "refused": refused_count,
            "refusal_reasons": refusal_reason_breakdown(statuses),
            "lane_refusals": lane_refusal_breakdown(statuses),
            "skipped_current": sum(
                1 for s in statuses if s.decision == "SKIP_CURRENT"
            ),
            "dry_run": not args.apply,
            # #DISK 28/11 : la borne de la passe --apply (None = pas de
            # borne, comportement inchange). Toujours present : un champ
            # absent se lirait "non mesure".
            "max_removals": args.max_removals,
            "degraded": gh_unavailable_reason is not None,
            "gh_unavailable_reason": gh_unavailable_reason,
            "api_stats": get_pr_resolution().stats,
            # #23330 : budget et effet de la confrontation au tip distant.
            # Toujours present (un champ absent se lirait "non mesure").
            "remote_tip_stats": dict(REMOTE_TIP_STATS),
            # v1.3 : chemins des worktrees REMOVE-ready dont le lock
            # d'agent a ete reconnu mort (l'apply les deverrouille puis
            # les retire). Toujours present, vide si rien -- un champ
            # absent se lirait "non mesure".
            "dead_lock_unlocked": [
                s.path for s in statuses if s.dead_lock_unlocked
            ],
            # #14195 : identite du code et de la ferme (additif, ne change
            # aucune decision) + nommage un par un des verrous vus. Sans
            # ces deux blocs, un rapport de la ferme X ne dit ni quelle
            # version du script l'a produit, ni quels verrous il a vus :
            # l'occurrence reste alors INDECIDABLE et l'on reconstitue
            # l'histoire depuis un journal de tache planifiee.
            "organ": organ_identity(),
            "locks": locks_summary(statuses),
            "statuses": [s.to_dict() for s in statuses],
        }
        if args.apply:
            out["apply_results"] = apply_results
            out["applied"] = removal_count
            out["apply_errors"] = error_count
            out["apply_quarantine_refusals"] = quarantine_refused_count
            out["apply_archive_refusals"] = archive_refused_count
            # #29365 : retraits refuses pour lien ignore non detachable.
            out["apply_link_refusals"] = link_refused_count
            # #DISK 28/11 : nombre de verdicts REMOVE au-dela de la borne
            # --max-removals (deferres, non retires, non des echecs).
            out["max_removals_deferred"] = max_removals_deferred
        print(json.dumps(out, indent=2, ensure_ascii=False))
    else:
        # Texte
        if args.apply:
            print(render_text(statuses, dry_run=False,
                              apply_results=apply_results,
                              gh_unavailable_reason=gh_unavailable_reason))
            print()
            print(f"applied={removal_count}  errors={error_count}"
                  f"  quarantine_refusals={quarantine_refused_count}",
                  end="")
            # La ligne ne s'allonge que quand l'archive a refuse : sans
            # `--max-pr-open-days`, la sortie texte est inchangee.
            if archive_refused_count:
                print(f"  archive_refusals={archive_refused_count}", end="")
            # #29365 : comme l'archive, la ligne ne s'allonge que si un
            # retrait a ete refuse pour un lien ignore non detachable.
            if link_refused_count:
                print(f"  link_refusals={link_refused_count}", end="")
            # #DISK 28/11 : la borne a deferre des retraits -- ne s'affiche
            # que quand `--max-removals` est en jeu, sinon la ligne est
            # inchangee.
            if max_removals_deferred:
                print(f"  max_removals_deferred={max_removals_deferred}",
                      end="")
            print()
        else:
            print(render_text(statuses, dry_run=True,
                              gh_unavailable_reason=gh_unavailable_reason))
        # #127 : symetrie du signal MUTE en mode texte. Un appelant qui ne lit
        # que stdout doit voir la meme information que le champ JSON `mute` et
        # que la ligne `MUTE:` sur stderr ; sans cette ligne, un passage
        # `scanned=0` rend un stdout blanc, indiscernable d'une passe propre
        # (reserve Hermes sur #22440, complement symetrique du flag JSON).
        if len(statuses) == 0:
            print(
                "scanned=0  (aucun worktree diagnostique -- passage muet, "
                "pas propre ; voir aussi MUTE sur stderr, #127)"
            )
        # #14195 : identite du code et de la ferme, et nommage un par un des
        # verrous vus -- en mode TEXTE aussi. Le journal de la tache
        # planifiee est un log texte : sans cette ligne, la ferme et la
        # version du script restaient invisibles dans le seul endroit ou
        # l'occurrence a ete observee (nuit du 2026-11-25 sur ai-01).
        ident = organ_identity()
        print(
            f"organ: script={ident['script_path']}"
            f" sha256={ident['script_sha256']}"
            f" repo_root={ident['repo_root']}"
            f" at={ident['generated_at']}"
        )
        lock_rows = locks_summary(statuses)
        if lock_rows:
            print(f"locks: {len(lock_rows)} verrou(s) vu(s)")
            for row in lock_rows:
                print(
                    f"  LOCK {row['path']} class={row['lock_class']}"
                    f" pid={row['lock_pid']} decision={row['decision']}"
                    f" reason={row['refusal_reason']}"
                    f" raw={row['reason']}"
                )
        # Budget API de la passe (#15369) : la mesure est un livrable, pas
        # un side-effect silencieux.
        st = get_pr_resolution().stats
        print(
            f"api: cache={st['cache_hits']} lot={st['listing_calls']}"
            f" hits_lot={st['listing_hits']} ancre={st['anchor_calls']}"
            f" degrade={st['listing_degraded']}"
        )
        # #23330 : ce que la confrontation au tip distant a change, pour
        # que la mesure soit lisible sans relire les refus un par un.
        rt = REMOTE_TIP_STATS
        if rt["calls"]:
            print(
                f"tip distant: appels={rt['calls']} ok={rt['ok']}"
                f" absent={rt['absent']} indetermine={rt['unknown']}"
                f" leves_egalite={rt['cleared_equal']}"
                f" leves_ancetre={rt['cleared_ancestor']}"
            )

    # #127 : un organe muet (scanned=0) n'est PAS une attestation de ferme
    # propre. Averti sur stderr -- le journal de la tache planifiee fusionne
    # les deux flux, et en --json le stdout doit rester pur pour json.loads.
    # Le champ JSON `mute` (ci-dessus) porte la meme information aux lecteurs
    # structurels ; aucun des deux ne modifie une decision de retrait.
    if len(statuses) == 0:
        print(
            "MUTE: aucun worktree diagnostique (scanned=0) -- ce rapport "
            "n'atteste pas une ferme propre ; le passage est silencieux, "
            "pas propre (#127).",
            file=sys.stderr,
        )

    # Seuil d'alerte (#3895) : stderr, jamais stdout -- en --json le stdout
    # doit rester pur pour `json.loads` ; la tache planifiee fusionne les
    # deux flux dans son journal.
    if (args.warn_threshold is not None
            and refused_count > args.warn_threshold):
        warn = build_warn_line(statuses)
        if warn:
            print(warn, file=sys.stderr)

    # Exit code (#3895) : un REFUS est une decision de l'outil, pas une
    # panne. La tache planifiee reste verte (LastResult 0) quand la passe
    # s'est deroulee ; seuls les echecs d'infrastructure gh/git et les
    # echecs d'application sortent en 2. Le detail des refus vit dans le
    # rapport (decompte par classe, lane_refusals, WARN au-dela du seuil).
    if error_count > 0:
        return 2
    return 0


def run() -> int:
    """`main()` avec le contrat d'erreur garanti (#17292, reworded #3895).

    `main()` ne rattrape que `RuntimeError` : toute autre exception
    s'echappait, et Python rend alors **1** en n'ecrivant rien sur stdout --
    un code que l'appelant ne pouvait distinguer ni d'une decision de refus
    (avant #3895), ni d'une panne nommee. Mesure : c'est exactement le couple
    (`rc ∈ {0,1}`, stdout vide) qui a rougi `Scripts Tests (CPU)` sur des PRs
    de plusieurs lanes le 2026-09-21, et que l'E2E lisait comme un
    `JSONDecodeError: Expecting value: line 1 column 1`.

    Ici une panne inattendue sort par le code d'erreur **documente** du script
    (2), traceback sur stderr. Depuis #3895 (refus = decision, plus un code
    de sortie), `1` n'est plus emis par l'organe : tout code != 0 est une
    panne, sans zone grise.
    """
    try:
        return main()
    except BrokenPipeError:
        # Le consommateur a ferme le pipe (`| head`, `| jq -e` qui sort tot) :
        # ce n'est PAS un echec de l'outil, et l'ecrire sur stderr serait un
        # diagnostic faux. On ferme stdout pour que l'interpreteur ne re-tente
        # pas d'y ecrire au shutdown, puis on sort sans code d'erreur.
        try:
            sys.stdout.close()
        except OSError:
            pass
        return 0
    except Exception:
        traceback.print_exc()
        print(
            "ERROR: echec inattendu, pas une decision de l'outil "
            "(voir le traceback ci-dessus)",
            file=sys.stderr,
        )
        return 2


if __name__ == "__main__":
    sys.exit(run())
