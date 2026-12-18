#!/usr/bin/env python3
r"""Organe merge_ready -- fusion hors cycle des PRs prevalidees (Q40, 2026-09-22).

Mandat (sign-off user 2026-09-22, registre Q40 option b) : les merges ne
doivent plus attendre le cycle de 2 h du coordinateur. Mesure fondatrice :
97 merges en 24 h concentres sur 4 creneaux avec 12 heures vides ; lead time
median d'une PR 28,5 h ; sur un echantillon de 20 PRs dont le dossier
d'adjoint etait rejete par le gate, 14 avaient une tete perimee et 13 une
discussion ayant bouge APRES le dossier, 0 un refus de fond. Un dossier
perit pendant qu'il attend le coordinateur.

Arbitrage user 2026-09-28 (Q67, option a) : l'organe ne merge QUE ce que le
coordinateur a LU et APPROUVE. Il ne remplace pas cette lecture ; il evite
seulement qu'un dossier perisse entre elle et le merge. Jusque-la, la
disposition de review n'etait que relevee : sur les 211 merges du journal
(23/09 -> 28/09), 6 portaient une approbation ``myia-ai-01``, et toute lane
ne portant pas la PR pouvait la faire merger par son seul dossier.

Arbitrage user 2026-10-19 (Q131) : les grains DEEP et les PRs hors flotte de
la session cloud (branche ``claude/*``, sans tag ``Grain:``) entrent dans le
perimetre, a la meme condition que toutes les autres : l'approbation
prealable du coordinateur (etape 2ter). L'organe ne merge rien que le
coordinateur n'a pas valide au prealable.

Retrait du dossier (2026-11-05, mandat user) : « On fait de la paperasse
pour faire de la paperasse, et au lieu d'accélérer ton travail, tous ces
tokens dépensés le ralentissent considérablement. » Mesure sur 24 h :
117 dossiers ``[ADJOINT PREFLIGHT]`` poses pour 96 PRs, dont 21 re-tampons
sur 13 PRs -- le dossier meurt a chaque changement de tete ou de discussion,
puis il est re-tamponne sans fin. Le dossier n'est plus une condition
d'entree : chaque fait qu'il attestait est revifie EN DIRECT au moment du
merge (approbation du coordinateur, organe B.0, collisions twin et slot,
base et piles declarees, arbre fusionne, ``mergeable_state`` et tete
inchangee), et la lecture qu'il documentait appartient a l'approbation du
coordinateur, qui seule gouverne le merge. Seule la porte STACK du gate
survit, appelee en processus (etape 3) : c'est le seul apport du gate
qu'aucune autre etape ne couvrait.

Mode MONO-PR (``--pr N``, #31048) : la voie manuelle du coordinateur -- PRs
signees ``myia-ai-01`` impossibles a approuver par le meme compte (HTTP 422),
PRs de harnais, passes de rattrapage -- fusionnait a la main, avec une boucle
ecrite par cycle qui rejouait une partie des portes, ou aucune (le 07/12, le
script du cycle c0284 a recu la porte 5bis.ter a la main, hors depot). Ce mode
evalue UNE PR nommee avec la MEME chaine, sans file, sans curseur, sans
budget de passe. Deux portes sont parametrables, chacune JOURNALISEE dans le
champ ``lifts`` de la ligne : ``--self-signed`` (exigence d'APPROVE
``myia-ai-01``) et ``--harness`` (exclusion ``.claude/``, ``.github/``,
``CLAUDE.md``). ``--base SHA`` rejoue la paire (SHA, tete) sur les portes
d'arbre seules -- diagnostic d'un cas fondeur ou d'une PR deja fusionnee,
jamais un merge (``--apply`` est refuse avec ``--base``), et son verdict est
``replay-ok``, pas ``would-merge``. Code de sortie : 0 = would-merge /
replay-ok / merged, 1 = refus ou erreur, 2 = demarrage impossible.

L'organe est deterministe et tourne sous l'identite coordinateur
(myia-ai-01) toutes les ~20 minutes, et seulement en perimetre (b) -- hors
harnais. Tour de controle par PR, TOUT doit tenir sinon skip avec raison
nommee :

1. pas un brouillon ;
2. perimetre (b) fail-closed : aucun fichier sous ``.claude/``, aucun
   ``CLAUDE.md`` (n'importe quel repertoire), aucun fichier sous
   ``.github/`` ; tier du tag ``Grain:`` DEEP, MED ou LIGHT (tier illisible
   refuse, sauf branche hors flotte ``claude/*`` qui n'a pas de tag, Q131)
   -- lecture par le parseur PARTAGE
   ``scripts/grain_tag.py`` (#9485, meme lecteur que variation_light_cap
   et le guard CI), jamais une regex locale ; liste de fichiers TRONQUEE
   (``changedFiles`` > fichiers listes, ou absent) -> skip fail-closed,
   un fichier harnais non liste ne doit pas passer ; PR qui se reclame
   (titre ou body) d'un parapluie GELE par un veto user
   (``FROZEN_UMBRELLAS``) -> skip ;
2ter. approbation du coordinateur : la DERNIERE voix de ``myia-ai-01``
   (etat reel ``APPROVED``/``CHANGES_REQUESTED``, ou verdict type en
   corps -- latest-wins, ``DISMISSED`` jamais) est un ``APPROVED`` reel,
   et elle couvre le CONTENU de la tete : soit elle est posee sur la tete
   elle-meme, soit la tete n'en differe que par des rafraichissements de
   base PROUVES content-free (``merge_dwell.last_authoritative_sha``, la
   remontee du plancher DWELL : un ``update-branch`` sans conflit ne
   perime pas la lecture, une resolution de conflit ou un commit de
   contenu la perime). Absente -> ``no-coordinator-approval`` ; perimee
   -> ``coordinator-approval-stale`` ; preuve illisible ->
   ``coordinator-approval-unverifiable`` (fail-closed). Controle place
   AVANT la porte STACK : une PR non lue ne paie pas l'index de pile ;
3. porte STACK (#20251), EN PROCESSUS via le module du gate
   (``check_adjoint_prevalidation`` importe, jamais un sous-processus) :
   ``gate.default_stack_index()`` construit et met en cache l'index des
   piles des PRs ouvertes ; ``gate.stack_reasons(pr, index)`` rend une
   raison par PR partenaire ouverte dont la tete porte des corrections
   absentes ici (sommet de pile perime) -> skip ``stack-top:<parente>`` ;
   index illisible (``None``) -> fail-open assume (convention UNKNOWN !=
   rouge forge), etat ``unmeasured`` journalise avec ses incidents ;
   construction SOUS BUDGET (un seul fil, attendu au plus le budget de la
   PR qui la declenche, une fois par passe) -> delai expire : skip
   ``stack-timeout``, porte ``unmeasured``, rien n'est fusionne ;
3bis. prelecture REST : ``repos/jsboige/CoursIA/pulls/<N>`` ->
   ``mergeable_state`` et ``head.sha``, budget COURT (#26799). Placee
   AVANT l'etape 4 : elle ne coute qu'une lecture, alors que les etapes
   qui suivent (B.0, collisions twin et slot) coutent ~150 s par PR
   (#26799, mesure : 90 s + 52 s + 8 s sur une PR bloquee). Une PR dont
   l'etat est ``blocked`` est donc refusee en ~1 s au lieu de ~150 s.
   Etat ni ``clean`` ni ``unstable`` -> skip ``mergeable-state:<etat>``
   (les etats « en cours de calcul » sont PARKES et rejouees en fin de
   passe) ; tete REST differente de la tete de la vue -> skip
   ``head-moved``. L'etape 6 reste la garde finale : elle relit l'etat
   et la tete au moment du merge.
4. organe B.0 ``check_unaddressed_nits.py <PR>`` exit 0 -- code de
   retour capture DIRECTEMENT (subprocess.returncode, jamais a travers
   un pipe) ;
5bis. si la PR touche ``scripts/notebook_tools/twin_pairs.d/`` : organe
   ``check_twin_index_collisions.py --base origin/main --head <tete>``
   exit 0, apres ``git fetch origin main pull/<N>/head``. Deux PRs au
   meme index sont chacune CLEAN contre ``main`` ; la seconde fait
   rougir ``main`` des que la premiere est mergee. La relecture a lieu
   PR par PR, contre le ``main`` du moment, donc apres les merges deja
   faits dans ce run. Collision -> skip ; fetch ou organe illisible ->
   skip fail-closed ;
5quinquies. organe ``premerge_combined_check.py --pr <N> --head <tete>``
   exit 0 : les tests d'integrite du depot (registres, inventaires,
   index) joues sur l'ARBRE FUSIONNE ``main`` du moment + tete. Mesure du
   2026-11-05 : ``main`` rouge ~18 h sur 30, chaque episode ouvert par une
   PR verte a sa propre tete et rouge une fois combinee a ce qui avait ete
   merge entretemps. Rouge -> ``combined-tree-red:<test>`` ; conflit ->
   ``combined-tree-conflict`` ; illisible -> ``combined-tree-unreadable``
   (fail-closed). ~1 min par PR qui atteint cette etape. Retrait
   operateur : ``MERGE_READY_COMBINED_CHECK=0`` ;
6. REST ``repos/jsboige/CoursIA/pulls/<N>`` : ``mergeable_state`` ==
   ``clean`` (jusqu'a 12 relectures a 10 s d'intervalle pendant ``unknown`` --
   apres un merge les PRs soeurs passent ``unknown``), et ``head.sha``
   identique a la tete de la vue, celle que l'approbation couvre ;
7. merge ``gh pr merge <N> --repo jsboige/CoursIA --squash
   --match-head-commit <sha>`` -- jamais ``--delete-branch``, jamais
   ``--admin``.

Comportement :
- DRY-RUN par defaut (imprime ce qui serait merge et pourquoi chaque
  autre PR est skippee) ; ``--apply`` merge reellement. ``--max N``
  (defaut 15) plafonne les merges par run (disjoncteur). Une erreur
  inattendue ATTRIBUABLE A UNE PR (reponse d'outil illisible, rc hors
  contrat pour cette seule PR) est journalisee ``run-error`` pour elle et
  le balayage CONTINUE (#17672 point 3 : une PR bizarre ne gele plus
  l'evaluation des suivantes) ; une erreur de PORTEE GENERALE -- jeton
  refuse, quota d'API, reseau injoignable, cf ``PASS_WIDE_ERROR_MARKERS``
  -- ARRETE le run, car la repeter sur chaque PR restante ne dirait rien
  de plus. ``rc=1`` est rendu des qu'une PR a erreur, isolee ou non, et le
  bilan nomme leur nombre. Jamais de merge en aveugle.
- Jeton : chaque sous-processus gh recoit ``GH_TOKEN`` epingle depuis
  ``gh auth token --user myia-ai-01``, resolu UNE fois au depart ;
  jamais ``gh auth switch``. Jeton irresolu -> exit 2.
- Ordre : les PRs approuvees par le coordinateur a la TETE EXACTE d'abord,
  puis les autres ; chaque groupe par numero croissant, apres le curseur de
  reprise (#28009). L'approbation est lue en UNE lecture GraphQL paginee a
  l'ouverture de la passe (``lire_priorite``) : un renseignement d'ORDRE,
  qui ne change ni une garde ni un verdict -- lecture non mesuree, l'ordre
  du curseur s'applique seul.
- Retenues : ``hold.txt`` a cote du journal (surchargeable
  ``--hold-file``), une PR par ligne -- ``<numero> [motif]`` ; lignes
  vides et commentaires ``# ...`` ignores. La sentinelle reserve le numero
  0 pour l'etat de ``Scripts Tests (CPU)`` sur ``main`` : ``failure`` ->
  retenue globale, ``success`` -> retrait de sa seule ligne. Le verdict
  juge est celui du **dernier commit de ``main`` qui porte un verdict
  TERMINE** de ce check : un check en cours, une annulation ou un
  ``timed_out`` ne sont pas des regressions, le verdict remonte au commit
  precedent ; au-dela de 20 commits sans verdict termine, refus fail-closed
  (borne ecrite). Une PR listee est
  sautee (``hold:<motif>``) AVANT tout appel gh. Fichier absent = aucune
  retenue utilisateur ; fichier illisible ou ligne malformee -> exit 2 (on
  ne merge pas sans savoir ce qui est retenu).
- **Qui merge le correctif d'un ``main`` rouge** : la retenue globale saute
  aussi la PR qui repare le rouge. Cette PR est donc mergee **a la main par
  le coordinateur** (``myia-ai-01``), qui retire ensuite la retenue :
  ``python scripts/coordination/merge_ready.py --clear-main-red-hold
  --hold-file <chemin>`` -- la commande ne touche que la ligne de la
  sentinelle, jamais les retenues du coordinateur. Le chemin vert la retire
  de lui-meme au run suivant, si ce run a lieu avant le correctif.
- Review : deux lectures distinctes. La disposition journalisee (champ
  ``review``) est CLASSEE a la tete que la ligne declare
  (``approved-exact-head`` / ``approval-not-on-head`` / ``no-approval``,
  point 1 de #17672) sur TOUTES les voix, bots compris ; elle informe.
  Ce qui BLOQUE est l'etape 2ter : la seule voix du coordinateur.
  Une quatrieme valeur, ``review-ready`` (point 2 de #17672), signale
  les PRs qui ont franchi TOUTES les portes delegables (perimetre, tag
  Grain, parapluie gele) et n'attendent que la relecture
  coordinateur -- le dashboard les distingue des PRs bloquees sur
  un autre probleme.
- Journal : une ligne JSON par PR evaluee (ts UTC en Z, pr, head,
  verdict, reason, merged, review, stack, plus stack_incidents quand la
  porte STACK en a publie) dans
  ``%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl`` (surchargeable
  ``--journal``), plus un resume humain sur stdout ; ``--json`` pour la
  sortie machine. ``stack`` nomme l'etat de la porte STACK mesuree en
  processus (#22005) : ``measured`` | ``unmeasured`` ; ``null`` = la
  porte n'a pas ete atteinte (skip en amont). Un would-merge dont la
  porte n'a pas ete mesuree est signale comme tel dans
  le resume humain (#22066), sans changer la decision de merge.
- Codes de sortie : 0 run termine (merge ou non) ; 1 arret sur erreur
  inattendue ; 2 impossible de demarrer (jeton/env).

Tous les sous-processus passent par un runner injectable -- la logique
est testable sans reseau (scripts/tests/test_merge_ready.py).
"""
from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterator, Protocol

# Les modules partages vivent dans scripts/ : grain_tag.py est LE lecteur du
# tag Grain (un seul lecteur depuis #9485, meme discipline que
# variation_light_cap.py) et check_adjoint_prevalidation.py porte la porte
# STACK (index des piles, #20251) -- la seule part du gate que l'organe
# appelle encore, en processus. L'organe ne re-ecrit NI la grammaire du tag
# NI le predicat de pile.
SCRIPTS_DIR = Path(__file__).resolve().parent.parent
COORDINATION_DIR = Path(__file__).resolve().parent
for _shared_dir in (SCRIPTS_DIR, COORDINATION_DIR):
    if str(_shared_dir) not in sys.path:
        sys.path.insert(0, str(_shared_dir))

from grain_tag import TIERS, parse_grain_tag  # noqa: E402
import check_adjoint_prevalidation as gate  # noqa: E402
# Les campagnes gelees par veto user (#17040) ont une definition PARTAGEE avec
# le gate (scripts/coordination/frozen_campaigns.py) : le gate ne peut pas
# importer cet organe (cet organe importe deja le gate), les deux importent
# le module -- un seul lecteur, meme discipline que grain_tag.
from frozen_campaigns import (  # noqa: E402,F401
    FROZEN_BRANCH_PREFIXES,
    FROZEN_UMBRELLAS,
    frozen_umbrella_exclusion,
)

#: La rotation du journal (#32481) rend le journal courant vide et porte la
#: queue dans une archive : le lecteur de la fenetre des PRs differees doit
#: parcourir les PIECES, pas seulement le fichier courant -- sinon la
#: memoire des PRs differees repart vide a chaque rotation (fail-OPEN
#: assume, impacte la fairness).
try:  # le module voisin est dans le meme dossier (#32481)
    from merge_ready_journal import journal_parts, tail_lignes
except ImportError:  # pragma: no cover -- chemin de secours, meme dossier
    sys.path.insert(0, str(COORDINATION_DIR))
    from merge_ready_journal import journal_parts, tail_lignes

# Le canon d'emission du verdict de review vit dans scripts/ci/ : le jeton de
# review du cluster ne peut poster que des COMMENT (#16926), donc le verdict
# reel s'ecrit ``VERDICT: <token>`` dans le CORPS de la voix. Importe, jamais
# recopie -- une regex locale divergerait en silence du canon qui gouverne le
# triage du pool.
# Le format de l'attestation de `lake build` local (#24989) vit dans
# scripts/lean/ : l'organe qui l'ECRIT (attest_local_build.py) et la garde
# qui la LIT ne doivent pas pouvoir diverger en silence. Un seul lecteur du
# format, meme discipline que grain_tag et merge_dwell. Le repertoire est
# ajoute AVANT scripts/ci pour que scripts/ci reste en priorite de resolution.
LEAN_DIR = SCRIPTS_DIR / "lean"
if str(LEAN_DIR) not in sys.path:
    sys.path.insert(0, str(LEAN_DIR))

CI_DIR = SCRIPTS_DIR / "ci"
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import pool_review_verdicts as review_canon  # noqa: E402
# La remontee first-parent qui saute les rafraichissements de base PROUVES
# content-free est celle du plancher DWELL (#16149) : importee, pas recopiee,
# pour que « la lecture du coordinateur couvre-t-elle encore cette tete ? » et
# « depuis quand le contenu n'a-t-il pas bouge ? » ne divergent jamais.
import merge_dwell  # noqa: E402
import session_hygiene  # noqa: E402 -- pid_etat fail-closed, partage avec l'organe de session
# Le format de l'attestation de build Lean local (#24989) : un seul lecteur,
# partage avec l'organe qui ecrit l'attestation.
import lean_build_attestation  # noqa: E402
# Le pli des jambes de check (#25059) : le fold CANONIQUE est
# scripts/pr_gate.py::dedupe_latest -- celui du gate lui-meme -- et la
# normalisation d'une jambe (check-run REST ou entree de rollup) est celle de
# scripts/check_run_state.py. Importes, jamais recopiés : une seconde
# implementation du pli divergerait en silence de celle qui gouverne le gate,
# et c'est exactement le defaut que #25059 veut fermer (l'organe qui l'a
# remplace n'a pas repris le pli de la chaine v9).
import pr_gate  # noqa: E402
import check_run_state  # noqa: E402
# #17437 : normalisation de l'auteur d'une review (orthographe REST des
# identites App) -- source unique de la forme canonique, jamais recopiee.
import gh_identity  # noqa: E402
# #28131 (voie L1) : verdict LOCAL du garde de perimetre quand son run
# heberge est encore en file. La grammaire du perimetre reste dans
# l'organe (`scripts/check_pr_perimeter.py`) : ce module ne fait que
# l'appeler, jamais la recopier.
import merge_ready_perimeter as perimeter  # noqa: E402
import combined_tree_replay  # noqa: E402 -- rejeu isole des tests rouges, a la meme tete (#30167)
# #29389 : un job en matrice porte un nom de check-run suffixe
# (`Scripts Tests (CPU) (1)`). La sentinelle main-red cherche ce check par
# son nom DECLARE : sans resolution, elle ne verrait plus aucune jambe et
# ne retiendrait plus rien. Resolution importee, jamais recopiee.
from matrix_legs import leg_matches  # noqa: E402
# #30734 : la lecture d'une mort de SESSION pytest-xdist dans le log d'un job
# est celle du classifieur du depot (`scripts/ci/classify_job_deaths.py`) :
# ses signatures et son garde-fou (aucun test nomme) sont importes, jamais
# recopies -- deux listes de signatures divergeraient en silence, et c'est
# la classe entiere qui redeviendrait invisible a l'un des deux organes.
import classify_job_deaths as job_deaths  # noqa: E402

REPO = "jsboige/CoursIA"
COORDINATOR_USER = "myia-ai-01"
# La voix du coordinateur : le login humain, PLUS l'App PROPRE a la lane
# coordinateur. L'App de machine ``coursia-lane-ai-01`` n'en fait TOUJOURS
# PAS partie (arbitrage ai-01 2026-11-13, maintenu).
#
# L'App propre existe desormais (Q187, 2026-11-14) : App 5763709, slug
# ``coursia-coord-ai01``, creee le 2026-11-14 sur le go du user, installee
# sur jsboige/CoursIA seulement, cle dediee
# ``.secrets/github-apps/coursia-coord-ai01.pem`` -- DISTINCTE de la cle de
# l'App de machine que la lane worker sœur ``myia-ai-01:CoursIA-2`` lit
# aussi. C'est cette separation de cles qui la rend eligible : seul le
# coordinateur peut forger son jeton. L'App de machine
# ``coursia-lane-ai-01[bot]`` reste EXCLUE pour la raison d'origine : sa cle
# vivant dans le clone partage, une APPROVE de CoursIA-2 sous cette App
# vaudrait celle du coordinateur -- la porte Q131 tomberait.
#
# Le mecanisme de preuve d'identite reste en place (``_voice_login`` /
# ``_typed_reviews``) : la preuve est le TYPE porte par la ligne (REST
# ``user.type`` / GraphQL ``author.__typename``), jamais une sonde
# ``users/<login>[bot]``. L'App propre entre donc UNIQUEMENT par une ligne
# typee ``Bot`` ; une forme nue sans type, ou un homonyme UTILISATEUR type
# ``User``, est refuse -- fail-closed.
COORDINATOR_LANE_APP_LOGIN = "coursia-coord-ai01[bot]"
COORDINATOR_VOICES = frozenset((COORDINATOR_USER, COORDINATOR_LANE_APP_LOGIN))
NITS_PATH = SCRIPTS_DIR / "check_unaddressed_nits.py"
TWIN_PATH = SCRIPTS_DIR / "notebook_tools" / "check_twin_index_collisions.py"
TWIN_CLAIMS_PATH = SCRIPTS_DIR / "notebook_tools" / "twin_open_claims.py"
TWIN_ATTEST_PATH = SCRIPTS_DIR / "notebook_tools" / "check_twin_attestation_squash.py"
TWIN_REGISTRY_PREFIX = "scripts/notebook_tools/twin_pairs.d/"
# Issue #20774 : au merge, le slot-reservation-guard doit lire la source
# `open_prs` (mode en ligne) pour qu'une collision cross-PR rougisse avant
# le merge. La voie rapide continue de l'appeler en `--offline` (pas de
# `gh` reseau) -- ici on dispose de `gh`, on en sert.
SLOT_PATH = SCRIPTS_DIR / "notebook_tools" / "check_slot_reservation.py"
SLOT_NOTEBOOK_PREFIX = "MyIA.AI.Notebooks/"
SLOT_RESERVATIONS_PATH = SCRIPTS_DIR / "notebook_tools" / "slot_reservations.json"
# Etape 5quinquies : tests d'integrite joues sur l'arbre fusionne (2026-11-05).
COMBINED_PATH = SCRIPTS_DIR / "coordination" / "premerge_combined_check.py"
COMBINED_DISABLE_ENV = "MERGE_READY_COMBINED_CHECK"
REPO_ROOT = SCRIPTS_DIR.parent


def _repo_relative(path: Path) -> str:
    """Chemin d'organe RELATIF au depot, pour l'argv des sous-processus.

    #26102 (repro ai-01 2026-11-13) : les argv absolus embarquent le chemin
    du worktree de la machine. Un worktree nomme pour une PR (p. ex.
    ``CoursIA-26102``) fait alors tripper toute assertion qui cherche le
    NUMERO d'une autre PR dans les commandes enregistrees, et le journal
    d'un meme run differe d'une machine a l'autre. Le couplage est double :
    argv relatifs ici + ``cwd=REPO_ROOT`` epingle dans
    ``SubprocessRunner.run`` -- les organes appeles resolvent leurs propres
    chemins depuis ``__file__`` ou le cwd, jamais depuis cet argv.
    Forme canonique en barres obliques (``as_posix``) : l'argv est identique
    sous Windows et POSIX -- Python accepte les deux sur les deux OS.
    """
    return path.relative_to(REPO_ROOT).as_posix()


# --- Verrou de fetch : mono-observateur entre deux instances d'un meme clone --
#
# Mesure du 15/12 (incident #32109, cite par le coordinateur) : deux
# processus `merge_ready` qui fetchent le MEME clone se disputent la ref
# `refs/remotes/origin/main`. Le perdant echoue sur
# `cannot lock ref 'refs/remotes/origin/main'` et sa PR sort en skip
# (`...-unreadable:fetch`) alors qu'elle est approuvee et clean -- un skip
# n'est pas un rouge, mais la PR attend une autre passe.
#
# Le verrou mono-observateur de la tache planifiee (`CoursIA\merge_ready`,
# `MultipleInstances = IgnoreNew`) ne couvre QUE la tache : le mode `--pr`
# manuel du coordinateur est une instance DISTINCTE du meme clone
# (`D:\CoursIA-wt-merge-ready`), lancee hors de la tache.
#
# Le verrou porte sur le FETCH -- la seule ecriture de ref partagee -- et non
# sur la vie du processus : une passe dure des minutes (la tache a un
# `ExecutionTimeLimit` de PT72H) et le mode `--pr` doit pouvoir s'inserer
# entre deux PRs. Il est fail-closed : sans verrou, la PR est ecartee avec un
# motif NOMME, distinct de `...-unreadable:fetch` -- une collision de
# verrou n'est pas un registre illisible.
FETCH_LOCK_TIMEOUT_S = 300.0
#: Surcharge operateur du delai (secondes), sans toucher au code.
FETCH_LOCK_TIMEOUT_ENV = "MERGE_READY_FETCH_LOCK_TIMEOUT_S"


class FetchLockTimeout(RuntimeError):
    """Le verrou de fetch n'a pas ete obtenu dans le delai."""

    def __init__(self, path: Path, timeout_s: float) -> None:
        super().__init__(
            f"verrou de fetch non obtenu en {timeout_s:g} s : {path}")
        self.path = path
        self.timeout_s = timeout_s


def _state_dir() -> Path:
    """Racine d'etat de la machine, hors depot.

    Meme resolution que `scripts/lean/lean_exec.py` : `LOCALAPPDATA`
    d'abord (Windows), puis `XDG_STATE_HOME` (POSIX), puis `~/.local/state`.
    """
    local = os.environ.get("LOCALAPPDATA")
    if local:
        return Path(local)
    xdg = os.environ.get("XDG_STATE_HOME")
    if xdg:
        return Path(xdg)
    return Path.home() / ".local" / "state"


def fetch_lock_path() -> Path:
    """Chemin du verrou de fetch -- une clef par clone.

    Le nom porte l'empreinte du chemin du clone : deux clones differents ne
    se disputent pas le meme verrou, et un clone deplace change de clef.
    """
    digest = hashlib.sha256(str(REPO_ROOT).encode("utf-8")).hexdigest()[:16]
    return (_state_dir() / "CoursIA" / "merge_ready"
            / f"fetch-{digest}.lock")


if os.name == "nt":
    import msvcrt

    def _try_lock(fh) -> bool:
        try:
            fh.seek(0)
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


@contextmanager
def fetch_lock(timeout_s: float = FETCH_LOCK_TIMEOUT_S) -> Iterator[None]:
    """Verrou exclusif interprocessus autour du fetch partage.

    Le meme couple de primitives que
    `scripts/coordination/tirage_journal.py::file_lock` (organe deja en
    service) : acquisition non bloquante, boucle de re-tentative,
    liberation au `finally` -- un corps qui echoue ne laisse pas le verrou
    tenu. Le verrou du systeme est rendu a la mort du processus : pas de
    verrou orphelin a purger.

    Il est pris sur le FICHIER, pas sur le processus : deux threads du meme
    organe se serialisent aussi.

    `MERGE_READY_FETCH_LOCK_TIMEOUT_S` surcharge le delai (secondes) sans
    toucher au code ; une valeur illisible est ignoree (le defaut tient).
    """
    surcharge = os.environ.get(FETCH_LOCK_TIMEOUT_ENV)
    if surcharge:
        try:
            timeout_s = float(surcharge)
        except ValueError:
            pass
    path = fetch_lock_path()
    path.parent.mkdir(parents=True, exist_ok=True)
    handle = open(path, "a+b")
    deadline = time.monotonic() + timeout_s
    try:
        while not _try_lock(handle):
            if time.monotonic() >= deadline:
                raise FetchLockTimeout(path, timeout_s)
            time.sleep(0.05)
        yield
    finally:
        _unlock(handle)
        handle.close()

# Parapluies et branches de campagne GELES par un veto user, exemption des
# redressements comprise : definition et historique portes par le module
# PARTAGE scripts/coordination/frozen_campaigns.py (importe ci-dessus -- les
# noms restent des attributs de cet organe pour ses appelants et ses tests).

# Codes de retour DOCUMENTES des organes appeles. Tout autre rc est une
# erreur inattendue -> arret du run, jamais de merge en aveugle.
NITS_DOCUMENTED_RC = frozenset({0, 1})  # clear / blocked
# Issue #20774 : 0 = tous les slots libres, 1 = collision, 2 = lecture impossible.
# Tout autre rc est inattendu -> arret du run, comme les autres organes.
SLOT_DOCUMENTED_RC = frozenset({0, 1, 2})  # clear / collision / unreadable

# --- disposition de review classsee a la tete evaluee (point 1 de #17672) ------
# Le dossier HACHE l'oid de chaque review dans son empreinte
# (``check_adjoint_prevalidation._fingerprint_payload``) sans le CLASSER : rien
# ne dit si l'approbation porte sur le commit qui va etre merge. Trois etats,
# toujours lus a la tete que la ligne de journal declare :
#   ``approved-exact-head``  une voix approbatrice gouverne CETTE tete ;
#   ``approval-not-on-head`` une approbation existe dans la fenetre lue, mais
#                            elle ne couvre pas la tete evaluee (tete avancee
#                            depuis l'approbation, ou voix posterieure qui n'approuve
#                            pas) ;
#   ``no-approval``          aucune approbation lue.
# Les deux surfaces du canon sont lues : l'etat REEL de l'API (APPROVED, quand un
# humain review) et le verdict type du CORPS en COMMENT -- la seule surface dont
# dispose le jeton du cluster. Lire la seule premiere classerait « sans
# approbation » des PR revues, le faux compte que #16926 a deja puni deux fois.
APPROVED_EXACT_HEAD = "approved-exact-head"
APPROVAL_NOT_ON_HEAD = "approval-not-on-head"
NO_APPROVAL = "no-approval"
NOT_EVALUATED = "not-evaluated"  # ligne d'un run interrompu avant evaluation
#: Disposition de la PR telle que la verrait l'organe si la lecture du
#: coordinateur etait reglee : perimetre, tag Grain et parapluie gele
#: sont verts, seule manque l'approbation du coordinateur a la tete
#: exacte. Sert au dashboard coordinateur a distinguer
#: « PR qui n'attend que sa relecture » de « PR qui a un autre probleme ».
#: Voir #17672 point 2.
REVIEW_READY = "review-ready"

#: Ce qui vaut approbation : l'etat REEL ``APPROVED``, ou le verdict type
#: ``LGTM`` emis en corps de voix (``VERDICT_RE`` du canon ne type que LGTM et
#: CONCERNS -- les deux etats reels suffisent au reste).
APPROVING_VOICES = frozenset({"APPROVED", "LGTM"})

MAX_MERGES_DEFAULT = 15
PR_LIST_LIMIT = 500  # le pool ouvert mesure ~220 PRs ; au-dela, ordre ancien d'abord
# Mesure du 2026-09-22 (22:15Z-22:45Z), merges en rafale sur la file vivante :
# avec 3 relectures espacees de 5 s, 5 PRs sur 20 restaient `unknown` et
# etaient sautees ; avec 12 relectures espacees de 10 s, les 11 suivantes
# (dont ces 5) sont toutes passees `clean` et ont ete mergees. Le plafond
# d'attente par PR (~2 min) reste petit devant le tour de 20 min.
MERGEABLE_RETRIES = 12
MERGEABLE_RETRY_SLEEP_S = 10.0

# --- attente de mergeabilite : budget court + rejeu (#26799) -----------------
#
# Mesure du 16/11 (ai-01, 12 PRs sondees) : l'etat de mergeabilite passe de
# `unknown` a `clean`/`blocked` en 10 a 20 s, SANS intervention -- le calcul
# se fait seul cote GitHub. L'organe attendait 120 s (12 x 10 s) sur CHAQUE PR
# rencontree, et chaque merge rebascule les PRs soeurs en `unknown` : le
# passage du 16/11 evaluait 132 PRs en 1 h 41, dont 90 % du temps porte par
# 28 PRs (#26799).
#
# Le correctif ne change pas la GARANTIE (la mergeabilite est verifiee au
# moment du merge) ; il change QUAND la lecture a lieu :
#
#   1. RECHAUFFAGE : une lecture sans attente par PR restante, juste apres
#      chaque merge et au debut du passage. Chaque lecture DEMARRE le calcul
#      de la PR ; les calculs se font en parallele cote serveur, au lieu
#      d'etre servis un par un par la passe.
#   2. BUDGET COURT : au tour d'une PR, l'etat est lu avec un budget court.
#      S'il est encore en cours de calcul, la PR est PARQUEE, pas refusee.
#   3. REJEU : les PRs parkees sont reevaluees en fin de passage, avec le
#      budget long -- leur calcul a eu tout le temps de se faire.
#
#: Budget court de la passe normale : deux relectures apres la premiere.
MERGEABLE_SHORT_RETRIES = 2

#: Etats de mergeabilite « en cours de calcul » : la valeur textuelle
#: `unknown` et l'ABSENCE de valeur (null). Les deux se resolvent seuls ;
#: traiter l'absence comme un refus definitif evaluait une PR mergeable
#: avant la fin de son calcul (mesure du 16/11 : `#26829` et `#26827` sont
#: passees de `unknown` a `blocked`/`clean` en moins de 20 s).
MERGEABLE_PENDING_STATES = ("", "unknown")

#: Motifs de skip qui signifient « etat en cours de calcul » : ces PRs sont
#: rejouees en fin de passage, pas comptees comme un refus.
PENDING_MERGEABLE_REASONS = ("mergeable-state:unknown", "mergeable-state:absent")

#: Nombre de LECTURES de rechauffage en parallele. Le rechauffage ne touche
#: qu'a des lectures : les merges restent strictement sequentiels.
WARMUP_MAX_WORKERS = 8

#: Motif d'arret d'une passe qui a epuise son budget de DUREE. Il se
#: distingue de `max-merges-reached` (nombre de merges) : la passe s'est
#: arretee parce qu'elle a dure trop longtemps, pas parce qu'elle a assez
#: merge.
PASS_BUDGET_REASON = "pass-budget-exceeded"

#: Budget de DUREE d'une passe, en secondes (issue #28009).
#:
#: La cadence nominale de la tache planifiee est de 20 min ; une passe qui
#: deborde se chevauche avec la suivante, et la machine sert deux passes
#: pour un seul tour. Mesures publiees le 22/11 (issue #26799) :
#:
#: | passage | PRs evaluees | etendue | fusions |
#: |---|---|---|---|
#: | 3523 (21/11 21:56Z) | 220 | 33 min | 0 |
#: | 3524 (21/11 22:30Z) | 220 | 1 h 54 | 6 |
#: | 3525 (22/11 00:25Z) | 173 | 3 h 48 | 1 |
#:
#: 45 min (2700 s) : deux fois la cadence nominale. La borne laisse une passe
#: normale se terminer (la plus longue mesuree avant le depassement est
#: 1 h 54, qui **debordera** -- c'est voulu : une passe a l'arret propre
#: vaut mieux qu'une passe qui chevauche la suivante) et arrete la derive
#: (3 h 48).
#:
#: La borne se lit ENTRE deux PRs : elle n'interrompt jamais un merge en
#: cours, et une PR non evaluee est journalisee avec ce motif (jamais une PR
#: disparue du bilan). La passe suivante **continue** apres la derniere PR
#: evaluee (curseur de reprise, `PASS_CURSOR_FILENAME`) : la file est relue
#: a chaque tour, mais son POINT DE DEPART avance.
PASS_BUDGET_S = 2700.0

#: Delai maximal d'UN sous-processus (s).
#:
#: Mesure du 24/11 (passe 3605) : une PR (#25063) a occupe 1 587 s, et rien
#: ne bornait ses sous-processus, donc une passe pouvait rester bloquee sur
#: un enfant muet bien au-dela de `PASS_BUDGET_S` (cette borne se lit
#: ENTRE deux PRs, elle n'interrompt jamais une PR en cours). Le journal
#: porte un verdict par PR, pas une duree par commande : il ne dit PAS
#: quelle commande a pris ce temps.
#:
#: Depasse : l'enfant est tue, le rc vaut `TIMEOUT_RC` (convention
#: `timeout(1)`), et l'appelant traite ce rc comme une MESURE IMPOSSIBLE
#: -- jamais comme un defaut trouve. Fail-closed : rien n'est fusionne sur
#: une mesure expiree.
CMD_TIMEOUT_S = 300.0

#: Delai PROPRE de l'etape 5quinquies (arbre combine), en secondes.
#:
#: Mesure du 28/11 (c0181, #29100) : l'etape herite du delai commun et
#: saute des PRs approuvees a leur tete et `clean`, avec le motif
#: `combined-tree-timeout` -- six sauts a 305-311 s dans le journal du
#: 28/11 (#28770, #28981, #28986, #28560, #28930, #28970), dont trois
#: fusionnees ensuite a la main. La meme suite, lancee a la main SANS ce
#: delai (`--timeout-s 1500`), rend GREEN en 246 s (#28930) et 327 s
#: (#28815) : la duree reelle est de part et d'autre de 300 s.
#:
#: Le delai n'est pas un rouge : une mesure expiree reste une MESURE
#: IMPOSSIBLE (fail-closed, rien n'est fusionne sur une mesure expiree --
#: ce contrat est conserve). Mais il retire de la file des PRs mergeables,
#: qui attendent alors une autre passe, ou un geste manuel.
#:
#: L'etape a donc SON propre delai, borne et nomme : 900 s, soit le double
#: de la mesure haute (327 s) -- une marge qui absorbe la variation de
#: charge des 27 runners sans laisser l'etape trainer indefiniment.
COMBINED_TREE_TIMEOUT_S = 900.0

#: Echeance de QUARANTAINE (#30167) : quand re-regarder une PR gelee parce que
#: le gauntlet est resté rouge au rejeu. Ce n'est PAS un delai d'evaluation
#: (celui-ci est `COMBINED_TREE_TIMEOUT_S`) : c'est l'horizon de re-regard,
#: journalise dans le motif de quarantaine pour que la PR gelee porte une
#: echeance lisible, pas seulement un motif de saut. 24 h = un horizon court,
#: tunable sans toucher au delai d'etape.
QUARANTINE_DEADLINE_H = 24.0

#: Le gauntlet -- le test INSTABLE de l'arbre combine (#30167, #28115).
#: Seuls ses rouges declenchent le rejeu + la quarantaine : un rouge d'un
#: AUTRE test d'integrite est deterministe (pas instable) et garde le saut
#: fail-closed d'avant. Match par prefixe de fichier : n'importe quel test de
#: ce fichier compte comme gauntlet.
GAUNTLET_TEST = "scripts/tests/test_guard_gauntlet.py"

#: Surcharge operationnelle du delai ci-dessus (``--combined-tree-timeout-s``).
#:
#: `None` = le delai nomme ci-dessus s'applique. Ce n'est pas une constante
#: modifiee sur place : la constante reste la reference, la surcharge n'est
#: qu'un etat de passage, remis a zero a chaque passe.
_COMBINED_TREE_TIMEOUT_S: float | None = None


def _combined_timeout_s() -> float:
    """Delai effectif de l'etape arbre combine."""
    if _COMBINED_TREE_TIMEOUT_S is None:
        return COMBINED_TREE_TIMEOUT_S
    return _COMBINED_TREE_TIMEOUT_S


def _reinitialiser_delai_etape() -> None:
    """Rend le delai de l'etape a son etat de REFERENCE.

    Le reglage est un etat de PASSE : il ne doit pas survivre a une passe,
    quelle qu'en soit la sortie -- y compris une sortie TOTALE (garde
    « impossible de demarrer », lecture de la file en echec). Sans cette
    remise a zero, un appel ulterieur a `_combined_tree` heriterait du
    reglage d'une passe terminee.
    """
    global _COMBINED_TREE_TIMEOUT_S
    _COMBINED_TREE_TIMEOUT_S = None

#: Echeance d'EVALUATION d'UNE PR (s), portee par le runner.
#:
#: Elle couvre la lecture ET l'evaluation de la PR, et elle est posee par
#: la boucle de passe (`set_pr_budget`). Chaque sous-processus de la PR
#: recoit alors `min(CMD_TIMEOUT_S, reste)` ; l'echeance passee, le runner
#: ne lance plus rien et rend `TIMEOUT_RC` immediatement.
#:
#: Elle borne AUSSI le seul travail en processus de l'evaluation, la
#: construction de l'index de pile (etape 3, ``_index_pile``) : la
#: construction recoit le budget de la PR qui la declenche -- celui d'une
#: evaluation, donc -- UNE fois par passe. Une PR n'attend jamais plus que
#: son propre budget, et la construction ne retient une passe que jusqu'a
#: l'echeance de ce budget-la.
#:
#: Elle doit aussi depasser le delai de l'etape arbre combine
#: (`COMBINED_TREE_TIMEOUT_S`, 900 s) : sinon l'echeance de la PR couperait
#: l'etape avant son propre delai, et le regain de `combined-tree-timeout`
#: que le delai propre supprime reviendrait par l'autre porte -- le motif
#: changeant, pas la mesure. D'ou 1 200 s = 900 s (l'etape) + 300 s (le
#: reste de l'evaluation).
#:
#: Le merge reste HORS echeance : une echeance atteinte au milieu d'un
#: merge laisserait l'etat de la fusion inconnu (le merge a un
#: disjoncteur propre, `MergeFailedError`).
PR_DEADLINE_S = 1200.0

#: Plafond du TEMPS CUMULE perdu en timeouts dans UNE passe (s).
#: Apres une echeance complete de PR perdue en timeout, la passe entre en
#: mode degrade. Les evaluations suivantes recoivent l'echeance degradee
#: (`PR_DEADLINE_DEGRADED_S`), tiree de la mesure.
PASS_TIMEOUT_BUDGET_S = 600.0

#: Duree d'evaluation d'une PR en mode degrade : le seuil tire de la MESURE.
#:
#: Mesure (dispatch c0259, #30525) : une evaluation qui aboutit a une fusion
#: coute **117 s (p10) / 186 s (mediane) / 372 s (p90)** sur 2 118 fusions
#: depuis le 10/11. L'echeance degradee doit laisser passer les evaluations
#: TYPIQUES : on retient le **p75** (~275 s). En deca, on ne laisse passer
#: que le quart le plus rapide ; au-dela, on laisse trainer la queue.
#:
#: Le defaut mesure (2026-12-04) : l'echeance degradee effective etait de
#: **20 s** (`min(20.0, PASS_BUDGET_S / 20)`), soit SOUS la mediane (186 s).
#: Aucune evaluation ne pouvait donc aboutir : 38 PRs approuvees ont expire
#: tour a tour, a 20 s chacune, entre 22:36Z et 23:48Z. Le mode degrade
#: etait devenu un MUR, pas une economie.
#:
#: C'est un seuil de REFERENCE mesure, pas une convention : la valeur
#: retenue est bornee par le `--pr-deadline-degraded-s` de l'exploitant et
#: par le budget de passe. La borne haute de 20 s disparait : elle n'etait
#: mesure par rien.
PR_EVALUATION_FLOOR_S = 275.0

#: Echeance d'evaluation d'UNE PR en MODE DEGRADE (s).
#: Une PR expiree reste saisie, jamais rougie, et sera retentee au cycle suivant.
#:
#: Elle vaut le seuil MESURE (`PR_EVALUATION_FLOOR_S`) : 120 s etait sous la
#: mediane (186 s), donc sous le seuil d'aboutissement d'une evaluation
#: typique. Mesure du 2026-12-04 : 38 PRs approuvees ont recu l'echeance
#: degradee et ont toutes expire -- le mode degrade ne laissait passer
#: aucune fusion.
PR_DEADLINE_DEGRADED_S = PR_EVALUATION_FLOOR_S

#: Nombre d'evaluations que visait l'ANCIEN plancher degrade (20 s).
#:
#: Il ne commande plus rien : le nombre d'evaluations vise par passe DECOULE
#: de l'echeance mesuree (`PR_EVALUATION_FLOOR_S`). Il reste comme la
#: reference du defaut mesure -- 20 evaluations a 20 s n'aboutissaient
#: aucune (38 PRs approuvees ont expire a la suite).
MIN_EVALUATIONS_PER_PASS = 20

#: rc d'un delai depasse -- convention `timeout(1)` (124).
TIMEOUT_RC = 124


def _est_un_timeout(motif: str | None) -> bool:
    """Indique si un motif de verdict nomme un delai expire."""
    return bool(motif) and "timeout" in motif


def _est_un_timeout_d_etape(motif: str | None) -> bool:
    """Le delai expire est-il celui d'une ETAPE a delai PROPRE ?

    Une etape qui a SON delai (l'arbre combine : 900 s ; les
    revendications d'ordinal : 600 s) dispose de son propre budget : son
    depassement est un defaut de l'ETAPE, pas une evaluation gaspillee.

    La distinction compte (#32336) : ce cout n'arme pas le mode degrade.
    Sinon le mode degrade tronque l'etape -- et les PRs approuvees et
    `clean` sont ecartees en cascade sur `combined-tree-timeout` (mesure
    du 15/12 : 6 PRs a 4 min 35 s chacune, de 18:16Z a 18:43Z).
    """
    if not motif:
        return False
    return motif.startswith("combined-tree-") or motif == (
        "twin-collision-timeout:open-claims"
    )

#: Verdict d'une PR que la passe n'a pas EVALUEE (arret sur le budget de
#: duree, #28009).
#:
#: Distinct de `skipped` : une PR `skipped` a ete EVALUEE puis refusee ; une
#: PR `unevaluated` n'a pas ete regardee. La ligne existe pour que la PR ne
#: disparaisse pas du bilan ; elle ne porte AUCUN cout d'evaluation, et
#: `merge_ready_pass_timing.py` l'ignore (il filtre sur `verdict` -- jamais
#: sur `review`, qui porte le litteral voisin `not-evaluated` pour une autre
#: raison : la porte de review n'a pas ete atteinte).
VERDICT_NOT_EVALUATED = "unevaluated"

#: Curseur de reprise d'une passe (revue du 22/11, #28009).
#:
#: `list_open_prs` rend les PRs **triees par numero croissant** ; sans
#: curseur, une passe arretee par le budget de duree repart de la file
#: entiere et s'arrete **au meme endroit** -- les PRs au-dessus de ce point
#: ne sont jamais evaluees (mesure du coordinateur sur le journal du 22/11 :
#: la borne aurait arrete la passe a #27652, et toutes les PRs au-dessus
#: seraient restees invisibles).
#:
#: Le curseur est le numero de la derniere PR **EVALUEE** : la passe
#: suivante commence apres elle, puis **boucle** (les PRs du dessous passent
#: en second temps). Chaque PR ouverte est donc evaluee en un nombre borne
#: de passes.
#:
#: Il vit dans un fichier a cote du journal -- meme dossier, meme duree de
#: vie, aucun mot de plus dans le journal (qui reste le contrat entre
#: l'organe qui produit et celui qui mesure). Un curseur illisible vaut
#: « depuis le debut » : la passe n'est jamais bloquee par son curseur.
PASS_CURSOR_FILENAME = "pass_cursor.json"


class CannotRunError(Exception):
    """Le run ne peut pas demarrer (jeton irresolu, env invalide)."""


class UnexpectedError(Exception):
    """Erreur inattendue d'un outil ou de l'API, non prevue par le contrat.

    Depuis #17672 (point 3), elle n'arrete plus le run par principe : le
    balayage distingue une erreur **attribuable a la PR** en cours (reponse
    illisible pour elle, rc hors contrat pour elle) -- journalisee
    ``run-error`` et le balayage continue -- d'une erreur de **portee
    generale** (jeton, quota, reseau), qui arrete tout (cf
    ``is_pass_wide``). Un ECHEC DE MERGE garde son propre disjoncteur
    (``MergeFailedError``) : il ne se confond pas avec ces deux cas.
    """


class PrTimeout(UnexpectedError):
    """Un delai de lecture a expire : la PR est SAISIE, jamais ROUGEE.

    Distincte d'`UnexpectedError` : une erreur inattendue nomme une
    anomalie et rougit le bilan de la passe (verdict `run-error`, rc=1) ;
    un delai expire ne prouve rien -- la mesure n'a pas abouti. La PR est
    donc journalisee `skipped` avec un motif de delai, le bilan ne compte
    ni erreur ni rouge, et la passe continue : le passage suivant
    reessaie. C'est ce que verrouille
    `test_merge_ready_timeout_bound.py::test_un_rc_124_ne_derive_rien`.
    """


class MergeFailedError(Exception):
    """La commande de merge a echoue -- arret du run (disjoncteur)."""


class BaseModifiedRaceError(Exception):
    """Le merge a echoue deux fois sur une course de base (#26771).

    Distinct de ``MergeFailedError`` : la course de base est **rejouable pour
    la PR**, donc le balayage CONTINUE -- la PR est journalisee ``skipped``
    avec le motif ``base-modified-race`` et les PRs suivantes sont evaluees.
    C'est la correction du passage de 15:16Z du 2026-11-15, qui a merge 11 PRs
    puis s'est arrete sur la 12e (``Base branch was modified``) et a fait
    attendre toute la suite de la file un passage de plus.
    """


#: Motif de la course de base, dans le texte d'echec de ``gh pr merge``
#: (GraphQL : « Base branch was modified. Review and try the merge again. »).
#: Reconnaissance **litterale** : un motif non reconnu n'est jamais lu comme
#: une course, il garde le disjoncteur. Une variante non ecrite ici ne serait
#: donc pas traitee -- c'est le compromis voulu (une lecture large des
#: messages d'erreur finirait par absorber de vrais echecs).
BASE_MODIFIED_MARKER = "base branch was modified"

#: Motif ecrit dans le journal pour une PR laissee par une course de base.
BASE_MODIFIED_RACE_REASON = "base-modified-race"


def is_base_modified_race(message: str) -> bool:
    """Le message d'echec decrit-il une course de base (#26771) ?"""
    return BASE_MODIFIED_MARKER in (message or "").lower()


# Marqueurs d'une erreur de PORTEE GENERALE : ce qui frappe tous les appels de
# la meme facon ne doit pas etre isole par PR, sinon une panne de jeton ou de
# quota se lit comme une collection de ``run-error`` attribuees a des PRs
# innocentes (#17672, point 3). Liste volontairement courte et litterale : un
# texte non reconnu fait ISOLER l'erreur (le balayage continue, rc=1, la PR
# est nommee), jamais l'inverse -- arreter le run sur un motif devine rendrait
# le balayage dependant d'une devinette.
PASS_WIDE_ERROR_MARKERS = (
    "bad credentials",
    "requires authentication",
    "rate limit",
    "http 401",
    "http 403",
    "could not resolve host",
    "no such host",
    "connection refused",
    "connection reset",
    "timed out",
)


def is_pass_wide(exc: BaseException) -> bool:
    """L'erreur frappe-t-elle TOUTE la passe (jeton, quota, reseau) ou une seule PR ?

    Le texte cherche est celui que les appels gh renseignent avec le stderr de
    l'outil (cf ``fetch_pr_view``), donc un refus d'authentification
    ou un quota epuise y figure tel que gh l'a ecrit.
    """
    text = str(exc).lower()
    return any(marker in text for marker in PASS_WIDE_ERROR_MARKERS)


# --- runner injectable --------------------------------------------------------


@dataclass(frozen=True)
class RunResult:
    returncode: int
    stdout: str
    stderr: str


class Runner(Protocol):
    """Contrat d'execution : un sous-processus capture, un sommeil."""

    def run(self, cmd: list[str], env: dict[str, str] | None = None) -> RunResult: ...

    def sleep(self, seconds: float) -> None: ...


class SubprocessRunner:
    """Runner reel : rc capture DIRECTEMENT (subprocess.returncode, jamais un pipe).

    Deux bornes, portees par le runner lui-meme :

    - `CMD_TIMEOUT_S` : delai d'UN sous-processus. Depasse, l'enfant est
      tue et le rc vaut `TIMEOUT_RC` (convention `timeout(1)`).
    - l'ECHEANCE DE PR` : posee par la boucle de passe (`set_pr_budget`),
      en SECONDES. Le runner en tire son instant limite -- le contrat
      reste dans un seul domaine d'horloge (le sien), et un runner de test
      peut la simuler sans horloge. Chaque sous-processus de la PR recoit
      alors `min(CMD_TIMEOUT_S, reste)` ; l'echeance passee, le runner ne
      lance plus rien et rend `TIMEOUT_RC` immediatement.
    - le DELAI PROPRE d'une etape (`set_cmd_own_deadline`) : il n'est PAS
      tronque par l'echeance de PR -- c'est l'ecart de #32336.
    """

    def __init__(self) -> None:
        self._pr_budget_s: float | None = None
        self._pr_deadline: float | None = None
        self.timeout_observer = None
        self.timeout_elapsed_s = 0.0
        self.pr_timeout_elapsed_s = 0.0
        self._cmd_timeout_s: float | None = None
        self._cmd_own_deadline: bool = False

    def set_pr_budget(self, budget_s: float | None) -> None:
        """Pose (ou leve) l'echeance de l'evaluation de la PR en cours.

        `None` = pas d'echeance (le reste de la passe). Le budget est en
        SECONDES : le runner en tire son instant limite, ce qui evite de
        melanger deux horloges.
        """
        self._pr_budget_s = budget_s
        self._pr_deadline = None
        if budget_s is not None:
            self.timeout_elapsed_s = 0.0
            self.pr_timeout_elapsed_s = 0.0

    def set_cmd_timeout(self, timeout_s: float | None) -> None:
        """Pose (ou leve) le delai du prochain sous-processus.

        `None` = le delai commun (`CMD_TIMEOUT_S`) s'applique. Un delai
        pose s'applique au prochain `run` seulement si l'appelant le
        repose : c'est ce qui permet a une etape d'avoir SON delai sans
        que les autres sous-processus de la meme PR en heredent.

        Un delai pose ICI est un delai de commande ordinaire : il est
        tronque par le reliquat de l'echeance de PR. Pour un delai
        PROPRE d'etape, voir `set_cmd_own_deadline`.
        """
        self._cmd_timeout_s = timeout_s
        self._cmd_own_deadline = False

    def set_cmd_own_deadline(self, timeout_s: float | None) -> None:
        """Pose (ou leve) le delai PROPRE de la prochaine etape.

        Difference avec `set_cmd_timeout` : un delai PROPRE n'est pas
        tronque par l'echeance de PR. L'echeance de PR est un horizon
        d'EVALUATION (toutes les etapes cumulees) ; une etape qui a son
        propre delai (l'arbre combine : 900 s ; les revendications
        d'ordinal : 600 s) en a un qui lui est propre, et l'echeance
        d'evaluation -- surtout en mode degrade, ou elle tombe a 275 s --
        ne doit pas la couper.

        Le temps que l'etape consomme est MIS EN PAUSE pour le budget de
        la PR : l'echeance de PR est repoussee de la duree consommee, et
        les etapes suivantes de la meme PR retrouvent leur reliquat.

        C'est l'ecart mesure de #32336 : le mode degrade tronquait l'etape
        arbre combine a 275 s, et les PRs approuvees et `clean` etaient
        saisies en cascade sur `combined-tree-timeout`.
        """
        self._cmd_timeout_s = timeout_s
        self._cmd_own_deadline = timeout_s is not None

    def _remaining_s(self) -> float | None:
        """Reste avant l'echeance de la PR, ou None s'il n'y en a pas."""
        if self._pr_budget_s is None:
            return None
        if self._pr_deadline is None:
            self._pr_deadline = time.monotonic() + self._pr_budget_s
        return self._pr_deadline - time.monotonic()

    def run(self, cmd: list[str], env: dict[str, str] | None = None) -> RunResult:
        # cwd epingle a la racine du depot : les argv d'organes sont RELATIFS
        # (cf. ``_repo_relative``) -- c'est ce qui les rend resolus ici, et le
        # journal independant du chemin du worktree de la machine.
        timeout = CMD_TIMEOUT_S
        propre = False
        if self._cmd_timeout_s is not None:
            timeout = self._cmd_timeout_s
            propre = self._cmd_own_deadline
        remaining = self._remaining_s()
        if remaining is not None:
            if remaining <= 0:
                # Echeance de la PR passee : rien ne part. La mesure est
                # IMPOSSIBLE, pas negative -- d'ou le meme rc qu'un delai
                # de sous-processus.
                res = RunResult(
                    TIMEOUT_RC, "",
                    f"echeance de PR atteinte avant {cmd[0] if cmd else '?'}",
                )
                if callable(self.timeout_observer):
                    self.timeout_observer(cmd, res.returncode, 0.0)
                return res
            if not propre:
                timeout = min(timeout, remaining)
            # Une etape a delai PROPRE garde SON delai : le reliquat de
            # l'echeance de PR ne la tronque pas (#32336). Le temps qu'elle
            # consomme est mis en PAUSE pour le budget de la PR -- cf le
            # `finally` plus bas.
        depart = time.monotonic()
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=env,
                cwd=REPO_ROOT,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            res = RunResult(
                TIMEOUT_RC, "",
                f"delai depasse ({timeout:.0f} s) sur {cmd[0] if cmd else '?'}",
            )
            self.timeout_elapsed_s += timeout
            self.pr_timeout_elapsed_s += timeout
            if callable(self.timeout_observer):
                self.timeout_observer(cmd, res.returncode, timeout)
            return res
        finally:
            if propre and self._pr_deadline is not None:
                # L'etape a depense du temps qui n'etait PAS celui du
                # budget de la PR : l'echeance de PR est repoussee de la
                # duree consommee, et les etapes suivantes de la meme PR
                # retrouvent leur reliquat.
                self._pr_deadline += time.monotonic() - depart
        return RunResult(proc.returncode, proc.stdout or "", proc.stderr or "")

    def run_many(
        self, cmds: list[list[str]], env: dict[str, str] | None = None
    ) -> list[RunResult]:
        """Execute plusieurs LECTURES en parallele (rechauffage, #26799).

        Le parallélisme ne porte que sur des lectures : les merges, eux,
        restent strictement sequentiels (contrainte de #26799). L'ordre des
        resultats suit l'ordre des commandes.
        """
        if not cmds:
            return []
        if len(cmds) == 1:
            return [self.run(cmds[0], env)]
        with ThreadPoolExecutor(
            max_workers=min(WARMUP_MAX_WORKERS, len(cmds))
        ) as pool:
            futures = [pool.submit(self.run, cmd, env) for cmd in cmds]
            return [future.result() for future in futures]

    def sleep(self, seconds: float) -> None:
        time.sleep(seconds)


def _set_pr_budget(runner: Runner, budget_s: float | None) -> None:
    """Pose l'echeance de PR sur le runner -- s'il sait la porter.

    Le contrat `Runner` n'impose PAS `set_pr_budget` : les runners de test
    n'en ont pas besoin, et un runner qui ne sait pas est traite comme un
    runner sans echeance (la borne par sous-processus, `CMD_TIMEOUT_S`,
    s'applique quand meme). Meme convention que `run_many` plus bas.
    """
    setter = getattr(runner, "set_pr_budget", None)
    if callable(setter):
        setter(budget_s)


def _set_cmd_timeout(runner: Runner, timeout_s: float | None) -> None:
    """Pose le delai du prochain sous-processus -- s'il sait le porter.

    Meme convention que `_set_pr_budget` : un runner qui n'expose pas
    `set_cmd_timeout` (les fakes de test, la plupart) est traite comme un
    runner sans delai propre, et le delai commun `CMD_TIMEOUT_S` s'applique
    -- c'est-a-dire le comportement d'AVANT, inchange. Le contrat `Runner`
    n'est donc pas etendu : aucun fake n'a a changer.
    """
    setter = getattr(runner, "set_cmd_timeout", None)
    if callable(setter):
        setter(timeout_s)


def _set_cmd_own_deadline(runner: Runner, timeout_s: float | None) -> None:
    """Pose le delai PROPRE de la prochaine etape -- s'il sait le porter.

    Un delai PROPRE n'est pas tronque par l'echeance de PR (#32336) : une
    etape qui a son propre delai le garde, meme en mode degrade, ou
    l'echeance d'evaluation tombe a 275 s.

    Meme convention que `_set_cmd_timeout` : un runner qui n'expose pas
    `set_cmd_own_deadline` (les fakes de test) retombe sur
    `set_cmd_timeout` -- c'est-a-dire le comportement d'AVANT, inchange.
    Le contrat `Runner` n'est donc pas etendu : aucun fake n'a a changer.
    """
    setter = getattr(runner, "set_cmd_own_deadline", None)
    if callable(setter):
        setter(timeout_s)
        return
    _set_cmd_timeout(runner, timeout_s)


def run_reads(
    runner: Runner, cmds: list[list[str]], gh_env: dict[str, str]
) -> list[RunResult]:
    """Execute des lectures, en parallele si le runner le permet.

    Le repli est SEQUENTIEL : un runner de test (ou tout runner qui n'implemente
    pas ``run_many``) reste utilisable tel quel, et l'ordre des lectures est
    alors deterministe.
    """
    many = getattr(runner, "run_many", None)
    if callable(many):
        return list(many(cmds, env=gh_env))
    return [runner.run(cmd, gh_env) for cmd in cmds]


# --- petites pieces pures -----------------------------------------------------


@dataclass(frozen=True)
class PRVerdict:
    """Verdict terminal d'une PR pour ce run (forme de la ligne de journal)."""

    pr: int
    head: str | None
    verdict: str  # skipped | would-merge | merged | merge-failed | run-error | unevaluated
    reason: str | None
    merged: bool
    #: Disposition de review classee a ``head`` (point 1 de #17672) ; une ligne
    #: ecrite avant evaluation (erreur inattendue) porte ``not-evaluated``.
    review: str = NOT_EVALUATED
    #: Etat de la porte STACK mesuree en processus (#22005) :
    #: ``measured`` | ``unmeasured``. ``None`` = la porte n'a pas ete
    #: atteinte (skip en amont).
    stack: str | None = None
    #: Incidents de mesure de la porte STACK, quand la porte en a publie.
    stack_incidents: tuple[str, ...] | None = None
    #: La RAISON du rouge quand elle est mesurable (section FAILURES de
    #: pytest, 22/11) : sans elle, le journal dit QUOI a rouge et force le
    #: lecteur a DEVINER pourquoi.
    detail: str | None = None
    #: Mode d'evaluation (#31048) : ``None`` = passe normale. ``single-pr`` =
    #: mode ``--pr N`` ; ``replay`` = mode ``--pr N --base <sha>``, borne aux
    #: portes d'arbre.
    mode: str | None = None
    #: Drapeaux qui ont leve une porte, nommee : ``self-signed:coordinator-
    #: approval``, ``harness:scope-exclusions``. Une porte levee est
    #: JOURNALISEE, jamais sautee en silence (#31048).
    lifts: tuple[str, ...] | None = None

    def journal_dict(self) -> dict:
        row = {
            "ts": utc_now_iso(),
            "pr": self.pr,
            "head": self.head,
            "verdict": self.verdict,
            "reason": self.reason,
            "merged": self.merged,
            "review": self.review,
            "stack": self.stack,
        }
        if self.stack_incidents:
            row["stack_incidents"] = list(self.stack_incidents)
        if self.detail:
            row["detail"] = self.detail
        if self.mode:
            row["mode"] = self.mode
        if self.lifts:
            row["lifts"] = list(self.lifts)
        return row


@dataclass(frozen=True)
class PrMode:
    """Mode d'evaluation d'UNE PR nommee (#31048).

    La voie manuelle du coordinateur (PR signees ``myia-ai-01`` impossibles a
    approuver par le meme compte, PRs de harnais) rejouait a la main une
    partie des portes, ou aucune ; ce correctif vivait hors depot et mourait
    au nettoyage de ``.tmp/``. Ce mode rend cette voie OUTILLEE : les portes
    d'arbre restent jouees, et les deux seules portes qui etaient sautees a la
    main deviennent des drapeaux explicites, chacun journalise.

    ``base`` non nul = REPLAY : la paire ``(base, tete)`` d'un cas fondeur ou
    d'une PR deja fusionnee est rejouee sur les portes d'arbre seules. Un
    replay ne fusionne jamais (``--apply`` est refuse avec ``--base``).
    """

    self_signed: bool = False
    harness: bool = False
    base: str | None = None

    @property
    def replay(self) -> bool:
        return self.base is not None

    def lifts(self) -> tuple[str, ...]:
        rows: list[str] = []
        if self.self_signed:
            rows.append("self-signed:coordinator-approval")
        if self.harness:
            rows.append("harness:scope-exclusions")
        return tuple(rows)

    def label(self) -> str:
        return "replay" if self.replay else "single-pr"


def utc_now_iso() -> str:
    """Horodatage UTC explicite, suffixe Z (jamais une heure locale nue)."""
    return _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _clock() -> float:
    """Horloge monotone du run.

    Point d'injection pour les tests : la borne de duree d'une passe (#28009)
    se lit sur cette horloge, et un test doit pouvoir la faire avancer sans
    attendre 45 minutes.
    """
    return time.monotonic()


def default_journal_path() -> Path:
    base = Path(os.environ.get("LOCALAPPDATA") or Path.home() / "AppData" / "Local")
    return base / "CoursIA" / "merge_ready" / "journal.jsonl"


def pass_cursor_path(journal_path: Path) -> Path:
    """Le fichier de curseur de reprise : a cote du journal, jamais dedans."""
    return journal_path.parent / PASS_CURSOR_FILENAME


def read_pass_cursor(journal_path: Path) -> int | None:
    """Le numero apres lequel la prochaine passe commence.

    `None` = depuis le debut de la file. Un curseur absent, illisible ou
    aberrant vaut `None` : le curseur ameliore la fairness, il ne bloque
    jamais une passe (fail-OPEN, comme le reste du harnais).
    """
    try:
        brut = json.loads(pass_cursor_path(journal_path).read_text(encoding="utf-8"))
        valeur = int(brut["after"])
    except (OSError, ValueError, KeyError, TypeError):
        return None
    return valeur if valeur > 0 else None


def write_pass_cursor(journal_path: Path, after: int | None) -> None:
    """Ecrit le curseur de reprise ; `None` le retire.

    Un echec d'ecriture n'interrompt PAS la passe : le curseur est un
    raccourci, pas une condition de service.
    """
    chemin = pass_cursor_path(journal_path)
    try:
        chemin.parent.mkdir(parents=True, exist_ok=True)
        if after is None:
            chemin.unlink(missing_ok=True)
            return
        chemin.write_text(json.dumps({"after": int(after)}), encoding="utf-8")
    except (OSError, TypeError, ValueError):
        pass


#: Fenetre de temps (s) sur laquelle une expiration reste retenue pour le
#: report en fin d'ordre (#30525, review du 05/12).
#:
#: La fenetre est une DUREE, pas un nombre de lignes : une passe ecrit une
#: ligne par PR du pool, donc les lignes `timeout` d'une passe peuvent se
#: trouver a plus de 50 lignes de la fin. Sur le journal de production
#: (187 Mo, 05/12), les 300 dernieres lignes portaient 31 expirations --
#: les 50 dernieres, ZERO.
PASS_DEFERRED_WINDOW_S = 7200.0

#: Taille du bloc lu EN ARRIERE (`seek`) pour trouver la queue du journal.
#:
#: Le journal de production fait 187 Mo : le lire entierement coute 3,0 s et
#: 1,6 Gio de pic par passe, pour une poignee de lignes utiles.
JOURNAL_TAIL_BLOCK_BYTES = 1024 * 1024

#: Lecture de la queue d'une **archive compressee** du journal (#32481) : un
#: gzip ne se lit pas en arriere par blocs, donc la queue est rendue par le
#: lecteur borne du module de rotation. Le budget borne la memoire ; le cout
#: de la decompression d'un gzip etant sequentiel, il est dit ici.
TAIL_LIGNES_ARCHIVE = 20000
TAIL_BYTES_ARCHIVE = 4 * 1024 * 1024


def _ts_de_ligne(ligne: str) -> float | None:
    """L'horodatage d'une ligne de journal, en secondes UTC (`None` sinon)."""
    try:
        row = json.loads(ligne)
    except ValueError:
        return None
    ts = row.get("ts") if isinstance(row, dict) else None
    if not isinstance(ts, str):
        return None
    try:
        moment = _dt.datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        return None
    return moment.replace(tzinfo=_dt.timezone.utc).timestamp()


def _lignes_recentes_piece(
    partie: Path, window_s: float, limite: float | None
) -> tuple[list[str], float | None]:
    """Les lignes d'une piece, lues EN ARRIERE, jusqu'a couvrir la fenetre.

    `limite` est la borne **deja connue** (la fenetre deduite de la piece
    la plus recente) : elle est reprise telle quelle, pour que la lecture
    s'arrete au meme endroit quelle que soit la piece parcourue.
    """
    try:
        taille = partie.stat().st_size
    except OSError:
        return [], limite
    if taille <= 0:
        return [], limite
    lignes: list[str] = []
    position = taille
    try:
        with partie.open("rb") as fh:
            while position > 0:
                bloc = min(JOURNAL_TAIL_BLOCK_BYTES, position)
                position -= bloc
                fh.seek(position)
                texte = fh.read(bloc).decode("utf-8", errors="replace")
                if position > 0:
                    # La premiere ligne du bloc est COPIE : elle est jetee.
                    coupure = texte.find("\n")
                    if coupure < 0:
                        lignes = []
                        continue
                    texte = texte[coupure + 1:]
                lignes = texte.splitlines() + lignes
                if limite is None:
                    ts_max = None
                    for ligne in lignes[-64:]:
                        ts = _ts_de_ligne(ligne)
                        if ts is not None:
                            ts_max = ts
                    if ts_max is None:
                        continue
                    limite = ts_max - window_s
                ts_min = None
                for ligne in lignes[:64]:
                    ts = _ts_de_ligne(ligne)
                    if ts is not None:
                        ts_min = ts
                        break
                if ts_min is not None and ts_min < limite:
                    break
    except OSError:
        return lignes, limite
    return lignes, limite


def _lignes_recentes(journal_path: Path, window_s: float) -> list[str]:
    """Les lignes de journal des `window_s` dernieres SECONDES.

    La lecture se fait PAR BLOCS EN ARRIERE (`seek`), et s'arrete des que la
    fenetre est couverte : le journal de production fait 187 Mo et le lire
    entierement coute 3,0 s et 1,6 Gio de pic par passe.

    Les **PIECES** sont parcourues de la plus recente a la plus ancienne
    (#32481) : apres une rotation, le journal courant est vide et la queue
    vit dans l'archive. Sans ce parcours, la memoire des PRs differees
    repartait vide a chaque rotation -- fail-OPEN assume dans le docstring
    de ``read_pass_deferred``, mais l'impact est de l'ordre de la fairness.

    La fenetre est elle-mesuree par le JOURNAL (son horodatage le plus
    recent), pas par l'horloge du poste : une machine qui dort entre deux
    passes ne voit donc pas ses expirations disparaitre.
    """
    lignes: list[str] = []
    limite: float | None = None
    for partie in reversed(journal_parts(journal_path)):
        if partie.name.endswith(".jsonl.gz"):
            # Un gzip ne se lit pas en arriere par blocs : la queue de la
            # piece est rendue par le lecteur borne du module de rotation.
            bloc = tail_lignes(
                partie, limit=TAIL_LIGNES_ARCHIVE, budget=TAIL_BYTES_ARCHIVE
            )
        else:
            bloc, limite = _lignes_recentes_piece(partie, window_s, limite)
        if not bloc:
            continue
        lignes = bloc + lignes
        if limite is None:
            ts_max = None
            for ligne in lignes[-64:]:
                ts = _ts_de_ligne(ligne)
                if ts is not None:
                    ts_max = ts
            if ts_max is None:
                continue
            limite = ts_max - window_s
        ts_min = _ts_de_ligne(lignes[0]) if lignes else None
        if ts_min is not None and ts_min < limite:
            break
    # Fenetre appliquee : une ligne plus ancienne que la limite n'appartient
    # pas a la fenetre des passes recentes.
    ts_max = None
    for ligne in lignes[-64:]:
        ts = _ts_de_ligne(ligne)
        if ts is not None:
            ts_max = ts
    if ts_max is None:
        return lignes
    limite = ts_max - window_s
    return [
        ligne
        for ligne in lignes
        if (ts := _ts_de_ligne(ligne)) is None or ts >= limite
    ]


def read_pass_deferred(
    journal_path: Path, window_s: float = PASS_DEFERRED_WINDOW_S
) -> set[int]:
    """Les PRs dont l'evaluation a expire, a remettre en fin d'ordre.

    Issue #28973 : une PR qui rend `*-timeout` ne doit pas consommer le
    budget des passes suivantes AVANT les autres. Elle reste dans la file
    (elle n'est jamais ecartee) -- mais elle passe en fin d'ordre, pour que
    les PRs qui aboutissent soient servies d'abord.

    La memoire est lue dans le JOURNAL, sur une FENETRE DE TEMPS -- jamais
    sur un nombre de lignes (#30525, review du 05/12) : une passe ecrit une
    ligne par PR du pool, donc les lignes `timeout` d'une passe se trouvent
    a plus de 50 lignes de la fin, et la lecture des "50 dernieres lignes"
    ne les voyait jamais. La lecture se fait par `seek` : le journal de
    production fait 187 Mo.

    Une PR dont l'evaluation a ABOUTI n'est plus differee : le journal porte
    son `merged`, et le report est donc passager. Un journal absent,
    illisible ou une ligne malformee valent une memoire VIDE : la fairness
    ameliore le service, elle ne bloque jamais une passe (fail-OPEN).
    """
    expirees: set[int] = set()
    reussies: set[int] = set()
    for ligne in _lignes_recentes(journal_path, window_s):
        ligne = ligne.strip()
        if not ligne:
            continue
        try:
            row = json.loads(ligne)
        except ValueError:
            continue
        if not isinstance(row, dict):
            continue
        pr = row.get("pr")
        if not isinstance(pr, int):
            continue
        motif = row.get("reason")
        if isinstance(motif, str) and "timeout" in motif:
            expirees.add(pr)
        if row.get("merged") is True:
            reussies.add(pr)
    return expirees - reussies


def _ordonner_avec_differees(prs: list[int], differees: set[int]) -> list[int]:
    """Les PRs dont l'evaluation a expire passent EN FIN de liste.

    L'ordre relatif des PRs non differees est conserve (#28973) : la passe
    continue a tourner dans le meme ordre, seule la PR qui a expire change
    de place. Une PR differee qui ABOUTIT sort de la memoire (le journal ne
    porte plus de timeout pour elle) : le report est donc passager.
    """
    if not differees:
        return list(prs)
    tete = [pr for pr in prs if pr not in differees]
    queue = [pr for pr in prs if pr in differees]
    return tete + queue


def _ordonner_apres_curseur(prs: list[int], curseur: int | None) -> list[int]:
    """Les PRs **au-dessus** du curseur d'abord, puis celles du dessous.

    La passe **boucle** : elle ne s'arrete plus toujours au meme endroit.
    L'ordre reste croissant par numero dans chaque groupe (c'est l'ordre de
    `list_open_prs`).
    """
    if curseur is None:
        return list(prs)
    return sorted(prs, key=lambda n: (0 if n > curseur else 1, n))


def _ordonner_par_priorite(prs: list[int], approuvees: set[int]) -> list[int]:
    """Les PRs **approuvees a la tete exacte** d'abord, puis les autres.

    Ordre du coordinateur (#28009) : une PR approuvee est la seule qui puisse
    etre mergee, elle ne doit pas attendre derriere les autres quand la passe
    s'arrete sur son budget de duree. L'ordre RECUE est conserve DANS CHAQUE
    groupe (croissant, curseur de reprise compris) : un groupe trop gros pour
    une passe reprend donc apres sa derniere PR evaluee, lui aussi -- sans
    cela la passe repartirait des memes PRs approuvees et affamerait la fin du
    groupe, le defaut meme que le curseur ferme pour la file entiere.
    """
    avant = [pr for pr in prs if pr in approuvees]
    reste = [pr for pr in prs if pr not in approuvees]
    return avant + reste


# --- lecture GROUPEE des approbations (ordre de service, #28009) -----------------
#
# La priorite a besoin de savoir, pour TOUT le pool ouvert, si la derniere
# voix du coordinateur est un APPROVED pose sur la tete courante. Elle ne sort
# pas de la lecture de liste : ``gh pr list --json latestReviews`` rend un
# ``commit.oid`` VIDE pour une approbation (mesure du 27/11 sur #28848 et
# #28849) -- il ne prouve pas la tete. Elle ne se prend pas non plus PR par
# PR : ce serait une lecture par PR, sur le jeton partage du coordinateur.
#
# UNE lecture GraphQL paginee a l'ouverture de la passe, filtree PAR AUTEUR
# sur chacune des voix du coordinateur : par PR elle ne porte que les
# dernieres reviews du coordinateur (etat, corps, date, oid). Mesure sur le
# pool reel du 27/11 : 255 PRs, 6 pages, 207 Kio, 14 s. Chaque rangee est
# remise au canon de l'etape 2ter (``coordinator_approval_oid`` : latest-wins
# sur les voix typees, APPROVED reel seulement) -- jamais reclassee ici.
#
# La page est celle du canon du triage (``pool_review_verdicts.PAGE_SIZE``) :
# 100 PRs x reviews font 504 sur ce depot (mesure du 20/09).

#: PRs ouvertes par page GraphQL.
PRIORITE_PAGE = 50
#: Garde pathologique : 20 pages x 50 = 1 000 PRs ouvertes ; au-dela, la
#: lecture est INCOMPLETE, donc non mesuree.
PRIORITE_MAX_PAGES = 20
#: Dernieres reviews du coordinateur lues par PR et par voix : la derniere
#: VOIX gouverne, il en faut plus d'une pour qu'un COMMENTED muet poste apres
#: un APPROVED ne le masque pas.
PRIORITE_REVUES = 10
#: Borne de DUREE de la lecture entiere (mesure : 14 s pour 6 pages), portee
#: par le runner comme l'echeance d'une PR.
PRIORITE_BUDGET_S = 90.0
#: Un login entre dans la requete GraphQL : il est borne a la grammaire des
#: logins GitHub avant d'y etre ecrit (fail-closed : hors grammaire, la
#: lecture n'est pas mesuree).
PRIORITE_LOGIN_RE = re.compile(r"^[A-Za-z0-9-]+(?:\[bot\])?$")

PRIORITE_QUERY = """
query($after: String) {
  repository(owner: "%s", name: "%s") {
    pullRequests(first: %d, states: OPEN, after: $after,
                 orderBy: {field: CREATED_AT, direction: ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number
        headRefOid
        %s
      }
    }
  }
}
"""

PRIORITE_LUE = "mesuree"
PRIORITE_NON_MESUREE = "non-mesuree"


def _priorite_aliases() -> dict[str, str]:
    """Alias GraphQL -> login de la voix du coordinateur que lit cet alias."""
    return {
        f"voix{index}": login
        for index, login in enumerate(sorted(COORDINATOR_VOICES))
    }


def _priorite_query() -> str:
    """La requete d'une page ; leve ``ValueError`` sur un login hors grammaire."""
    owner, _, name = REPO.partition("/")
    champs = []
    for alias, login in sorted(_priorite_aliases().items()):
        if not PRIORITE_LOGIN_RE.match(login):
            raise ValueError(f"login hors grammaire : {login!r}")
        champs.append(
            f'{alias}: reviews(last: {PRIORITE_REVUES}, author: "{login}") '
            "{ totalCount nodes { state body submittedAt "
            "author { login __typename } commit { oid } } }"
        )
    return PRIORITE_QUERY % (owner, name, PRIORITE_PAGE, "\n".join(champs))


def _priorite_motif(texte: str) -> str:
    """Premiere ligne non vide d'un diagnostic, bornee.

    Le motif d'une lecture non mesuree est imprime dans le bilan : il nomme
    la CAUSE (stderr du runner, message GraphQL), pas le seul code de retour.
    """
    for ligne in (texte or "").splitlines():
        ligne = " ".join(ligne.split())
        if ligne:
            return ligne[:160]
    return ""


def _priorite_page(brut: str, noeuds: list[dict]) -> tuple[bool, str | None]:
    """Range une page dans ``noeuds`` ; dit s'il y en a une autre (curseur).

    Une reponse illisible, une erreur GraphQL ou un payload sans
    ``pullRequests`` leve ``UnexpectedError`` : une page doit etre LUE ENTIERE
    pour compter.
    """
    try:
        data = json.loads(brut)
    except json.JSONDecodeError as exc:
        raise UnexpectedError(f"page priorite : stdout illisible ({exc})") from exc
    if not isinstance(data, dict):
        raise UnexpectedError("page priorite : reponse illisible")
    if data.get("errors"):
        erreurs = data["errors"]
        premiere = erreurs[0] if isinstance(erreurs, list) and erreurs else None
        cause = (
            _priorite_motif(str(premiere.get("message") or ""))
            if isinstance(premiere, dict) else ""
        )
        raise UnexpectedError(
            "page priorite : erreur GraphQL" + (f" : {cause}" if cause else "")
        )
    donnees = data.get("data") if isinstance(data.get("data"), dict) else {}
    depot = donnees.get("repository") if isinstance(donnees.get("repository"), dict) else {}
    pulls = depot.get("pullRequests")
    if not isinstance(pulls, dict) or not isinstance(pulls.get("nodes"), list):
        raise UnexpectedError("page priorite : pullRequests absent du payload")
    noeuds.extend(node for node in pulls["nodes"] if isinstance(node, dict))
    info = pulls.get("pageInfo") if isinstance(pulls.get("pageInfo"), dict) else {}
    if not info.get("hasNextPage"):
        return False, None
    return True, (str(info.get("endCursor") or "") or None)


def _priorite_approuvees(noeuds: list[dict]) -> tuple[set[int], list[int]]:
    """PRs approuvees a la TETE EXACTE, et PRs dont la lecture est INCOMPLETE.

    L'incompletude est nommee, jamais lue comme une absence d'approbation :
    une PR sans tete lue, ou dont une voix du coordinateur a plus de reviews
    que la fenetre, n'est priorisee par personne -- elle garde sa place dans
    l'ordre du curseur.
    """
    approuvees: set[int] = set()
    tronquees: list[int] = []
    for node in noeuds:
        if not isinstance(node, dict) or not isinstance(node.get("number"), int):
            continue
        numero = node["number"]
        tete = str(node.get("headRefOid") or "")
        rangees: list[dict] = []
        complete = bool(tete)
        for alias in sorted(_priorite_aliases()):
            connexion = node.get(alias)
            revues = connexion.get("nodes") if isinstance(connexion, dict) else None
            if not isinstance(revues, list):
                complete = False
                continue
            total = connexion.get("totalCount")
            if isinstance(total, int) and total > len(revues):
                complete = False
            for revue in revues:
                if not isinstance(revue, dict):
                    continue
                auteur = revue.get("author")
                commit = revue.get("commit")
                rangees.append({
                    # Forme canonique de ``_typed_reviews`` : le TYPE est porte
                    # par la ligne (``author.__typename``), jamais sonde.
                    "author": dict(auteur) if isinstance(auteur, dict) else {},
                    "state": revue.get("state") or "",
                    "body": revue.get("body") or "",
                    "submittedAt": revue.get("submittedAt") or "",
                    "commit": {
                        "oid": (commit.get("oid") if isinstance(commit, dict) else "")
                        or "",
                    },
                })
        if not complete:
            tronquees.append(numero)
            continue
        # Canon de l'etape 2ter, sans runner (lecture pure des rangees typees).
        if coordinator_approval_oid({"reviews": rangees}) == tete:
            approuvees.add(numero)
    return approuvees, tronquees


def lire_priorite(runner: Runner, gh_env: dict[str, str]) -> dict:
    """Approbations du coordinateur sur le pool ouvert, en UNE lecture paginee.

    Rend toujours un etat NOMME -- jamais un ensemble vide qui se lirait
    « aucune PR approuvee » : ``{"lecture": "mesuree", "approuvees": {...},
    "tronquees": [...], "pages": n, "lues": n}`` ou ``{"lecture":
    "non-mesuree", "motif": "..."}``.

    Renseignement d'ORDRE : il decide de la seule PLACE d'une PR dans la
    file. Aucune panne de cette lecture ne peut donc arreter ou rougir la
    passe -- quelle qu'en soit la forme (rc non nul, delai, sortie illisible,
    exception du runner) : elle vaut « priorite non mesuree », et l'ordre du
    curseur s'applique seul. Le verdict de chaque PR, lui, ne change pas : il
    releve l'approbation a l'etape 2ter, en lecture TYPEE, sur la tete
    evaluee -- la priorite ne cree jamais une approbation.
    """
    try:
        requete = _priorite_query()
    except ValueError as exc:
        return {"lecture": PRIORITE_NON_MESUREE, "motif": str(exc)}
    _set_pr_budget(runner, PRIORITE_BUDGET_S)
    try:
        apres: str | None = None
        noeuds: list[dict] = []
        pages = 0
        while True:
            cmd = ["gh", "api", "graphql", "-f", "query=" + requete]
            if apres:
                # Le nom de la variable est celui de la requete (``$after``) :
                # mesure du 27/11 -- sous un autre nom, le serveur rend la
                # PREMIERE page a chaque tour et la garde de pages sonne.
                cmd += ["-f", "after=" + apres]
            res = runner.run(cmd, env=gh_env)
            pages += 1
            if res.returncode != 0:
                # Le code de retour seul ne dit rien d'actionnable : le motif
                # porte la cause lue sur stderr (mesure du 27/11 -- quota
                # GraphQL epuise : « page 1 rc=1 » ne nommait pas la limite).
                cause = _priorite_motif(res.stderr)
                return {
                    "lecture": PRIORITE_NON_MESUREE,
                    "motif": (f"page {pages} rc={res.returncode}"
                              + (f" : {cause}" if cause else ""))[:200],
                }
            suite, curseur = _priorite_page(res.stdout, noeuds)
            if not suite:
                break
            if pages >= PRIORITE_MAX_PAGES:
                return {
                    "lecture": PRIORITE_NON_MESUREE,
                    "motif": f"garde de {PRIORITE_MAX_PAGES} pages atteinte",
                }
            if not curseur:
                return {"lecture": PRIORITE_NON_MESUREE,
                        "motif": "page sans curseur"}
            apres = curseur
    except Exception as exc:  # noqa: BLE001 -- lecture d'ORDRE, cf docstring
        # Motif sur UNE ligne : le resume humain l'imprime en fin de ligne, et
        # le message d'un runner de test cite la requete (multiligne).
        motif = " ".join(f"{type(exc).__name__} : {exc}".split())
        return {"lecture": PRIORITE_NON_MESUREE, "motif": motif[:200]}
    finally:
        # La borne se leve TOUJOURS : une borne qui fuit sur la boucle
        # tronquerait l'evaluation des PRs a celle d'une lecture annexe.
        _set_pr_budget(runner, None)
    approuvees, tronquees = _priorite_approuvees(noeuds)
    return {
        "lecture": PRIORITE_LUE,
        "approuvees": approuvees,
        "tronquees": tronquees,
        "pages": pages,
        "lues": len(noeuds),
    }


def _priorite_resume(priorite: dict) -> dict:
    """La priorite sous forme de payload (le bilan la nomme toujours)."""
    if priorite.get("lecture") != PRIORITE_LUE:
        return {"read": "unreadable", "reason": str(priorite.get("motif") or "")}
    return {
        "read": "measured",
        "approved": sorted(priorite.get("approuvees") or ()),
        "truncated": sorted(priorite.get("tronquees") or ()),
        "pages": int(priorite.get("pages") or 0),
        "read_prs": int(priorite.get("lues") or 0),
    }


# Une retenue decidee par le coordinateur (collision, ordre de stack,
# arbitrage en attente) est invisible aux portes comme a B.0 : un would-merge
# ne dit pas que j'ai decide de merger. Avant ce fichier, les retenues
# vivaient dans un hold.txt de scratchpad de SESSION, que cet organe ne
# lisait pas -- un run --apply, ou la tache planifiee, les aurait ignorees.
HOLD_LINE = re.compile(r"^(\d+)(?:\s+(.*))?$")
MAIN_RED_HOLD_PREFIX = "main-red-sentinel "
MAIN_RED_HOLD_NUMBER = 0  # identifiant global reserve, jamais un numero de PR
SCRIPTS_TESTS_CHECK = "Scripts Tests (CPU)"

#: L'issue canonique du rouge de `main` (#26706). La sentinelle ne se
#: contente plus de retenir les merges : elle ouvre (ou REUTILISE) UNE issue
#: vivante, que la lane de reparation reclame (`[CLAIMED]`) et que la PR de
#: reparation nomme (`See #`). La FERMETURE appartient a la sentinelle, qui la
#: fait au VERT mesure -- pas au merge du correctif, qui precede le rejeu de
#: `main`. Un episode = une issue, pas une issue par run : le titre est le
#: prefixe ci-dessous, suivi du check et du test en echec.
MAIN_RED_ISSUE_TITLE_PREFIX = "[main-red]"

#: Marqueur HTML de l'issue du rouge. Le titre est l'index (GitHub indexe
#: `main-red`, pas les crochets) ; le marqueur, lui, survit a une
#: renumeration par un humain et se relit par `grep` dans le depot comme
#: sur GitHub. Les deux sont poses sur l'issue.
MAIN_RED_ISSUE_MARKER = "<!-- coursia:main-red-sentinel -->"

#: Borne ECRITE de la remontee dans l'historique de `main` (#24828, revue
#: ai-01 du 2026-11-10, point 1). On juge le dernier commit qui porte un
#: VERDICT TERMINE de `Scripts Tests (CPU)` ; au-dela de cette borne, et
#: seulement au-dela, l'organe refuse de demarrer (fail-closed).
MAIN_RED_HISTORY_LIMIT = 20

#: Conclusions qui portent un VERDICT DE CODE. Seul `failure` pose la
#: retenue, `success` la retire. Tout le reste -- `cancelled`,
#: `timed_out`, `action_required`, `skipped`, `stale` -- est de l'INFRA :
#: une annulation ou un runner perdu n'est pas une regression, et le
#: verdict remonte au commit precedent (point 2 de la meme revue).
MAIN_RED_CODE_VERDICTS = ("success", "failure")

#: Etapes d'INFRASTRUCTURE du job `Scripts Tests (CPU)`. Une `failure` dont
#: la PREMIERE etape en echec est l'une d'elles n'est pas un verdict de code :
#: le job n'a pas execute un seul test. Le cas mesure (12/11, run 43316243195,
#: job 131524893709, runner `myia-ai-01-wsl-14`) : l'etape
#: `actions/checkout@v4` a tire les 1 606 branches (`fetch-depth: 0`) de 22:12
#: a 22:31Z puis a echoue sur `RPC failed; curl 28 Operation too slow`. Les
#: gardes de plancher de collection qui suivent ont alors echoue faute de
#: fichiers -- consequence, pas cause. Aucun test n'etait identifie dans le
#: log : la sentinelle retenait `main` sur une panne de checkout.
#:
#: Les marqueurs sont des sous-chaines du NOM de l'etape, en minuscules. Les
#: noms rendus par l'API sont ceux du workflow (mesure sur le job cite :
#: `Run actions/checkout@v4`, `Run actions/setup-python@v5`,
#: `Install dependencies`, `Purger un work dir reutilise au graphe
#: incomplet (#15387)`).
MAIN_RED_INFRA_STEP_MARKERS = (
    "set up job",
    "actions/checkout",
    "actions/setup-python",
    "install dependencies",
    "purger un work dir",
    "[heal]",
    # T-K (#25510) : les deux etapes du checkout borne tirees
    # ("T-K : ascendance de la tete + la base, sans les 1 606 branches",
    # "T-K : controle -- la base est visible, son historique est lu").
    # Une panne de reseau sur le `git fetch --unshallow` est une panne
    # d'infrastructure, pas un verdict de code : la sentinelle doit
    # remonter au commit precedent, comme pour `actions/checkout`.
    "t-k :",
)


def default_hold_path(journal_path: Path) -> Path:
    """La retenue vit a cote du journal : meme machine, meme duree de vie."""
    return journal_path.parent / "hold.txt"


def load_holds(path: Path) -> dict[int, str]:
    """Lit le fichier de retenues : ``{numero: motif}``.

    Absent -> aucune retenue. Une ligne qui n'est ni vide, ni un commentaire,
    ni ``<numero> [motif]`` est une erreur : ``#17530`` en tete de ligne se
    lirait sinon comme un commentaire et la retenue tomberait en silence.
    """
    if not path.exists():
        return {}
    try:
        text = path.read_text(encoding="utf-8-sig")
    except OSError as exc:
        raise CannotRunError(f"fichier de retenues {path} illisible : {exc}") from exc
    holds: dict[int, str] = {}
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        if line.startswith("#") and not re.match(r"#\s*\d", line):
            continue
        match = HOLD_LINE.match(line)
        if match is None:
            raise CannotRunError(
                f"fichier de retenues {path}, ligne {lineno} malformee : {raw!r} "
                "(attendu : <numero> [motif])"
            )
        reason = (match.group(2) or "").strip().lstrip("#-").strip()
        holds[int(match.group(1))] = reason or "hold.txt"
    return holds


def _main_commit_history(
    runner: Runner, gh_env: dict[str, str], limit: int = MAIN_RED_HISTORY_LIMIT
) -> list:
    """SHA des `limit` derniers commits de `main`, du plus recent au plus ancien.

    L'historique est lu en UN appel : c'est lui qui remplace la lecture de la
    seule tete, puisque le verdict a juger n'est pas forcement celui de la
    tete (point 1 de la revue ai-01 du 2026-11-10).
    """
    result = runner.run(
        [
            "gh", "api",
            f"repos/{REPO}/commits?sha=main&per_page={limit}",
            "--jq", ".[] | .sha",
        ],
        env=gh_env,
    )
    if result.returncode != 0:
        raise CannotRunError(
            "lecture de l'historique de main impossible pour la sentinelle CI"
        )
    shas = []
    for line in (result.stdout or "").splitlines():
        sha = line.strip().strip('"')
        if re.fullmatch(r"[0-9a-fA-F]{7,40}", sha):
            shas.append(sha)
    return shas


def _scripts_tests_check(
    runner: Runner, gh_env: dict[str, str], sha: str,
    strict_in_progress: bool = False,
) -> "dict | None":
    """Check ``Scripts Tests (CPU)`` d'un commit, ou None si ce check n'existe pas.

    None signifie « pas de signal sur ce commit » -- une poussee qui ne
    touche pas les chemins du workflow, ou un check renomme. Ce n'est ni un
    vert ni un rouge : la remontee continue.

    Le job porte une matrice (#29389) : les check-runs sont
    ``Scripts Tests (CPU) (1)`` et ``Scripts Tests (CPU) (2)``. Les deux
    jambes sont reconnues et la plus grave est lue.

    ``strict_in_progress`` (#24828, decision ai-01 du 2026-12-06) : quand une
    jambe est encore EN COURS et qu'AUCUNE jambe n'est rouge, la lecture rend
    « en cours » au lieu de la jambe verte. Sans ce parametre, le classement
    par gravite rend la jambe ``success`` (rang 1) devant la jambe en cours
    (conclusion vide, rang 0) : le commit est alors juge vert a demi. La
    jambe rendue porte ``_strict_en_cours`` pour que l'appelant distingue ce
    « en cours » d'une jambe naturellement en cours.
    """
    checks_result = runner.run(
        [
            "gh", "api", f"repos/{REPO}/commits/{sha}/check-runs?per_page=100",
            "--paginate", "--jq",
            ".check_runs[] | {name, conclusion, status, started_at, output, details_url} | tojson",
        ],
        env=gh_env,
    )
    if checks_result.returncode != 0:
        raise CannotRunError(f"lecture des checks de {sha} impossible")
    try:
        checks = [
            json.loads(line) for line in (checks_result.stdout or "").splitlines()
            if line.strip()
        ]
    except ValueError as exc:
        raise CannotRunError(f"reponse des checks de {sha} non JSON") from exc
    scripts_checks = [
        row for row in checks if leg_matches(row.get("name"), SCRIPTS_TESTS_CHECK)
    ]
    if not scripts_checks:
        return None
    # #29389 : le job porte une matrice (`Scripts Tests (CPU) (1)` et `(2)`).
    # On lit la jambe la plus GRAVE, pas la plus recente : une jambe verte
    # qui demarre apres une jambe rouge ne doit pas masquer le rouge. Le
    # classement est celui de `measure_scripts_tests_duration.run_walls` --
    # `failure` l'emporte sur `cancelled`, qui l'emporte sur `success`.
    if strict_in_progress:
        en_cours = [
            row for row in scripts_checks
            if str(row.get("status") or "").lower() != "completed"
        ]
        rouge = [
            row for row in scripts_checks
            if str(row.get("conclusion") or "").lower() == "failure"
        ]
        if en_cours and not rouge:
            # Une jambe encore en cours et aucune rouge : « en cours ».
            choisie = max(
                en_cours, key=lambda row: str(row.get("started_at") or "")
            )
            choisie["_strict_en_cours"] = True
            return choisie
    _rank = {"failure": 3, "cancelled": 2, "success": 1, "neutral": 1, "skipped": 0}
    return max(
        scripts_checks,
        key=lambda row: (
            _rank.get(str(row.get("conclusion") or "").lower(), 0),
            str(row.get("started_at") or ""),
        ),
    )


def _job_id_of_check(check: dict) -> str:
    """Identifiant du job GitHub Actions qui a produit ce check-run.

    Le `details_url` d'un check-run de job porte le job : mesure sur le job
    cite par le coordinateur (131524893709), il vaut
    `https://github.com/jsboige/CoursIA/actions/runs/43316243195/job/131524893709`.
    On retombe sur l'identifiant du check-run lui-meme, qui vaut le job
    dans ce cas. Vide si rien n'est identifiable -- et alors on ne lit
    AUCUNE etape : une lecture impossible ne vaut pas un verdict.
    """
    details_url = str(check.get("details_url") or "")
    match = re.search(r"/job/(\d+)", details_url)
    if match:
        return match.group(1)
    raw = str(check.get("id") or "").strip()
    return raw if raw.isdigit() else ""


def _parse_job_steps(stdout: str) -> list[dict] | None:
    """Liste des etapes lue dans la reponse ``gh api``.

    ``None`` = lecture illisible (fail-closed) ; une liste vide = lecture
    reussie sans etape. Le retour accepte les deux formes de sortie de
    ``--jq`` : un tableau JSON (forme compacte) ou un objet par ligne.
    """
    text = (stdout or "").strip()
    if not text:
        return []
    try:
        payload = json.loads(text)
    except ValueError:
        payload = None
    if isinstance(payload, list):
        return [row for row in payload if isinstance(row, dict)]
    if isinstance(payload, dict):
        return [payload]
    steps: list[dict] = []
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            row = json.loads(line)
        except ValueError:
            return None
        if not isinstance(row, dict):
            return None
        steps.append(row)
    return steps or None


def _read_job_steps(runner: Runner, gh_env: dict[str, str],
                    check: dict) -> list[dict] | None:
    """Etapes du job associe au check-run (``None`` si la lecture echoue).

    Une seule lecture de job par commit juge, et seulement dans le cas
    `failure` sans test identifie. La lecture est **globale** : elle rend
    toutes les etapes, avec leur statut ET leur conclusion, parce que la
    decision "runner perdu" (#25510 T-J) porte sur l'ensemble des etapes et
    pas sur la premiere etape en echec.
    """
    job_id = _job_id_of_check(check)
    if not job_id:
        return None
    result = runner.run(
        [
            "gh", "api", f"repos/{REPO}/actions/jobs/{job_id}",
            "--jq",
            '[.steps[] | {n: .name, o: .number, s: .status, c: .conclusion}]',
        ],
        env=gh_env,
    )
    if result.returncode != 0:
        return None
    return _parse_job_steps(result.stdout or "")


def _first_failing_step(steps: list[dict]) -> str:
    """Nom de la PREMIERE etape en echec ("" si aucune).

    Fonction PURE sur la liste des etapes : la decision se teste sans
    `jq` ni reseau. Le tri se fait sur le numero d'etape : l'API renvoie les
    etapes dans l'ordre, mais le tri le rend explicite.
    """
    failing = [row for row in steps
               if str(row.get("c") or "").lower() == "failure"]
    if not failing:
        return ""
    ordered = sorted(failing, key=_step_order)
    return str(ordered[0].get("n") or "")


def _step_order(step: dict) -> int:
    """Numero d'etape (ordre d'execution) ; 0 quand il est absent."""
    try:
        return int(step.get("o") or 0)
    except (TypeError, ValueError):
        return 0


def _runner_lost(steps: list[dict]) -> bool:
    """Vrai si le job a echoue SANS qu'aucune etape soit en echec.

    C'est la mesure du 2026-11-16 (run 43777127542, job 133012644184,
    runner `myia-ai-01-linux-main-1`) : le job a rendu `completed/failure`
    alors que l'etape 11 « Run tests » etait restee `in_progress` (conclusion
    nulle) et que les etapes suivantes etaient `pending` -- le runner a
    disparu au milieu d'une etape (reboot de l'hote a 00:32Z). Aucune etape
    n'etant en `failure`, la sentinelle lisait un **verdict de code** la ou
    il y avait une perte d'infrastructure.

    Fonction PURE : la liste des etapes suffit, rien n'est relu.

    - aucune etape en `failure` ET au moins une etape non `completed`
      -> runner perdu (infrastructure) ;
    - une etape en `failure` -> verdict de code, ce n'est pas un runner perdu ;
    - toutes les etapes `completed` sans etape en echec -> on ne sait pas :
      la retenue reste (fail-closed).
    """
    if not steps:
        return False
    if any(str(row.get("c") or "").lower() == "failure" for row in steps):
        return False
    return any(str(row.get("s") or "").lower() != "completed" for row in steps)


def _is_infra_step(step_name: str) -> bool:
    """Vrai si l'etape nommee est une etape d'INFRASTRUCTURE."""
    lowered = (step_name or "").lower()
    return any(marker in lowered for marker in MAIN_RED_INFRA_STEP_MARKERS)


def _identified_test(runner: Runner, gh_env: dict[str, str], check: dict) -> str:
    """Nom du test en echec identifie dans le check, sinon dans le log du run.

    Vide quand aucun test n'est identifie -- et c'est precisement ce cas
    qui demande de regarder les ETAPES du job : un `failure` sans test
    identifiable peut etre une panne d'infrastructure.
    """
    summary = str((check.get("output") or {}).get("summary") or "")
    test_match = re.search(r"(?:FAILED|ERROR)\s+([^\s<]+(?:\s*::\s*[^\s<]+)*)", summary)
    if test_match:
        return test_match.group(1)
    # Le check-run natif Actions contient souvent un resume sans le detail
    # pytest. Dans ce cas, lire le log d'echec du run associe au check.
    details_url = str(check.get("details_url") or "")
    run_match = re.search(r"/actions/runs/(\d+)(?:/|$)", details_url)
    if run_match:
        log_result = runner.run(
            ["gh", "run", "view", run_match.group(1), "--repo", REPO, "--log-failed"],
            env=gh_env,
        )
        if log_result.returncode == 0:
            test_match = re.search(
                r"(?:FAILED|ERROR)\s+([^\s<]+(?:\s*::\s*[^\s<]+)*)",
                log_result.stdout or "",
            )
            if test_match:
                return test_match.group(1)
    return ""


def _read_job_log(runner: Runner, gh_env: dict[str, str], job_id: str) -> str:
    """Log du job ``job_id`` (``""`` si la lecture echoue ou est vide).

    Le log du JOB, pas le log d'echec du run : le job porte une matrice
    (#29389), et le log du run melangerait les jambes.

    La LECTURE est celle du classifieur du depot (`classify_job_deaths`), y
    compris sa POLITIQUE de drapeau : les ARGV viennent de
    `job_deaths.job_log_api_commands` (drapeau `--allow-escape-sequences`,
    puis repli sans drapeau quand le `gh` ne le connait pas), jamais
    recopies. Une copie divergerait en silence et rendrait le geste INERTE
    sur les `gh` qui refusent de sortir les sequences ANSI sans ce drapeau
    (#19095) : le log resterait vide, la mort de session ne serait jamais
    vue, et la retenue `main-red` reviendrait sur un episode de parc.

    L'EXECUTION passe par le runner de la sentinelle : ses tests n'ont
    aucun appel GitHub. Le delai est celui du runner (`CMD_TIMEOUT_S`).
    """
    commands = job_deaths.job_log_api_commands(job_id)
    result = runner.run(["gh", *commands[0]], env=gh_env)
    if result.returncode != 0 and job_deaths.is_unknown_flag_error(result.stderr or ""):
        result = runner.run(["gh", *commands[1]], env=gh_env)
    if result.returncode != 0:
        return ""
    return (result.stdout or "")[:job_deaths.LOG_CAP_BYTES]


def _worker_death(runner: Runner, gh_env: dict[str, str], check: dict) -> bool:
    """Vrai si le log du job montre une mort de SESSION pytest-xdist (#30734).

    Mesure du 2026-12-06 (run 47589465456, job 145896940945, runner
    `myia-ai-01-linux-main-1`) : a 85 % de la suite, quatre workers rendent
    `node down: Not properly terminated`, le scheduleur `loadscope` leve
    `KeyError: <WorkerController gw5>` et pytest s'arrete sur `INTERNALERROR`
    -- sans le bloc `short test summary`. Le check conclut `failure`, la
    premiere etape en echec est `Run tests` (ce n'est donc ni un runner
    perdu ni une etape d'infrastructure) et aucun test n'est nomme : la
    sentinelle retenait toute la flotte sur un verdict de code que personne
    ne pouvait reparer, et ouvrait une issue `[main-red]` pour l'episode.

    Conservateur PAR CONSTRUCTION -- c'est la regle du classifieur, importee
    telle quelle : il faut une SIGNATURE de mort de session ET l'absence de
    tout test nomme par pytest. Un rouge de contenu dont le teardown tue des
    workers ensuite reste un verdict de code.

    Un log absent ou illisible ne reclasse rien : on garde le verdict de
    l'etape (fail-closed).
    """
    job_id = _job_id_of_check(check)
    if not job_id:
        return False
    return job_deaths.worker_death_from_log(_read_job_log(runner, gh_env, job_id))


def _verdict_de_code_du_commit(
    runner: Runner, gh_env: dict[str, str], sha: str, check: dict,
    skipped: list[tuple[str, str]],
) -> "tuple[str, str] | None":
    """Verdict de CODE d'un commit deja lu, ou None (motif ajoute a ``skipped``).

    Un commit n'est pas juge quand sa jambe lue est encore en cours, quand sa
    conclusion n'est pas un verdict de code (infra), ou quand sa ``failure``
    sans test identifie est une panne d'infrastructure. Le motif est ajoute a
    ``skipped`` pour que le refus fail-closed nomme ce qui a ete ecarte.
    """
    status = str(check.get("status") or "").lower()
    conclusion = str(check.get("conclusion") or "").lower()
    if status != "completed":
        skipped.append((sha, f"en-cours({status or 'sans-statut'})"))
        return None
    if conclusion not in MAIN_RED_CODE_VERDICTS:
        skipped.append((sha, f"infra({conclusion or 'sans-verdict'})"))
        return None
    test_name = ""
    if conclusion == "failure":
        test_name = _identified_test(runner, gh_env, check)
        if not test_name:
            # Aucun test identifie : la ``failure`` peut venir de
            # l'infrastructure. UNE lecture de job, dans ce cas seul.
            steps = _read_job_steps(runner, gh_env, check)
            if steps is None:
                # Lecture illisible : fail-closed, la retenue reste.
                pass
            elif _runner_lost(steps):
                # Runner perdu en cours d'etape (#25510 T-J) : le job a
                # rendu ``failure`` sans qu'aucune etape ne soit en echec.
                # C'est de l'infrastructure, pas un verdict de code : le
                # verdict remonte au commit precedent, comme ``cancelled``.
                skipped.append((sha, "infra(runner-lost)"))
                print(
                    "merge_ready : sentinelle main-red -- commit "
                    f"{sha[:9]} ecarte, runner perdu en cours d'etape "
                    "(job en echec sans etape en echec) : le verdict "
                    "remonte au commit precedent"
                )
                return None
            else:
                step = _first_failing_step(steps)
                if step and _is_infra_step(step):
                    skipped.append((sha, f"infra(failure-step:{step})"))
                    print(
                        "merge_ready : sentinelle main-red -- commit "
                        f"{sha[:9]} ecarte, premiere etape en echec "
                        f"'{step}' (infrastructure) : le verdict remonte "
                        "au commit precedent"
                    )
                    return None
                if _worker_death(runner, gh_env, check):
                    # Mort de SESSION pytest-xdist (#30734) : le parc est
                    # tombe au milieu de l'etape de test sans qu'un seul
                    # test soit nomme. Infrastructure, pas verdict de
                    # code : le verdict remonte au commit precedent,
                    # comme `cancelled`.
                    skipped.append((sha, "infra(worker-death)"))
                    print(
                        "merge_ready : sentinelle main-red -- commit "
                        f"{sha[:9]} ecarte, mort de session xdist "
                        "(workers en panne dans le log du job, aucun "
                        "test nomme) : le verdict remonte au commit "
                        "precedent"
                    )
                    return None
    return conclusion, test_name


def refresh_main_red_hold(
    runner: Runner, gh_env: dict[str, str], hold_path: Path
) -> None:
    """Actualise la retenue globale depuis le dernier VERDICT DE CODE de `main`.

    Ce qui est juge, et comment (#24828, revue ai-01 du 2026-11-10) :

    1. **Un check en cours n'est pas un refus de demarrer.** On remonte
       l'historique de `main` jusqu'au dernier commit qui porte un verdict
       TERMINE de `Scripts Tests (CPU)`, et on juge celui-la. Refuser parce
       que la tete est en cours serialiserait tous les merges sur la suite
       lourde -- mesure du 2026-11-10 sur la flotte : mediane 26,6 min,
       p90 112,8 min, et 69,7 % des runs annules par la poussee suivante.
    2. **Seul `failure` pose la retenue.** `cancelled`, `timed_out` et les
       autres conclusions sans verdict de code sont de l'INFRA (runner
       perdu, annulation en rafale) : le verdict remonte au commit
       precedent, comme au point 1.
    3. **Fail-closed borne.** Si aucun des `MAIN_RED_HISTORY_LIMIT` derniers
       commits ne porte de verdict termine, l'organe refuse de demarrer et
       nomme la borne.
    4. **Une `failure` sans test identifie peut etre une panne
       d'infrastructure.** On lit alors les etapes du job : si le job a
       echoue **sans qu'aucune etape ne soit en echec** et qu'au moins une
       etape ne soit pas terminee, c'est un **runner perdu en cours
       d'etape** (#25510 T-J) : le commit est ecarte comme
       `infra(runner-lost)` et le verdict remonte au commit precedent, comme
       `cancelled`. Sinon, si la PREMIERE etape en echec est une etape
       d'infrastructure (checkout, setup-python, installation, purge HEAL),
       le commit est ecarte comme
       `infra(failure-step:<nom>)` et le verdict remonte au commit
       precedent, comme pour `cancelled`. Le cas mesure (12/11, run
       43316243195) : le checkout avait echoue sur `curl 28` apres 19 min
       de fetch, aucun test n'avait ete execute, et la sentinelle retenait
       `main` sur une panne d'infrastructure.
    5. **Une `failure` a l'etape de test sans test nomme peut encore etre
       une mort de SESSION** (#30734). Les etapes ne concluent pas alors :
       on lit le LOG du job, et si le classifieur du depot y lit une mort de
       session pytest-xdist (des workers en panne ET aucun test nomme par
       pytest), le commit est ecarte comme `infra(worker-death)` et le
       verdict remonte au commit precedent. Le cas mesure (12/06, run
       47589465456) : quatre workers `node down`, `INTERNALERROR`, aucun
       resume de tests en echec -- et, de 01:57Z a 02:36Z, une retenue
       globale sur un episode sans correctif a ecrire. Un log illisible ne
       reclasse rien : la retenue reste.

    Borne assumee : un rouge reel qui tuerait des workers a CHAQUE run, sans
    jamais nommer de test, serait ecarte comme infrastructure. La suite est
    rejouee a chaque poussee sur `main`, et le motif `infra(worker-death)`
    est imprime a chaque ecart : c'est un signe a lire, pas un verdict.

    6. **Un commit a demi juge n'est pas un vert** (decision ai-01 du
       2026-12-06, #24828). Le job porte une matrice : tant qu'une jambe est
       encore en cours et qu'aucune n'est rouge, le commit n'est PAS juge --
       la remontee continue vers le commit jugeable precedent. Sans ce
       contrat, le classement par gravite rendait la jambe verte devant la
       jambe en cours et declarait un vert 10 min 29 s avant le second
       verdict (mesure du 2026-12-06). Garde : si aucun commit plus ancien
       de la fenetre n'est jugeable, le comportement actuel reste, pour ne
       pas ajouter de refus en rafale apres une salve de fusions annulees.

    La ligne posee par cette sentinelle est la seule que le chemin vert peut
    retirer ; les retenues du coordinateur ne sont jamais touchees.
    """
    history = _main_commit_history(runner, gh_env, MAIN_RED_HISTORY_LIMIT)
    if not history:
        raise CannotRunError(
            "historique de main vide pour la sentinelle CI ; refus fail-closed"
        )

    judged = None
    skipped = []
    strict_skipped = []
    for sha in history:
        check = _scripts_tests_check(runner, gh_env, sha, strict_in_progress=True)
        if check is None:
            skipped.append((sha, "check-absent"))
            continue
        verdict = _verdict_de_code_du_commit(runner, gh_env, sha, check, skipped)
        if verdict is None:
            if check.get("_strict_en_cours"):
                strict_skipped.append(sha)
            continue
        judged = (sha, check, verdict[0], verdict[1])
        break

    if judged is None and strict_skipped:
        # Garde de la decision ai-01 du 2026-12-06 : « en cours » n'est
        # declare que s'il reste dans la fenetre un commit plus ancien
        # JUGABLE. Sans commit plus ancien jugeable, le comportement actuel
        # reste -- sinon une salve de fusions annulees ajouterait des refus
        # en rafale.
        for sha in strict_skipped:
            check = _scripts_tests_check(runner, gh_env, sha)
            if check is None:
                skipped.append((sha, "check-absent"))
                continue
            verdict = _verdict_de_code_du_commit(runner, gh_env, sha, check, skipped)
            if verdict is None:
                continue
            judged = (sha, check, verdict[0], verdict[1])
            break

    if judged is None:
        raise CannotRunError(
            "aucun verdict termine de {!r} sur les {} derniers commits de main "
            "({} ecarte(s) : {}) ; refus fail-closed".format(
                SCRIPTS_TESTS_CHECK, len(history), len(skipped),
                ", ".join(f"{sha[:9]}:{motif}" for sha, motif in skipped[:5]),
            )
        )

    sha, check, conclusion, test_name = judged

    lines = hold_path.read_text(encoding="utf-8-sig").splitlines() if hold_path.exists() else []
    owned = [line for line in lines if line.strip().startswith(f"{MAIN_RED_HOLD_NUMBER} {MAIN_RED_HOLD_PREFIX}")]
    retained = [line for line in lines if line not in owned]
    # Le numero d'issue inscrit par un run precedent est la voie
    # DETERMINISTE de reutilisation : l'index de recherche de GitHub peut
    # avoir du retard, et deux runs rapproches ne doivent pas ouvrir deux
    # issues pour le meme episode.
    known_issue = _issue_number_from_line(owned[0] if owned else "")
    if conclusion == "success":
        updated = retained
    else:
        test_name = test_name or "test-non-identifie-dans-le-check"
        reason = (
            f"{MAIN_RED_HOLD_NUMBER} {MAIN_RED_HOLD_PREFIX}sha={sha} "
            f"check={SCRIPTS_TESTS_CHECK} conclusion={conclusion} test={test_name}"
        )
        if known_issue is not None:
            reason += f" issue={known_issue}"
        updated = [*retained, reason]
    if updated != lines:
        hold_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = hold_path.with_name(hold_path.name + ".tmp")
        tmp_path.write_text("\n".join(updated) + ("\n" if updated else ""), encoding="utf-8")
        tmp_path.replace(hold_path)

    # L'issue canonique du rouge (#26706) : c'est elle que la lane de
    # reparation reclame. Elle est traitee APRES la retenue, qui est deja
    # ecrite : une panne de l'issue ne doit jamais faire perdre la
    # retenue -- l'issue est un canal de coordination, pas la porte.
    if conclusion == "success":
        etat, numero = close_main_red_issue(
            runner, gh_env, sha, SCRIPTS_TESTS_CHECK, known_issue
        )
        if etat == "ferme":
            print(
                "merge_ready : sentinelle main-red -- issue [main-red] #{} "
                "fermee (vert au commit {})".format(numero, sha[:9])
            )
        elif etat == "echec":
            print(
                "merge_ready : sentinelle main-red -- fermeture de l'issue "
                "[main-red] impossible ; elle sera reprise au run suivant"
            )
    else:
        etat, numero = ensure_main_red_issue(
            runner, gh_env, sha, SCRIPTS_TESTS_CHECK, test_name, known_issue
        )
        if etat == "create":
            print(
                "merge_ready : sentinelle main-red -- issue [main-red] #{} "
                "ouverte ({} en echec au commit {})".format(
                    numero, SCRIPTS_TESTS_CHECK, sha[:9]
                )
            )
        elif etat == "reuse":
            print(
                "merge_ready : sentinelle main-red -- issue [main-red] #{} "
                "reutilisee ({} en echec au commit {})".format(
                    numero, SCRIPTS_TESTS_CHECK, sha[:9]
                )
            )
        else:
            print(
                "merge_ready : sentinelle main-red -- issue [main-red] non "
                "ouverte ; la retenue reste posee"
            )
        if numero is not None and known_issue != numero:
            # On inscrit le numero dans la retenue : le run suivant vise
            # CETTE issue, sans repasser par la recherche.
            _record_issue_in_hold(hold_path, numero)


def clear_main_red_hold(hold_path: Path) -> bool:
    """Retire UNIQUEMENT la ligne de la sentinelle du fichier de retenues.

    Le chemin vert la retire deja au run suivant ; cette fonction existe pour
    le cas ou le correctif d'un `main` rouge doit etre merge AVANT ce run --
    la retenue globale saute aussi la PR qui repare le rouge (point 3 de la
    revue ai-01 du 2026-11-10). Les retenues du coordinateur ne sont
    jamais touchees. Renvoie True si une ligne a ete retiree.
    """
    if not hold_path.exists():
        return False
    lines = hold_path.read_text(encoding="utf-8-sig").splitlines()
    kept = [
        line for line in lines
        if not line.strip().startswith(
            f"{MAIN_RED_HOLD_NUMBER} {MAIN_RED_HOLD_PREFIX}")
    ]
    if kept == lines:
        return False
    tmp_path = hold_path.with_name(hold_path.name + ".tmp")
    tmp_path.write_text("\n".join(kept) + ("\n" if kept else ""), encoding="utf-8")
    tmp_path.replace(hold_path)
    return True


# --- l'issue canonique du rouge de `main` (#26706) -----------------------------
#
# Le 15/11, le rouge de `main` a recu QUATRE reparations concurrentes
# (#26696, #26697, #26698, plus une tentative locale) : quatre lanes ont
# repare le meme defaut sans le savoir, parce que rien ne leur disait que
# le rouge etait deja pris. La sentinelle retenait les merges, mais elle ne
# PUBLIAIT rien : elle ne donnait a personne une adresse a reclamer.
#
# Le canal de coordination est donc une ISSUE, pas la retenue elle-meme :
# une seule issue vivante par episode, que la lane qui repare reclame avec
# `[CLAIMED]`. La PR de reparation porte `See #` : la FERMETURE appartient a
# la sentinelle seule, qui la fait au VERT -- une fois `main` rejoue. La
# sentinelle l'ouvre au rouge et la ferme au vert.


def _issue_number_from_line(line: str) -> int | None:
    """Numero d'issue inscrit dans une ligne de retenue, ou None."""
    match = re.search(r"(?:^|\s)issue=(\d+)(?:\s|$)", line or "")
    return int(match.group(1)) if match else None


def _record_issue_in_hold(hold_path: Path, number: int) -> bool:
    """Inscrit le numero de l'issue du rouge dans la ligne de la sentinelle.

    La retenue est la VOIE DETERMINISTE : le run suivant sait quelle issue
    viser, sans repasser par la recherche (dont l'index peut avoir du
    retard). Renvoie True si la ligne a ete reecrite.
    """
    if not hold_path.exists():
        return False
    lines = hold_path.read_text(encoding="utf-8-sig").splitlines()
    changed = False
    updated = []
    for line in lines:
        if line.strip().startswith(
            f"{MAIN_RED_HOLD_NUMBER} {MAIN_RED_HOLD_PREFIX}"
        ) and _issue_number_from_line(line) is None:
            line = f"{line} issue={number}"
            changed = True
        updated.append(line)
    if not changed:
        return False
    tmp_path = hold_path.with_name(hold_path.name + ".tmp")
    tmp_path.write_text("\n".join(updated) + "\n", encoding="utf-8")
    tmp_path.replace(hold_path)
    return True


def main_red_issue_title(check: str, test: str) -> str:
    """Titre canonique de l'issue du rouge : `[main-red] <check> — <test>`."""
    return "{} {} — {}".format(
        MAIN_RED_ISSUE_TITLE_PREFIX, check, test or "test-non-identifie"
    )


def main_red_issue_body(sha: str, check: str, test: str) -> str:
    """Corps de l'issue : ce qui est rouge, ou, et ce qu'on attend."""
    return (
        "{marker}\n"
        "\n"
        "Rouge de `main` : le check `{check}` est en `failure` au commit `{sha}`.\n"
        "\n"
        "- **Test en echec** : `{test}`\n"
        "- **Commit juge** : `{sha}`\n"
        "- **Posee par** : `scripts/coordination/merge_ready.py` (sentinelle "
        "`main-red`, #24828)\n"
        "- **Effet** : la retenue globale `main-red-sentinel` est posee — "
        "aucun merge n'est possible tant que ce verdict tient.\n"
        "\n"
        "## Ce qu'une lane de reparation fait\n"
        "\n"
        "1. Reclamer cette issue : `[CLAIMED] lane <machine:workspace> -- "
        "<cause>`.\n"
        "2. Reparer la cause, pousser le correctif, le faire merger.\n"
        "3. Nommer la livraison : `See #N`, ou N est le numero de cette "
        "issue — **pas** `Closes`.\n"
        "\n"
        "**La fermeture appartient a la sentinelle, pas a la PR.** Le correctif "
        "fusionne alors que `main` n'a pas encore rejoue `Scripts Tests (CPU)` "
        "(20 a 30 min) : une fermeture par la PR rendrait l'episode sans "
        "issue ouverte pendant ce temps, et la branche « aucune issue → voie "
        "normale » enverrait alors chaque lane reparer seule. La PR porte donc "
        "`See #N`, et l'issue reste **ouverte** jusqu'au vert mesure par la "
        "sentinelle.\n"
        "\n"
        "L'issue est **fermee automatiquement** par la sentinelle des que le "
        "verdict redevient vert : aucune fermeture manuelle n'est necessaire.\n"
        "\n"
        "Refs #24828 · #26706\n"
    ).format(
        marker=MAIN_RED_ISSUE_MARKER,
        check=check,
        sha=sha,
        test=test or "test-non-identifie",
    )


def _search_main_red_issue(
    runner: Runner, gh_env: dict[str, str]
) -> tuple[str, dict | None]:
    """Cherche l'issue `[main-red]` VIVANTE du depot.

    Renvoie `(etat, issue)` avec `etat` dans ``{"ok", "absent", "illisible"}``.

    ``illisible`` n'est PAS un ``absent`` : une recherche qui echoue ne
    prouve pas qu'aucune issue n'existe. Ouvrir dans ce cas creerait un
    doublon — deux lanes y reclameraient le meme rouge. Le defaut est donc
    fail-CLOSED : recherche illisible -> aucune creation.
    """
    result = runner.run(
        [
            "gh",
            "api",
            "-X",
            "GET",
            "search/issues",
            "-f",
            "q=repo:{} is:issue is:open in:title main-red".format(REPO),
            "-f",
            "per_page=20",
        ],
        env=gh_env,
    )
    if result.returncode != 0:
        return ("illisible", None)
    try:
        payload = json.loads(result.stdout or "{}")
    except ValueError:
        return ("illisible", None)
    items = payload.get("items") if isinstance(payload, dict) else None
    if not isinstance(items, list):
        return ("illisible", None)
    trouvee = None
    for item in items:
        if not isinstance(item, dict):
            continue
        title = str(item.get("title") or "")
        body = str(item.get("body") or "")
        # Le titre est l'index, le marqueur HTML est la preuve : une issue
        # renumerotee a la main reste reconnaissable par son marqueur.
        if not title.startswith(MAIN_RED_ISSUE_TITLE_PREFIX) and (
            MAIN_RED_ISSUE_MARKER not in body
        ):
            continue
        try:
            number = int(item.get("number"))
        except (TypeError, ValueError):
            continue
        if trouvee is None:
            trouvee = {
                "number": number,
                "title": title,
                "body": body,
            }
        else:
            # Episode incoherent : deux issues vivantes pour le meme rouge.
            # On garde la plus ancienne et on le signale.
            print(
                "merge_ready : sentinelle main-red -- DEUX issues [main-red] "
                "vivantes ({} et {}) ; la plus ancienne est retenue".format(
                    trouvee["number"], number
                )
            )
    if trouvee is None:
        return ("absent", None)
    return ("ok", trouvee)


def _write_body_file(body: str) -> str:
    """Ecrit un corps dans un fichier temporaire et rend son chemin.

    Le corps passe par un fichier, jamais par `-f body=@...` : ce dernier
    n'est expanse que par `-F`, et GitHub recevrait alors le litteral
    `@chemin` (regle `gh-posting-hygiene`).
    """
    handle = tempfile.NamedTemporaryFile(
        "w", suffix=".md", delete=False, encoding="utf-8"
    )
    try:
        handle.write(body)
    finally:
        handle.close()
    return handle.name


def _read_main_red_issue(
    runner: Runner, gh_env: dict[str, str], number: int
) -> tuple[str, dict | None]:
    """Lit l'ETAT d'une issue connue par son numero.

    Renvoie `(etat, issue)` avec `etat` dans ``{"ok", "absent", "illisible"}``.

    La lecture est le meme coup que l'edition : elle rend `state`, `title` et
    `body` d'un coup. C'est elle qui permet de comparer avant d'editer, et de
    REOUVRIR une issue fermee alors que le rouge tient (#26706, revue
    ai-01 du 16/11) : une PR de reparation porte `See #`, donc la fermeture
    appartient a la sentinelle -- mais une PR ancienne portant encore
    `Closes #` peut l'avoir fermee au merge, avant le rejeu de `main`.
    """
    result = runner.run(
        [
            "gh",
            "issue",
            "view",
            str(number),
            "--repo",
            REPO,
            "--json",
            "number,title,body,state",
        ],
        env=gh_env,
    )
    if result.returncode != 0:
        return ("illisible", None)
    try:
        payload = json.loads(result.stdout or "{}")
    except ValueError:
        return ("illisible", None)
    if not isinstance(payload, dict):
        return ("illisible", None)
    try:
        lu = int(payload.get("number"))
    except (TypeError, ValueError):
        return ("absent", None)
    if lu != number:
        return ("absent", None)
    return (
        "ok",
        {
            "number": lu,
            "title": str(payload.get("title") or ""),
            "body": str(payload.get("body") or ""),
            "state": str(payload.get("state") or "").upper(),
        },
    )


def _reopen_main_red_issue(
    runner: Runner, gh_env: dict[str, str], number: int, sha: str, check: str
) -> bool:
    """Rouvre l'issue du rouge fermee a tort, en citant le SHA rouge.

    Le SHA rouge est dans le commentaire : c'est la preuve que l'issue
    vivante porte CET episode-la, et pas un episode deja resolu.
    """
    commentaire = (
        "Rouge de `main` toujours actif : le check `{check}` est en `failure` "
        "au commit `{sha}`. Cette issue est **réouverte** -- la fermeture "
        "d'un episode appartient a la sentinelle, au vert mesure (#26706)."
    ).format(check=check, sha=sha)
    result = runner.run(
        [
            "gh",
            "issue",
            "reopen",
            str(number),
            "--repo",
            REPO,
            "--comment",
            commentaire,
        ],
        env=gh_env,
    )
    return result.returncode == 0


def ensure_main_red_issue(
    runner: Runner, gh_env: dict[str, str], sha: str, check: str, test: str,
    known_number: int | None = None,
) -> tuple[str, int | None]:
    """Ouvre ou REUTILISE l'issue canonique du rouge de `main` (#26706).

    Renvoie `("create"|"reuse"|"echec", numero)` :

    - ``reuse`` : une issue vivante existe, son titre et son corps ont ete
      alignes sur le verdict courant (un meme episode qui change de test
      en echec reste UNE issue) ;
    - ``create`` : l'issue vient d'etre ouverte ;
    - ``echec`` : rien n'a ete fait — recherche illisible, creation refusee
      ou impossible a lire. La RETENUE reste posee dans tous les cas : elle
      est ecrite AVANT, l'issue n'est qu'un canal de coordination.

    ``known_number`` est le numero inscrit dans la retenue par un run
    precedent : c'est la voie DETERMINISTE de reutilisation. Elle prime sur
    la recherche, parce que l'index de recherche de GitHub peut avoir du
    retard — deux runs rapproches ne doivent pas ouvrir deux issues.

    Sur cette voie, l'ETAT de l'issue est relu avant toute ecriture : si elle
    est **fermee** alors que le rouge tient, elle est **réouverte** — une PR
    de reparation ancienne portant `Closes #` peut l'avoir fermee au merge,
    avant que `main` ait rejoue ses tests ; et titre et corps ne sont
    reecrits que s'ils different du verdict courant.
    """
    title = main_red_issue_title(check, test)
    body = main_red_issue_body(sha, check, test)
    if known_number is not None:
        etat_lu, item = _read_main_red_issue(runner, gh_env, known_number)
        if etat_lu == "ok" and item is not None:
            if item.get("state") == "CLOSED":
                if _reopen_main_red_issue(
                    runner, gh_env, known_number, sha, check
                ):
                    print(
                        "merge_ready : sentinelle main-red -- issue [main-red] "
                        "#{} RÉOUVERTE (le rouge tient toujours au commit "
                        "{})".format(known_number, sha[:9])
                    )
                    item = dict(item)
                    item["state"] = "OPEN"
                else:
                    print(
                        "merge_ready : sentinelle main-red -- issue [main-red] "
                        "#{} fermee et rouverture impossible ; elle sera "
                        "reprise au run suivant".format(known_number)
                    )
            _align_main_red_issue(
                runner, gh_env, known_number, title, body, item
            )
        else:
            _align_main_red_issue(runner, gh_env, known_number, title, body)
        return ("reuse", known_number)
    etat, item = _search_main_red_issue(runner, gh_env)
    if etat == "illisible":
        return ("echec", None)
    if etat == "absent":
        body_path = _write_body_file(body)
        try:
            result = runner.run(
                [
                    "gh",
                    "issue",
                    "create",
                    "--repo",
                    REPO,
                    "--title",
                    title,
                    "--body-file",
                    body_path,
                ],
                env=gh_env,
            )
        finally:
            os.unlink(body_path)
        if result.returncode != 0:
            return ("echec", None)
        match = re.search(r"/issues/(\d+)", result.stdout or "")
        if not match:
            return ("echec", None)
        return ("create", int(match.group(1)))

    number = int(item["number"])
    _align_main_red_issue(runner, gh_env, number, title, body, item)
    return ("reuse", number)


def _align_main_red_issue(
    runner: Runner, gh_env: dict[str, str], number: int, title: str, body: str,
    item: dict | None = None,
) -> None:
    """Aligne titre et corps de l'issue sur le verdict courant."""
    if item is not None and item.get("title") == title and item.get("body") == body:
        return
    if item is None or item.get("title") != title:
        runner.run(
            ["gh", "issue", "edit", str(number), "--repo", REPO, "--title", title],
            env=gh_env,
        )
    if item is None or item.get("body") != body:
        body_path = _write_body_file(body)
        try:
            runner.run(
                [
                    "gh",
                    "issue",
                    "edit",
                    str(number),
                    "--repo",
                    REPO,
                    "--body-file",
                    body_path,
                ],
                env=gh_env,
            )
        finally:
            os.unlink(body_path)


def close_main_red_issue(
    runner: Runner, gh_env: dict[str, str], sha: str, check: str,
    known_number: int | None = None,
) -> tuple[str, int | None]:
    """Ferme l'issue `[main-red]` vivante, si elle existe.

    Renvoie `("ferme"|"rien"|"echec", numero)`. Une recherche illisible ne
    ferme rien : l'issue sera reprise au run suivant. ``known_number``
    (inscrit dans la retenue) prime sur la recherche : la fermeture vise
    alors exactement l'issue de l'episode.
    """
    if known_number is not None:
        number = known_number
    else:
        etat, item = _search_main_red_issue(runner, gh_env)
        if etat == "illisible":
            return ("echec", None)
        if etat == "absent":
            return ("rien", None)
        number = int(item["number"])
    commentaire = (
        "Vert au commit `{sha}` : le check `{check}` est redevenu `success`. "
        "La sentinelle `main-red` retire la retenue globale ; cette issue "
        "est fermee automatiquement (#26706)."
    ).format(sha=sha, check=check)
    result = runner.run(
        ["gh", "issue", "close", str(number), "--repo", REPO, "--comment", commentaire],
        env=gh_env,
    )
    if result.returncode != 0:
        return ("echec", number)
    return ("ferme", number)


def scope_exclusion(path: str) -> str | None:
    """Raison d'exclusion de perimetre (b) pour un chemin, sinon None.

    Fail-closed : .claude/ et .github/ (repertoires), CLAUDE.md (tout
    niveau). Les separateurs sont normalises en / (gh rend des /, on
    accepte aussi des \\ par prudence).
    """
    p = (path or "").replace("\\", "/")
    if p == ".claude" or p.startswith(".claude/"):
        return f"scope:.claude:{path}"
    if p == ".github" or p.startswith(".github/"):
        return f"scope:.github:{path}"
    if p == "CLAUDE.md" or p.endswith("/CLAUDE.md"):
        return f"scope:CLAUDE.md:{path}"
    return None


OUT_OF_FLEET_BRANCH_PREFIX = "claude/"


def grain_exclusion(body: str | None, head_ref: str | None = None) -> str | None:
    """Raison d'exclusion du tag Grain, sinon None.

    Le lecteur est le parseur PARTAGE (grain_tag.parse_grain_tag, #9485) :
    formes tolerees (gras, titre, sans deux-points) et refus de substance
    (aucun TIER/GENRE lisible -> None). DEEP est dans le perimetre depuis
    Q131 (2026-10-19), sous la meme approbation prealable du coordinateur
    que MED et LIGHT. Une PR hors flotte (branche ``claude/*``) n'a pas de
    tag par construction : son absence n'est pas une exclusion. Ailleurs,
    un tag absent ou un tier hors (DEEP, MED, LIGHT) est illisible au sens
    de la grammaire -> fail-closed.
    """
    tag = parse_grain_tag(body)
    if tag is None:
        if (head_ref or "").startswith(OUT_OF_FLEET_BRANCH_PREFIX):
            return None
        return "grain-tier-unparsable"
    tier = tag.get("tier") or ""
    if tier not in TIERS:
        return f"grain-tier-unknown:{tier}"
    return None


# --- appels gh (tous par le runner, tous avec GH_TOKEN epingle) ---------------


def resolve_token(runner: Runner) -> str:
    """Resout UNE fois le jeton du coordinateur, sans jamais ``gh auth switch``.

    GH_TOKEN/GITHUB_TOKEN sont RETIRES de l'env de resolution : une variable
    ambiante prendrait precedent sur ``--user`` et rendrait silencieusement le
    jeton d'une autre identite.
    """
    env = {
        key: value
        for key, value in os.environ.items()
        if key not in ("GH_TOKEN", "GITHUB_TOKEN")
    }
    res = runner.run(["gh", "auth", "token", "--user", COORDINATOR_USER], env=env)
    token = res.stdout.strip()
    if res.returncode != 0 or not token:
        raise CannotRunError(
            f"gh auth token --user {COORDINATOR_USER} a echoue "
            f"(rc={res.returncode}) : {res.stderr.strip()[:200]}"
        )
    return token


def _json_stdout(res: RunResult, what: str) -> object:
    try:
        return json.loads(res.stdout)
    except json.JSONDecodeError as exc:
        raise UnexpectedError(f"{what} : stdout illisible ({exc})") from exc


def list_open_prs(
    runner: Runner, gh_env: dict[str, str]
) -> tuple[list[int], list[int]]:
    """PRs ouvertes triees croissant, et PRs a rechauffer.

    UNE SEULE lecture de liste : elle porte aussi les DERNIERES reviews
    (``latestReviews``), ce qui permet de choisir les PRs a rechauffer SANS
    appel REST supplementaire. Revue coordinateur du 16/11 : le rechauffage
    de TOUT le pool ouvert coutait ~1 500 lectures REST par passage, sous le
    jeton que le coordinateur partage avec l'attestation Lean et les
    relectures (05:06Z : 1 879 restants sur 5 000).
    """
    res = runner.run(
        ["gh", "pr", "list", "--repo", REPO, "--state", "open",
         "--limit", str(PR_LIST_LIMIT), "--json", "number,latestReviews"],
        env=gh_env,
    )
    if res.returncode != 0:
        raise UnexpectedError(
            f"gh pr list rc={res.returncode} : {res.stderr.strip()[:200]}"
        )
    rows = _json_stdout(res, "gh pr list")
    if not isinstance(rows, list):
        raise UnexpectedError("gh pr list : la reponse n'est pas une liste")
    numbers = sorted(
        int(row["number"])
        for row in rows
        if isinstance(row, dict) and row.get("number") is not None
    )
    return numbers, warm_up_candidates(rows)


#: Les PRs rechauffees sont celles qui peuvent atteindre l'etape 6 (la lecture
#: de mergeabilite) : celles qui portent une VOIX du coordinateur. Une PR
#: sans approbation s'arrete a l'etape 2 (``no-coordinator-approval``) : la
#: rechauffer consommerait le jeton partage pour rien.
#:
#: Ce choix NE DECIDE RIEN : le rechauffage est une lecture a EFFET DE BORD,
#: sans verdict. Une PR mal rechauffee n'est jamais mergee a tort -- elle est
#: PARQUEE puis rejouee au budget long. Le critere est donc VOLONTAIREMENT
#: permissif (une voix qui approuve, ou qui commente apres avoir approuve) :
#: mieux vaut rechauffer une PR de trop qu'une de moins.
WARMUP_VOICES = frozenset((COORDINATOR_USER, COORDINATOR_LANE_APP_LOGIN))

#: Etats d'une review qui disent « cette PR peut encore etre mergee ».
WARMUP_STATES = frozenset(("APPROVED", "COMMENTED", "LGTM"))


def _warmup_state(review: dict) -> str:
    """Etat d'une review, pour le CHOIX du rechauffage (aucun verdict).

    Un ``COMMENTED`` porte son verdict dans son CORPS (le canal du jeton du
    cluster) : c'est ce verdict qui compte, pas l'etat muet. L'extraction
    est celle du CANON (``pool_review_verdicts._voice``) -- la meme pour les
    deux formes (``VERDICT: X`` et le prefixe de persona) : un verdict
    reecrit ici derivera de celui qui gouverne.
    """
    state = str(review.get("state") or "")
    voice = review_canon._voice(review.get("body")) or {}
    verdict = str(voice.get("verdict") or "")
    if state == "COMMENTED" and verdict:
        return verdict
    return state or verdict


def warm_up_candidates(rows: list) -> list[int]:
    """PRs a rechauffer : celles qui portent une voix du coordinateur.

    Les PRs sans aucune voix du coordinateur s'arretent a l'etape 2 : elles
    n'atteignent jamais la lecture de mergeabilite, et les rechauffer
    consommerait le jeton partage pour rien. Mesure du 16/11 sur le pool
    vivant : 178 PRs ouvertes, 35 candidates.
    """
    out: list[int] = []
    for row in rows:
        if not isinstance(row, dict):
            continue
        number = row.get("number")
        if number is None:
            continue
        for review in row.get("latestReviews") or []:
            if not isinstance(review, dict):
                continue
            author = review.get("author") or {}
            login = str(author.get("login") or "") if isinstance(author, dict) else ""
            if login not in WARMUP_VOICES:
                continue
            if _warmup_state(review) in WARMUP_STATES:
                out.append(int(number))
                break
    return sorted(set(out))


#: ``reviews`` est lu par la MEME commande que le reste : la disposition de
#: review se classe sans appel supplementaire (l'oid de review y figure, mesure
#: du 2026-09-25 : ``gh pr view --json reviews`` rend ``commit.oid``).
PR_VIEW_FIELDS = (
    "number,state,title,isDraft,body,headRefName,headRefOid,baseRefName,baseRefOid,files,"
    "changedFiles,comments,reviews"
)


def fetch_pr_view(runner: Runner, pr: int, gh_env: dict[str, str]) -> dict:
    """Une vue par PR : brouillon, body (tag Grain), tete, fichiers, commentaires,
    reviews (disposition de review classee a la tete, point 1 de #17672)."""
    res = runner.run(
        ["gh", "pr", "view", str(pr), "--repo", REPO, "--json", PR_VIEW_FIELDS],
        env=gh_env,
    )
    if res.returncode != 0:
        if res.returncode == TIMEOUT_RC:
            # Delai depasse : la PR n'a pas ete LUE. Ce n'est pas une
            # anomalie -- la PR est saisie, le bilan ne la rougit pas.
            raise PrTimeout(f"gh pr view {pr} : delai depasse")
        raise UnexpectedError(
            f"gh pr view {pr} rc={res.returncode} : {res.stderr.strip()[:200]}"
        )
    view = _json_stdout(res, f"gh pr view {pr}")
    if not isinstance(view, dict):
        raise UnexpectedError(f"gh pr view {pr} : la reponse n'est pas un objet")
    return view


#: Pagination de la liste des fichiers d'une PR. ``gh pr view --json files``
#: plafonne a **100** fichiers ; le REST ``/pulls/{n}/files`` est pagine et
#: porte jusqu'a 3 000 fichiers. La troncature de la vue ne peut pas etre
#: toleree : le controle de perimetre est fail-closed (un fichier hors
#: perimetre cache derriere le plafond doit bloquer), donc une liste tronquee
#: rendait la PR **non mergeable** — mesure sur #27684 (146 fichiers, 100
#: listes, skip `files-truncated:100/146`).
PR_FILES_PER_PAGE = 100
PR_FILES_MAX_PAGES = 30


def fetch_pr_files(
    runner: Runner, pr: int, view: dict, gh_env: dict[str, str]
) -> list[dict] | None:
    """Liste COMPLETE des fichiers d'une PR, ou ``None`` si elle est illisible.

    Deux sources :

    - la vue ``gh pr view --json files`` : complete quand sa taille atteint
      ``changedFiles`` — aucun appel supplementaire dans ce cas ;
    - le REST ``/pulls/{n}/files``, pagine, lu jusqu'a epuisement, quand la
      vue est tronquee.

    La forme rendue est celle de la vue (``{"path": ...}``) pour que les
    consommateurs (perimetre, attestation Lean, collisions twin/slot) ne
    changent pas : le REST nomme le champ ``filename``.

    ``None`` = liste illisible (quota, 5xx, stdout non-JSON) : l'appelant
    garde le comportement fail-closed.
    """
    listed = view.get("files") or []
    changed = view.get("changedFiles")
    if isinstance(changed, int) and len(listed) >= changed:
        return list(listed)
    fichiers: list[dict] = []
    for page in range(1, PR_FILES_MAX_PAGES + 1):
        res = runner.run(
            [
                "gh", "api",
                f"repos/{REPO}/pulls/{pr}/files"
                f"?per_page={PR_FILES_PER_PAGE}&page={page}",
            ],
            env=gh_env,
        )
        if res.returncode != 0:
            return None
        try:
            data = _json_stdout(res, f"gh api pulls/{pr}/files page {page}")
        except UnexpectedError:
            return None
        if not isinstance(data, list):
            return None
        for row in data:
            if not isinstance(row, dict):
                return None
            chemin = row.get("filename") or row.get("path")
            if not isinstance(chemin, str) or not chemin.strip():
                # Fail-closed (reserve 1 de NanoClaw, #27749) : une ligne sans
                # nom de fichier ne vaut pas « fichier hors perimetre » — un
                # chemin vide ne matche aucune exclusion, donc la garde le
                # lirait comme du hors harnais. La ligne est ILLISIBLE : on
                # rend `None` comme pour une lecture impossible, et l'appelant
                # bloque sur `files-unreadable` au lieu de trancher sur une
                # liste incomplete.
                return None
            fichiers.append({"path": chemin})
        if len(data) < PR_FILES_PER_PAGE:
            break
        if isinstance(changed, int) and len(fichiers) >= changed:
            break
    return fichiers


def _review_voice_state(review: dict) -> str | None:
    """L'etat REEL d'une review, ou le verdict type de son corps (canal COMMENT).

    Meme lecture a deux surfaces que le canon (``REAL_STATES`` puis
    ``VERDICT_RE``), pour la meme raison : le jeton du cluster ne peut poster que
    des COMMENT, son verdict vit donc dans le corps (#16926). Une voix sans
    verdict type n'est pas une approbation -- un commentaire de lane, de CI ou
    un ``COMMENTED`` muet ne dit rien de la disposition.

    ``DISMISSED`` n'est jamais approbateur : une approbation ANNULEE ne
    gouverne plus, meme si son corps porte encore le jeton type (reserve 2
    Hermes 2026-09-26 : le croisement des deux surfaces manquait).
    """
    state = str(review.get("state") or "")
    if state == "DISMISSED":
        return None
    if state in review_canon.REAL_STATES:
        return state
    match = review_canon.VERDICT_RE.search(str(review.get("body") or ""))
    return match.group(1) if match else None


def review_disposition(view: dict, head: str) -> str:
    """La disposition de review, CLASSEE a la tete evaluee (point 1 de #17672).

    La tete gouverne : une approbation posee sur un commit anterieur ne couvre
    pas le commit qui va etre merge, et c'est cette difference que le dossier
    n'exprime pas (il hache l'oid de review sans le comparer). La voix qui
    gouverne une tete est la PLUS RECENTE des VOIX posees sur cette tete
    (latest-wins, la discipline du canon) : une approbation suivie, sur la
    meme tete, d'une voix qui n'approuve pas, n'est plus une approbation.
    Une ligne qui n'est pas une voix au sens du canon (pas d'etat REEL ni de
    ``VERDICT`` type en corps -- commentaire de lane, ``[OVERRIDE]``, CI) ne
    detrone rien : le latest-wins porte sur les voix, pas sur les lignes
    ``reviews[]`` (reserve 1 Hermes 2026-09-26).

    Fonction pure : la vue est deja fetchee, aucun appel supplementaire.
    """
    reviews = [row for row in (view.get("reviews") or []) if isinstance(row, dict)]
    at_head = [
        row
        for row in reviews
        if str(((row.get("commit") or {}).get("oid")) or "") == head
    ]
    voices_at_head = [row for row in at_head if _review_voice_state(row)]
    if voices_at_head:
        latest = max(voices_at_head, key=lambda row: str(row.get("submittedAt") or ""))
        if _review_voice_state(latest) in APPROVING_VOICES:
            return APPROVED_EXACT_HEAD
    if any(_review_voice_state(row) in APPROVING_VOICES for row in reviews):
        return APPROVAL_NOT_ON_HEAD
    return NO_APPROVAL


# --- approbation du coordinateur (etape 2ter, Q67 option a) --------------------


def _voice_login(row: dict) -> str:
    """Login d'auteur d'une ligne de review, TYPE PAR LA LIGNE elle-meme.

    #17437, relecture ai-01 du 2026-11-12 : la preuve d'identite est le
    champ de TYPE de la ligne (REST ``user.type`` / GraphQL
    ``author.__typename``), JAMAIS une sonde globale -- ``gh api
    users/<slug>[bot]`` prouve que l'App EXISTE, pas que l'AUTEUR de la
    ligne est l'App : un compte UTILISATEUR homonyme du slug serait
    confondu avec elle. Les lignes typees reconstruisent le suffixe par
    ``gh_identity`` ; une ligne NON typee n'est une voix que pour
    l'orthographe canonique EXACTE de l'humain (``myia-ai-01``, nu par
    construction) : toute forme nue App est refusee, sans sonde ni
    reconstruction -- fail-closed par construction, plus de cas muets.
    #17437/Q187 : l'App propre ``coursia-coord-ai01`` entre donc par la
    ligne typee ``Bot`` (suffixe reconstruit), et l'homonyme UTILISATEUR
    type ``User`` reste nu donc hors ``COORDINATOR_VOICES``.
    """
    author = row.get("author") or row.get("user") or {}
    if not isinstance(author, dict):
        return ""
    if author.get("__typename") or author.get("type"):
        return gh_identity.normalize_author_login(author)
    login = str(author.get("login") or "")
    if login == COORDINATOR_USER:
        return login
    return ""


def _typed_reviews(runner: Runner, pr: int,
                   gh_env: dict[str, str] | None = None) -> list[dict]:
    """Reviews d'une PR sur la surface REST TYPEE, en forme canonique.

    #17437 : ``gh pr view --json reviews`` rend l'auteur SANS champ de type ;
    la preuve de type par ligne se prend sur une surface qui le transporte.
    REST ``pulls/N/reviews`` rend chaque ligne avec ``user.login`` (deja
    suffixe pour une App) ET ``user.type`` -- les deux ce dont
    ``_voice_login`` a besoin. La ligne est mappee a la forme attendue par
    ``_review_voice_state`` et le latest-wins (``submittedAt``,
    ``commit.oid`` depuis ``commit_id``).

    Echec de lecture : liste vide -- la preuve illisible vaut refus, le
    verdict ``no-coordinator-approval`` en rend compte (fail-closed).
    """
    cmd = ["gh", "api", f"repos/{REPO}/pulls/{pr}/reviews",
           "--paginate", "--slurp"]
    res = runner.run(cmd, env=gh_env) if gh_env else runner.run(cmd)
    if res.returncode != 0 or not (res.stdout or "").strip():
        return []
    try:
        pages = json.loads(res.stdout)
    except json.JSONDecodeError:
        return []
    flat: list = []
    for page in pages if isinstance(pages, list) else [pages]:
        if isinstance(page, list):
            flat.extend(page)
        elif isinstance(page, dict):
            flat.append(page)
    out: list[dict] = []
    for row in flat:
        if not isinstance(row, dict):
            continue
        user = row.get("user") or {}
        out.append({
            "author": {
                "login": (user or {}).get("login") or "",
                "type": (user or {}).get("type") or "",
            },
            "state": row.get("state") or "",
            "body": row.get("body") or "",
            "submittedAt": row.get("submitted_at") or "",
            "commit": {"oid": row.get("commit_id") or ""},
        })
    return out


def coordinator_approval_oid(view: dict, runner: Runner | None = None,
                             gh_env: dict[str, str] | None = None) -> str | None:
    """Oid du commit que la DERNIERE voix du coordinateur approuve, ou None.

    #17437 : la voix du coordinateur est le login humain PLUS l'App propre a
    la lane coordinateur (``COORDINATOR_VOICES`` ; App 5763709, cle dediee,
    Q187 2026-11-14). L'App de machine ``coursia-lane-ai-01[bot]`` reste
    refusee : forgeable par la lane soeur (bloc justificatif au-dessus de sa
    definition). La preuve d'identite est TYPEE PAR LIGNE : l'App propre
    n'entre que par une ligne typee ``Bot`` (REST ``user.type`` / GraphQL
    ``author.__typename``), jamais par une forme nue ni par un homonyme
    UTILISATEUR. Avec un runner, les reviews se relisent sur la surface REST
    typee (``pulls/N/reviews``, ``user.type`` par ligne) ; sans runner
    (lecture pure, tests), seules comptent les lignes deja typees du payload
    et l'orthographe canonique exacte de l'humain -- une forme nue App n'est
    JAMAIS resolue (relecture ai-01 2026-11-12 : la sonde prouve que
    l'App existe, pas que l'auteur de la ligne est l'App).

    Latest-wins sur les seules voix du coordinateur, lues comme le canon (etat
    reel, puis verdict type en corps) : un ``CHANGES_REQUESTED`` ou un
    ``VERDICT: CONCERNS`` posterieur retire l'approbation, un ``COMMENTED``
    sans verdict (une phrase de levee, par exemple) ne la retire pas. Seul
    l'etat REEL ``APPROVED`` vaut approbation : c'est le geste explicite de
    lecture, pas un jeton de corps.
    """
    rows: list = []
    if runner is not None and isinstance(view.get("number"), int):
        rows = _typed_reviews(runner, view["number"], gh_env)
    if not rows:
        # Surface CLI non typee : l'humain nu canonique y est reconnu
        # (orthographe exacte), toute forme App y est invisible -- les
        # lignes typees du payload restent valables (tests, GraphQL).
        rows = [row for row in view.get("reviews") or []
                if isinstance(row, dict)]
    voices = [
        row
        for row in rows
        if _voice_login(row) in COORDINATOR_VOICES
        and _review_voice_state(row)
    ]
    if not voices:
        return None
    latest = max(voices, key=lambda row: str(row.get("submittedAt") or ""))
    if str(latest.get("state") or "") != "APPROVED":
        return None
    oid = str(((latest.get("commit") or {}).get("oid")) or "")
    return oid or None


def _dwell_fetch(runner: Runner, gh_env: dict[str, str]):
    """``fetch`` de ``merge_dwell`` passe par le runner, jeton epingle."""

    def fetch(path: str) -> object:
        res = runner.run(["gh", "api", path], env=gh_env)
        if res.returncode != 0:
            raise merge_dwell.DwellError(f"gh api {path} rc={res.returncode}")
        try:
            return json.loads(res.stdout)
        except json.JSONDecodeError as exc:
            raise merge_dwell.DwellError(f"gh api {path} : reponse non-JSON") from exc

    return fetch


def _dwell_git(runner: Runner):
    """``run_git`` de ``merge_dwell`` passe par le runner, dans ce depot."""

    def run_git(args: list[str]) -> tuple[int, str]:
        res = runner.run(["git", "-C", str(REPO_ROOT), *args])
        return res.returncode, res.stdout

    return run_git


def coordinator_approval_reason(
    view: dict, head: str, runner: Runner, gh_env: dict[str, str]
) -> str | None:
    """Etape 2ter : ``None`` si l'approbation du coordinateur couvre ``head``.

    Une approbation posee sur une tete anterieure couvre encore la tete
    courante si les deux ne different que par des rafraichissements de base
    prouves content-free : les deux tetes remontent alors au MEME dernier
    commit de contenu. Toute autre difference perime la lecture ; une preuve
    illisible vaut refus.
    """
    approved = coordinator_approval_oid(view, runner, gh_env)
    if approved is None:
        return "no-coordinator-approval"
    if approved == head:
        return None
    base = str(view.get("baseRefOid") or "")
    if not base:
        return "coordinator-approval-unverifiable:no-base"
    fetch = _dwell_fetch(runner, gh_env)
    run_git = _dwell_git(runner)
    try:
        current = merge_dwell.last_authoritative_sha(
            REPO, head, base, fetch=fetch, run_git=run_git
        )
        read = merge_dwell.last_authoritative_sha(
            REPO, approved, base, fetch=fetch, run_git=run_git
        )
    except merge_dwell.DwellError:
        return "coordinator-approval-unverifiable"
    if current == read:
        return None
    return "coordinator-approval-stale"


def _lean_manifest_at_head(
    runner: Runner, gh_env: dict[str, str], head: str
) -> dict | None:
    """Le manifeste `ci_lakes.json` a la TETE de la PR, ou None.

    La lecture est TOLERANTE : un manifeste illisible ne leve pas d'exception
    dans la garde -- l'absence d'information laisse la decision au motif
    generique (le blocage fail-closed est conserve).
    """
    path = "repos/{}/contents/{}?ref={}".format(
        REPO, lean_build_attestation.LEAN_MANIFEST_RELATIVE, head
    )
    res = runner.run(["gh", "api", path], env=gh_env)
    if res.returncode != 0:
        return None
    try:
        payload = json.loads(res.stdout)
    except json.JSONDecodeError:
        return None
    return lean_build_attestation.manifest_from_api_payload(payload)


def lean_undeclared_lakes(
    runner: Runner, gh_env: dict[str, str], head: str, touched: list[str]
) -> list[str]:
    """Les lakes INTRODUITS par le diff et non declares au manifeste (#27875).

    Seule une PR qui touche un `lakefile.*` est concernee : les autres ne
    paient aucune lecture.
    """
    if not any(lean_build_attestation.lake_root_of_path(p) for p in touched):
        return []
    manifest = _lean_manifest_at_head(runner, gh_env, head)
    if manifest is None:
        return []
    return lean_build_attestation.undeclared_lakes(touched, manifest)


def _lean_attestation_reason(undeclared: list[str]) -> str:
    """Le motif rendu quand l'attestation manque ou est perimee.

    Un lake INTRODUIT par la PR et non declare au manifeste rend le motif
    generique muet (« pas d'attestation ») alors que le blocage est
    STRUCTUREL : aucune attestation ne peut couvrir un lake que le manifeste
    ne declare pas. On nomme donc le lake -- le motif porte le geste.
    """
    if undeclared:
        return "lean:lake-not-declared:" + ",".join(undeclared)
    return "lean:no-local-build-attestation"


def lean_build_attestation_reason(
    view: dict, head: str, runner: Runner, gh_env: dict[str, str]
) -> str | None:
    """Etape 2bis (#24989) : ``None`` si la PR n'exige pas d'attestation Lean,
    ou si elle en porte une qui couvre la tete courante.

    La regle HARD `lean-merge-discipline.md` §1 exige un ``lake build``
    **local** par ai-01 avant tout merge d'une PR qui touche du Lean : le
    vert de la CI ne le remplace pas (incident #866, revert #885). Depuis le
    retrait du dossier (2026-11-05), l'APPROVE du coordinateur est la seule
    porte -- la regle ne tenait plus que par sa vigilance.

    Detection : le diff contient-il un fichier Lean (``.lean``,
    ``lakefile.*``, ``lean-toolchain``, ``lake-manifest.json``) ? Une PR qui
    n'en contient pas n'est pas concernee : le controle ne coute alors rien.

    Preuve exigee : un commentaire d'attestation pose par ``myia-ai-01``
    (l'organe `scripts/lean/attest_local_build.py` le produit ; une lane ne
    s'atteste pas elle-meme). La couverture de tete suit la MEME regle que
    l'APPROVE : l'attestation vaut a la tete exacte, ou sur une tete qui n'en
    differe que par des rafraichissements de base PROUVES content-free. Un
    commit de contenu posterior la perime.

    Motifs : ``lean:no-local-build-attestation`` (aucune attestation, ou
    attestation perimee), ``lean:lake-not-declared:<racine>`` (la PR INTRODUIT
    un lake que le manifeste ne declare pas : aucune attestation ne peut le
    couvrir tant que la declaration n'est pas posee) et
    ``lean:local-build-attestation-unverifiable``
    (preuve illisible : base absente, ou chaine de commits illisible).
    """
    touched = lean_build_attestation.lean_paths(
        str((row or {}).get("path") or "") for row in (view.get("files") or [])
    )
    if not touched:
        return None
    # #27875 : un lake INTRODUIT par la PR et non declare au manifeste rend
    # le blocage muet -- on le nomme des la detection.
    undeclared = lean_undeclared_lakes(runner, gh_env, head, touched)
    attestation = lean_build_attestation.attestation_from_comments(
        view.get("comments") or []
    )
    if attestation is None:
        return _lean_attestation_reason(undeclared)
    attested = str(attestation.get("sha") or "")
    if attested == head:
        return None
    base = str(view.get("baseRefOid") or "")
    if not base:
        return "lean:local-build-attestation-unverifiable:no-base"
    fetch = _dwell_fetch(runner, gh_env)
    run_git = _dwell_git(runner)
    try:
        current = merge_dwell.last_authoritative_sha(
            REPO, head, base, fetch=fetch, run_git=run_git
        )
        read = merge_dwell.last_authoritative_sha(
            REPO, attested, base, fetch=fetch, run_git=run_git
        )
    except merge_dwell.DwellError:
        return "lean:local-build-attestation-unverifiable"
    if current == read:
        return None
    return _lean_attestation_reason(undeclared)


def run_nits(runner: Runner, pr: int, gh_env: dict[str, str]) -> int:
    """Etape 4 : organe B.0. Retourne son rc (0 = clear), hors contrat -> arret."""
    res = runner.run([sys.executable, _repo_relative(NITS_PATH), str(pr)], env=gh_env)
    if res.returncode == TIMEOUT_RC:
        # L'organe n'a pas repondu : MESURE IMPOSSIBLE, pas un verdict
        # « bloque ». La PR sera reessayee au passage suivant.
        return TIMEOUT_RC
    if res.returncode not in NITS_DOCUMENTED_RC:
        raise UnexpectedError(
            f"B.0 PR {pr} rc={res.returncode} hors contrat : "
            f"{(res.stderr or res.stdout).strip()[:200]}"
        )
    return res.returncode


#: Les revendications d'ordinal des PRs ouvertes sont une propriete de l'ETAT
#: des PRs ouvertes, pas de la PR evaluee : les lire par PR candidate repete la
#: MEME lecture N fois dans la passe (#29987).
#:
#: La lecture est COUTEUSE : `twin_open_claims.py --json` interroge l'API des
#: PRs ouvertes et lit les FICHIERS de chacune d'elles, donc une requete par PR
#: ouverte. Mesure du 2026-12-02 (ai-01) : **165 s** pour l'etat courant des
#: PRs ouvertes. Rejouee par PR candidate, la passe payait N x 165 s, alors que
#: l'echeance de PR (`PR_DEADLINE_S = 1200 s`) et le budget de passe
#: (`PASS_BUDGET_S = 2700 s`) ne permettent qu'une poignee de lectures --
#: 7 au plus par PR evaluee, 16 au plus par passe, a la mesure -- : le delai
#: par sous-processus (`CMD_TIMEOUT_S = 300 s`) les interrompait des que la
#: lecture depasse 300 s sous charge, et la PR mergeable etait refusee avec le
#: motif `twin-collision-unreadable:open-claims`
#: (observe sur #29506 par le coordinateur, c0227).
#:
#: Le cache est VALIDE POUR UNE PASSE (il est vide au debut de chaque passe,
#: voir `reset_open_claims_cache`). Fenetre residuelle : une revendication
#: ouverte EN COURS DE PASSE n'est pas vue -- c'est la meme fenetre que celle
#: declaree par l'organe lui-meme (#26464, limite 2), et elle est attrapee apres
#: coup par l'integrite du registre
#: (`test_audit_index_unique_and_no_identical_duplicates_per_pair`). Le jugement
#: par l'arbre de fusion, lui, reste PAR PR et sur un `fetch` frais : une
#: collision introduite sur `main` pendant la passe reste vue.
#: La lecture REUSSIE de la passe, en cache. UN attribut de module, pas un
#: `dict` : la cle est unique (une seule lecture par passe), et un `dict`
#: invite a lire un cache multi-entrees qui n'existe pas.
_OPEN_CLAIMS_CACHE: tuple[int, str] | None = None

#: Delai PROPRE de la lecture des revendications d'ordinal, en secondes.
#:
#: Mesure du 2026-12-02 (c0227, #29987) : la lecture rend **165 s** sur la
#: machine de la lane (etat courant des PRs ouvertes), contre un delai commun
#: de 300 s -- une marge de moins de deux fois, sur une lecture dont la
#: duree depend du NOMBRE de PRs ouvertes. La lecture a donc SON delai,
#: borne et nomme : **600 s**.
#:
#: Le RAPPORT qu'on a reellement choisi : 600 s = **3,6 x la mesure** (165 s),
#: et **2 x le delai commun** (300 s). Le choix reste defendable -- la marge
#: absorbe la croissance du nombre de PRs ouvertes, qui allonge la lecture.
#: L'analogie avec `COMBINED_TREE_TIMEOUT_S` (900 s pour l'arbre combine,
#: #29100) ne porte PAS la meme symetrie : la-dou 900 s = 3 x le delai commun,
#: et sa justification est le double de la mesure haute de l'ETAPE (327 s) --
#: qui n'est pas la meme mesure que celle de la lecture des revendications.
#: Comparer les deux constantes par leur seul rapport au delai commun serait
#: faux : 600 s n'est le double d'aucune des deux mesures citees ici.
#:
#: L'echeance de PR (`PR_DEADLINE_S = 1200 s`) peut encore la reduire : le
#: runner prend `min(delai de l'etape, reste)`. Au chemin nominal (reste
#: superieur a 600 s), l'echeance ne mord donc pas -- elle ne reduit le delai
#: de l'etape qu'apres 600 s deja consommees sur la PR. C'est voulu -- une PR
#: ne doit pas retenir la passe au-dela de son budget -- et c'est pourquoi
#: l'echec d'une lecture n'est PAS memorise (voir `_read_open_claims`).
OPEN_CLAIMS_TIMEOUT_S = 600.0


def reset_open_claims_cache() -> None:
    """Ouvre une nouvelle passe : les revendications sont relues."""
    global _OPEN_CLAIMS_CACHE
    _OPEN_CLAIMS_CACHE = None


def _read_open_claims(runner: Runner) -> tuple[int, str]:
    """Lit les revendications d'ordinal des PRs ouvertes -- UNE fois par passe.

    Rend ``(rc, stdout)``. Le rc `TIMEOUT_RC` se distingue de l'echec de
    l'organe : le premier est une mesure impossible (la PR sera reessayee), le
    second un registre illisible (la PR sera rejugee). Les deux font sauter le
    merge -- le fail-closed est conserve, seule la cause est nommee.

    Seule une lecture **reussie** est memorisee : un echec (delai depasse,
    registre casse) est rejoue au candidat suivant, qui a son propre budget.
    Memoriser un echec condamnerait toute la passe sur une lecture isolee.

    Le delai pose sur le runner est PROPRE a la lecture
    (`OPEN_CLAIMS_TIMEOUT_S`) et le delai commun est restaure dans le
    `finally` -- y compris quand `run()` leve.
    """
    global _OPEN_CLAIMS_CACHE
    if _OPEN_CLAIMS_CACHE is not None:
        return _OPEN_CLAIMS_CACHE
    _set_cmd_own_deadline(runner, OPEN_CLAIMS_TIMEOUT_S)
    try:
        res = runner.run(
            [sys.executable, _repo_relative(TWIN_CLAIMS_PATH), "--json"]
        )
    finally:
        _set_cmd_timeout(runner, None)
    valeur = (res.returncode, res.stdout)
    if res.returncode == 0:
        _OPEN_CLAIMS_CACHE = valeur
    return valeur


def twin_collision_reason(
    runner: Runner, pr: int, head: str, files: list[dict]
) -> str | None:
    """Etape 5bis : collision d'index twin-pairs contre le ``main`` du moment.

    Ne coute rien aux PRs qui ne touchent pas le registre twin. Pour les
    autres, un fetch puis l'organe partage : ``None`` si l'organe rend 0,
    un motif de skip sinon. L'organe rend 1 sur collision, 2 quand il n'a
    pas pu lire deux revisions -- et « je n'ai pas pu lire » n'est pas
    « c'est propre » : skip, jamais merge.

    La classification semantique de la collision (#18725) distingue deux cas :
      ON-MAIN    la base porte deja l'index et une tete le RE-porte.
                 Le merge rendrait le garde CI ``test_audit_index_unique``
                 DRIFT-INTRO sur une autre PR qui n'a rien demande.
                 Skip dur, motif ``twin-collision-on-main:<pair>/<index>``
                 + message human lisible nommant la collision et le geste.
      MULTI-PR   la base NE porte PAS l'index, mais deux ou plusieurs tetes
                 differentes le portent (concurrence de lanes). La premiere
                 mergee gagne, la seconde renumerote. Avertissement seul,
                 le merge continue (le gate CI bloque de toute facon si la
                 seconde arrive avant renumerotation).

    Le jugement le plus tranchant est celui de l'ARBRE DE FUSION (`--merged`) :
    il repond a la seule question qui compte au merge -- « `main` sera-t-il
    rouge apres ce merge ? ». Le jugement base+tete compare deux revisions
    prises separement, et la base lue est celle du MOMENT DE LA LECTURE ;
    une collision introduite sur `main` par une autre PR entretemps n'y est
    pas visible, alors qu'elle est dans l'arbre de fusion (mesure du
    2026-11-03 : #23832 et #24010 ont alloue les memes ordinals 0024-0026
    sur `search-05-geneticalgorithms`, et les deux PRs sont passees).
    """
    touched = any(
        str((row or {}).get("path") or "").startswith(TWIN_REGISTRY_PREFIX)
        for row in files
    )
    if not touched:
        return None
    try:
        with fetch_lock():
            fetch = runner.run(
                ["git", "-C", str(REPO_ROOT), "fetch", "--quiet", "origin",
                 "main", f"pull/{pr}/head"]
            )
    except FetchLockTimeout:
        # Un autre merge_ready tient le fetch de ce clone : la PR est
        # ecartee, PAS approuvee -- motif nomme, distinct du registre
        # illisible (l'attente est faite, elle n'a pas echoue).
        return "twin-collision-lock-timeout"
    if fetch.returncode != 0:
        if fetch.returncode == TIMEOUT_RC:
            return "twin-collision-timeout"
        return "twin-collision-unreadable:fetch"
    # Les PRs OUVERTES : l'ordinal qu'une PR CONCURRENTE revendique deja. Ni
    # le jugement base+tete ni l'arbre de fusion ne le voient -- les deux ne
    # portent que des revisions MERGEES. L'API des PRs ouvertes, elle, sait.
    # Mesure du 2026-11-04 : 5 collisions de ce type etaient VIVANTES entre PRs
    # ouvertes (csp-1-fundamentals 0034, csp-6-hybridization 0024/0025,
    # gametheory-15-cooperativegames 0044, search-13-limited-discrepancy-search
    # 0013) -- aucune n'etait visible de l'arbre de fusion, puisque aucune des
    # deux PRs n'etait mergee.
    claims_rc, claims_stdout = _read_open_claims(runner)
    if claims_rc != 0:
        if claims_rc == TIMEOUT_RC:
            # L'organe n'a pas repondu dans le delai : MESURE IMPOSSIBLE, pas
            # un registre illisible. Motif distinct de celui du fetch
            # (`twin-collision-timeout`) : la PR sera reessayee au passage
            # suivant, et le motif ne doit pas faire croire a un defaut du
            # registre (#29987).
            return "twin-collision-timeout:open-claims"
        # « je n'ai pas pu lire » n'est pas « c'est propre » : skip dur, comme
        # pour le fetch de l'arbre de fusion. La PR sera rejugee.
        return "twin-collision-unreadable:open-claims"
    try:
        fd, claims_path = tempfile.mkstemp(prefix="twin-claims-",
                                           suffix=".json")
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(claims_stdout)
    except OSError:
        return "twin-collision-unreadable:open-claims"
    try:
        res = runner.run(
            [sys.executable, _repo_relative(TWIN_PATH), "--repo", ".",
             "--base", "origin/main", "--head", head, "--merged", "--json",
             "--open-claims", claims_path, "--head-pr", str(pr)]
        )
    finally:
        # L'organe a lu le fichier ; il ne sert plus.
        try:
            os.unlink(claims_path)
        except OSError:
            pass
    # Le rapport JSON est lu MEME quand l'organe rend 0 : le mode `--merged`
    # peut etre ILLISIBLE (merge en conflit) alors que le jugement classique
    # ne bloque rien -- et « je n'ai pas pu lire » n'est pas « c'est propre ».
    # Lecture JSON tolérante : si le champ `verdict` est absent (organe
    # anterieur a #18683), on retombe sur le motif historique
    # ``twin-index-collision`` pour rétro-compat.
    try:
        data = json.loads(res.stdout)
    except (json.JSONDecodeError, ValueError):
        data = None
    if isinstance(data, dict):
        # --- ARBRE DE FUSION (le jugement qui repond a la question du merge)
        # Le jugement base+tete dit ce que la base et la tete portent
        # separement. L'arbre de fusion dit ce que le MERGE rend visible --
        # c'est le seul verdict qui repond a « `main` sera-t-il rouge apres
        # ce merge ? ». Il est juge AVANT le classement ON-MAIN/MULTI-PR :
        # un doublon que le merge INTRODUIT ne se classe pas (il n'existe
        # dans aucune revision prise isolement), et le laisser passer parce
        # que `cross_ref` est vide laisserait merger la PR qui casse `main`.
        merged_reasons = data.get("merged_reasons") or []
        if merged_reasons:
            first = merged_reasons[0]
            return (
                "twin-collision-on-merge:%s/%s -- %s"
                % (first.get("pair"), first.get("index"),
                   first.get("gist")
                   or "renumeroter le fichier que la tete ajoute vers le "
                      "premier index libre de la paire par `git mv` PUR")
            )
        if data.get("merged_unreadable"):
            # « je n'ai pas pu lire » n'est pas « c'est propre » : l'arbre de
            # fusion n'est pas definissable (merge en conflit). Skip dur --
            # la PR sera rejugee apres rebasage.
            return "twin-collision-unreadable:merged"
        # --- PRs OUVERTES : l'ordinal revendique par une PR concurrente
        # L'arbre de fusion repond a « que portera `main` apres ce merge ? ».
        # Il ne voit pas une PR CONCURRENTE non encore mergee : les deux PRs
        # revendiquent le meme ordinal, aucune n'est dans l'arbre de fusion, et
        # la collision n'apparait qu'apres le second merge -- en rouge
        # fleet-wide. Merger celle-ci la rendrait inevitable.
        open_reasons = data.get("open_pr_reasons") or []
        if open_reasons:
            first = open_reasons[0]
            return (
                "twin-collision-open-pr:%s/%s -- %s"
                % (first.get("pair"), first.get("index"),
                   first.get("gist")
                   or "renumeroter le fichier de la tete vers le premier "
                      "index libre de la paire par `git mv` PUR")
            )
    if res.returncode == 0:
        return None
    if res.returncode == 1:
        # L'organe a detecte une collision ; on la classifie par verdict.
        if not isinstance(data, dict):
            return "twin-index-collision"
        cross_ref = data.get("cross_ref") or []
        base_ref = data.get("base_ref") or "origin/main"
        # Verdict requis sur CHAQUE collision : si UNE collision n'a pas de
        # verdict reconnu (organe anterieur a #18683 / #18725, ou verdict
        # inconnu/None), on ne peut pas distinguer ON-MAIN de MULTI-PR, et
        # un ON-MAIN ferait rougir `main` CI des le premier merge. Fail-closed
        # : on garde le motif historique ``twin-index-collision`` tant que la
        # classification de toutes les collisions n'est pas acquise. Pas de
        # confiance silencieuse sur un mix verdict-connu + verdict-absent.
        if not all(
            isinstance(c, dict) and c.get("verdict") in ("ON-MAIN", "MULTI-PR")
            for c in cross_ref
        ):
            return "twin-index-collision"
        # Si aucun verdict ON-MAIN, c'est du MULTI-PR (avertissement seul).
        on_main = [
            c for c in cross_ref
            if isinstance(c, dict) and c.get("verdict") == "ON-MAIN"
        ]
        if not on_main:
            return None  # MULTI-PR : la premiere mergee gagne
        # ON-MAIN : skip dur. On nomme la premiere collision pour le diagnostic.
        first = on_main[0]
        pair = str(first.get("pair") or "?")
        index = str(first.get("index") or "?")
        gist = (
            "renumeroter la tete vers le premier index libre de "
            f"'{pair}' (max sur base + 1) par `git mv` PUR, "
            "puis committer. Voir scripts/notebook_tools/"
            "check_twin_index_collisions.py::ordinal_correction_gist."
        )
        return f"twin-collision-on-main:{pair}/{index} -- {gist}"
    if res.returncode == TIMEOUT_RC:
        return "twin-collision-timeout"
    return f"twin-collision-unreadable:rc={res.returncode}"


def twin_attestation_reason(
    runner: Runner, pr: int, head: str, files: list[dict],
    base: str | None = None,
) -> str | None:
    """Etape 5bis.ter : l'attestation jumelle doit decrire l'ARBRE DE FUSION.

    Le squash-merge re-hashe l'arbre : un blob atteste sur la branche peut ne
    jamais atterrir sur `main`. Le test
    ``test_audit_shas_exist_in_file_history`` verifie que le sha atteste par la
    derniere attestation d'une paire est un blob que le carnet a reellement eu
    dans son historique, sous le path declare -- un sha qui n'atterrit jamais
    sur `main` le fait rougir.

    La CI de PR ne voit pas cette classe : elle travaille sur
    ``refs/pull/N/merge``, ou les commits intermediaires restent joignables ;
    seul l'arbre de fusion revele l'orphelin. D'ou la place de cette porte :
    elle est la DERNIERE ligne de defense, celle qui evite que `main` ne
    rougisse (mesure du 2026-11-23 : `test_audit_shas_exist_in_file_history` a
    gele `main` environ 3 h ; les squashes de #28094 et #27869 ont orpheline
    des ``csharp_sha``).

    Cout nul pour les PRs qui ne touchent pas le registre twin (filtre
    prefixe). Pour les autres : un fetch, puis l'organe partage
    (``check_twin_attestation_squash.py``), qui simule le squash et compare la
    derniere attestation de chaque paire touchee aux blobs de l'arbre de
    fusion.

    Fail-closed, sans exception : un timeout, une sortie vide, une lecture
    impossible ou un conflit de fusion font sauter le merge. « Je n'ai pas pu
    lire » n'est jamais « c'est propre » -- c'est la regle que 5bis applique
    deja pour les collisions d'index.

    Codes de l'organe : 0 = conforme, y compris ``META-ONLY`` (#31988 : le
    blob atteste differe de celui de l'arbre de fusion, mais le contenu
    atteste est identique -- seules les metadonnees de niveau carnet ont
    bouge sur ``main`` ; aucun geste de la lane n'est du, donc aucun motif
    n'est publie) ; 1 = defaut trouve (MISMATCH, NODESC, CONFLICT) ;
    2 = mesure impossible.

    Le motif porte le geste qui debloque (#28892) : sur un sha atteste qui
    differe du blob de l'arbre de fusion, l'organe joint un ``remedy`` -- la
    commande de rebaseline a lancer sur la branche rafraichie -- et il est
    ajoute au motif tel quel. Sans lui, la lane lit « atteste X / arbre de
    fusion Y » et n'a pas le geste : #28532 a rougi `main` le 27/11 pour une
    attestation exacte de sa branche, que `main` avait devancee sur le meme
    carnet.

    ``base`` surcharge l'arbre de reference (``origin/main`` par defaut) :
    le mode replay (#31048) rejoue la paire d'un cas fondeur, et le fetch de
    ``pull/<pr>/head`` n'a alors plus d'objet -- la tete est nommee par
    l'appelant, qui sait ce qu'il rejoue.
    """
    touched = any(
        str((row or {}).get("path") or "").startswith(TWIN_REGISTRY_PREFIX)
        for row in files
    )
    if not touched:
        return None
    if base is None:
        try:
            with fetch_lock():
                fetch = runner.run(
                    ["git", "-C", str(REPO_ROOT), "fetch", "--quiet", "origin",
                     "main", f"pull/{pr}/head"]
                )
        except FetchLockTimeout:
            return "twin-attestation-lock-timeout"
        if fetch.returncode != 0:
            if fetch.returncode == TIMEOUT_RC:
                return "twin-attestation-timeout"
            return "twin-attestation-unreadable:fetch"
    res = runner.run(
        [sys.executable, _repo_relative(TWIN_ATTEST_PATH),
         "--base", base or "origin/main", "--head", head, "--json"]
    )
    if res.returncode == 0:
        return None
    if res.returncode == TIMEOUT_RC:
        return "twin-attestation-timeout"
    if res.returncode == 2:
        # Mesure impossible : timeout, erreur git, sortie vide.
        return "twin-attestation-unreadable:rc=2"
    # rc = 1 : l'organe a lu et a trouve un defaut. Le motif nomme la paire
    # et les cotes en cause -- il est journalise tel quel.
    try:
        data = json.loads(res.stdout)
    except (json.JSONDecodeError, ValueError):
        return "twin-attestation-unreadable:sortie-illisible"
    if not isinstance(data, dict):
        return "twin-attestation-unreadable:sortie-illisible"
    verdict = str(data.get("verdict") or "?").lower()
    reason = str(data.get("reason") or "").strip()
    motif = (
        f"twin-attestation-{verdict}:{reason[:180]}" if reason
        else f"twin-attestation-{verdict}:defaut-non-nomme"
    )
    remedy = str(data.get("remedy") or "").strip()
    if remedy:
        return f"{motif} -- {remedy}"
    return motif


def slot_reservation_reason(
    runner: Runner, pr: int, head: str, files: list[dict]
) -> str | None:
    """Etape 5bis.bis (#20774) : collision de slot contre les PRs ouvertes.

    Le `slot-reservation-guard` (scripts/notebook_tools/check_slot_reservation.py)
    est appele en voie rapide en `--offline` (pas de `gh` reseau). Au merge on
    dispose de `gh` : on appelle ici le MEME organe en mode en ligne, et la
    source `open_prs` devient lisible. Une collision entre la PR courante et
    une autre PR ouverte sur le meme slot est un skip dur -- sans cette
    garde, deux PRs distinctes visent le meme slot ICT-48 sous des noms
    differents et mergent l'une apres l'autre sans que rien ne rouspette
    (cf. ICT-48 et SL-12b mesures le 14/10 dans #20774).

    Cout nul pour les PRs qui ne touchent pas de carnet (filtre prefixe).
    Pour les autres, un fetch puis l'organe partage. Sortie : ``None`` si
    l'organe rend 0 (clear), un motif de skip sinon.

    Filiation avec `twin_collision_reason` (5bis) :
      - 5bis porte les collisions de twin-pair (registre `twin_pairs.d/`) ;
      - 5bis.bis porte les collisions de slot de carnet contre la base et
        les PRs ouvertes. Les deux sont independants et complementaires :
        un meme slot vise par deux PRs n'est PAS une collision de
        twin-pair (les chemins different) -- c'est precisement le trou
        que cette garde bouche, et que `check_pr_path_collisions.py` ne
        couvre pas par construction (collision de chemins != collision
        de slot).
    """
    touched = any(
        str((row or {}).get("path") or "").startswith(SLOT_NOTEBOOK_PREFIX)
        and str((row or {}).get("path") or "").endswith(".ipynb")
        and not str((row or {}).get("path") or "").endswith("_output.ipynb")
        for row in files
    )
    if not touched:
        return None
    # Le fetch que la docstring annonce : l'organe lit l'arbre de `head` par
    # `git`, et ne le rapatrie pas lui-meme. Une tete absente du clone de
    # l'organe (clone partiel, PR jamais fetchee) le faisait sortir en rc=2,
    # donc en skip `slot-collision-unreadable` d'une PR pourtant approuvee a
    # sa tete exacte (mesure du 17/10 : #20468 et #20471, trois passes de
    # suite). Meme geste que `twin_collision_reason` (5bis).
    try:
        with fetch_lock():
            fetch = runner.run(
                ["git", "-C", str(REPO_ROOT), "fetch", "--quiet", "origin",
                 "main", f"pull/{pr}/head"]
            )
    except FetchLockTimeout:
        return "slot-collision-lock-timeout"
    if fetch.returncode != 0:
        if fetch.returncode == TIMEOUT_RC:
            return "slot-collision-timeout"
        return "slot-collision-unreadable:fetch"
    # Mode en ligne : sans `--offline`, l'organe lit `gh pr list --json files`
    # pour la source `open_prs`. La voie rapide ne dispose pas de `gh`, ce
    # qui l'a forcee a `--offline` ; ici on en sert.
    res = runner.run(
        [sys.executable, _repo_relative(SLOT_PATH),
         "--base", "origin/main", "--head", head,
         "--exclude-pr", str(pr),
         "--json"],
        env={**os.environ, "GH_TOKEN": _runner_token(runner)},
    )
    if res.returncode == 0:
        return None
    if res.returncode == 1:
        # L'organe a detecte une collision : on tente de nommer la premiere
        # pour le diagnostic. Lecture JSON tolerante (cf. pattern 5bis).
        try:
            data = json.loads(res.stdout)
        except (json.JSONDecodeError, ValueError):
            return "slot-collision"
        if not isinstance(data, dict):
            return "slot-collision"
        # L'organe rend une liste sous la cle `verdicts` (cf. emit JSON de
        # `check_slot_reservation.py` ligne 1001) ; la collision est un etat
        # `conflict` avec un `conflicts[0]["state"]`. On prend la premiere
        # pour la nommer. Note : avant #20913-fixes, le parse lisait
        # `data.get("targets")` (cle inexistante), ce qui rendait la branche
        # de motif nomme morte (fallback `slot-collision` muet) ; les tests
        # passaient par des fixtures qui n'alignaient pas sur l'organe reel.
        conflicts: list[tuple[str, str]] = []
        for row in (data.get("verdicts") or []):
            if isinstance(row, dict) and row.get("verdict") == "conflict":
                state = str((row.get("conflicts") or [{}])[0].get("state") or "?")
                target = str(row.get("target") or "?")
                conflicts.append((target, state))
        if not conflicts:
            return "slot-collision"
        first_target, first_state = conflicts[0]
        # Motif : on cite la cible et la cause (taken_on_base / reserved_by_open_pr /
        # declared_reserved / duplicate_within_revision). Le geste est explicite
        # par la cause : voir la docstring de l'organe.
        return (
            f"slot-collision-on-merge:{first_state}:{first_target} -- "
            f"renumeroter ou retirer la PR concurrente (voir {SLOT_PATH.name})"
        )
    if res.returncode == TIMEOUT_RC:
        return "slot-collision-timeout"
    if res.returncode == 2:
        return "slot-collision-unreadable"
    return f"slot-collision-unreadable:rc={res.returncode}"


def _runner_token(runner: Runner) -> str:
    """Renvoie le token gh resolu par le runner (helpers, ne double pas l'appel)."""
    return resolve_token(runner)


# Conventions retenues pour detecter une PR empilee sur une parente non-encore
# mergee, dans le body de la PR courante. Le format le plus frequent dans
# CoursIA est "Depends on #N" (po-2024 Origami pli 2-9 sur pli 1), suivi de
# "Blocked by #N" (GitHub-style) et de "Stacked on #N" (convention locale
# signalee par po-2027 c.1485). Les emojis prefixant la mention sont
# tolerees (PRs pedagogiques :sparkles: Depends on #N).
_STACKED_PATTERNS = (
    re.compile(r"(?:^|\s|[\W_])(?:depends\s+on|blocked\s+by|stacked\s+on|"
               r"requires|stack\s*:)\s*#(\d+)", re.IGNORECASE | re.MULTILINE),
)


def find_stacked_parents(body: str | None) -> list[int]:
    """Renvoie TOUS les numeros de parentes empilees declarees, dedupliques.

    Un body peut declarer plusieurs dependances **directes** de la meme PR :
    ``Depends on #A`` puis ``Blocked by #B``. Ce n'est pas une chaine
    recursive, ce sont deux parentes que la PR courante attend l'une **et**
    l'autre -- n'en lire qu'une laisse la seconde invisible, et si la
    premiere est MERGED le chemin nominal repart sans avoir examine la
    seconde (defaut mesure du 2026-10-08, review du coordinateur).

    Ne considere pas les PRs mentionnees en passant : le marqueur
    "depends on" / "blocked by" doit etre explicite. L'ordre d'apparition
    est conserve, les doublons retires -- un body qui repete la meme
    parente ne fait pas travailler le runner deux fois."""
    if not body:
        return []
    seen: dict[int, None] = {}
    for pattern in _STACKED_PATTERNS:
        for match in pattern.finditer(body):
            seen.setdefault(int(match.group(1)), None)
    return list(seen)


@dataclass
class CombinedPassContext:
    """Contexte de passe pour l'etape 5quinquies (22/11).

    Une passe evalue jusqu'a une centaine de candidats, et l'etape jouait un
    worktree NEUF a chaque fois -- ``worktree add`` puis ``worktree remove``,
    38 s + 9 s par candidat (mesure du coordinateur sur l'arbre de main).
    Ce contexte donne a la passe UN worktree, reutilise par
    ``checkout --detach`` : l'organe n'y fait plus qu'un changement de tete
    entre deux candidats.

    Le worktree est nomme par le PID de la passe : deux passes concurrentes
    ne se partagent donc jamais le meme dossier. Un partage ferait jouer les
    tests d'un candidat sur l'arbre d'un AUTRE -- un verdict faux.

    La BASE, elle, reste resolue par l'organe a chaque candidat : elle doit
    etre COURANTE, sinon l'organe rate le conflit entre deux PRs fusionnees
    contre le meme ``main@T`` (fenetre residuelle de #24828). Mesure du
    22/11 : le ``main`` n'ajoute que ~0,4 s au fetch (18,9 s avec, 18,5 s
    pour la seule tete) -- le cout du fetch est l'aller-retour reseau, pas
    la ref. Un ``main`` par passe n'economiserait que 2 % du fetch et
    acheterait une base perimee.
    """
    worktree: Path
    #: Vrai des que l'organe a ete invoque au moins une fois dans la passe.
    #: Le worktree n'existe alors que si l'organe l'a pose : une passe qui
    #: n'a evalue AUCUN candidat (porte STACK refuse, rollback operateur)
    #: n'a rien a retirer, et ne lance donc rien du tout.
    used: bool = False

    def cleanup(self, runner: Runner, gh_env: dict[str, str]) -> None:
        """Retire le worktree de la passe.

        Le retrait est fait par l'ORGANE (``--cleanup``), pas par un ``git``
        lance ici : l'organe sait deja poser et retirer ce worktree, et la
        passe ne doit pas payer un aller-retour reseau pour le faire.

        Rien n'est lance si l'organe n'a jamais ete invoque : une passe sans
        evaluation ne laisse pas de worktree, et une passe qui n'a rien
        demande au disque ne demande rien au disque en sortant.
        """
        if not self.used:
            return
        rm = runner.run(
            [sys.executable, _repo_relative(COMBINED_PATH), "--cleanup",
             "--worktree", _repo_relative(self.worktree)],
            env=gh_env,
        )
        if rm.returncode != 0:
            # Un worktree que git refuse de retirer est RAPPORTE, pas detruit.
            print(f"worktree de passe non retire : {self.worktree}",
                  file=sys.stderr)


#: Contexte de passe courant (module-level : la chaine d'appels de l'etape
#: 5quinquies est profonde, on ne la remplit pas de parametres).
COMBINED_CTX: CombinedPassContext | None = None


def purger_worktrees_passe_orphelins(
    runner: Runner, gh_env: dict[str, str]
) -> None:
    """Retire les residus de passes dont le PID est mesure mort.

    PID insondable = vivant par prudence. Un worktree refuse par Git reste
    en place et est nomme au journal ; cette purge ne force jamais le retrait.
    """
    racine = REPO_ROOT / ".tmp"
    if not racine.is_dir():
        return
    for candidat in sorted(racine.glob("premerge-passe-*")):
        suffixe = candidat.name.removeprefix("premerge-passe-")
        if not suffixe.isdecimal() or candidat == racine / f"premerge-passe-{os.getpid()}":
            continue
        pid = int(suffixe)
        vivant, _ = session_hygiene.pid_etat(pid)
        if vivant:
            continue
        res = runner.run(
            ["git", "-C", str(REPO_ROOT), "worktree", "remove",
             _repo_relative(candidat)],
            env=gh_env,
        )
        if res.returncode == 0:
            print(f"premerge-passe worktree orphelin retire : {candidat.name}")
            continue
        # Git a refuse : soit le worktree est sale (arbre non vide), soit le
        # dossier n'est PLUS dans le registre (worktree retire a la main, le
        # dossier vide qui reste). Dans ce dernier cas, le dossier vide part
        # seul -- mais seulement apres l'echec du retrait par l'organe.
        if candidat.is_dir() and not any(candidat.iterdir()):
            try:
                candidat.rmdir()
            except OSError as exc:
                print(f"premerge-passe residu vide non retire : {candidat.name} ({exc})")
                continue
            print(f"premerge-passe residu vide retire : {candidat.name}")
            continue
        detail = (res.stderr or res.stdout or "git worktree remove refuse").strip()
        print(f"premerge-passe worktree orphelin refuse : {candidat.name} -- {detail}")


def combined_pass_context() -> CombinedPassContext | None:
    """Prepare le contexte de passe ; ``None`` si l'etape est indisponible.

    ``None`` n'est pas un echec : l'organe retombe alors sur son comportement
    d'avant (un worktree par candidat).
    """
    if os.environ.get(COMBINED_DISABLE_ENV, "1").strip() == "0":
        return None
    worktree = REPO_ROOT / ".tmp" / f"premerge-passe-{os.getpid()}"
    return CombinedPassContext(worktree=worktree)


def _one_line(text: str, limit: int = 600) -> str:
    """Aplatit une queue de sortie en UNE ligne bornee (#28147).

    Le motif journalise doit rester lisible en une ligne : les retours a la
    ligne sont remplaces par un espace, les blancs sont reduits, et la queue
    est tronquee par la fin au-dela de ``limit``.
    """
    flat = " ".join((text or "").split())
    if not flat:
        return ""
    if len(flat) <= limit:
        return flat
    return flat[: limit - 3] + "..."


def _quarantine_deadline() -> str:
    """Echeance de quarantaine, horodatee UTC ISO (``Z`` explicite).

    ``maintenant + QUARANTINE_DEADLINE_H`` : l'horizon de re-regard de la PR
    gelee, journalise dans le motif de quarantaine. Ce n'est PAS un delai
    d'evaluation (celui-ci est `COMBINED_TREE_TIMEOUT_S`).
    """
    fin = (_dt.datetime.now(_dt.timezone.utc)
           + _dt.timedelta(hours=QUARANTINE_DEADLINE_H))
    return fin.strftime("%Y-%m-%dT%H:%M:%SZ")


def _combined_tree(
    runner: Runner, pr: int, head: str, gh_env: dict[str, str]
) -> tuple[str | None, str | None]:
    """Etape 5quinquies : les tests d'integrite passent-ils sur ``main`` + tete ?

    ``(None, None)`` si l'organe rend GREEN (exit 0). Sinon un motif de skip
    et la RAISON du rouge :
    ``combined-tree-red:<premier test rouge>``, ``combined-tree-conflict``, ou
    ``combined-tree-unreadable:<etape>`` -- « je n'ai pas pu jouer les
    tests » n'est pas « ils passent ». ``MERGE_READY_COMBINED_CHECK=0``
    retire l'etape (rollback operateur, jamais un reglage de lane).

    Le motif porte la QUEUE de sortie pytest aplatie en une ligne (#28147) ;
    la RAISON est rendue A PART : la section FAILURES de pytest. Le journal
    portait `FAILED <id>`, ce qui dit QUOI a rougi mais pas POURQUOI -- et
    force le lecteur a DEVINER pourquoi une PR approuvee a ete sautee
    (22/11 : deux PRs approuvees sautees sur `test_guard_gauntlet`, aucune
    ne touchant le gauntlet).

    L'etape a son PROPRE delai (`COMBINED_TREE_TIMEOUT_S`, 900 s) : le
    delai commun de 300 s produisait `combined-tree-timeout` sur des PRs
    approuvees dont l'arbre combine rend GREEN en 246-327 s (#29100). Le
    fail-closed est intact -- un delai depasse reste
    `combined-tree-timeout`, et rien n'est fusionne.
    """
    if os.environ.get(COMBINED_DISABLE_ENV, "1").strip() == "0":
        return None, None
    argv = [sys.executable, _repo_relative(COMBINED_PATH), "--pr", str(pr),
            "--head", head, "--json"]
    ctx = COMBINED_CTX
    if ctx is not None:
        argv += ["--worktree", _repo_relative(ctx.worktree),
                 "--reuse-worktree"]
        ctx.used = True
    # Delai PROPRE de l'etape (#29100) : l'arbre combine est le seul
    # sous-processus dont la duree reelle est mesuree (246-327 s sous
    # charge des 27 runners) -- le delai commun de 300 s le coupait au
    # milieu et transformait une mesure reussie en MESURE IMPOSSIBLE.
    # Le delai est repose a `None` juste apres : les sous-processus
    # suivants de la meme PR gardent le delai commun.
    _set_cmd_own_deadline(runner, _combined_timeout_s())
    try:
        res = runner.run(argv, env=gh_env)
    finally:
        _set_cmd_timeout(runner, None)
    payload: dict = {}
    lines = (res.stdout or "").strip().splitlines()
    if lines:
        try:
            parsed = json.loads(lines[-1])
            if isinstance(parsed, dict):
                payload = parsed
        except ValueError:
            payload = {}
    detail = payload.get("failure_detail") or None
    verdict = payload.get("verdict")
    if res.returncode == 0 and verdict == "GREEN":
        return None, None
    if res.returncode == 1 and verdict == "CONFLICT":
        return "combined-tree-conflict", detail
    if res.returncode == 1 and verdict == "RED":
        failed = tuple(payload.get("failed") or [])
        tail = _one_line(payload.get("output_tail") or "")
        nom = failed[0] if failed else "unnamed"
        base = f"combined-tree-red:{nom}"
        if tail:
            base = f"{base} | pytest-tail: {tail}"
        # #30167 : le gauntlet est le test instable de l'arbre combine. Quand
        # C'est lui qui rougit a la tete exacte, la PR approuvee ne saute plus
        # sans rejeu ni quarantaine : le rejeu isole des tests rouges, a la
        # MEME tete (meme organe, scope aux rouges -- combined_tree_replay,
        # sonde sur le modele de #28131), tranche :
        #   VERT              -> le rouge etait isole (gauntlet flaky) : la PR
        #                        n'est pas sautee ;
        #   ROUGE / impossible -> quarantaine : la PR est gelee (motif +
        #                        echeance), pas simplement sautee.
        # Un rouge d'un AUTRE test d'integrite est deterministe : le saut
        # fail-closed d'avant (`combined-tree-red:<test>`) reste le bon.
        if any(GAUNTLET_TEST in t for t in failed):
            replay = combined_tree_replay.replay_failed_tests(
                runner, REPO, pr, head, failed,
                ctx.worktree if ctx is not None else None,
                gh_env,
            )
            if replay.outcome == "green":
                return None, None
            reason = (f"{base} | action: quarantaine "
                      f"| echeance: {_quarantine_deadline()} "
                      f"| rejeu: {replay.outcome}")
            return reason, detail
        return base, detail
    if res.returncode == TIMEOUT_RC:
        # Delai depasse : MESURE IMPOSSIBLE, pas un arbre de fusion rouge.
        return "combined-tree-timeout", detail
    unreadable = (f"combined-tree-unreadable:"
                  f"{payload.get('reason') or 'rc-' + str(res.returncode)}")
    tail = _one_line(payload.get("output_tail") or "")
    if tail:
        unreadable = f"{unreadable} | pytest-tail: {tail}"
    return unreadable, detail


def combined_tree_reason(
    runner: Runner, pr: int, head: str, gh_env: dict[str, str]
) -> str | None:
    """Le MOTIF de l'etape 5quinquies, seul : ``None`` si l'organe rend GREEN.

    L'API publique reste celle d'avant : UN motif, en une ligne. La raison
    du rouge (section FAILURES de pytest) est rendue par `_combined_tree`,
    qui la rend A PART -- elle ne pollue pas le motif journalise.
    """
    reason, _detail = _combined_tree(runner, pr, head, gh_env)
    return reason


def stacked_parent_state(
    runner: Runner, parent_pr: int, gh_env: dict[str, str]
) -> str:
    """Renvoie l'etat logique de la PR parente empilee.

    Sorties : ``MERGED``, ``OPEN``, ``CLOSED``, ``unreadable``. Le check
    d'empilement est fail-CLOSED : tout etat non lisible equivaut a
    ``unreadable`` et bloque le merge par defaut (meme politique que
    ``base_ref_liveness`` ligne 905)."""
    res = runner.run(
        ["gh", "pr", "view", str(parent_pr),
         "--json", "state,mergedAt", "--repo", REPO],
        env=gh_env,
    )
    if res.returncode != 0:
        return "unreadable"
    data = _json_stdout(res, f"gh pr view {parent_pr}")
    if not isinstance(data, dict):
        return "unreadable"
    state = str(data.get("state") or "").upper()
    merged_at = data.get("mergedAt")
    if state == "MERGED" or merged_at:
        return "MERGED"
    if state == "OPEN":
        return "OPEN"
    if state in {"CLOSED", "DRAFT"}:
        return "CLOSED"
    return "unreadable"


def base_ref_liveness(
    runner: Runner, gh_env: dict[str, str], base_ref_name: str
) -> str:
    """Etape 5ter, suite (#19014) : la base non-`main` peut etre **vivante**
    (une PR ouverte dont la tete est cette branche) ou **morte** (la PR
    porteuse a ete fermee ou squash-marigee, la branche n'est rattachee a
    aucune PR ouverte). Le gate refusait les deux (#19002) ; depuis le
    retrait du dossier (2026-11-05), merge_ready porte seul ce refus et doit
    nommer lequel des deux s'applique -- une lane qui lit ``base-live-not-main`` doit
    attendre le merge de la PR porteuse, une lane qui lit ``base-gone``
    doit retargeter sur ``main`` (cf. git-workflow.md L898 collision guard).

    La distinction se fait sur la liste ``gh pr list --state all`` filtree
    sur ``head:<base_ref_name>``. Une PR OPEN avec cette tete = live,
    sinon (CLOSE/MERGED/absente) = gone. Erreur REST = ``unreadable``
    (fail-CLOSED : on ne declare pas un etat qu'on n'a pas mesure)."""
    res = runner.run(
        ["gh", "pr", "list", "--repo", REPO, "--state", "all",
         "--search", f"head:{base_ref_name}",
         "--json", "number,state", "--limit", "5"],
        env=gh_env,
    )
    if res.returncode != 0:
        return "unreadable"
    rows = _json_stdout(res, "gh pr list --search head:")
    if not isinstance(rows, list):
        return "unreadable"
    for row in rows:
        if not isinstance(row, dict):
            continue
        if str(row.get("state") or "").upper() == "OPEN":
            return "live"
    return "gone"


def mergeable_pending(state: str) -> bool:
    """L'etat de mergeabilite est-il EN COURS DE CALCUL ?

    Deux formes, meme sens : la valeur textuelle ``unknown`` et l'absence de
    valeur (``null``). Une PR dont l'etat est en cours de calcul n'est pas
    une PR refusee : son etat se resout tout seul en 10 a 20 s (mesure du
    16/11). La traiter comme un refus evaluait une PR mergeable avant la
    fin de son calcul -- et la traiter comme un etat stable bloquait le
    passage (#26799).
    """
    return state in MERGEABLE_PENDING_STATES


def mergeable_state_and_head(
    runner: Runner, pr: int, gh_env: dict[str, str], retries: int | None = None
) -> tuple[str, str]:
    """Etape 6 : (mergeable_state, head.sha) via REST, avec retry sur l'etat
    « en cours de calcul ».

    Apres un merge, les PRs soeurs passent ``unknown`` le temps que GitHub
    recalcule : jusqu'a `retries` relectures avec court sommeil avant de
    conclure.

    Le budget par defaut est COURT (#26799) : au-dela, l'appelant parke la PR
    et la rejoue en fin de passage, ou le calcul a eu le temps de se faire.
    Le budget LONG (`MERGEABLE_RETRIES`) est reserve a ce rejeu.
    """
    budget = MERGEABLE_SHORT_RETRIES if retries is None else retries
    data: dict = {}
    for attempt in range(budget + 1):
        res = runner.run(
            ["gh", "api", f"repos/{REPO}/pulls/{pr}"], env=gh_env
        )
        if res.returncode != 0:
            if res.returncode == TIMEOUT_RC:
                # Delai depasse : etat de mergeabilite INCONNU. « timeout »
                # n'est ni « clean » ni un etat pending : la PR est saisie
                # (`mergeable-state:timeout`), jamais rougie.
                return "timeout", ""
            raise UnexpectedError(
                f"gh api pulls/{pr} rc={res.returncode} : {res.stderr.strip()[:200]}"
            )
        data = _json_stdout(res, f"pulls/{pr}")  # type: ignore[assignment]
        if not isinstance(data, dict):
            raise UnexpectedError(f"pulls/{pr} : la reponse n'est pas un objet")
        state = str(data.get("mergeable_state") or "")
        if not mergeable_pending(state):
            return state, str(((data.get("head") or {}).get("sha")) or "")
        if attempt < budget:
            runner.sleep(MERGEABLE_RETRY_SLEEP_S)
    state = str(data.get("mergeable_state") or "")
    return state, str(((data.get("head") or {}).get("sha")) or "")


def warm_up_mergeability(
    runner: Runner, gh_env: dict[str, str], prs: list[int]
) -> int:
    """Rechauffage : une lecture REST par PR CANDIDATE, sans attente (#26799).

    Chaque lecture DEMARRE le calcul de mergeabilite de la PR cote GitHub,
    et ces calculs se font en parallele cote serveur. Sans rechauffage, la
    passe sert ces calculs UN PAR UN : la premiere PRRencontre paie seule
    son attente (120 s), puis la suivante, et ainsi de suite -- 28 PRs
    portaient 90 % du passage du 16/11.

    Seules les PRs CANDIDATES (celles qui portent une voix du
    coordinateur, donc les seules qui peuvent atteindre l'etape 6) sont
    rechauffees : rechauffer tout le pool ouvert coutait ~1 500 lectures
    REST par passage, sous le jeton que le coordinateur partage (revue du
    16/11). Le choix ne porte AUCUN verdict -- une PR mal rechauffee est
    parkee puis rejouee, jamais mergee a tort.

    Le rechauffage ne LIT aucun etat a exploiter : c'est un effet de bord
    serveur. Il ne change donc aucun verdict, et les merges restent
    strictement sequentiels (les lectures sont les seules paralleles).

    L'etat de chaque PR est relu normalement, au tour de la PR : c'est cette
    relecture qui fait foi, et elle est faite au moment du merge.
    """
    if not prs:
        return 0
    cmds = [
        ["gh", "api", f"repos/{REPO}/pulls/{pr}", "--jq", ".mergeable_state"]
        for pr in prs
    ]
    run_reads(runner, cmds, gh_env)
    return len(cmds)


# --- etape 6 bis : `unstable` est-il un etat mergeable ? (#25059) -------------

#: Une jambe terminee et sans reproche : meme ensemble que le gate
#: (``pr_gate.CONCLUSION_OK`` -- success, neutral, skipped). Un ``cancelled``
#: n'y est pas : une jambe annulee n'a rien mesure.
CHECK_GREEN = pr_gate.CONCLUSION_OK

#: Le nom du check requis : la porte elle-meme. C'est le nom que le gate
#: utilise pour se comparer a lui (``DEFAULT_SELF_NAME``).
GATE_CHECK_NAME = pr_gate.DEFAULT_SELF_NAME

#: Second marqueur de non-bloquant du depot : le gate reconnait ``advisory``
#: (``pr_gate.ADVISORY_MARKER``), et le depot ecrit aussi ``non-blocking``
#: dans le nom de certains checks. #25059 les nomme tous les deux.
NON_BLOCKING_MARKER = "non-blocking"

#: Roster des jobs dont le WORKFLOW porte le marqueur advisory (le nom du job
#: ne le porte pas). Derive des YAML de ``.github/workflows``, une fois par
#: run : le relire a chaque PR serait du gaspillage.
_ADVISORY_JOBS: frozenset[str] | None = None


def advisory_jobs() -> frozenset[str]:
    """Le roster advisory du depot, lu une fois.

    Fail-open sur le roster : un roster illisible signifie « moins de checks
    reconnus comme non bloquants », donc une decision PLUS stricte -- jamais
    un merge plus permissif.
    """
    global _ADVISORY_JOBS
    if _ADVISORY_JOBS is None:
        try:
            _ADVISORY_JOBS = pr_gate.derive_advisory_jobs()
        except Exception:  # pragma: no cover - lecture des YAML impossible
            _ADVISORY_JOBS = frozenset()
    return _ADVISORY_JOBS


def _is_non_blocking(name: str, jobs: frozenset[str]) -> bool:
    """Un check qui ne bloque pas, au sens du gate ET de #25059.

    Le test est celui du gate : ``pr_gate.is_advisory`` (le job porte le
    marqueur, ou son workflow le porte -- roster derive des YAML). Le second
    marqueur du depot (``non-blocking``) est ajoute ici parce qu'il n'est pas
    dans ``ADVISORY_MARKER`` : un check qui ne porte QUE ce marqueur ne
    bloque pas le gate, il ne doit pas bloquer l'organe de merge non plus.
    """
    workflow_label = "advisory" if name in jobs else ""
    if pr_gate.is_advisory(name, workflow_label):
        return True
    return NON_BLOCKING_MARKER in (name or "").lower()


def unstable_state_reason(
    runner: Runner, pr: int, head: str, gh_env: dict[str, str]
) -> tuple[str | None, str]:
    """Etape 6 bis (#25059) : l'etat ``unstable`` accepte-t-il la PR ?

    Retourne ``(raison, detail)``. ``raison is None`` = la PR passe, et
    ``detail`` porte le compte ``unstable-accepted:<n advisory/cancelled-
    superseded>>``. Sinon ``raison`` nomme le check qui bloque -- un saut
    nomme, jamais un refus muet.

    Le pli est celui du gate : ``pr_gate.dedupe_latest``, applique deux fois
    sur deux ensembles de jambes :
      - sur TOUTES les jambes : la plus recente par nom -- c'est elle qui
        fait foi (une jambe encore en vol est donc celle qui compte) ;
      - sur les jambes TERMINEES seulement : la derniere terminee par nom --
        c'est elle qui dit si le nom a ete vert au moins une fois.

    Regle (#25059) : ``unstable`` est accepte si et seulement si
      1. la derniere jambe du ``PR gate`` est terminee et ``success`` ;
      2. chaque nom de check non advisory a au moins une jambe terminee ;
      3. la derniere jambe TERMINEE de chaque nom non advisory est verte.

    Ce qui n'est pas accepte : une porte absente ou non verte, un nom sans
    jambe terminee, un nom dont la derniere jambe terminee est rouge, et une
    lecture des jambes impossible (fail-closed : l'absence de mesure n'est
    pas une mesure).
    """
    res = runner.run(
        ["gh", "api",
         f"repos/{REPO}/commits/{head}/check-runs?per_page=100",
         "--paginate",
         "--jq",
         ".check_runs[] | {name, conclusion, status, started_at, id} | tojson"],
        env=gh_env,
    )
    if res.returncode != 0:
        return ("mergeable-state:unstable:check-runs-unreadable", "")
    try:
        raw = [
            json.loads(line)
            for line in (res.stdout or "").splitlines()
            if line.strip()
        ]
    except ValueError:
        return ("mergeable-state:unstable:check-runs-unreadable", "")
    legs: list[dict] = []
    for row in raw:
        leg = check_run_state.normalize_leg(row)
        # `normalize_leg` garde cinq champs ; le statut est ajoute ici pour
        # que le motif du saut dise « en vol » plutot que « sans verdict ».
        leg["status"] = str(row.get("status") or "").lower()
        legs.append(leg)
    latest = {leg["name"]: leg for leg in pr_gate.dedupe_latest(legs)}
    done_legs = [leg for leg in legs if leg.get("conclusion")]
    latest_done = {leg["name"]: leg for leg in pr_gate.dedupe_latest(done_legs)}

    # 1. la porte elle-meme : sa derniere jambe (la plus recente) doit etre
    #    terminee et verte. Une porte qui tourne encore n'est pas un acquis.
    gate_leg = next(
        (leg for name, leg in latest.items()
         if name == GATE_CHECK_NAME or name.startswith(GATE_CHECK_NAME + " /")),
        None,
    )
    if gate_leg is None:
        return ("mergeable-state:unstable:no-pr-gate-leg", "")
    if gate_leg.get("conclusion") != "success":
        state = (gate_leg.get("conclusion") or gate_leg.get("status")
                 or "no-verdict")
        return (f"mergeable-state:unstable:{GATE_CHECK_NAME}:{state}", "")

    jobs = advisory_jobs()
    advisory_count = 0
    # #28131 (voie L1) : le garde de perimetre heberge est en file, le merge
    # n'attend pas la file -- on mesure LOCALEMENT, avec le meme organe.
    local_perimeter = 0
    for name in sorted(latest):
        if name == gate_leg["name"]:
            continue
        if _is_non_blocking(name, jobs):
            advisory_count += 1
            continue
        done = latest_done.get(name)
        if done is None:
            if name == perimeter.PERIMETER_CHECK_NAME:
                verdict = perimeter.local_perimeter_verdict(
                    runner, pr, head, gh_env, REPO
                )
                if verdict.blocking is False:
                    local_perimeter += 1
                    continue
                return (
                    f"mergeable-state:unstable:{name}:{verdict.detail}",
                    verdict.detail,
                )
            return (f"mergeable-state:unstable:{name}:no-completed-leg", "")
        if done.get("conclusion") not in CHECK_GREEN:
            return (
                f"mergeable-state:unstable:{name}:{done.get('conclusion')}",
                "",
            )
    # Le compte du verdict : les checks non bloquants rencontres, et les
    # jambes annulees d'un run remplace (une jambe annulee qui n'est pas la
    # derniere terminee de son nom a ete supersedee par une verte).
    superseded = 0
    for name, leg in latest_done.items():
        superseded += sum(
            1
            for other in done_legs
            if other["name"] == name
            and other.get("conclusion") == "cancelled"
            and (other.get("started_at") or "", other.get("id") or 0)
            != (leg.get("started_at") or "", leg.get("id") or 0)
        )
    return (
        None,
        f"unstable-accepted:{advisory_count + superseded} advisory/cancelled-superseded"
        + (f"+{local_perimeter} perimeter-local" if local_perimeter else ""),
    )


def merge_pr(runner: Runner, pr: int, head: str, gh_env: dict[str, str]) -> None:
    """Etape 7 : squash merge epingle sur la tete evaluee (jamais --admin,
    jamais --delete-branch).

    Un echec ``Base branch was modified`` est une **course** (#26771) : `main`
    a bouge entre la lecture de l'etat et la pose du merge -- le merge
    precedent du meme passage, ou un merge manuel concurrent, suffit a la
    provoquer. Ce n'est ni une panne de l'organe ni une PR casse : le motif
    est **rejouable pour la PR**. On relit l'etat de la PR apres la courte
    pause prevue, et on retente une seule fois a la meme tete ; si la
    tentative echoue encore, la PR est journalisee ``skipped`` et le
    balayage CONTINUE.

    Tout autre echec garde le disjoncteur (``MergeFailedError``) : un motif
    non reconnu n'est jamais lu comme une course.
    """
    argv = ["gh", "pr", "merge", str(pr), "--repo", REPO,
            "--squash", "--match-head-commit", head]
    res = runner.run(argv, env=gh_env)
    if res.returncode == 0:
        return
    message = (res.stderr or res.stdout or "").strip()
    if not is_base_modified_race(message):
        raise MergeFailedError(
            f"gh pr merge {pr} rc={res.returncode} : {message[:200]}"
        )
    # Course de base : pause courte (celle du chemin nominal), puis relecture
    # de l'etat de la PR (etat de fusion + tete) -- une relecture illisible
    # n'interrompt pas la course : le merge est rejoue a la tete connue.
    runner.sleep(MERGEABLE_RETRY_SLEEP_S)
    try:
        view = fetch_pr_view(runner, pr, gh_env)
    except UnexpectedError:
        view = {}
    print(
        f"merge_ready : course de base sur PR {pr} (tete {head}) -- "
        f"etat relu : mergeable_state="
        f"{view.get('mergeable_state') or 'inconnu'}, "
        f"tete={((view.get('head') or {}).get('sha')) or 'inconnue'}",
        file=sys.stderr,
    )
    res = runner.run(argv, env=gh_env)
    if res.returncode == 0:
        return
    raise BaseModifiedRaceError(
        f"gh pr merge {pr} rc={res.returncode} apres un rejeu : "
        f"{(res.stderr or res.stdout or '').strip()[:200]}"
    )


# --- tour de controle par PR ---------------------------------------------------

# La raison rendue par ``gate.stack_reasons`` nomme la PR partenaire sous la
# forme ``OPEN #<N>`` : le motif de skip n'en retient que ce numero (motif
# court ; la raison complete vit dans le rapport de la porte).
_STACK_PARTNER_RE = re.compile(r"OPEN #(\d+)")


# --- index de pile : le seul travail EN PROCESSUS, attendu sous budget (#28428) ---
#
# La porte STACK (etape 3) est la seule etape couteuse qui ne passe PAS par
# le runner : ``gate.default_stack_index()`` construit l'index DANS le
# processus (enumeration des PR ouvertes, fetch de leurs tetes, lectures git
# par PR). Appellee en direct, elle ne recevait pas le budget de la PR, et
# une construction lente retenait la passe sans borne (review du 26/11 sur
# la tete 4bd21455d5a1).
#
# Trois regles, chacune avec son temoin dans
# ``scripts/tests/test_merge_ready_timeout_bound.py`` :
#
# - UN SEUL fil construit (mono-vol). Une construction en cours n'est jamais
#   relancee : les PRs qui arrivent attendent la meme ;
# - UNE echeance par construction : le budget de la PR qui la declenche, pris
#   a son lancement (``PR_DEADLINE_S`` si son runner n'en porte pas). Une PR
#   n'attend donc jamais plus que son propre budget, et la construction ne
#   retient jamais une passe plus longtemps qu'UN budget -- l'echeance passee,
#   les PRs suivantes sont saisies sans attendre ;
# - delai expire : la PR est SAISIE (``stack-timeout``), sa ligne porte la
#   porte ``unmeasured`` et l'incident, et RIEN n'est fusionne sur un etat
#   inconnu. La construction continue en fil arriere : quand elle finit, les
#   PRs suivantes servent son resultat, sans attendre.
#
# L'etat est celui de CE module, jamais l'indicateur ``built`` du module du
# gate : dans un meme processus, un autre appelant peut l'avoir laisse a
# Vrai sans qu'aucune construction bornee ait eu lieu ici.
_PILE_VERROU = threading.Lock()
_PILE_CONSTRUCTION: dict[str, Any] = {
    "evenement": None, "resultat": None, "echeance": None, "budget": None,
}


def _reste_avant_echeance(runner: Runner) -> float | None:
    """Budget restant de la PR (s), ou ``None`` si le runner n'en porte pas.

    L'echeance est portee par le runner de production (``_remaining_s``) ;
    les runners scriptes ne l'ont pas. Une echeance deja passee rend 0.
    """
    reste = getattr(runner, "_remaining_s", None)
    if not callable(reste):
        return None
    valeur = reste()
    return None if valeur is None else max(float(valeur), 0.0)


def _attendre_la_pile(evenement: threading.Event, reste_s: float) -> bool:
    """Attend la fin de la construction AU PLUS `reste_s` secondes.

    Rend True quand la construction est finie. Echeance deja passee : rien
    n'est attendu, l'etat est seulement lu.
    """
    if reste_s <= 0:
        return evenement.is_set()
    return evenement.wait(reste_s)


def _construire_pile(
    construire: Any, gate: Any, evenement: threading.Event,
    resultat: dict[str, Any],
) -> None:
    """Corps du fil : l'index (ou l'erreur) de la construction va au dict.

    Toute exception est gardee pour la PR qui attendait -- un ``SystemExit``
    du gate aussi, qui terminait l'organe en appel direct.
    """
    try:
        resultat["index"] = construire()
        cache = getattr(gate, "_STACK_INDEX_CACHE", None)
        resultat["incidents"] = [
            str(item) for item in ((cache or {}).get("incidents") or [])
        ]
    except BaseException as exc:  # noqa: BLE001 -- remontee a la PR qui attendait
        resultat["erreur"] = exc
    finally:
        evenement.set()


def _index_pile(
    gate: Any, budget_pr_s: float | None,
) -> tuple[dict | None, list[str], bool]:
    """L'index de pile, attendu sous budget.

    Rend ``(index, incidents, delai_expire)``. ``budget_pr_s`` est le
    budget restant de la PR qui demande l'index (``None`` : sans echeance) ;
    c'est lui que recoit la construction quand cette PR la declenche. Une PR
    qui arrive pendant qu'elle tourne attend au plus ce qui reste de cette
    echeance, et jamais plus que son propre budget.

    Delai expire : ``(None, incidents, True)`` -- l'appelant saisit la PR,
    il ne fusionne pas sur un etat inconnu. Une erreur de la construction
    remonte a l'appelant, comme l'appel direct d'avant, et la construction
    est retentee a la demande suivante.
    """
    with _PILE_VERROU:
        evenement = _PILE_CONSTRUCTION["evenement"]
        resultat = _PILE_CONSTRUCTION["resultat"]
        aboutie = (
            evenement is not None and evenement.is_set()
            and resultat is not None and "index" in resultat
        )
        if not aboutie and (evenement is None or evenement.is_set()):
            # Aucune construction de ce module n'a abouti, et aucune ne
            # tourne (celle qui a echoue est retentee) : on en lance une,
            # sous le budget de la PR qui la declenche.
            budget = PR_DEADLINE_S if budget_pr_s is None else max(budget_pr_s, 0.0)
            evenement = threading.Event()
            resultat = {}
            _PILE_CONSTRUCTION.update(
                evenement=evenement, resultat=resultat,
                echeance=time.monotonic() + budget, budget=budget,
            )
            # La fonction est resolue ICI, pas dans le fil : le fil ne doit
            # jamais appeler autre chose que ce que l'appelant a vu.
            threading.Thread(
                target=_construire_pile,
                args=(gate.default_stack_index, gate, evenement, resultat),
                daemon=True, name="merge-ready-index-pile",
            ).start()
        echeance = _PILE_CONSTRUCTION["echeance"]
        budget = _PILE_CONSTRUCTION["budget"]
    if aboutie:
        # Reutiliser le resultat du fil : rappeler le gate ici contournerait
        # la borne si son cache avait ete invalide entre les deux appels.
        return resultat.get("index"), list(resultat.get("incidents") or []), False
    attente = max(echeance - time.monotonic(), 0.0)
    if budget_pr_s is not None:
        attente = min(attente, budget_pr_s)
    if not _attendre_la_pile(evenement, attente):
        return None, [
            "construction de l'index pile : delai depasse (budget de "
            + (f"{budget:.0f}" if budget >= 10 else f"{budget:.3g}")
            + " s) -- porte STACK non mesuree, PR saisie"
        ], True
    if "erreur" in resultat:
        raise resultat["erreur"]
    return resultat.get("index"), list(resultat.get("incidents") or []), False


def evaluate_pr(
    view: dict,
    pr: int,
    runner: Runner,
    gh_env: dict[str, str],
    retries: int | None = None,
    mode: PrMode | None = None,
) -> PRVerdict:
    """Applique dans l'ordre les controles pre-merge (1 a 6, 5bis compris). Tout echec = skip nomme.

    Les controles bon marche (brouillon, perimetre, tag) passent AVANT la
    porte STACK -- la premiere etape couteuse, dont l'index de pile est
    construit une fois par run puis cache par le module du gate ; la porte
    avant les organes. La PRE-lecture REST passe entre les deux : elle ne
    coute qu'une requete et elle ecarte une PR bloquee avant que les organes
    ne payent leurs ~150 s (#26799) ; la LECTURE REST finale reste en
    dernier, juste avant le merge, pour minimiser la fenetre de course.

    La disposition de review (point 1 de #17672) est classee pour TOUTE PR
    evaluee, skip compris, et reportee a la tete que la ligne declare : la
    tete de la vue -- celle que l'approbation couvre et que le merge
    epingle, l'etape 6 ayant deja refuse une tete qui a bouge depuis.

    ``mode`` (#31048) est le mode mono-PR : ``None`` = passe normale, et le
    chemin ordinal est INCHANGE. En mode replay (``mode.base`` non nul), la
    paire (base, tete) est rejouee sur les portes d'arbre seules -- les
    portes qui n'ont de sens que sur une PR vivante (etat ouvert, pile,
    mergeabilite REST, arbre combine de la PR, lecture finale) sont hors du
    chemin, et le verdict terminal est ``replay-ok``, jamais ``would-merge``.
    """

    view_head = str(view.get("headRefOid") or "")
    disposition = review_disposition(view, view_head)
    # Le mode et les levees signaturent TOUTE ligne du mode mono-PR, skip
    # compris : une porte levee sans trace serait un saut silencieux, ce que
    # #31048 interdit.
    mode_label = mode.label() if mode is not None else None
    lifts = (mode.lifts() if mode is not None else ()) or None

    def skip(reason: str, stack: str | None = None,
             stack_incidents: tuple[str, ...] | None = None,
             detail: str | None = None) -> PRVerdict:
        return PRVerdict(pr, view_head, "skipped", reason, False, disposition,
                         stack, stack_incidents, detail, mode_label, lifts)

    # 0. PR deja fermee ou fusionnee (#28887) : la liste des candidates est
    # figee au debut de la passe, et une PR fusionnee entre-temps garde
    # `mergeable_state: unknown` pour toujours -- l'evaluer coutait ~134 s
    # de sondage par PR avant le skip, et le budget de passe s'y epuisait.
    # Une vue sans champ `state` (anciens tests, lecture partielle) reste
    # evaluee comme avant.
    #
    # Un REPLAY (#31048) rejoue par construction une paire passee : le cas
    # fondateur est une PR fusionnee, et son etat n'est pas ce qu'on rejoue.
    etat_pr = str(view.get("state") or "").upper()
    if etat_pr and etat_pr != "OPEN" and not (mode is not None and mode.replay):
        return skip(f"not-open:{etat_pr.lower()}")
    # 1. prefiltre bon marche.
    if view.get("isDraft"):
        return skip("draft")
    # 2. perimetre (b), fail-closed.
    # La liste de fichiers est COMPLETE avant le controle : `gh pr view --json
    # files` plafonne a 100 (mesure : #27684, 146 fichiers) et la troncature
    # rendait la PR non mergeable au lieu de signaler un fichier hors
    # perimetre. `fetch_pr_files` pagine le REST quand la vue est tronquee.
    changed = view.get("changedFiles")
    if not isinstance(changed, int):
        # Sans le nombre de fichiers modifies, l'exhaustivite n'est pas
        # demontrable : fail-closed, comme avant le correctif.
        return skip("files-unknown-count")
    fichiers = fetch_pr_files(runner, pr, view, gh_env)
    if fichiers is None:
        # Liste illisible (quota, 5xx) : fail-closed — mais le motif dit
        # qu'il s'agit d'une LECTURE, pas d'un contenu de PR.
        return skip("files-unreadable")
    if len(fichiers) < changed:
        # Le REST plafonne a 3 000 fichiers : au-dela, la liste reste
        # incomplete et le controle de perimetre ne peut pas etre trustworthy.
        return skip(f"files-truncated:{len(fichiers)}/{changed}")
    if len(fichiers) != len(view.get("files") or []):
        # Les consommateurs en aval (attestation Lean, collisions twin/slot)
        # lisent `view["files"]` : ils doivent voir la liste COMPLETE.
        view = dict(view)
        view["files"] = fichiers
    # Drapeau `--harness` (#31048) : les PRs de harnais (`.claude/`,
    # `.github/`, `CLAUDE.md`) sont exclues de la passe normale pour une
    # bonne raison -- elles ne passent pas par la revue de code ordinaire.
    # La voie manuelle du coordinateur les fusionnait sans le dire ; ici la
    # levee est NOMMEE, journalisee, et tous les autres controles restent
    # joues. Sans drapeau, le controle est celui d'avant.
    if mode is None or not mode.harness:
        for file_row in fichiers:
            reason = scope_exclusion(str((file_row or {}).get("path") or ""))
            if reason is not None:
                return skip(reason)
    reason = grain_exclusion(view.get("body"), view.get("headRefName"))
    if reason is not None:
        return skip(reason)
    reason = frozen_umbrella_exclusion(
        view.get("title"), view.get("body"), view.get("headRefName")
    )
    if reason is not None:
        return skip(reason)
    # 2bis. garde Lean (#24989) : une PR qui touche du Lean exige une
    # attestation de `lake build` local posee par le coordinateur et
    # couvrant la tete (regle HARD `lean-merge-discipline.md` §1). Placee
    # AVANT 2ter : une PR sans attestation n'attend pas sa relecture, elle
    # est bloquee pour un AUTRE motif -- la porter en disposition
    # ``review-ready`` serait un mensonge.
    reason = lean_build_attestation_reason(view, view_head, runner, gh_env)
    if reason is not None:
        return skip(reason)
    # 2ter. approbation du coordinateur (Q67) : une PR non lue ne paie pas
    # l'index de pile. Si on skip ici, les portes delegables EN AMONT ont
    # toutes ete vertes (perimetre 2, tag et parapluie gele) -- c'est
    # precisement la definition de l'etat REVIEW_READY (#17672 point 2) :
    # seule manque l'approbation ai-01 a la tete exacte. On la porte en
    # disposition, le ``reason`` conserve la granularite
    # (``no-coordinator-approval`` / ``coordinator-approval-stale`` /
    # ``coordinator-approval-unverifiable``).
    #
    # Drapeau `--self-signed` (#31048) : une PR signee `myia-ai-01` ne peut
    # pas recevoir d'APPROVE du meme compte (HTTP 422). La voie manuelle la
    # fusionnait sans approbation et sans le dire ; ici la levee est NOMMEE
    # et journalisee, et les autres portes restent jouees.
    if mode is None or not mode.self_signed:
        reason = coordinator_approval_reason(view, view_head, runner, gh_env)
        if reason is not None:
            return PRVerdict(pr, view_head, "skipped", reason, False,
                             REVIEW_READY, None, None, None,
                             mode_label, lifts)    # 3. porte STACK (#20251), en processus. C'est le seul apport du gate
    # qu'aucune autre etape ne couvrait ; le module du gate l'expose
    # directement : ``default_stack_index`` construit l'index une fois par
    # run (verrou + cache dans le module), ``stack_reasons`` nomme les
    # sommets de pile perimes. Fail-open sur index illisible, meme
    # convention que le gate (UNKNOWN != rouge forge) : l'etat se
    # journalise, il ne fabrique aucun refus.
    #
    # La construction elle-meme est attendue SOUS BUDGET (``_index_pile``) :
    # c'est du travail en processus, que le runner ne borne pas. Un delai
    # expire fait exception au fail-open -- comme tout delai de cet organe,
    # la PR est SAISIE, jamais fusionnee sur un etat inconnu.
    stack_state: str | None
    stack_inc: tuple[str, ...] | None
    if mode is not None and mode.replay:
        # Un replay porte sur une paire (base, tete) : l'index de pile est
        # construit sur les PRs OUVERTES du moment. Il ne dit rien de la
        # paire rejouee. La porte n'est pas sautee en silence pour autant :
        # l'etat se journalise (`unmeasured` + incident nomme).
        stack_state = "unmeasured"
        stack_inc = ("mode-replay:porte STACK non jouee",)
    else:
        index, incidents_pile, delai_expire = _index_pile(
            gate, _reste_avant_echeance(runner),
        )
        if delai_expire:
            return skip("stack-timeout", "unmeasured", (incidents_pile[0],))
        if index is None:
            stack_state = "unmeasured"
            stack_inc = tuple(str(item) for item in incidents_pile) or None
        else:
            stack_state = "measured"
            stack_inc = None
            reasons = gate.stack_reasons(pr, index)
            if reasons:
                # Motif court nommant la PR partenaire ; la raison complete du
                # gate (commits partages, sujets manquants) vit dans le rapport
                # de la porte elle-meme.
                match = _STACK_PARTNER_RE.search(reasons[0])
                partner = match.group(1) if match else "?"
                return skip(f"stack-top:{partner}", "measured")
    # 3bis. Prelecture REST bon marche : ne pas payer les etapes couteuses
    # (B.0, collisions d'index twin et de slot) pour une PR que l'etape 6
    # refuserait. Elle est placee AVANT l'etape 4 (#26799) : la lecture
    # REST ne coute qu'une requete, alors que les etapes suivantes coutent
    # ~150 s par PR -- mesure sur trois PRs bloquees (#28166, #28168,
    # #28171) : 90 s + 52 s + 8 s avant d'apprendre, en 0,8 s, que la PR
    # est bloquee. L'etape 6 reste la garde finale contre une evolution de
    # l'etat ou de la tete pendant ces tests.
    #
    # En replay (#31048), la PR peut etre FUSIONNEE : son etat de
    # mergeabilite ne se calcule plus, et la prelecture refuserait pour une
    # raison qui n'a rien a voir avec la paire rejouee. Elle est donc hors
    # du chemin replay -- comme l'etape 6, qui n'a pas d'objet non plus.
    if mode is None or not mode.replay:
        pre_state, pre_live_head = mergeable_state_and_head(
            runner, pr, gh_env, retries=retries
        )
        if pre_state not in ("clean", "unstable"):
            # Etat « en cours de calcul » : la PR n'est pas refusee, elle est
            # PARQUEE (motif repris dans PENDING_MERGEABLE_REASONS) et rejouee en
            # fin de passe, quand le calcul sera termine (#26799).
            return skip(f"mergeable-state:{pre_state or 'absent'}",
                        stack_state, stack_inc)
        if pre_live_head != view_head:
            return skip("head-moved", stack_state, stack_inc)
    # 4. organe B.0 (re-verification reelle).
    nits_rc = run_nits(runner, pr, gh_env)
    if nits_rc == TIMEOUT_RC:
        # Delai depasse : la PR est SAISIE (`b0-timeout`), jamais rougie.
        return skip("b0-timeout", stack_state, stack_inc)
    if nits_rc != 0:
        return skip("b0-organ-blocked", stack_state, stack_inc)
    # 5bis. collision d'index twin contre le main du moment.
    reason = twin_collision_reason(runner, pr, view_head, view.get("files") or [])
    if reason is not None:
        return skip(reason, stack_state, stack_inc)
    # 5bis.ter. attestation jumelle decrivant l'arbre de fusion (#28202) :
    # le squash-merge re-hashe l'arbre, un blob atteste sur la branche peut
    # ne jamais atterrir sur `main` -- et la CI de PR ne le voit pas (elle
    # travaille sur `refs/pull/N/merge`). Fail-closed comme 5bis. En mode
    # replay, la base est celle que l'appelant rejoue (`--base <sha>`).
    reason = twin_attestation_reason(
        runner, pr, view_head, view.get("files") or [],
        base=(mode.base if mode is not None else None),
    )
    if reason is not None:
        return skip(reason, stack_state, stack_inc)
    # 5bis.bis. collision de slot contre la base ET les PRs ouvertes (#20774).
    # Independant de 5bis : 5bis = twin-pair registry, 5bis.bis = slot de carnet.
    reason = slot_reservation_reason(runner, pr, view_head, view.get("files") or [])
    if reason is not None:
        return skip(reason, stack_state, stack_inc)
    # 5ter. defense en profondeur : la base de la PR doit etre `main` (#19002,
    # distingue en #19014). Depuis le retrait du dossier (2026-11-05),
    # merge_ready est seul porteur de ce controle : c'est l'organe qui
    # **execute** le merge, il doit verifier lui-meme. Le `view` charge a
    # l'etape 0 porte la base via `PR_VIEW_FIELDS` ; on la lit ici pour
    # eviter un round-trip REST supplementaire. La base morte
    # (squash-mergee ou fermee) et la base empilee sur une PR ouverte
    # (vivante) portent toutes deux un nom qui n'est pas `main`, mais la
    # lane n'a pas le meme geste a faire (retargeter vs. attendre) -- d'ou
    # les deux motifs distincts `base-gone` et `base-live-not-main`.
    base_ref_name = view.get("baseRefName") or ""
    if base_ref_name != "main":
        liveness = base_ref_liveness(runner, gh_env, base_ref_name)
        if liveness == "live":
            return skip(f"base-live-not-main:{base_ref_name}",
                        stack_state, stack_inc)
        if liveness == "gone":
            return skip(f"base-gone:{base_ref_name}", stack_state, stack_inc)
        return skip(f"base-not-main-unreadable:{base_ref_name}",
                    stack_state, stack_inc)
    # 5quater. PR empilee via convention body (depends on / blocked by /
    # stacked on) avec baseRefName == main. Le cas Origami 2026-10-08 :
    # 6 PRs empilees logiquement, baseRefName = main sur chacune (la
    # convention GitHub est de rebrancher chaque PR sur main apres un
    # update-branch), 5 d'entre elles sans CI complete parce que la
    # racine n'avait pas ete mergee. base_ref_liveness ne s'applique
    # pas (base = main), mais la parente empilee dans le body donne
    # l'info manquante. Refus tant que la parente n'est pas MERGED.
    # TOUTES les parentes declarees sont examinees, pas seulement la
    # premiere : un body « Depends on #A / Blocked by #B » dont #A est
    # MERGED ne doit pas repartir au nominal en laissant #B ouverte.
    for parent in find_stacked_parents(view.get("body")):
        if parent == pr:
            # Se declarer soi-meme parente est un body mal forme : etat
            # explicite plutot qu'ignorance silencieuse.
            return skip(f"stacked-on-main:{parent}:self-reference",
                        stack_state, stack_inc)
        pstate = stacked_parent_state(runner, parent, gh_env)
        if pstate != "MERGED":
            return skip(f"stacked-on-main:{parent}:{pstate}",
                        stack_state, stack_inc)
    # Replay (#31048) : la paire rejouee a franchi toutes les portes d'arbre
    # (perimetre/tag, attestation Lean, B.0, collision d'index twin,
    # 5bis.ter, slot, base, parentes empilees). Les portes suivantes portent
    # sur la PR VIVANTE -- arbre combine de `refs/pull/N/merge`, et lecture
    # REST finale : elles n'ont pas d'objet sur une paire passee, et les
    # jouer fabriquerait un refus qui ne dit rien du cas rejoue. Le verdict
    # est nomme pour ce qu'il est : ni `would-merge` ni un feu vert de merge.
    if mode is not None and mode.replay:
        return PRVerdict(
            pr, view_head, "replay-ok", None, False,
            disposition, stack_state, stack_inc, None, mode_label, lifts,
        )
    # 5quinquies. tests d'integrite sur l'arbre fusionne main + tete. Place
    # apres tous les autres controles bon marche (il coute ~1 min) et avant le
    # REST final, qui reste le dernier pour garder la fenetre de course courte.
    reason, detail = _combined_tree(runner, pr, view_head, gh_env)
    if reason is not None:
        return skip(reason, stack_state, stack_inc, detail)
    # 6. REST : mergeable + tete.
    state, live_head = mergeable_state_and_head(
        runner, pr, gh_env, retries=retries
    )
    accepted_detail: str | None = None
    if state == "unstable":
        # 6bis (#25059) : `unstable` n'est pas un refus automatique. La chaine
        # v9 l'acceptait quand le pli latest-wins etait vert ; l'organe qui l'a
        # remplace ne l'a pas repris, et 13 PRs approuvees a la tete dormaient
        # la-dessus (mesure du coordinateur, 07/11 13:20Z). La decision est
        # prise SUR LES JAMBES, au pli du gate : un saut nomme, jamais un refus
        # muet.
        reason, detail = unstable_state_reason(
            runner, pr, live_head or view_head, gh_env
        )
        if reason is not None:
            return skip(reason, stack_state, stack_inc)
        accepted_detail = detail
    elif state != "clean":
        return skip(f"mergeable-state:{state or 'absent'}",
                    stack_state, stack_inc)
    if live_head != view_head:
        return skip("head-moved", stack_state, stack_inc)
    return PRVerdict(
        pr, view_head, "would-merge", accepted_detail, False,
        disposition, stack_state, stack_inc, None, mode_label, lifts,
    )


# --- journal -------------------------------------------------------------------


def append_journal(path: Path, verdict: PRVerdict) -> None:
    """Une ligne JSON par PR evaluee ; repertoire cree si absent.

    Une PR que la passe n'a pas EVALUEEe (arret sur le budget de duree,
    #28009) ecrit elle aussi une ligne -- verdict ``unevaluated`` -- pour que
    la file reste lisible ; elle ne porte aucun cout d'evaluation et
    ``merge_ready_pass_timing.py`` l'ignore.
    """
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(verdict.journal_dict(), ensure_ascii=False) + "\n")
    except OSError as exc:
        raise UnexpectedError(f"ecriture du journal {path} impossible : {exc}") from exc


# --- sortie --------------------------------------------------------------------


def _stack_suffix(verdict: PRVerdict) -> str:
    """Mention de la porte STACK quand la mesure n'a pas abouti (#22066).

    La porte est fail-open : un incident de mesure ne fabrique aucun refus.
    Mais un READY dont la porte STACK n'a pas ete mesuree ne doit pas se
    lire comme un READY complet -- la mention le dit, sans rien changer a
    la decision.
    """
    if verdict.stack != "unmeasured":
        return ""
    incidents = verdict.stack_incidents or ()
    detail = f" ({'; '.join(incidents)})" if incidents else ""
    return f" [STACK non mesure{detail}]"


def _describe(verdict: PRVerdict) -> str:
    if verdict.verdict == "merged":
        return (
            f"PR #{verdict.pr} MERGED ({verdict.head}) [review: {verdict.review}]"
            f"{_stack_suffix(verdict)}"
        )
    if verdict.verdict == "would-merge":
        return (
            f"PR #{verdict.pr} WOULD MERGE ({verdict.head}) [dry-run] "
            f"[review: {verdict.review}]{_stack_suffix(verdict)}"
        )
    if verdict.verdict == "merge-failed":
        return f"PR #{verdict.pr} MERGE ECHOUE : {verdict.reason}"
    if verdict.verdict == "run-error":
        return f"PR #{verdict.pr} ERREUR INATTENDUE : {verdict.reason}"
    return f"PR #{verdict.pr} skip : {verdict.reason}"


def emit_output(
    args: argparse.Namespace,
    results: list[PRVerdict],
    stopped_reason: str | None,
    exit_code: int,
    warmup: dict | None = None,
    not_evaluated: list[PRVerdict] | None = None,
    timeouts: dict | None = None,
    priority: dict | None = None,
    single: dict | None = None,
) -> None:
    """Resume humain sur stdout, ou payload machine unique en --json."""
    if args.json:
        payload = {
            "apply": args.apply,
            "max": args.max,
            "stopped_reason": stopped_reason,
            "exit_code": exit_code,
            "results": [v.journal_dict() for v in results],
            # Les PRs que la passe n'a pas EVALUEEes (arret sur le budget de
            # duree, #28009) : elles ne sont pas dans `results`, et le bilan
            # doit les nommer -- une PR de la file ne disparait pas.
            "not_evaluated": [
                {"pr": v.pr, "reason": v.reason} for v in (not_evaluated or [])
            ],
        }
        if warmup:
            payload["warmup"] = warmup
        if timeouts:
            payload["timeouts"] = timeouts
        if priority is not None:
            payload["priority"] = _priorite_resume(priority)
        if single:
            payload["single"] = single
        print(json.dumps(payload, ensure_ascii=False))
        return
    mode = "APPLY" if args.apply else "DRY-RUN"
    if single:
        levees = ", ".join(single.get("lifts") or []) or "aucune"
        base = f", base {single['base']}" if single.get("base") else ""
        print(
            f"== merge_ready --pr {single['pr']} "
            f"({single['mode']}{base}, levees : {levees}) =="
        )
    else:
        print(f"== merge_ready ({mode}, max {args.max}) ==")
    for verdict in results:
        print(_describe(verdict))
        # La raison du rouge, quand elle est mesurable : sans elle, le
        # lecteur doit DEVINER pourquoi une PR approuvee a ete sautee (22/11).
        if verdict.detail:
            for ligne in verdict.detail.splitlines():
                print(f"  | {ligne}")
    merged = sum(1 for v in results if v.merged)
    would = sum(1 for v in results if v.verdict == "would-merge")
    skipped = sum(1 for v in results if v.verdict == "skipped")
    errored = sum(1 for v in results if v.verdict == "run-error")
    # La disposition de review ne se compte que sur les candidates au merge :
    # c'est la que « approbation a la tete exacte » ou « ailleurs » decide.
    candidates = [v for v in results if v.verdict in ("merged", "would-merge")]
    at_head = sum(1 for v in candidates if v.review == APPROVED_EXACT_HEAD)
    off_head = sum(1 for v in candidates if v.review == APPROVAL_NOT_ON_HEAD)
    print(
        f"bilan : {len(results)} evaluee(s), {merged} merge(s), "
        f"{would} would-merge, {skipped} skip(s)"
        # Une erreur isolee ne s'annonce par aucune ligne « arret » : sans ce
        # compte, un run qui a continue malgre une PR en erreur se lirait comme
        # un run propre (#17672 point 3).
        + (f", {errored} erreur(s) isolee(s)" if errored else "")
        + (
            f", candidates : {at_head} approved-exact-head, "
            f"{off_head} approval-not-on-head"
            if candidates
            else ""
        )
    )
    if priority is not None:
        # L'ordre de service se lit dans le bilan (#28009) : une priorite non
        # mesuree se dit -- elle ne se lit pas « aucune PR approuvee ».
        resume = _priorite_resume(priority)
        if resume["read"] == "measured":
            incompletes = len(resume["truncated"])
            print(
                f"priorite : {len(resume['approved'])} PR(s) approuvee(s) a la tete "
                f"exacte servie(s) en premier -- lecture groupee de "
                f"{resume['read_prs']} PR(s) en {resume['pages']} page(s)"
                + (f", {incompletes} lecture(s) incomplete(s)" if incompletes else "")
            )
        else:
            print(
                "priorite : NON MESUREE (%s) -- ordre du curseur seul"
                % (resume["reason"] or "motif absent")
            )
    if stopped_reason:
        print(f"arret : {stopped_reason}")
    if not_evaluated:
        # Les PRs non evaluees sont nommees une par une : le compte seul
        # dirait « combien », pas « lesquelles » -- et une PR de la file qui
        # n'apparait nulle part est une PR que l'on croit perdue.
        print(
            "non evaluees : %d PRs (motif : %s) -- %s"
            % (
                len(not_evaluated),
                PASS_BUDGET_REASON,
                ", ".join(f"#{v.pr}" for v in not_evaluated),
            )
        )
    if warmup:
        # Le cout du rechauffage est nomme : c'est lui qui pesait sur le
        # jeton partage du coordinateur (revue du 16/11).
        print(
            "rechauffage : %d lecture(s) REST sur %d candidate(s) "
            "(pool ouvert : %d PRs)"
            % (
                int(warmup.get("reads") or 0),
                int(warmup.get("candidates") or 0),
                int(warmup.get("pool") or 0),
            )
        )
    if timeouts:
        # Le temps perdu en timeouts est nomme : c'est lui qui affame une
        # passe (28/11).
        etapes = timeouts.get("etapes_a_delai_propre") or []
        print(
            "timeouts : %s s cumule(s) sur un plafond de %s s%s%s"
            % (
                timeouts.get("cumul_s"),
                timeouts.get("plafond_s"),
                " -- MODE DEGRADE (echeance max %s s, plancher %s s, %s evaluations visees)"
                % (
                    timeouts.get("echeance_degradee_s"),
                    timeouts.get("plancher_evaluation_s"),
                    timeouts.get("evaluations_par_passe"),
                )
                if timeouts.get("degrade")
                else "",
                " -- %d PR(s) saisie(s) sur une ETAPE a delai PROPRE, hors "
                "plafond d'evaluation : %s"
                % (len(etapes), ", ".join("#%d" % pr for pr in etapes))
                if etapes
                else "",
            )
        )


# --- boucle de run ---------------------------------------------------------------


def merge_verdict(
    runner: Runner, gh_env: dict[str, str], pr: int, decision: PRVerdict,
    results: list[PRVerdict], journal_path: Path,
    mode: str | None = None, lifts: tuple[str, ...] | None = None,
) -> tuple[PRVerdict, str | None, int]:
    """Applique le merge d'une PR et journalise le verdict.

    Rend (verdict, raison d'arret du passage, code de sortie). Le verdict
    porte le sort du merge : ``merged`` (reussi), ``merge-failed`` (le
    passage s'arrete) ou ``skipped`` (course de base -- le balayage
    CONTINUE, #26771).

    La boucle principale et le rejeu (#26799) partagent CETTE gestion du
    merge : la copier deux fois avait deux chemins de sortie pour un meme
    evenement (revue coordinateur du 16/11).

    ``mode`` / ``lifts`` (#31048) signent les verdicts de sortie quand le
    merge est demande par le mode mono-PR : sans eux, une PR de harnais
    fusionnee sous ``--harness`` perdrait la trace de sa levee dans la ligne
    qui compte le plus -- celle du merge.
    """
    try:
        merge_pr(runner, pr, decision.head or "", gh_env)
    except MergeFailedError as exc:
        failed = PRVerdict(
            pr, decision.head, "merge-failed", str(exc), False,
            decision.review, decision.stack, decision.stack_incidents,
            decision.detail, mode, lifts,
        )
        results.append(failed)
        append_journal(journal_path, failed)
        return failed, f"merge-failed:PR-{pr}", 1
    except BaseModifiedRaceError as exc:
        # Course de base (#26771) : le motif est REJOUABLE pour la PR. La PR
        # est journalisee ``skipped`` et le balayage CONTINUE -- une course
        # sur la 12e PR d'un passage ne doit plus faire attendre toute la
        # suite de la file. Le motif est nu dans le journal (greppable) ; le
        # detail est sur stderr.
        print(f"merge_ready : {exc}", file=sys.stderr)
        skipped = PRVerdict(
            pr, decision.head, "skipped", BASE_MODIFIED_RACE_REASON, False,
            decision.review, decision.stack, decision.stack_incidents,
            decision.detail, mode, lifts,
        )
        results.append(skipped)
        append_journal(journal_path, skipped)
        return skipped, None, 0
    merged = PRVerdict(
        pr, decision.head, "merged", decision.reason, True,
        decision.review, decision.stack, decision.stack_incidents,
        decision.detail, mode, lifts,
    )
    # Le verdict de succes n'est PAS journalise ici : l'appelant le
    # journalise apres le rechauffage qui suit le merge (ordre de la boucle
    # principale). Les deux sorties qui arrevent le passage sont, elles,
    # journalisees sur place.
    return merged, None, 0


def run_single_pr(
    args: argparse.Namespace,
    runner: Runner,
    gh_env: dict[str, str],
    journal_path: Path,
    holds: dict[int, str],
) -> int:
    """Mode ``--pr N`` (#31048) : UNE PR nommee, les memes portes, une ligne.

    La voie manuelle du coordinateur fusionnait a la main les PRs que
    ``merge_ready`` ne peut pas servir (PR signees ``myia-ai-01``, PRs de
    harnais, passes de rattrapage) : chaque cycle ecrivait sa boucle, et
    chaque boucle rejouait une partie des portes -- ou aucune. Le 07/12, le
    script du cycle c0284 a recu la porte 5bis.ter a la main, hors depot.

    Ce chemin ne reimplemente AUCUNE porte : il appelle ``evaluate_pr``, la
    meme chaine que la passe normale, avec deux levees nommees (``--self-
    signed``, ``--harness``) et un mode replay borne aux portes d'arbre
    (``--base``). Ce qui change par rapport a la passe : il n'y a pas de
    file, pas de curseur, pas de rechauffage, pas de budget de passe -- une
    PR, une evaluation, une ligne de journal.

    Code de sortie : 0 = ``would-merge`` (ou ``replay-ok``, ou ``merged``),
    1 = refus (``skipped``) ou erreur, 2 = demarrage impossible (gere par
    ``run``). Un refus est un code non nul : une boucle shell qui enchaine
    doit voir le refus sans lire la sortie.
    """
    pr = int(args.pr)
    mode = PrMode(self_signed=args.self_signed, harness=args.harness,
                  base=args.base)
    results: list[PRVerdict] = []
    exit_code = 0
    hold_reason = holds.get(MAIN_RED_HOLD_NUMBER, holds.get(pr))
    if hold_reason is not None:
        # La sentinelle main rouge et les retenues du coordinateur valent
        # aussi ici : la voie manuelle ne les contournait pas non plus.
        verdict = PRVerdict(
            pr, None, "skipped", f"hold:{hold_reason}", False, NOT_EVALUATED,
            None, None, None, mode.label(), mode.lifts() or None,
        )
        results.append(verdict)
        append_journal(journal_path, verdict)
        exit_code = 1
    else:
        try:
            _set_pr_budget(runner, args.pr_deadline_s)
            try:
                view = fetch_pr_view(runner, pr, gh_env)
                verdict = evaluate_pr(view, pr, runner, gh_env, mode=mode)
            finally:
                _set_pr_budget(runner, None)
        except PrTimeout as exc:
            verdict = PRVerdict(
                pr, None, "skipped", f"timeout:{exc}", False, NOT_EVALUATED,
                None, None, None, mode.label(), mode.lifts() or None,
            )
        except UnexpectedError as exc:
            verdict = PRVerdict(
                pr, None, "run-error", str(exc), False, NOT_EVALUATED,
                None, None, None, mode.label(), mode.lifts() or None,
            )
        if verdict.verdict == "would-merge" and args.apply:
            # Le merge passe par le helper PARTAGE (meme porte de sortie que
            # la passe) : une seconde implementation du merge serait un
            # second comportement a maintenir.
            verdict, stop, code = merge_verdict(
                runner, gh_env, pr, verdict, results, journal_path,
                mode=mode.label(), lifts=mode.lifts() or None,
            )
            if stop is not None:
                exit_code = code
            elif verdict.merged:
                # Le helper ne journalise pas le succes : c'est l'appelant.
                results.append(verdict)
                append_journal(journal_path, verdict)
                exit_code = 0
            else:
                exit_code = 1
        else:
            results.append(verdict)
            append_journal(journal_path, verdict)
            exit_code = 0 if verdict.verdict in ("would-merge", "replay-ok") else 1
    emit_output(
        args, results, None, exit_code,
        single={
            "pr": pr,
            "mode": mode.label(),
            "base": mode.base,
            "self_signed": mode.self_signed,
            "harness": mode.harness,
            "lifts": list(mode.lifts()),
        },
    )
    _reinitialiser_delai_etape()
    return exit_code


def run(argv: list[str] | None = None, runner: Runner | None = None) -> int:
    """Point d'entree testable : parse les arguments, execute un run complet."""
    args = _parse_args(argv)
    # Delai de l'etape arbre combine : la surcharge operationnelle, le cas
    # echeant, sinon le delai nomme. Global de passage, remis a zero a la
    # fin de la passe -- une passe suivante ne doit pas heriter du reglage
    # d'une autre.
    global _COMBINED_TREE_TIMEOUT_S
    _COMBINED_TREE_TIMEOUT_S = args.combined_tree_timeout_s
    # Une passe nouvelle ne reutilise pas le resultat d'une passe precedente.
    # Un fil encore actif reste partage pour eviter deux constructions en vol.
    with _PILE_VERROU:
        evenement = _PILE_CONSTRUCTION["evenement"]
        if evenement is not None and evenement.is_set():
            _PILE_CONSTRUCTION.update(
                evenement=None, resultat=None, echeance=None, budget=None,
            )
    active_runner = runner if runner is not None else SubprocessRunner()
    # Une passe ne reutilise pas la lecture des revendications d'une passe
    # precedente : l'etat des PRs ouvertes a pu changer entre les deux
    # (#29987).
    reset_open_claims_cache()
    journal_path = (
        args.journal if args.journal is not None else default_journal_path()
    )
    hold_path = (
        args.hold_file if args.hold_file is not None else default_hold_path(journal_path)
    )
    if args.clear_main_red_hold:
        # Voie manuelle : aucune lecture GitHub, aucune PR evaluee. La ligne
        # de la sentinelle seule est retiree ; les retenues du coordinateur
        # restent intactes.
        try:
            removed = clear_main_red_hold(hold_path)
        except OSError as exc:
            print(
                f"merge_ready : fichier de retenues {hold_path} illisible -- {exc}",
                file=sys.stderr,
            )
            _reinitialiser_delai_etape()
            return 2
        if args.json:
            emit_output(
                args, [], "main-red-hold-cleared" if removed else "main-red-hold-absent", 0
            )
        else:
            print(
                "merge_ready : ligne de la sentinelle retiree"
                if removed else
                "merge_ready : aucune ligne de la sentinelle a retirer"
            )
        _reinitialiser_delai_etape()
        return 0
    try:
        holds = load_holds(hold_path)
        token = resolve_token(active_runner)
        refresh_main_red_hold(active_runner, {**os.environ, "GH_TOKEN": token}, hold_path)
        holds = load_holds(hold_path)
    except CannotRunError as exc:
        print(f"merge_ready : impossible de demarrer -- {exc}", file=sys.stderr)
        _reinitialiser_delai_etape()
        return 2
    gh_env = {**os.environ, "GH_TOKEN": token}

    if args.pr is not None:
        # Mode MONO-PR (#31048) : une PR nommee, aucune lecture de file. Les
        # retenues et la sentinelle main rouge ont ete relues juste avant,
        # comme pour une passe -- la voie manuelle ne les contournait pas.
        return run_single_pr(args, active_runner, gh_env, journal_path, holds)

    results: list[PRVerdict] = []
    stopped_reason: str | None = None
    exit_code = 0
    # Borne de DUREE de la passe (#28009). L'horloge demarre AVANT la lecture
    # de la file : la borne couvre la passe entiere (liste + rechauffage +
    # boucle), pas seulement la boucle. Elle se lit ENTRE deux PRs, donc elle
    # n'interrompt jamais un merge en cours.
    pass_started = _clock()
    try:
        prs, warm_candidates = list_open_prs(active_runner, gh_env)
    except UnexpectedError as exc:
        # Echec avant la boucle : aucune PR evaluee, rien a journeler.
        print(f"merge_ready : ARRET sur erreur inattendue -- {exc}", file=sys.stderr)
        emit_output(args, results, f"unexpected-error:{exc}", 1)
        _reinitialiser_delai_etape()
        return 1

    # Curseur de reprise (revue du 22/11) : la passe continue apres la
    # derniere PR EVALUEEe de la passe precedente, puis boucle. Sans lui, une
    # passe arretee par le budget repart de la file entiere et s'arrete au
    # MEME endroit -- les PRs du haut ne sont jamais vues (file affamee).
    curseur = read_pass_cursor(journal_path)
    prs = _ordonner_apres_curseur(prs, curseur)

    # Priorite de service (#28009, ordre du coordinateur) : les PRs approuvees
    # a la tete exacte passent EN PREMIER, chacune des deux groupes gardant
    # l'ordre du curseur. Renseignement d'ordre seulement : la lecture ne
    # change ni une garde ni un verdict, et une lecture non mesuree laisse
    # l'ordre du curseur seul.
    priorite = lire_priorite(active_runner, gh_env)
    approuvees = set(priorite.get("approuvees") or ())
    if approuvees:
        prs = _ordonner_par_priorite(prs, approuvees & set(prs))

    # Remise en fin d'ordre des PRs dont l'evaluation a expire (#28973).
    #
    # Elle s'applique APRÈS la priorite, jamais avant : une PR qui a expire
    # est le plus souvent une PR APPROUVEE, donc le tri par priorite la
    # renverrait en tete et annulerait le report.
    #
    # La memoire est courte et lue dans le journal (dernieres lignes) : une
    # PR qui ABOUTIT ne porte plus de ligne de timeout, elle sort donc de la
    # memoire toute seule -- le report est passager, jamais une sanction.
    differees = read_pass_deferred(journal_path)
    if differees:
        prs = _ordonner_avec_differees(prs, differees)

    merged_count = 0
    #: Derniere PR **EVALUEE** de cette passe : c'est le curseur que la
    #: passe suivante reprend (revue du 22/11).
    dernier_evalue: int | None = None
    #: La file entiere a-t-elle ete parcourue ? Si oui, le curseur se remet a
    #: zero : la passe suivante repart du debut.
    file_parcourue = False
    #: PRs dont l'etat de mergeabilite etait « en cours de calcul » a leur
    #: tour : elles sont PARQUEES, pas refusees, et rejouees en fin de
    #: passe (#26799).
    replay_queue: list[tuple[int, PRVerdict]] = []

    # Rechauffage de tete (#26799) : une lecture par PR CANDIDATE, sans
    # attente. Chaque lecture demarre le calcul de mergeabilite de sa PR ;
    # les calculs se font en parallele cote serveur. Sans ce geste, la passe
    # sert ces calculs un par un, et chaque PR paie seule son attente.
    #
    # Seules les PRs qui peuvent atteindre l'etape 6 sont rechauffees (une
    # voix du coordinateur) : rechauffer tout le pool coutait ~1 500
    # lectures REST par passage, sous le jeton partage du coordinateur
    # (revue du 16/11).
    warmup_reads = warm_up_mergeability(active_runner, gh_env, warm_candidates)

    # --- contexte de l'etape 5quinquies (22/11) --------------------------------
    #
    # UN worktree pour toute la passe : l'etape jouait un `worktree add` +
    # un `worktree remove` par candidat (38 s + 9 s, mesure du coordinateur).
    # L'organe y fait un `checkout --detach` d'un candidat a l'autre. Le
    # contexte echoue sans rien casse : `combined_pass_context` rend `None`
    # et l'etape retombe sur son comportement d'avant.
    global COMBINED_CTX
    # Au DEBUT de la passe, avant de poser son propre worktree : les residus
    # de passes tuees (PID mesure mort) sont retires. Un worktree de PID
    # VIVANT n'est jamais touche (deux passes concurrentes) ; un refus de git
    # est RAPPORTE, jamais force.
    purger_worktrees_passe_orphelins(active_runner, gh_env)
    COMBINED_CTX = combined_pass_context()

    def _budget_depasse(maintenant: float | None = None) -> bool:
        if args.pass_budget_s <= 0:
            return False
        if maintenant is None:
            maintenant = _clock()
        return (maintenant - pass_started) >= args.pass_budget_s

    #: Chaque PR comptabilise son cout cumule de commandes expirees. Quand
    #: le total atteint le budget timeout, les evaluations suivantes recoivent
    #: une echeance courte.
    temps_timeout_cumule = 0.0
    mode_degrade = False
    temps_timeout_par_pr: dict[int, float] = {}
    #: PRs saisies sur le depassement d'une ETAPE a delai PROPRE. Hors du
    #: plafond d'evaluation (elles n'arment pas le mode degrade, #32336),
    #: mais NOMMEES : elles ne disparaissent pas du bilan.
    temps_timeout_etapes: list[int] = []
    #: Echeance d'evaluation d'une PR en mode degrade.
    #:
    #: Elle est tiree de la MESURE (`PR_EVALUATION_FLOOR_S` = p75 des durees
    #: d'evaluation qui aboutissent), bornee par le budget de passe pour que
    #: la passe tienne dans son budget, et par `--pr-deadline-degraded-s`
    #: (que l'exploitant peut abaisser pour borner le cout d'une passe).
    #:
    #: Le nombre d'evaluations vise par passe **decoule** de cette echeance :
    #: une echeance plus longue, c'est moins d'evaluations par passe. C'est
    #: la contrepartie mesuree du defaut (dispatch c0259) -- avant, 20 s
    #: donnaient 20 evaluations qui ABOUTIRAIENT toutes a expirer.
    evaluations_par_passe = max(
        1, int(args.pass_budget_s // PR_EVALUATION_FLOOR_S)
    )
    evaluation_min_s = min(
        args.pr_deadline_degraded_s,
        args.pass_budget_s / evaluations_par_passe,
    )
    echeance_en_cours = args.pr_deadline_s
    pr_en_cours: int | None = None

    def _echeance_de_pr() -> float:
        if not mode_degrade:
            return args.pr_deadline_s
        return evaluation_min_s

    def _compter_timeout(pr_num: int, motif: str | None) -> None:
        nonlocal temps_timeout_cumule, mode_degrade
        if not _est_un_timeout(motif):
            return
        elapsed = getattr(active_runner, "pr_timeout_elapsed_s", 0.0)
        cout = elapsed or echeance_en_cours
        if hasattr(active_runner, "pr_timeout_elapsed_s"):
            active_runner.pr_timeout_elapsed_s = 0.0
        if _est_un_timeout_d_etape(motif):
            # Le depassement d'une ETAPE a delai PROPRE n'ARME pas le mode
            # degrade (#32336) : c'est le budget de l'etape qui a expire,
            # pas l'evaluation. Armer le mode degrade sur ce motif, c'est
            # tronquer l'etape elle-meme -- et ecarter en cascade les PRs
            # approuvees et `clean`.
            if pr_num not in temps_timeout_etapes:
                temps_timeout_etapes.append(pr_num)
            return
        precedent = temps_timeout_par_pr.get(pr_num, 0.0)
        temps_timeout_par_pr[pr_num] = max(precedent, cout)
        temps_timeout_cumule = sum(temps_timeout_par_pr.values())
        if temps_timeout_cumule >= args.timeout_budget_s:
            mode_degrade = True

    def _observer_timeout_commande(
        cmd: list[str], rc: int, timeout_s: float
    ) -> None:
        if pr_en_cours is not None and rc == TIMEOUT_RC:
            _compter_timeout(pr_en_cours, f"timeout:{timeout_s}")

    if isinstance(active_runner, SubprocessRunner):
        active_runner.timeout_observer = _observer_timeout_commande

    for pr in prs:
        # Disjoncteur --max : plafond de DECISIONS de merge du run.
        if merged_count >= args.max:
            stopped_reason = "max-merges-reached"
            break
        if _budget_depasse():
            stopped_reason = PASS_BUDGET_REASON
            break
        if MAIN_RED_HOLD_NUMBER in holds or pr in holds:
            reason = holds.get(MAIN_RED_HOLD_NUMBER, holds.get(pr, "hold.txt"))
            held = PRVerdict(pr, None, "skipped", f"hold:{reason}", False)
            results.append(held)
            try:
                append_journal(journal_path, held)
            except UnexpectedError as exc:
                stopped_reason = f"unexpected-error:{exc}"
                exit_code = 1
                break
            dernier_evalue = pr
            continue
        try:
            dernier_evalue = pr
            pr_en_cours = pr
            echeance_en_cours = _echeance_de_pr()
            if isinstance(active_runner, SubprocessRunner):
                active_runner.timeout_observer = _observer_timeout_commande
            _set_pr_budget(active_runner, echeance_en_cours)
            try:
                view = fetch_pr_view(active_runner, pr, gh_env)
                decision = evaluate_pr(view, pr, active_runner, gh_env)
            finally:
                _set_pr_budget(active_runner, None)
            _compter_timeout(pr, decision.reason)
            pr_en_cours = None
            if decision.verdict == "would-merge":
                if args.apply:
                    decision, stop, code = merge_verdict(
                        active_runner, gh_env, pr, decision, results, journal_path
                    )
                    if stop:
                        stopped_reason = stop
                        exit_code = code
                        break
                    if not decision.merged:
                        # Course de base (#26771) : deja journalise, le
                        # balayage CONTINUE (le motif est nu dans le
                        # journal, le detail est sur stderr).
                        continue
                    # Le merge rebascule les PRs soeurs en « etat en cours de
                    # calcul » : on les rechauffe TOUTES maintenant, en
                    # parallele, au lieu de les servir une par une au fil de
                    # la passe (#26799). Seules les CANDIDATES restantes le
                    # sont : rechauffer le pool entier coutait ~1 500
                    # lectures REST par passage (revue du 16/11).
                    warmup_reads += warm_up_mergeability(
                        active_runner, gh_env,
                        [p for p in warm_candidates if p > pr],
                    )
                    results.append(decision)
                    append_journal(journal_path, decision)
                    merged_count += 1
                    continue
                merged_count += 1
            elif (decision.reason or "") in PENDING_MERGEABLE_REASONS:
                # Etat de mergeabilite « en cours de calcul » a son tour : la
                # PR est parsee, PAS refusee. Elle sera reevaluee en fin de
                # passe, avec le budget long -- son calcul aura eu le temps
                # de se faire pendant le reste du passage (#26799).
                replay_queue.append((pr, decision))
                continue
            results.append(decision)
            append_journal(journal_path, decision)
        except PrTimeout as exc:
            # Delai depasse : la PR est SAISIE, jamais ROUGIE. L'observateur
            # du runner compte les timeouts de commande ; le timeout composite
            # est compte via la duree de son echeance de PR.
            _compter_timeout(pr, f"timeout:{exc}")
            pr_en_cours = None
            timed_out = PRVerdict(pr, None, "skipped", f"timeout:{exc}", False)
            results.append(timed_out)
            append_journal(journal_path, timed_out)
            continue
        except UnexpectedError as exc:
            pr_en_cours = None
            errored = PRVerdict(pr, None, "run-error", str(exc), False)
            results.append(errored)
            append_journal(journal_path, errored)
            exit_code = 1
            if is_pass_wide(exc):
                # Toute la passe est touchee : repeter l'echec sur chacune des
                # PRs restantes ne dirait rien de plus.
                stopped_reason = f"unexpected-error:{exc}"
                break
            # Erreur attribuable a CETTE PR : elle est nommee et journalisee,
            # le balayage continue (#17672 point 3). `stopped_reason` reste
            # None -- le run ne s'est PAS arrete, l'ecrire ici serait un
            # constat faux (le bilan, lui, compte les erreurs isolees).
            continue
    else:
        # La boucle s'est achevee SANS arret : toute la file a ete parcourue.
        file_parcourue = True

    # Curseur de reprise (revue du 22/11) : la passe suivante continue apres
    # la derniere PR EVALUEEe de celle-ci, puis boucle. Une passe qui a
    # parcouru toute la file remet le curseur a zero : la suivante repart du
    # debut. Le curseur ne remplace pas la file relue a chaque tour -- il
    # en change le POINT DE DEPART.
    write_pass_cursor(journal_path, None if file_parcourue else dernier_evalue)

    # PRs NON EVALUEES : la passe s'est arretee sur son budget de duree avant
    # de les atteindre. Elles sont journalisees avec un motif nomme -- jamais
    # une PR disparue du bilan (#28009). Elles ne sont PAS dans `results` :
    # `results` ne compte que les PRs EVALUEES, et le bilan distingue les
    # deux comptes (le compte « evaluee(s) » reste exact). La passe suivante
    # les atteint : la file est relue a chaque tour et le curseur de reprise
    # fait avancer son point de depart (revue du 22/11).
    not_evaluated: list[PRVerdict] = []
    if stopped_reason == PASS_BUDGET_REASON:
        deja = {v.pr for v in results} | {parked for parked, _ in replay_queue}
        for pr in prs:
            if pr in deja:
                continue
            left = PRVerdict(
                pr, None, VERDICT_NOT_EVALUATED, PASS_BUDGET_REASON, False
            )
            not_evaluated.append(left)
            try:
                append_journal(journal_path, left)
            except UnexpectedError as exc:
                stopped_reason = f"unexpected-error:{exc}"
                exit_code = 1
                break

    # --- rejeu des PRs parkees ------------------------------------------------
    #
    # Le calcul de mergeabilite de ces PRs a ete demarre a leur tour ; il a
    # eu tout le reste du passage pour se faire. Elles sont donc reevaluees
    # ici, avec le budget LONG : la garantie reste intacte (la mergeabilite
    # est lue au moment du merge), mais le passage ne l'a plus payee en
    # attente serielle.
    if replay_queue:
        if stopped_reason is not None:
            # La passe s'est arretee avant le rejeu : les PRs parkees sont
            # journalisees telles quelles (un motif nomme, jamais une PR
            # disparue du bilan).
            for pr, parked in replay_queue:
                results.append(parked)
                append_journal(journal_path, parked)
            replay_queue = []
        else:
            for pr, parked in replay_queue:
                if merged_count >= args.max:
                    stopped_reason = "max-merges-reached"
                    results.append(parked)
                    append_journal(journal_path, parked)
                    break
                try:
                    pr_en_cours = pr
                    echeance_en_cours = _echeance_de_pr()
                    if isinstance(active_runner, SubprocessRunner):
                        active_runner.timeout_observer = _observer_timeout_commande
                    _set_pr_budget(active_runner, echeance_en_cours)
                    try:
                        view = fetch_pr_view(active_runner, pr, gh_env)
                        decision = evaluate_pr(
                            view, pr, active_runner, gh_env,
                            retries=MERGEABLE_RETRIES,
                        )
                    finally:
                        _set_pr_budget(active_runner, None)
                    _compter_timeout(pr, decision.reason)
                    pr_en_cours = None
                    if decision.verdict == "would-merge":
                        if args.apply:
                            # Meme gestion du merge que la boucle principale
                            # (helper partage) : le rejeu ne connait pas une
                            # seconde porte de sortie.
                            decision, stop, code = merge_verdict(
                                active_runner, gh_env, pr, decision,
                                results, journal_path,
                            )
                            if stop:
                                stopped_reason = stop
                                exit_code = code
                                break
                            if not decision.merged:
                                continue
                            results.append(decision)
                            append_journal(journal_path, decision)
                            merged_count += 1
                            continue
                        merged_count += 1
                    results.append(decision)
                    append_journal(journal_path, decision)
                except PrTimeout as exc:
                    _compter_timeout(pr, f"timeout:{exc}")
                    pr_en_cours = None
                    timed_out = PRVerdict(pr, None, "skipped", f"timeout:{exc}", False)
                    results.append(timed_out)
                    append_journal(journal_path, timed_out)
                    continue
                except UnexpectedError as exc:
                    errored = PRVerdict(pr, None, "run-error", str(exc), False)
                    results.append(errored)
                    append_journal(journal_path, errored)
                    exit_code = 1
                    if is_pass_wide(exc):
                        stopped_reason = f"unexpected-error:{exc}"
                        break
                    continue

    if COMBINED_CTX is not None:
        COMBINED_CTX.cleanup(active_runner, gh_env)
        COMBINED_CTX = None

    emit_output(
        args, results, stopped_reason, exit_code,
        warmup={
            "reads": warmup_reads,
            "candidates": len(warm_candidates),
            "pool": len(prs),
        },
        not_evaluated=not_evaluated,
        timeouts={
            "cumul_s": round(temps_timeout_cumule, 1),
            "plafond_s": args.timeout_budget_s,
            "degrade": mode_degrade,
            "echeance_degradee_s": args.pr_deadline_degraded_s,
            "plancher_evaluation_s": evaluation_min_s,
            "evaluations_par_passe": evaluations_par_passe,
            "etapes_a_delai_propre": list(temps_timeout_etapes),
        },
        priority=priorite,
    )
    # La surcharge du delai de l'etape est un etat de PASSE : une passe
    # suivante (ou un appel direct a `_combined_tree`) ne doit pas en
    # heriter.
    _reinitialiser_delai_etape()
    return exit_code


def _parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
    )
    parser.add_argument(
        "--apply",
        action="store_true",
        help="merger reellement (defaut : dry-run, aucun merge)",
    )
    parser.add_argument(
        "--pr",
        type=int,
        default=None,
        metavar="N",
        help=(
            "mode MONO-PR (#31048) : evalue cette seule PR avec les portes "
            "de la passe normale, au lieu de balayer la file. Ecrit sa ligne "
            "au journal, comme une passe. Code de sortie : 0 = would-merge "
            "(ou replay-ok), 1 = refus, 2 = demarrage impossible."
        ),
    )
    parser.add_argument(
        "--self-signed",
        action="store_true",
        help=(
            "mode --pr seulement : leve l'exigence d'APPROVE myia-ai-01 "
            "(PR signees par ce compte, HTTP 422 sur son propre APPROVE). La "
            "levee est JOURNALISEE (champ `lifts`), les autres portes restent "
            "jouees."
        ),
    )
    parser.add_argument(
        "--harness",
        action="store_true",
        help=(
            "mode --pr seulement : leve l'exclusion harnais (.claude/, "
            ".github/, CLAUDE.md). La levee est JOURNALISEE (champ `lifts`), "
            "les autres portes restent jouees."
        ),
    )
    parser.add_argument(
        "--base",
        default=None,
        metavar="SHA",
        help=(
            "mode --pr seulement, REPLAY : rejoue la paire (SHA, tete de la "
            "PR) sur les portes d'arbre seules. Sert a un cas fondeur d'une "
            "PR DEJA fusionnee. Ne fusionne jamais (refuse avec --apply)."
        ),
    )
    parser.add_argument(
        "--max",
        type=int,
        default=MAX_MERGES_DEFAULT,
        metavar="N",
        help=f"plafond de merges par run, disjoncteur (defaut {MAX_MERGES_DEFAULT})",
    )
    parser.add_argument(
        "--journal",
        type=Path,
        default=None,
        help=(
            "chemin du journal JSONL (defaut "
            "%%LOCALAPPDATA%%/CoursIA/merge_ready/journal.jsonl)"
        ),
    )
    parser.add_argument(
        "--hold-file",
        type=Path,
        default=None,
        help="fichier de retenues (defaut : hold.txt a cote du journal)",
    )
    parser.add_argument(
        "--clear-main-red-hold",
        action="store_true",
        help=(
            "retire UNIQUEMENT la ligne de la sentinelle du fichier de "
            "retenues, puis sort (aucun appel gh, aucune PR evaluee). "
            "Sert au correctif d'un `main` rouge : la retenue globale saute "
            "aussi la PR qui le repare."
        ),
    )
    parser.add_argument(
        "--pass-budget-s",
        type=float,
        default=PASS_BUDGET_S,
        metavar="S",
        help=(
            "budget de duree d'une passe, en secondes (defaut "
            f"{int(PASS_BUDGET_S)} s). Depasse, la passe s'arrete PROPREMENT "
            "et les PRs restantes sont journalisees avec le motif "
            f"'{PASS_BUDGET_REASON}' ; la passe suivante continue apres la "
            "derniere PR evaluee (curseur de reprise)."
        ),
    )
    parser.add_argument(
        "--pr-deadline-s",
        type=float,
        default=PR_DEADLINE_S,
        metavar="S",
        help=(
            "echeance d'evaluation d'UNE PR, en secondes (defaut "
            f"{int(PR_DEADLINE_S)} s). Portee par le runner : chaque "
            "sous-processus de la PR recoit "
            f"`min({int(CMD_TIMEOUT_S)} s, reste)`, et l'echeance passee le "
            "sous-processus ne part plus. Une PR dont le delai expire est "
            "SAISIE (motif `timeout:...`), jamais rougie. Elle borne aussi "
            "l'attente de la construction de l'index de pile (motif "
            "`stack-timeout`) : par passe, la construction a UNE echeance, "
            "celle de la PR qui la declenche ; passee, les PRs suivantes "
            "sont saisies sans attendre."
        ),
    )
    parser.add_argument(
        "--timeout-budget-s",
        type=float,
        default=PASS_TIMEOUT_BUDGET_S,
        metavar="S",
        help=(
            "plafond du temps CUMULE perdu en timeouts dans une passe, en "
            f"secondes (defaut {int(PASS_TIMEOUT_BUDGET_S)} s). Depasse, la "
            "passe bascule en mode degrade : l'echeance par PR tombe a "
            f"`--pr-deadline-degraded-s` (defaut {int(PR_DEADLINE_DEGRADED_S)} s)."
        ),
    )
    parser.add_argument(
        "--pr-deadline-degraded-s",
        type=float,
        default=PR_DEADLINE_DEGRADED_S,
        metavar="S",
        help=(
            "echeance d'evaluation d'UNE PR en mode degrade, en secondes "
            f"(defaut {int(PR_DEADLINE_DEGRADED_S)} s). Elle est plafonnee "
            "par le seuil MESURE d'une evaluation qui aboutit "
            f"({int(PR_EVALUATION_FLOOR_S)} s) ; le nombre d'evaluations vise "
            "par passe en decoule (budget de passe / echeance)."
        ),
    )
    parser.add_argument(
        "--combined-tree-timeout-s",
        type=float,
        default=None,
        metavar="S",
        help=(
            "delai propre de l'etape arbre combine, en secondes (defaut "
            f"{int(COMBINED_TREE_TIMEOUT_S)} s). Cette etape seule sache "
            "reellement combien de temps elle prend (246-327 s mesures sous "
            "charge) ; le delai commun la coupait au milieu et transformait "
            "une mesure reussie en MESURE IMPOSSIBLE (#29100). Depasse, le "
            "motif reste `combined-tree-timeout` et rien n'est fusionne."
        ),
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="sortie machine (un seul objet JSON) sur stdout",
    )
    args = parser.parse_args(argv)
    # Mode mono-PR (#31048) : les drapeaux qui levent une porte n'existent
    # que la, et un replay ne fusionne jamais. Une combinaison refusee est
    # une erreur d'appel, pas un reglage silencieux.
    if args.pr is not None and args.pr <= 0:
        parser.error("--pr doit etre un numero de PR positif")
    if args.pr is None and (args.self_signed or args.harness or args.base):
        parser.error(
            "--self-signed, --harness et --base n'ont de sens qu'avec --pr N"
        )
    if args.base is not None and args.apply:
        parser.error(
            "--base rejoue une paire passee (replay) : il ne fusionne jamais, "
            "--apply est refuse"
        )
    if args.max < 0:
        parser.error("--max doit etre >= 0")
    if args.pass_budget_s < 0:
        parser.error("--pass-budget-s doit etre >= 0")
    if args.pr_deadline_s < 0:
        parser.error("--pr-deadline-s doit etre >= 0")
    if args.timeout_budget_s < 0:
        parser.error("--timeout-budget-s doit etre >= 0")
    if args.pr_deadline_degraded_s < 0:
        parser.error("--pr-deadline-degraded-s doit etre >= 0")
    if args.combined_tree_timeout_s is not None and args.combined_tree_timeout_s < 0:
        parser.error("--combined-tree-timeout-s doit etre >= 0")
    delai_etape = (COMBINED_TREE_TIMEOUT_S if args.combined_tree_timeout_s is None
                   else args.combined_tree_timeout_s)
    if args.pr_deadline_s <= delai_etape:
        # L'echeance de PR est la borne EXTERIEURE de l'evaluation de la PR :
        # plus courte que le delai de l'etape, elle COUPE l'etape avant son
        # propre delai, et le regain de `combined-tree-timeout` revient par
        # l'autre porte -- le motif changeant, pas la mesure.
        #
        # Ce n'est pas une erreur d'argument : le bouton de l'echeance sert
        # aussi aux passes de test (42 s). C'est un AVERTISSEMENT -- et les
        # valeurs PAR DEFAUT (1 200 s > 900 s) garantissent la non-troncature.
        print(
            f"merge_ready : ATTENTION -- echeance de PR "
            f"({args.pr_deadline_s:g} s) plus courte que le delai de l'etape "
            f"arbre combine ({delai_etape:g} s) : l'etape sera tronquee a "
            "l'echeance de la PR",
            file=sys.stderr,
        )
    return args


def main() -> int:
    return run()


if __name__ == "__main__":
    sys.exit(main())
