#!/usr/bin/env python3
"""La COUCHE de RÉSOLUTION du `runs-on` d'un workflow (#26364, tranche T7).

L'organe `scripts/ci/check_self_hosted_runner_policy.py` parle au disque (il
lit les workflows), au réseau (il interroge l'API GitHub pour les labels) et
au journal (il rend son rapport et son code de sortie). La RÉSOLUTION d'un
`runs-on` n'a besoin d'aucun de ces trois : elle reçoit une valeur déjà lue
(une chaîne, une liste, un mapping, ou None) et rend une STRUCTURE -- la
sélection de runner, les jambes auditées d'une forme hybride, les jambes
d'une chaîne de routage, ou le fait qu'une condition commence par une garde
admise.

Ce module est donc NEUF et PUR : ni lecture de fichier, ni appel réseau, ni
écriture, ni horloge, ni code de sortie, ni journal. Il reçoit du texte ou
des structures déjà lues et rend des structures.

Ce qui est résolu ici
---------------------
* la SÉLECTION de runner d'une sélection STATIQUE (`_runner_selection`) :
  est-ce auto-hébergé, quel groupe, quels labels, quelle erreur ;
* la FORME HYBRIDE auditée (`_hybrid_runs_on`) : une jambe locale sous une
  garde ÉNUMÉRÉE, et un repli hébergé ou PR ;
* la FORME CHAÎNÉE auditée (`_chain_runs_on`) : deux jambes locales au
  minimum, chacune sous une garde ÉNUMÉRÉE, et un repli ;
* la DÉCOUPE de l'expression (`_split_top_level`) : hors guillemets et au
  niveau des parenthèses nul ;
* la GARDE EN TÊTE de condition (`_starts_with_accepted_guard`) : la garde
  même-dépôt, seule ou suivie d'un prédicat de sélection.

Ce qui reste dans l'organe
--------------------------
L'organe garde ce qui se DÉCIDE et ce qui se LIT : l'ALLOWLIST des
workflows auto-hébergés, les REFUS et leur code, le CLIQUET des jobs
hébergés sur `pull_request`, la LECTURE des workflows, le RAPPORT et le
CODE DE SORTIE. Il garde aussi les NOMS de la résolution -- les appelants
d'AVANT les appellent par lui -- et les DÉLÈGUE ici.

Le module est le SEUL propriétaire du VOCABULAIRE de la résolution (les
jeux de labels, les gardes énumérées, les replis, les motifs compilés) :
l'organe le RELIT, il ne le redéfinit pas. Une seule écriture, deux
surfaces.

La frontière est un CONTRAT, pas une intention : elle est vérifiée sur
l'ARBRE SYNTAXTIQUE de ce fichier par
`scripts/tests/test_self_hosted_runs_on.py` -- aucun import d'I/O, de
réseau ou d'horloge, aucun appel d'I/O, aucun import de l'organe -- avec un
TÉMOIN NÉGATIF qui prouve que le détecteur mord. L'équivalence avec
l'organe d'AVANT est prouvée hors dépôt par le harnais
`/workspace/eq_t7_84/harnais.py`.
"""

from __future__ import annotations

import json
import re
from typing import Any

# Dedicated label set for the containerized Linux runner (mission #13378,
# dispatch ai-01 2026-08-31, po-2024): routes ONLY to the Docker container,
# never to the Windows fast-guards runners -- the distinct label is the
# routing guarantee (a windows dispatch must not land on Linux).
LINUX_RUNNER_LABELS = {
    "self-hosted",
    "coursia-ephemeral",
    "coursia-linux",
}
# Dedicated label set for the PR-gate waiter pool (#13363 jambe A, po-2024):
# 24 slots deployed via `supervise.sh waiters` (1 vCPU / 512 MiB / 128 pids,
# coursia-waiters.service). A waiter never carries coursia-linux -- the
# distinct label is what lets the gate WAIT without holding a work slot
# (arbitrage ai-01 2026-09-02: "attendre ne coute pas de CPU").
WAITER_LABELS = {
    "self-hosted",
    "coursia-waiter",
}
# Dedicated label set for the RESERVED slot of the `main` verification
# (#25510, tranche T-L, lane myia-ai-01:CoursIA-2). The slot is deployed by
# `scripts/ci/docker/linux-runner/persist/ai-01/create-main-slot.sh` with
# the labels `self-hosted,coursia-main,coursia-linux`, and it is DISJOINT
# from the PR pool (`coursia-ephemeral`): a reserved slot that carried the
# PR label would be one more client of the PR queue -- the very problem it
# exists to solve (measured 2026-11-12: the CPU job of `main` waited more
# than 27 minutes, 31 runners on 31 busy).
#
# This set is deliberately NOT in DEDICATED_LABEL_SETS: it is admitted only
# in the audited HYBRID form (see MAIN_PUSH_GUARD / MAIN_PUSH_FALLBACK_LABELS
# below) -- a push guard AND an enumerated fallback to the PR pool. A static
# use of the set is refused: a reserved slot reachable by any trigger would
# again serve the queue it was created to bypass.
MAIN_RUNNER_LABELS = {
    "self-hosted",
    "coursia-main",
    "coursia-linux",
}
# Enumerated guard: the reserved slot is reached ONLY on a push. The value is
# a literal, not a pattern -- `github.event_name` distinguishes pull_request
# from push, and a push carries only repository-owned refs.
MAIN_PUSH_GUARD = "github.event_name == 'push'"
# Garde enumeree du LOT de PRs (#25510) : la suite lourde d'un lot tourne sur
# une branche `lot/*` du depot, lancee par `workflow_dispatch` depuis
# `scripts/ci/lot_reel.py`. Un lot porte `main` + les PRs approuvees, il n'y
# en a qu'un a la fois, et une branche `lot/*` appartient au depot. Il a donc
# droit au jeu reserve pour la meme raison que `main` : la disponibilite (ne
# pas attendre la file des PRs), pas le secret.
LOT_MAIN_GUARD = (
    "github.event_name == 'workflow_dispatch' "
    "&& startsWith(github.ref, 'refs/heads/lot/')"
)
# Gardes enumerees qui donnent acces au jeu reserve `coursia-main`.
MAIN_RESERVED_GUARDS = frozenset({MAIN_PUSH_GUARD, LOT_MAIN_GUARD})
# Enumerated fallback: the PR pool. A SELF-HOSTED fallback means the PR leg
# must keep the SAME-REPO job guard -- a fork PR must never reach a local
# runner through the fallback leg. The organ therefore requires the job-level
# guard for this form (see `fallback_self_hosted`).
MAIN_PUSH_FALLBACK_LABELS = {
    "self-hosted",
    "coursia-ephemeral",
    "coursia-linux",
}
# Dedicated label set for the HEAVY family of slots (#21978, routage par
# label) : the `persist` slots of po-2024, deployed by
# `scripts/ci/docker/linux-runner/persist/po-2024/create-persist-slots.sh`
# with `--cpus 3 --memory 4g --pids-limit 512` and the DISJOINT label set
# `self-hosted,coursia-persistent,coursia-linux` (l.64 du script).
#
# The family does NOT exist on the machine yet : measured on 2026-11-14
# (`gh api repos/jsboige/CoursIA/actions/runners`), the 7 slots
# `myia-po-2024-linux-persist-{1..7}` still carry BOTH `coursia-ephemeral`
# and `coursia-persistent` -- the drift the versioned script detects. The
# routing delivered here is therefore OFF by default (see
# CI_HEAVY_PERSISTENT_VAR) and stays inert until the machine-side gesture
# (`create-persist-slots.sh --apply` on po-2024) has been made.
#
# This set is deliberately NOT in DEDICATED_LABEL_SETS : a STATIC selection
# of the heavy pool stays refused. The family is reachable only through the
# audited ROUTING CHAIN (see _chain_runs_on), whose heavy leg is gated on
# the operator switch and restricted to the workflows that may carry a
# heavy job (HEAVY_WORKFLOW_ALLOWLIST).
HEAVY_RUNNER_LABELS = {
    "self-hosted",
    "coursia-persistent",
    "coursia-linux",
}
# Variable de depot du basculement, ABSENTE PAR DEFAUT : the heavy family
# is reached only if an operator sets it
# (`gh variable set CI_HEAVY_PERSISTENT --body true`). Same model as
# CI_OVERFLOW_LOCAL (#22461) : the fleet's behaviour does not change before
# the machine side is fixed, and the gesture is reversible.
CI_HEAVY_PERSISTENT_VAR = "CI_HEAVY_PERSISTENT"

GITHUB_HOSTED_LABELS = {
    "ubuntu-latest",
    "ubuntu-24.04",
    "ubuntu-22.04",
    "ubuntu-20.04",
    "ubuntu-slim",
    "windows-latest",
    "windows-2025",
    "windows-2022",
    "windows-2019",
    "macos-latest",
    "macos-26",
    "macos-15",
    "macos-14",
    "macos-13",
}

SAME_REPO_GUARD = (
    "github.event.pull_request.head.repo.full_name == github.repository"
)
# Universal form (#13874): ne s'appuie pas sur la valeur textuelle de
# github.event_name (qui distingue pull_request de pull_request_target,
# le second etant le vecteur d'exfiltration classique sur runner public).
# Teste la presence du champ pull_request + l'identite du repo source,
# couvrant les deux variantes de declencheur en un seul predicat.
# Acceptee en plus de la forme directe SAME_REPO_GUARD.
SAME_REPO_GUARD_UNIVERSAL = (
    "github.event.pull_request.head.repo.full_name == null "
    "|| github.event.pull_request.head.repo.full_name == github.repository"
)
ACCEPTED_SAME_REPO_GUARDS = frozenset({SAME_REPO_GUARD, SAME_REPO_GUARD_UNIVERSAL})

# Audited hybrid runs-on (#13363 jambe B). Exactly ONE shape is statically
# provable, under TWO enumerated guards: the self-hosted leg is reached ONLY
# when the exact same-repo guard is true -- the #22461 guard additionally
# requires vars.CI_OVERFLOW_LOCAL == 'true'; everything else falls back to a
# GitHub-hosted label. Guard, label set and fallback are enumerated -- any
# variation (different guard, different labels, different fallback) stays an
# unauditable expression and keeps the DYNAMIC_RUNS_ON rejection.
#
# c.509 (dispatch c.2180, owner myia-ai-01:CoursIA-2) : the audited label
# set is now a TUPLE of accepted dedicated sets, not a single set. The
# waiter pool (WAITER_LABELS) keeps the #13363 B role (pr-gate.yml
# aggregator that polls up to 45 min -- the dedicated label is what lets
# the gate WAIT without holding a work slot, arbitrage ai-01 2026-09-02).
# The Linux pool (LINUX_RUNNER_LABELS, [self-hosted, coursia-ephemeral,
# coursia-linux]) is added to relieve the ubuntu-latest queue (#14283
# tranche 5 + Q35 etape 4 tranche 2): the same audited dynamic form now
# applies to pure-Python guards (gitleaks, kernel-drift, papermill
# ratchet, outputs-required) routed to the containerized Linux leg
# without forfeiting the same-repo guard or the github-hosted fallback.
# Every other expression stays an unauditable DYNAMIC_RUNS_ON.
#
# #22461 (dispatch ai-01 2026-10-27) : SECONDE garde enumeree. La garde
# meme-depot conjoine a la variable de debordement vars.CI_OVERFLOW_LOCAL
# == 'true' -- le parc local ne recoit le job que si un operateur a bascule
# la variable de depot (phase A du debordement : l'offre hebergee saturee
# portait 28 des 29 jobs en file de l'echantillon, mesure #22461). Le nom
# de la variable et sa valeur sont ENUMERES : toute autre variable, toute
# autre valeur, toute autre expression reste hors audit (DYNAMIC_RUNS_ON,
# refus inchange). Cette garde n'admet QUE le pool Linux ; la garde
# d'origine conserve ses deux pools -- rien n'est retreci.
HYBRID_RUNS_ON_GUARD = SAME_REPO_GUARD
HYBRID_RUNS_ON_LABELS = WAITER_LABELS  # kept for backward compat (single set)
HYBRID_RUNS_ON_LABEL_SETS = (WAITER_LABELS, LINUX_RUNNER_LABELS)
HYBRID_RUNS_ON_FALLBACK = "ubuntu-latest"
# #27184 (18/11) : le repli heberge audite accepte AUSSI l'image pinniee
# ``ubuntu-24.04``. Le rollout d'Ubuntu 26.04 sur ``ubuntu-latest`` a retire
# Python 3.9 de l'image ; les workflows qui l'installent (ict-tests.yml,
# slow-lane.yml) pinnent leur repli/scale heberge sur 24.04. Les DEUX
# litteraux restent heberges GitHub (GITHUB_HOSTED_LABELS) : aucun routage
# nouveau vers le parc local, la chaine d'audit garde son sens.
HYBRID_RUNS_ON_FALLBACKS = ("ubuntu-latest", "ubuntu-24.04")
# Variable de depot de la seconde garde (phase A du debordement, #22461) :
# nom et valeur ENUMERES -- cf. bloc de commentaire ci-dessus.
CI_OVERFLOW_LOCAL_VAR = "CI_OVERFLOW_LOCAL"
HYBRID_RUNS_ON_OVERFLOW_GUARD = (
    f"{SAME_REPO_GUARD} && vars.{CI_OVERFLOW_LOCAL_VAR} == 'true'"
)
# Garde enumeree -> ensembles de labels admis pour la forme hybride. La
# garde d'origine (#13363/c.509) garde exactement ses deux pools ; la garde
# overflow (#22461) n'admet que LINUX_RUNNER_LABELS.
HYBRID_RUNS_ON_GUARD_LABEL_SETS: dict[str, tuple[set[str], ...]] = {
    HYBRID_RUNS_ON_GUARD: HYBRID_RUNS_ON_LABEL_SETS,
    HYBRID_RUNS_ON_OVERFLOW_GUARD: (LINUX_RUNNER_LABELS,),
}
# #21978 (routage par label) : la famille LOURDE est atteinte par une garde
# ENUMEREE, adossée à une variable de depot ABSENTE PAR DEFAUT. La garde
# combine la garde meme-depot (une PR de fork n'atteint jamais un runner
# local) et le basculement d'operateur (le comportement de la flotte ne
# change pas tant que le geste machine-side n'est pas fait).
HEAVY_RUNS_ON_GUARD = (
    f"{SAME_REPO_GUARD} && vars.{CI_HEAVY_PERSISTENT_VAR} == 'true'"
)
# La forme HYBRIDE admet aussi la famille lourde : c'est la forme du job
# dont le repli est heberge (le golden-set), qui n'a pas besoin de chaine.
# L'autorisation des workflows qui la citent reste fermee
# (HEAVY_WORKFLOW_ALLOWLIST).
HYBRID_RUNS_ON_GUARD_LABEL_SETS[HEAVY_RUNS_ON_GUARD] = (HEAVY_RUNNER_LABELS,)
# Jeux de labels admis par jambe de CHAINE DE ROUTAGE. Le push reserve de
# `main` y figure (le job CPU l'atteint sur push), la garde de debordement
# et la garde lourde. Toute autre jambe reste hors audit -> refus.
CHAIN_LEG_LABEL_SETS: dict[str, tuple[set[str], ...]] = {
    MAIN_PUSH_GUARD: (MAIN_RUNNER_LABELS,),
    LOT_MAIN_GUARD: (MAIN_RUNNER_LABELS,),
    HYBRID_RUNS_ON_OVERFLOW_GUARD: (LINUX_RUNNER_LABELS,),
    HEAVY_RUNS_ON_GUARD: (HEAVY_RUNNER_LABELS,),
}
# Gardes actionnees par un OPERATEUR : leur etat par defaut (variable
# absente) laisse la jambe locale inatteignable. Une chaine dont TOUTES les
# jambes locales sont de ce type, et dont le repli est heberge, est
# exemptee de l'allowlist des workflows (cf. `operator_gated`).
OPERATOR_GATED_GUARDS = frozenset({
    HYBRID_RUNS_ON_OVERFLOW_GUARD,
    HEAVY_RUNS_ON_GUARD,
})
# Repli d'une chaine : soit heberge, soit le pool PR auto-heberge ENUMERE.
CHAIN_FALLBACK_LABEL_SETS: tuple[set[str], ...] = (MAIN_PUSH_FALLBACK_LABELS,)

_HYBRID_PATTERN = re.compile(
    r"^\s*\("
    r"(?P<guard>[^()]+)"
    r"\)\s*&&\s*fromJSON\(\s*(?P<q1>['\"])(?P<labels>.*?)(?P=q1)\s*\)"
    r"\s*\|\|\s*(?:"
    r"(?P<q2>['\"])(?P<fallback>.*?)(?P=q2)"
    r"|fromJSON\(\s*(?P<q3>['\"])(?P<fallback_labels>.*?)(?P=q3)\s*\)"
    r")\s*$"
)

def _is_github_hosted_label(label: str) -> bool:
    return label.lower() in GITHUB_HOSTED_LABELS

def _runner_selection(
    runs_on: Any,
) -> tuple[bool, str | None, set[str], str | None]:
    """Return (is_self_hosted, group, labels, error) for a static selection.

    Any explicit runner group is self-hosted. A scalar/list label is considered
    GitHub-hosted only when every value names a documented hosted-image family;
    custom labels route to self-hosted runners even when the implicit
    ``self-hosted`` label is omitted from the workflow.
    """
    if isinstance(runs_on, str):
        labels = {runs_on.lower()}
        return not _is_github_hosted_label(runs_on), None, labels, None
    if isinstance(runs_on, list):
        if not runs_on or not all(isinstance(item, str) for item in runs_on):
            return False, None, set(), "runs-on list must contain labels"
        labels = {item.lower() for item in runs_on}
        is_self_hosted = any(not _is_github_hosted_label(item) for item in labels)
        return is_self_hosted, None, labels, None
    if isinstance(runs_on, dict):
        group = runs_on.get("group")
        raw_labels = runs_on.get("labels", [])
        if group is None and "labels" not in runs_on:
            return False, None, set(), "runs-on mapping needs group or labels"
        if group is not None and not isinstance(group, str):
            return False, None, set(), "runner group must be a string"
        if isinstance(raw_labels, str):
            labels = {raw_labels.lower()}
        elif isinstance(raw_labels, list) and raw_labels and all(
            isinstance(item, str) for item in raw_labels
        ):
            labels = {item.lower() for item in raw_labels}
        elif raw_labels == [] and group is not None:
            labels = set()
        else:
            return False, None, set(), "runner labels must be a string or list"
        is_self_hosted = group is not None or any(
            not _is_github_hosted_label(item) for item in labels
        )
        return is_self_hosted, group, labels, None
    return False, None, set(), "runs-on has an unsupported type"

def _hybrid_runs_on(runs_on: Any) -> dict[str, Any] | None:
    """Return the audited hybrid legs for ``runs_on``, or None if it is not
    one of the enumerated forms (#13363, then the #22461 overflow guard, then
    the #25510 push guard for the reserved `main` slot).
    The caller keeps the DYNAMIC_RUNS_ON rejection for every other
    expression."""
    if not isinstance(runs_on, str):
        return None
    text = runs_on.strip()
    if not (text.startswith("${{") and text.endswith("}}")):
        return None
    match = _HYBRID_PATTERN.match(text[3:-2].strip())
    if match is None:
        return None
    guard = " ".join(match.group("guard").split())
    fallback_labels: set[str] | None = None
    if match.group("fallback_labels") is not None:
        try:
            fallback_labels = {
                str(item) for item in json.loads(match.group("fallback_labels"))
            }
        except json.JSONDecodeError:
            return None
    if guard == MAIN_PUSH_GUARD:
        # Slot reserve de `main` (#25510, T-L) : garde push ENUMEREE, jeu de
        # labels ENUMERE, repli ENUMERE vers le pool PR. Les trois elements
        # forment un ENSEMBLE : la forme n'est auditee que si les trois y
        # sont. Toute autre combinaison reste hors audit (et donc refusee).
        if fallback_labels != MAIN_PUSH_FALLBACK_LABELS:
            return None
        try:
            labels = {str(item) for item in json.loads(match.group("labels"))}
        except json.JSONDecodeError:
            return None
        if labels != MAIN_RUNNER_LABELS:
            return None
        return {
            "labels": labels,
            "guard": guard,
            "fallback_labels": fallback_labels,
            "fallback_self_hosted": True,
        }
    allowed_label_sets = HYBRID_RUNS_ON_GUARD_LABEL_SETS.get(guard)
    if allowed_label_sets is None:
        return None
    if match.group("fallback") not in HYBRID_RUNS_ON_FALLBACKS:
        return None
    try:
        labels = {str(item) for item in json.loads(match.group("labels"))}
    except json.JSONDecodeError:
        return None
    if labels not in allowed_label_sets:
        return None
    # La garde qui a matche est rendue avec les labels : c'est elle qui dit
    # si la jambe locale est atteignable par un simple push de meme depot
    # (garde meme-depot) ou seulement apres un basculement d'operateur
    # (garde de debordement #22461).
    return {
        "labels": labels,
        "guard": guard,
        "fallback_labels": fallback_labels,
        "fallback_self_hosted": False,
    }

# ---------------------------------------------------------------------------
# Chaine de routage (#21978)
# ---------------------------------------------------------------------------
#
# La forme hybride auditee porte UNE jambe locale et UN repli. Le routage par
# label en demande DEUX : la famille lourde quand l'operateur l'active, la
# famille ordinaire sinon. L'expression devient une chaine :
#
#   ${{ (G1) && fromJSON('["..."]') || (G2) && fromJSON('["..."]') || 'ubuntu-latest' }}
#
# La chaine est auditee jambe par jambe : chaque garde doit figurer dans
# CHAIN_LEG_LABEL_SETS et chaque jeu de labels doit etre celui admis pour
# cette garde. Le repli final est soit heberge (`ubuntu-latest`), soit le
# pool PR auto-heberge ENUMERE (CHAIN_FALLBACK_LABEL_SETS) -- un repli
# auto-heberge impose la garde meme-depot au niveau du job, comme pour le
# slot reserve de `main`.
#
# Toute forme non reconnue rend None : l'appelant conserve le refus
# DYNAMIC_RUNS_ON. La chaine n'ouvre aucune porte nouvelle : elle rend
# auditables deux formes qui etaient refusees jusqu'ici (un job qui cite
# deux gardes), jamais une forme non enumerate.

def _split_top_level(text: str, separator: str) -> list[str] | None:
    """Decoupe `text` sur `separator` au niveau de parentheses nul et hors
    guillemets. None si le texte est mal balance (guillemet ouvert,
    parenthesis fermee en trop)."""
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    quote: str | None = None
    index = 0
    length = len(text)
    while index < length:
        char = text[index]
        if quote is not None:
            buf.append(char)
            if char == quote:
                quote = None
            index += 1
            continue
        if char in ("'", '"'):
            quote = char
            buf.append(char)
            index += 1
            continue
        if char == "(":
            depth += 1
            buf.append(char)
            index += 1
            continue
        if char == ")":
            depth -= 1
            if depth < 0:
                return None
            buf.append(char)
            index += 1
            continue
        if depth == 0 and text.startswith(separator, index):
            parts.append("".join(buf))
            buf = []
            index += len(separator)
            continue
        buf.append(char)
        index += 1
    if quote is not None or depth != 0:
        return None
    parts.append("".join(buf))
    return parts

# Le guard peut contenir UN niveau de parentheses interne (un appel de
# fonction comme `startsWith(...)`). L'admission reste un litteral exact de
# CHAIN_LEG_LABEL_SETS : aucune autre expression n'est reconnue.
_CHAIN_LEG_PATTERN = re.compile(
    r"^\s*\((?P<guard>(?:[^()]|\([^()]*\))+)\)\s*&&\s*"
    r"fromJSON\(\s*(?P<q>['\"])(?P<labels>.*?)(?P=q)\s*\)\s*$"
)
_CHAIN_FALLBACK_LABELS_PATTERN = re.compile(
    r"^\s*fromJSON\(\s*(?P<q>['\"])(?P<labels>.*?)(?P=q)\s*\)\s*$"
)

def _chain_runs_on(runs_on: Any) -> dict[str, Any] | None:
    """Return the audited routing CHAIN for ``runs_on``, or None.

    Une chaine compte DEUX jambes locales au minimum et se termine par un
    repli. Chaque jambe est validee contre CHAIN_LEG_LABEL_SETS : garde
    enumeratee ET jeu de labels admis pour cette garde.
    """
    if not isinstance(runs_on, str):
        return None
    text = runs_on.strip()
    if not (text.startswith("${{") and text.endswith("}}")):
        return None
    parts = _split_top_level(text[3:-2].strip(), "||")
    if parts is None or len(parts) < 3:
        # Moins de trois morceaux : ce n'est pas une chaine (la forme
        # hybride a une jambe) -- le parseur de la forme hybride reste
        # l'unique lecteur de ce cas.
        return None
    legs: list[dict[str, Any]] = []
    fallback_labels: set[str] | None = None
    fallback = None
    for index, part in enumerate(parts):
        is_last = index == len(parts) - 1
        match = _CHAIN_LEG_PATTERN.match(part)
        if match is not None:
            if is_last:
                # Une jambe locale ne peut pas etre le dernier morceau : le
                # dernier est le repli.
                return None
            guard = " ".join(match.group("guard").split())
            allowed = CHAIN_LEG_LABEL_SETS.get(guard)
            if allowed is None:
                return None
            try:
                labels = {str(item) for item in json.loads(match.group("labels"))}
            except json.JSONDecodeError:
                return None
            if labels not in allowed:
                return None
            legs.append({"guard": guard, "labels": labels})
            continue
        if not is_last:
            # Un repli au milieu de la chaine n'est pas une forme auditee.
            return None
        stripped = part.strip()
        if stripped in {
            f"'{label}'" for label in HYBRID_RUNS_ON_FALLBACKS
        } | {
            f'"{label}"' for label in HYBRID_RUNS_ON_FALLBACKS
        }:
            fallback = stripped.strip("'\"")
            continue
        fallback_match = _CHAIN_FALLBACK_LABELS_PATTERN.match(part)
        if fallback_match is None:
            return None
        try:
            labels = {str(item) for item in json.loads(fallback_match.group("labels"))}
        except json.JSONDecodeError:
            return None
        if labels not in CHAIN_FALLBACK_LABEL_SETS:
            return None
        fallback_labels = labels
    if len(legs) < 2 or (fallback is None and fallback_labels is None):
        return None
    return {
        "legs": legs,
        "fallback": fallback,
        "fallback_labels": fallback_labels,
        "fallback_self_hosted": fallback_labels is not None,
        "operator_gated": (
            all(leg["guard"] in OPERATOR_GATED_GUARDS for leg in legs)
            and fallback_labels is None
        ),
    }

def _starts_with_accepted_guard(condition: str) -> bool:
    """True iff ``condition`` leads with one of the accepted same-repo
    guards, optionally followed by `&& ...` selection predicates. The guard
    must be the LEAD predicate, and any suffix joined by `||` is rejected
    (the `||` would let the guard fall through). The standalone tests
    ``test_guard_weakened_by_or_is_rejected`` and
    ``test_universal_guard_weakened_by_or_is_rejected`` verify that
    `|| always()` is refused.

    Parentheses: the direct guard may be bare or wrapped. The UNIVERSAL guard
    carries an internal `||`, so it is accepted bare only when it is the whole
    condition; combined with `&& ...` it MUST be wrapped --
    `(<universal>) && <selection>`. This is not a parser limitation to work
    around: in GitHub expressions `&&` binds tighter than `||`, so the bare
    form reads `A == null || (A == repo && sel)` and runs the job on every
    non-pull_request event regardless of the selection. The bare scan below
    splits at the first top-level operator (the internal `||`) and rejects;
    ``_guard_violation_message`` names the required parentheses
    (#14148, NanoClaw concern 1).
    """
    if not condition:
        return False
    # Short-circuit: the whole condition is itself an accepted guard.
    if condition in ACCEPTED_SAME_REPO_GUARDS:
        return True
    lead = condition
    suffix = ""
    if lead.startswith("("):
        depth = 0
        for idx, ch in enumerate(lead):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    lead = lead[: idx + 1]
                    suffix = condition[idx + 1 :].lstrip()
                    break
    else:
        # Bare form: scan character by character for a top-level ` && `
        # or ` || ` (4 chars including surrounding spaces). An external
        # `&&` joining a selection predicate is OK; an external `||` is
        # rejected because it lets the guard fall through. The internal
        # `||` of the universal form is captured by the short-circuit
        # above (whole-condition match), so this branch only fires when
        # the condition is followed by an external operator.
        depth = 0
        i = 0
        while i < len(lead) - 3:
            ch = lead[i]
            if ch == "(":
                depth += 1
                i += 1
                continue
            if ch == ")":
                depth -= 1
                i += 1
                continue
            if depth == 0 and lead[i : i + 4] in (" && ", " || "):
                lead = lead[:i]
                suffix = condition[i:]
                break
            i += 1
    for accepted in ACCEPTED_SAME_REPO_GUARDS:
        if lead == accepted or lead == "(" + accepted + ")":
            if not suffix:
                return True
            if suffix.lstrip().startswith("&&"):
                return True
            return False
    return False
