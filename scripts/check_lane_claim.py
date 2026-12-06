#!/usr/bin/env python3
"""Lane-claim guard -- the "one command before you edit" of issue #9774.

#9774 (mandat user 2026-08-06) diagnosed why two lanes delivered #9764 twice:
the `[CLAIMED]` signal lived on the per-lane dashboard, which (a) does not cross
lanes, (b) is garbage-collected by auto-condensation, and (c) mixed local and
UTC timestamps -- a stamp `2026-08-07T00:52Z` that was actually 00:52 CEST
inverted the cross-lane claim order and nearly got the coordinator to entrench
the wrong priority. None of it was a discipline failure: both workers passed
their `gh pr list` guard, which only sees PUSHED work. The collision is born in
the "I decided to work on X" -> "I pushed" window, where the only signal is the
claim, and the claim was in a silo.

This tool operationalises the worker-side of the fix (the rule change itself
needs user sign-off; this is the mechanism that the rule will call):

  - **check** (default): before editing a file for a grain on issue #N, run
        check_lane_claim.py N --lane myia-po-2024:CoursIA
    It reads the issue comments, reconstructs the claim state per lane, and
    exits 1 if ANOTHER lane holds an active (unreleased) claim -- do not start,
    pick elsewhere. Exit 0 means the way is clear (optionally: your own lane
    already claimed, you are resuming).

  - **--stale-threshold HOURS** (check mode): treat OTHER lanes' claims older
    than HOURS as STALE -- the guard no longer blocks on them, it prints a
    `STALE_CLAIM <lane> <age>h` warning instead. This unblocks a lane when a
    prior claimer died (killed session, re-image, exhausted credit) without a
    release. Age is the server `createdAt`, never the body. The new claimant
    MUST still post its own `[CLAIMED]`; the stale claim is not a silent bypass.

  - **--claim "<intention>"**: post a `[CLAIMED] lane <machine:workspace>`
    comment. GitHub server-stamps it UTC -- the body carries NO timestamp, so
    Defaut 2 (local time wearing a `Z` suffix) is impossible by construction.

  - **--release [--note "..."]**: post a `[RELEASED]` comment, closing the
    active claim of this lane on the issue. It ALWAYS posts the simple
    hand-back marker, and NEVER the delivery one (#28873).

  - **--deliver "<PR#>"**: post a `[DELIVERED] lane <machine:workspace> -- PR #N`
    comment, the attestation that the substance of the grain is carried by that
    PR. It is an EXPLICIT, NAMED gesture: the release path never posts it.
    The marker is state-bound: while the PR stays OPEN the lane keeps an
    active claim on the issue (it blocks cross-lane claims, and it is the
    bound the LOCKED verdict reads), and once the PR reaches MERGED on main
    the claim becomes `locked: True` -- reopening the issue then needs an
    `[OVERRIDE]`.
    Without a `paths:` clause the marker arms the WHOLE issue (epic-wide):
    that is why the release path must not choose it on the lane's behalf. A
    lane that stops, or that delivers, has two distinct gestures --
    `--release` (the hand-back) and `--deliver <PR>` (the delivery). The
    first is the common case; the second names the PR it attests to.
    Measured on #16231 (comment 7213719654): a `--release` had posted
    `[DELIVERED] … -- PR #N` without a clause, and the issue stayed locked
    to a lane that had just handed it back.

  - **--paths PATH [PATH ...]** (path mode, #9959): given one or more file
    paths/globs, list the OPEN PRs whose `files[]` intersect any of them and
    whose Grain tag names a DIFFERENT lane. Exit 2 with the colliding PRs
    printed by number + lane + intersection paths; exit 0 if the path is
    clear; exit 1 if `gh` itself fails. `--paths` complements -- it does not
    replace -- the issue-claim check above: the issue comment is still the
    authoritative claim record (single locus, server-stamped), `--paths`
    only adds the missing "is there already an OPEN PR on the same file?"
    leg of L898. The motivating incident (2026-08-08 R3D, #9955 / #8696) was
    two lanes of the SAME machine, only minutes apart, each having passed
    the issue-claim check -- there was no other-lane issue claim to trip on.
    **The leg also runs when an issue number is supplied** (#16570): it used
    to be reachable ONLY without one, so the exact invocation L898 prescribes
    (`<N> --lane L --paths p`) silently skipped it and printed `free_paths`
    -- a list describing the CLAIM scope, never the open-PR space -- which
    read as an all-clear on an occupied file. In that mixed form the finding
    is merged into the issue report as `open_pr_collisions` and routes the
    verdict to `exit 2`, after a blocking claim (which keeps `exit 1`).

The authoritative timestamp is the comment's server `createdAt`, NEVER a stamp
written in the body. That is the whole of the Defaut-2 fix.

The lane token is read by `grain_tag.extract_lane` -- the SAME reader the Grain
tag and the G-VAR-2 organ use (#9485, single reader), so a claim comment and a
PR body never disagree on what a lane is.

Limitation (documented): claim state is comment-based. A merged PR that
references the issue is not auto-detected as a release -- the lane should
`--release` (or post `[DONE]`) when its PR lands. Detecting merges is a future
flag; the comment contract is the MVP.

Composite comments, the WRITTEN tie-break (#12624): a comment carrying
several markers is legal ONLY across lines -- each line-anchored marker is
its own event and the walk order applies ("dernier marqueur gagne": a
`[CLAIMED] lane X` followed on a LATER LINE by `[RELEASED] lane X` reduces
to released). A second marker on the SAME line as a head marker is NEVER an
event (the #10228 mid-prose protection must stand -- the claim template
itself carries a mid-line `[RELEASED]` citation), so a one-line "lift +
re-claim" repair comment enacts ONLY the head: the re-claim is silently
swallowed. That shape is flagged (`composite_single_line_markers`) and the
canonical repair gesture is documented in
.claude/rules/lane-claim-protocol.md: ONE comment per marker, a broken
marker is repaired by a NEW comment carrying only `[CLAIMED]`.

  - **Plafond hebdomadaire des EPICs (#22500 point 3)**: a claim on a DAUGHTER
    of an `umbrella` (outside the `consolidation` class) that has already been
    visited this week -- another daughter created, or a claim posted on the EPIC
    itself -- is BLOCKED with the cause `PLAFOND EPIC (#22500)`. The semantic
    is NOT re-implemented here: it is `umbrella_visit_cause` / `parent_refs` /
    `claim_visit_stamp` / `is_consolidation` / `apply_child_visits` from
    `scripts/pick_idle_grain.py`, imported on demand. Zero extra request when
    the issue has no parent (the common case); see `epic_visit_cap`.

Exit codes: 0 ok / 1 blocked (other lane holds active issue claim, OR the
weekly EPIC cap of #22500) / 2 io-or-gh error (issue mode) OR cross-lane
OPEN-PR collision (--paths mode).
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path

#13737 tranche 4 : le cluster coordination est reloge dans scripts/coordination/.
# Les predicats de claim (`claim_cap_advice`, `lift_grammar`) y vivent.
_SCRIPTS_COORD_DIR = Path(__file__).resolve().parent / "coordination"
if str(_SCRIPTS_COORD_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_COORD_DIR))

# Shared lane reader (#9485) -- see scripts/grain_tag.py.
from grain_tag import extract_lane, lane_marker_residues
from claim_cap_advice import cap_action_line, open_daughters
from pr_catalogue import est_catalogue
# Predicat de discrimination levee B.0 / arbitrage de claim (#30136).
from lift_grammar import est_levee_b0

# Provenance Git des tetes de PR (#21436) -- see scripts/pr_provenance.py.
import pr_provenance

# Registre des renommages, lecteur partage (#30717) : fichier gele + fichiers
# du repertoire `rename-ledger.d/`.
_SCRIPTS_NOTEBOOK_TOOLS_DIR = Path(__file__).resolve().parent / "notebook_tools"
if str(_SCRIPTS_NOTEBOOK_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_NOTEBOOK_TOOLS_DIR))
import rename_ledger_io  # noqa: E402

# --- Couche de lecture : deux seaux, separes site par site (#17437) --------
#
# Le seau est PAR COMPTE : toutes les lanes sortent sous `jsboige` et vident le
# meme quota -- les lectures de cette lane ont ete refusees le 03/12 vers 12:04Z
# pendant que les 9 Apps installees restaient a 0 appel. Une App porte un seau
# PAR INSTALLATION : les LECTURES de ce module peuvent donc partir ailleurs.
#
# L'ECRITURE ne bascule pas, et ce n'est pas une precaution de style : un jeton
# d'installation ne peut pas commenter (`Resource not accessible by
# integration`, 403 mesure). Ce module ecrit son `[CLAIMED]`, son `[RELEASED]`
# et son `[DELIVERED]` : une bascule globale casserait le geste central de
# l'organe. D'ou deux fonctions distinctes, employees site par site -- chaque
# site dit dans quel seau il lit ou ecrit, et la relecture le voit.
#
# Les deux rendent l'environnement herite quand il n'y a rien a poser :
# c'est-a-dire le comportement d'avant #17437. Une couche de lecture en panne
# degrade le QUOTA, jamais le verdict.

#: [module | None] -- une seule resolution de `gh_identity` par processus.
_GH_IDENTITY: list = []
#: [env | None] -- une seule forge de jeton de lecture par processus.
_READ_ENV: list = []


def _gh_identity():
    """`scripts/ci/gh_identity.py`, importe a la demande.

    Tardif et defensif : l'organe forge un jeton (coffre, sous-processus), donc
    il ne doit rien couter au chemin qui n'appelle jamais GitHub (une lecture
    d'aide, un test hors ligne). S'il est injoignable, la lecture retombe sur
    l'identite de base et l'organe rend son verdict quand meme.
    """
    if _GH_IDENTITY:
        return _GH_IDENTITY[0]
    module = None
    try:
        ci_dir = Path(__file__).resolve().parent / "ci"
        if str(ci_dir) not in sys.path:
            sys.path.insert(0, str(ci_dir))
        import gh_identity  # noqa: PLC0415
        module = gh_identity
    except Exception:  # noqa: BLE001 -- couche de lecture optionnelle
        module = None
    _GH_IDENTITY.append(module)
    return module


def _read_env() -> dict | None:
    """L'environnement des LECTURES : jeton de l'App de la lane, ou None.

    `gh_identity.read_env()` copie l'environnement et y pose `GH_TOKEN` = jeton
    d'installation ; sans App exploitable, il annonce le repli sur stderr une
    fois par processus et rend l'environnement inchange (None ici = heritage).
    """
    if _READ_ENV:
        return _READ_ENV[0]
    env = None
    module = _gh_identity()
    if module is not None:
        try:
            env = module.read_env()
        except Exception:  # noqa: BLE001
            env = None
    _READ_ENV.append(env)
    return env


def _write_env() -> dict:
    """L'environnement des ECRITURES : le jeton du compte, jamais celui de l'App.

    Rend une COPIE de `os.environ` (gh resout alors l'identite de base, comme
    avant #17437). Le seul geste utile est l'ecartement : si un jeton d'App
    avait ete pose dans l'environnement du processus, il est retire ici pour
    qu'il ne puisse pas atteindre un POST -- c'est la propriete que le 403
    mesure impose.
    """
    env = dict(os.environ)
    if _READ_ENV and _READ_ENV[0]:
        jeton = _READ_ENV[0].get("GH_TOKEN")
        if jeton and env.get("GH_TOKEN") == jeton:
            env.pop("GH_TOKEN", None)
    return env

# #19643 / c.1753 -- borne sur l'appel `gh pr list` interne (autrefois sans
# `timeout=`). Le picker belt (pick_idle_grain.py:2355) appelle ce script
# une fois par candidat, et chaque appel re-telecharge la liste des PRs
# ouvertes : sans borne, un appel `gh` lent (secondary rate limit, backoff
# silencieux) bloque tout le tapis. La constante est surchargeable par
# l'env `CHECK_LANE_CLAIM_GH_TIMEOUT` (utile pour les tests et le debug
# operateur) ; defaut 60s = 6x le nominal observe sur po-2027.
_GH_OPEN_PRS_TIMEOUT_S = int(
    os.environ.get("CHECK_LANE_CLAIM_GH_TIMEOUT", "60")
)

# #19643 / c.1753 -- cache de session : si l'env `CHECK_LANE_CLAIM_OPEN_PRS_JSON`
# pointe sur un fichier JSON valide, `_gh_open_prs_with_files` lit le cache
# au lieu de re-telecharger via `gh`. Le picker belt ecrit 1 fois le fichier,
# invoque check_lane_claim N fois (1 par candidat), et sauve N-1 appels `gh`
# (~6s x N = le bottleneck mesure du tapis c.1753). Le fallback fetch `gh`
# est preserve si le fichier est absent ou corrompu.
#
# #21742 -- ce cache ne vaut PLUS comme preuve de liberte : le producteur
# (picker belt) y ecrivait une liste issue de `gh pr list --limit 200`, donc
# TRONQUEE (mesure : 362 PRs ouvertes sur le depot, 200 seulement dans la
# fenetre). Le format courant (`_OPEN_PRS_CACHE_FORMAT`) porte explicitement
# la completude ; une liste nue (format heritage) n'en porte aucune et vaut
# absence de cache.
_OPEN_PRS_CACHE_PATH = os.environ.get("CHECK_LANE_CLAIM_OPEN_PRS_JSON")
# v3 (#26725) -- la liste `files` d'une PR n'est plus la liste BRUTE de
# `/pulls/{n}/files` : pour une PR dont la base n'est pas la branche par
# defaut, l'enumeration la reduit a ce que la PR change reellement (cf
# `_reduce_stacked_pr_files`). Un cache v2 porte les listes base-relatives
# d'avant -- dont les milliers de fichiers de rattrapage d'une PR empilee --
# et n'a donc pas le droit d'etre relu.
# v4 (#28347) -- chaque PR porte la PROVENANCE de sa tete (`headRepository`).
# Un cache v3 ne la porte pas : l'exemption de la PR du catalogue y serait
# accordee sur le seul NOM de la branche, donc aussi a une branche homonyme
# venue d'un fork. Le cache v3 est donc traite comme absent.
_OPEN_PRS_CACHE_FORMAT = "open-prs-v4"

# --- #21742 : enumeration COMPLETE des PRs ouvertes ----------------------------
#
# Le mode `--paths` de ce script repond "CLEAR" quand aucune PR ouverte d'une
# autre lane ne touche les chemins demandes. Cette reponse n'a de valeur que
# si l'enumeration des PRs ouvertes est COMPLETE. Mesure du 2026-10-21 : deux
# truncations distinctes, toutes deux silencieuses :
#
#   1. la LISTE des PRs : `gh pr list --limit 200` renvoyait 200 PRs sur 362
#      ouvertes -> 162 PRs invisibles -> un "CLEAR" sur un chemin detenu par
#      une PR hors fenetre (reproduction firsthand : chemin `scripts/` d'une
#      PR ouverte #20802, verdict "Path is free") ;
#   2. la liste de FICHIERS d'une PR : `--json files` plafonne a 100 chemins
#      par PR (3 PRs ouvertes en depassent : #20687 1070, #21555 597,
#      #21413 323) -> un chemin porte par la queue invisible d'une de ces PRs
#      disparait du verdict.
#
# La voie retenue : enumeration PAGINEE explicite (GraphQL, `hasNextPage`
# jusqu'a false -- la completude de la LISTE est etablie, pas supposee) +
# refetch REST des seules PRs dont la liste de fichiers est plafonnee (le
# `totalCount` de GraphQL dit exactement lesquelles). Quand la completude ne
# peut pas etre etablie, l'enumeration leve `OpenPrsIncompleteError` et les
# appelants rendent un verdict `UNKNOWN` -- fail-closed : une enumeration
# incomplete ne prouve PAS la liberte d'un chemin.
_OPEN_PRS_GRAPHQL_PAGE = 100
# Plafond de securite : au-dela, l'enumeration est declaree incomplete
# plutot que de bouffer la memoire. Mesure : 362 PRs ouvertes.
_OPEN_PRS_HARD_CAP = int(os.environ.get("CHECK_LANE_CLAIM_OPEN_PRS_MAX", "3000"))
# Budget global de l'enumeration complete (toutes pages + refetch fichiers).
# Mesure : 13s (4 pages GraphQL) + 11s (refetch REST des 3 PRs plafonnees).
_OPEN_PRS_TOTAL_TIMEOUT_S = int(
    os.environ.get("CHECK_LANE_CLAIM_GH_TIMEOUT_TOTAL", "300")
)
# Memo de processus : le mode batch (#19643) boucle sur N issues et chaque
# issue re-demande la liste des PRs ouvertes -> sans memo, N fetches. Le memo
# rend le fetch unique par processus ; le fichier-cache (v2) le rend unique
# par session.
_OPEN_PRS_MEMO: list[dict] | None = None
# #22983 -- index des numeros d'issues cites par les bodies des PRs
# ouvertes. Clé : `id()` de la liste servie (la liste elle-meme est
# memoisee par `_OPEN_PRS_MEMO`, donc l'identite est stable pendant un
# tirage). Sans cet index, la jambe IMPLICIT rescannait tous les bodies
# pour chaque candidat (~0,6 s x 150 = ~105 s mesures).
_OPEN_PRS_INDEX_MEMO: tuple[list[dict], int, dict[int, list[dict]]] | None = None
# Index local des PRs par couple (issue citee, lane). Contrairement a la
# simple index d'issues ci-dessus, celui-ci evite aussi de re-parser la lane
# de chaque PR a chaque issue du batch. Le fingerprint de valeur est recalcule
# a chaque lecture: l'identite d'une liste ne suffit pas si son contenu change
# en place (body, numero, remplacement, ajout ou retrait d'une PR).
_OPEN_PRS_LANE_INDEX_MEMO: tuple[
    list[dict], str, tuple[tuple[int, str, str], ...],
    dict[tuple[int, str | None], list[dict]],
] | None = None

# --- markers -----------------------------------------------------------------

# A comment is a claim EVENT only if it carries one of these bracketed markers.
# `[DONE]`/`[RELEASED]`/`[CANCELLED]`/`[ABANDONED]` close a claim; `[CLAIMED]`
# opens one; `[DELIVERED]` (#12320) closes a claim AND records the PR number
# that carries the substance -- the 3rd marker, distinct from `[RELEASED]`
# ("abandoned, reprenez") and `[DONE]` ("my work is in"): `[DELIVERED]` says
# "the substance is on a PR, verify its state before re-claiming". Closing
# semantics are identical to `[RELEASED]` for the reducer (it pops the lane
# from `state`); the `pr_ref` attribute on the event is the durable trace
# that downstream consumers can read. The future v2 conditional semantics
# ("`[DELIVERED]` blocks while PR is OPEN, lifts when PR is CLOSED-without-
# merge, locks permanently when PR is MERGED") is gated on coordinator
# sign-off and lives in a follow-up -- this v1 closes the WRITING GAP, not
# the CONDITIONAL GAP. Read on ISSUE comments (the claim registry per
# #9774), not on the dashboard. Case-insensitive, tolerates inner spaces.
# Line-anchored (`(?m)^...`): a marker only enacts a state change when it
# STARTS a line -- the convention of every `--claim`/`--release` post and every
# coordinator dispatch. A marker MENTIONED mid-sentence in prose is not an event.
# Closes the #10228 false-negative: ai-01's claim comment ended with the
# instructional sentence "Release with `[RELEASED]` when your PR lands" -- the
# unanchored regex took that mid-prose `[RELEASED]` as the final-intent close,
# neutralising the real `[CLAIMED]` and reporting the issue CLEAR while another
# lane held an active claim. `findall` still returns markers in order, so the
# legitimate "last marker wins" design (a `[CLAIMED]\n[DONE]` edit sequence on
# separate lines) is preserved -- only mid-line mentions are rejected.
# Decoration tolerance (#10906): issue comments are markdown-rendered, and
# agents legitimately post `**[CLAIMED] ...**`, `## [CLAIMED] ...`, `- [CLAIMED]
# ...`, `> [CLAIMED] ...` etc. The legacy `^[ \t]*\[` anchor voided every such
# marker (8 voided on 70 issues, including po-2024's [CLAIMED] on #10043 and
# po-2025's on #10038). The prefix group eats up to 6 leading `#>*+-` chars
# (headings / bullets / blockquotes / nested lists), then an optional `**`/`__`
# bold pair opener, then whitespace, then the bracket. A `[` NOT immediately at
# a decorator position (e.g. `- Prose with [CLAIMED] mid-line`) still does not
# match -- the mid-prose non-regression property is preserved.
# #12711 -- the decor class was ASCII-pure, so a leading non-ASCII decoration
# (`→` U+2192, `➡` U+27A1, `➜` U+279C, `»` U+00BB, `•` U+2022, `–` U+2013,
# `—` U+2014) voided the marker to BOTH regexes: the claim was never read (no
# block) and the bare-marker lint never flagged it (no WARN). Measured on
# #12465: `→DELIVERED #12465 ...` posted by po-2026 went unread, po-2027 then
# got CLEAR and delivered the same notebook 15 h later (#12512 / #12638).
# `_DECOR` is the shared, broadened decoration class for all four regexes.
_DECOR = r"(?:[#>*+\-→➡➜»•–—]{1,6}[ \t]*)*"
_MARKER_RE = re.compile(
    r"(?m)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(CLAIMED-AMEND|CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\s*\]",
    re.IGNORECASE,
)
# #13022 -- CLAIMED-AMEND is listed FIRST (longest first): the alternation
# would still backtrack to it after a bare `CLAIMED` fails at `\]`, but the
# explicit order keeps the intent readable. Measured on #11703: po-2027's
# `[CLAIMED-AMEND] ... -- paths: <8 globs>` (union of two scopes) was a no-op
# for this regex -- the organ kept crediting the earlier epic-wide-unmatched
# `[CLAIMED]` and the amendment existed only for human eyes. The fix makes
# CLAIMED-AMEND an OPEN action (see `_OPEN`): in the walk-order reducer, a
# later open event REPLACES the lane's earlier claim, so the amend comment
# carries the FULL corrected scope (union semantics -- same discipline as the
# pre-fix workaround of re-posting a canonical `[CLAIMED]` with the complete
# path list).
# #11239 -- malformed-marker lint. A claim line written WITHOUT the brackets
# (`CLAIMED #11222 -- ...`) is invisible to `_MARKER_RE` above: the organ
# reports `unattributed_markers: 0` and answers CLEAR to every other lane,
# while the writer believes their lock is posted. Measured 2026-08-16 on
# #11222: two lanes delivered the same fix seven minutes apart (#11230 /
# #11233). This regex is the WARN-side of that gap. Same decoration tolerance
# as `_MARKER_RE`, but the marker word must appear BARE (no `[`), and the line
# must carry a claim motif (`lane <machine:workspace>` or `#N`) so prose that
# merely MENTIONS a marker word is not flagged. Deliberately NOT a parser
# widening -- a malformed line must surface as a warning, never as a claim
# event. The motif tail is on the same line only (no `[\s\S]` cross-line).
_MALFORMED_MARKER_RE = re.compile(
    r"(?m)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*"
    r"(CLAIMED-AMEND|CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\b"
    r"[^\n]*(?:lane\s+\S+:\S+|#\d+)",
    re.IGNORECASE,
)
# #12624 -- quasi-marker lint (Defaut 1). `_MARKER_RE` requires the EXACT
# keyword alone in brackets; `_MALFORMED_MARKER_RE` requires the keyword BARE
# (no brackets). A bracketed line-head token that is ALMOST a keyword falls
# between the two and is invisible to both: measured 2026-08-22 on #12329,
# `[CLAGED] lane myia-po-2024:CoursIA-2 -- paths: ...` was never read, the
# organ answered CLEAR, and a second lane formalised the same four files
# nine hours later (#12343 / #12433, +375 lines of Lean). Two quasi shapes:
#   - "typo": the first word in brackets is at edit distance <= 2 of a known
#     keyword (`CLAGED` -> CLAIMED, `CLAMED` -> CLAIMED, `RELESED` -> RELEASED);
#   - "suffix": the first word IS a known keyword but the bracket carries
#     extra content (`[RELEASED claim-malformed]`) -- `_MARKER_RE`'s
#     `\[\s*KEYWORD\s*\]` rejects it, so the gesture enacts nothing.
# Same decoration tolerance as `_MARKER_RE`; same claim-motif gate as
# `_MALFORMED_MARKER_RE` (a `lane <tok>` / `#N` / `paths:` on the line) so
# prose that merely mentions an almost-word is not flagged. WARN-only by
# design: the quasi marker is SIGNALED, never auto-corrected and never
# enacted -- an auto-correction would guess intent where the writer must
# re-post the canonical form themselves.
_QUASI_MARKER_RE = re.compile(
    r"(?m)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*"
    r"\[([A-Za-z][A-Za-z_-]{2,})((?:[ \t][^\]\n]*)?)\]",
    re.IGNORECASE,
)
# #12624 -- the claim motif that gates BOTH quasi shapes. Same selectivity
# rationale as `_MALFORMED_MARKER_RE`'s tail: a bracketed almost-word on a
# line that carries no claim motif is prose, not a failed gesture.
_CLAIM_MOTIF_RE = re.compile(r"(?:lane\s+\S+:\S+|#\d+|paths?\s*:)", re.IGNORECASE)
# #12624 -- composite single-line detection (Defaut 2). A line-anchored head
# marker followed LATER ON THE SAME LINE by another exact bracketed keyword
# carrying a claim motif: the incident's repair comment was one single line
# `[RELEASED claim-malformed] ignore ... Re-claim ici : [CLAIMED] lane X --
# paths: ...`. Only the HEAD token is line-anchored, so only the head can be
# an event; the mid-line `[CLAIMED]` is deliberately NOT one (#10228
# mid-prose protection -- the claim template itself carries a mid-line
# `[RELEASED]`). The writer must learn that their re-claim was not read.
_MIDLINE_KEYWORD_RE = re.compile(
    r"\[\s*(CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\s*\]",
    re.IGNORECASE,
)
_KEYWORDS = ("CLAIMED", "RELEASED", "CANCELLED", "ABANDONED", "DONE", "OVERRIDE", "DELIVERED")
# #15982 -- tokens que `_MARKER_RE` lit REELLEMENT, donc a ne jamais signaler
# comme quasi-marqueurs. `CLAIMED-AMEND` en fait partie mais n'est PAS dans
# `_KEYWORDS` (il n'a pas la semantique d'un mot-cle simple : c'est un OPEN
# remplacant, cf `_OPEN`) -- c'est cette absence qui faisait signaler un
# marqueur canonique des que la classification composee l'a regarde.
_ENACTED_MARKERS = frozenset(_KEYWORDS) | {"CLAIMED-AMEND"}


def _blank_keeping_shape(line: str) -> str:
    """Meme longueur, memes fins de ligne, tout le reste efface."""
    return "".join(c if c in "\r\n" else " " for c in line)


def _mask_fenced_blocks(body: str) -> str:
    """Blanchit les blocs de code fences -- ce que GitHub rend comme du CODE.

    Signale par po-2026 le 2026-08-20, mesure firsthand le meme jour : citer un
    marqueur VERBATIM dans un commentaire d'arbitrage le RESSUSCITE. Toutes les
    formes de citation en debut de ligne matchent `_MARKER_RE` -- blockquote,
    puce, gras, et le bloc fence, qui est precisement la forme canonique pour
    citer un marqueur mot pour mot. L'evenement est alors attribue a la lane
    nommee dans la citation, avec le `createdAt` du commentaire CITEUR, donc
    plus recent : l'arbitrage qui devait clore un claim le rouvre.

    Consequence mesuree : un `[OVERRIDE]` de ai-01 qui cite le `[CLAIMED]`
    qu'il arbitre reinstalle ce claim par-dessus son propre verdict.

    Le remede est le meme principe que le correctif YAML de #11881 quelques
    heures plus tot : scanner ce que le CONSOMMATEUR rend, pas les octets
    bruts. Un bloc fence est de la citation par construction -- GitHub ne
    l'interprete jamais comme un acte, l'organe non plus.

    Portee volontairement etroite -- les FENCES seulement :

    - le blockquote `> [CLAIMED]` et la puce `- [CLAIMED]` restent des
      marqueurs valides : #10906 les a explicitement rehabilites apres avoir
      mesure 8 marqueurs legitimes annules par l'ancre stricte. Les exclure
      ici rouvrirait ce faux negatif-la ;
    - le bloc indente a 4 espaces n'est pas masque : l'indentation appartient
      aussi aux listes imbriquees, ou les marqueurs sont legitimes.

    Une fence non refermee masque jusqu'a la fin -- c'est exactement ce que
    GitHub affiche, donc ce qu'un relecteur humain voit.

    La longueur est preservee caractere pour caractere : les offsets des
    matches restent valides sur le corps ORIGINAL, que `_line_for_match`
    continue de lire pour extraire la ligne verbatim.
    """
    out: list[str] = []
    fence: str | None = None
    for line in body.splitlines(keepends=True):
        stripped = line.lstrip()
        if fence is None:
            opener = None
            for ch in ("`", "~"):
                if stripped.startswith(ch * 3):
                    opener = ch * (len(stripped) - len(stripped.lstrip(ch)))
                    break
            if opener is None:
                out.append(line)
            else:
                fence = opener
                out.append(_blank_keeping_shape(line))
        else:
            out.append(_blank_keeping_shape(line))
            tail = stripped.rstrip()
            if tail.startswith(fence) and not tail.strip(fence[0]):
                fence = None
    return "".join(out)


# #13022 -- `[CLAIMED-AMEND]` is an OPEN action. Semantics (the one chosen for
# the fix): the amend comment REPLACES the lane's previous claim scope -- the
# walk-order reducer already does this for any later open event
# (`state[ev.lane] = ev`), so mapping CLAIMED-AMEND to "open" gives
# replace-previous-scope for free. The amend line must therefore carry the
# FULL corrected scope (a `paths:` union), exactly like the canonical
# re-[CLAIMED] workaround it supersedes. An amend WITHOUT a paths clause
# replaces the previous scope with EPIC-WIDE (legacy unscoped semantics) --
# deliberate, fail-CLOSED: an amendment that names no scope is not permissive.
_OPEN = {"CLAIMED", "CLAIMED-AMEND"}
_CLOSE = {"RELEASED", "CANCELLED", "ABANDONED", "DONE", "DELIVERED"}
# #20128 -- vocabulaire de RECONNAISSANCE, distinct de `_CLOSE` ci-dessus (celui
# que le reduceur LIT). Il sert au seul AVERTISSEMENT (#12624/#15982) : reconnaitre
# qu'un token veut LEVER, synonymes compris, pour le DIRE a son auteur.
#
# Mesure 2026-10-09 : `[CLAIMED-RETRACT]` (lane po-2027:CoursIA-2, issue #20083) est
# vu par `_find_suspected_typo_markers` (`kind='compose'`) mais `is_release_shaped`
# rendait False, donc l'avertissement etait SAUTE en silence : la lane croyait avoir
# rendu le grain, le reduceur gardait son claim vivant, et la PR #20084 d'une AUTRE
# lane est restee bloquee par un mot absent d'un ensemble de cinq.
#
# Ce vocabulaire n'enacte RIEN -- `_MARKER_RE` (l'alternation qui decide) et `_CLOSE`
# restent byte-identiques. Doctrine #12624 : on signale, on n'enacte pas.
_CLOSE_SHAPED = frozenset(_CLOSE) | {"RETRACT", "RETRACTED"}
# `[OVERRIDE] lane <machine:workspace>` (#10223): coordinator adjudication --
# GRANTS the claim to the named lane and CLOSES every other lane's claim in one
# gesture. Distinct from CLAIMED (grants to one) and RELEASED/DONE (closes one):
# override does both at once, which is the only mechanical trace of a
# coordinator merging against a held claim (the gap that let #10169 / #10161 be
# merged without a written adjudication). Additive: the existing markers keep
# their semantics, so no prior test changes.
#
# `paths:` clause (#10342 for [OVERRIDE], extended to [CLAIMED]/[RELEASED] by
# #10419): an optional path scope after the lane token. When present on an
# [OVERRIDE], the "close all others" effect is BOUND to the listed paths
# (fnmatch, comma-separated). When present on a [CLAIMED], the claim is SCOPED
# to those paths -- two lanes whose scoped claims do NOT intersect are free to
# work the same issue in parallel (the nominal pattern for multi-instance
# audits like #10382, one lane per notebook). Other lanes remain FREE on paths
# outside the scope. Syntax: `[CLAIMED] lane <machine:workspace> -- paths: g1, g2`.
# Without the clause, the marker is EPIC-WIDE (legacy semantics, preserved):
# an unscoped [CLAIMED] blocks every other lane, an unscoped [OVERRIDE] closes
# every other lane -- exactly as before #10342/#10419.
_OVERRIDE = {"OVERRIDE"}
# The token is OPTIONAL; the lane stays REQUIRED (an override without a named
# beneficiary is unattributed, per existing semantics). Capture groups:
# 1 = comma-separated path list (already stripped of surrounding spaces).
# Recognised on [CLAIMED], [RELEASED] (attached; the reducer treats release as
# a full lane-close, so the scope is informational there), [OVERRIDE], and
# [CLAIMED-AMEND] (#13022: the clause is the whole point of an amend -- it
# names the corrected/union scope that replaces the lane's previous claim).
# #22445 -- [DELIVERED] honours the clause too. It is a CLOSE marker, but the
# v2 conditional reducer re-marks it as an ACTIVE OPEN claim while its PR is
# OPEN/MERGED (`_resolve_delivered_v2`), so the lane keeps occupying the
# issue: with the clause ignored, a lane that delivered a BOUNDED slice
# re-locked the whole umbrella as epic-wide -- the exact opposite of the
# protocol's advice to declare `paths:` and stop blocking siblings. On the
# CLOSED branch the event is popped and the scope stays informational, same as
# [RELEASED]. A dead glob still lifts the re-marked claim back to epic-wide
# (`empty_scope`, #10958), so this widening cannot fail open.
# Same leading-decoration tolerance as `_MARKER_RE` (#10906). In practice the
# reducer feeds this regex the `_line_for_match` output (which starts at the
# `[`), so the legacy `^[ \t]*\[` anchor already worked -- the prefix group is
# defense-in-depth for direct calls on a full decorated marker line. The path
# list capture deliberately does NOT strip a trailing `**`/`__` (closing pair
# of a bold-wrapped claim): `paths: dir/**` is a legitimate recursive glob,
# indistinguishable from a closing decorator by suffix alone. Trailing `*` in
# fnmatch matches empty, so a captured `glob**` still matches `glob`.
# #23720 (2026-10-31, lane myia-ai-01:CoursIA-2) -- la clause canonique est
# le SEGMENT FINAL de la ligne du marqueur (`-- paths: g1, g2`). Le motif
# ci-dessous lit donc la **derniere** occurrence du mot-cle sur la ligne :
# le quantificateur `[^\n]*` est désormais **greedy** (il etait non-greedy),
# de sorte que le moteur backtracke depuis la fin de ligne.
#
# Pourquoi : une lane qui ecrit "une clause `paths:` ..." dans le texte
# d'INTENTION de son marqueur detonait le parseur -- le mot-cle etait lu au
# premier endroit, la truncation d'annotation (` -- `) coupait le reste, et la
# portee rendue etait un jeton MORT ("`"), c'est-a-dire une claim epic-wide
# (fail-closed #10958/#11098) : la lane se verrouillait elle-meme sur
# l'issue entiere. Mesure sur `main` au tip `3c599591c2d2` :
#
#   '[CLAIMED] lane X -- une clause `paths:` (backticks) -- paths: a.py'
#     -> portee rendue : ["`"]      (avant #23720)
#     -> portee rendue : ["a.py"]   (apres #23720)
#
# Le lookbehind `(?<![`"'\w])` refuse une occurrence **encadree** (backtick,
# guillemet) ou precedee d'un caractere de mot : une mention en prose n'est
# pas une clause. Une occurrence en MARQUE (`**paths:**`) reste acceptee --
# la decoration n'est pas un mot.
_PATHS_CLAUSE_RE = re.compile(
    r"(?im)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(?:CLAIMED-AMEND|CLAIMED|RELEASED|DELIVERED|OVERRIDE)\s*\][^\n]*(?<![`\"'\w])paths\s*:\s*([^\n]+?)\s*$"
)
# #12320 -- `[DELIVERED] lane <m:w> -- PR #N`. The PR reference is OPTIONAL on
# a DELIVERED marker (a DELIVERED without a PR is functionally equivalent to a
# RELEASED, but the vocabulary choice still records the writer's intent of
# "my work is in a PR I have the number for"). Captured as an integer (the
# first `#\d+` on the marker line), or None when absent. The `PR #` prefix is
# required (loose `\d+` would catch issue numbers and other integers) so the
# intent is unambiguous and the writer cannot accidentally invent a PR
# reference that the consumer will go fetch. The fetch itself (state of PR
# N) is left to consumers: the reducer stays pure.
_DELIVERED_PR_REF_RE = re.compile(
    r"(?im)\bPR\s*#(\d+)\b"
)
# #10958 -- the annotation suffix separator. Fleet claims append a trailing
# annotation after the glob list: `paths: a/** -- 2026-08-11T18:10Z` (body
# timestamp) or `paths: .../** — Phase 2 : ...` (prose rationale). The clause
# regex swallows it into the LAST glob, which then matches no tracked file and
# the claim silently ends up non-blocking (fail-open). The separator must be
# whitespace-delimited on BOTH sides so a `foo--bar.py` (internal dashes, no
# spaces) is never cut. Em/en dashes are included because fleet markers use
# both (` -- ` in timestamps, ` — ` in prose rationales).
_ANNOTATION_SUFFIX_RE = re.compile(r"\s+(?:--|—|–)\s+")
# #12052 -- the parenthetical annotation separator. Fleet markers sometimes
# append a prose parenthetical after the glob list (often a tranche or phase
# label): `paths: MyIA.AI.Notebooks/GenAI/** (Phase 2, tranche A)`. Without
# this separator, the parenthetical rides the LAST glob into `_split_paths_brace_aware`
# where the comma inside the parens splits it further -- yielding one or more
# GLOB-FREE fragments that fnmatch will never match (e.g. `tranche A)`), so
# the scoped claim silently ends up with a PARTIALLY-DEAD scope and is
# lifted to epic-wide by `_empty_scope_in` (fail-CLOSED, not fail-open -- a
# broken claim is not a permissive claim). The separator requires a SPACE
# before the opening paren so legitimate filename characters (e.g. a glob
# with a paren in it -- rare but possible) are not cut.
_PAREN_ANNOTATION_RE = re.compile(r" \(")
# #12072 -- off-marker scope declaration. `_PATHS_CLAUSE_RE` reads the `paths:`
# clause ONLY on the marker line (`[^\n]*?` forbids the newline): a clause
# written on its OWN line in a separate paragraph is read as None -> epic-wide,
# silently, while the declaring lane believes it scoped. This regex finds a
# scope-declaration-shaped line ANYWHERE in the body (line-start `paths:` /
# `Paths:` / `Path :`, case-insensitive, same decoration tolerance as the
# marker regexes) so the event can expose it and the lint can say so instead of
# staying silent. Used only as a SIGNAL (`scope_declared_off_marker`) -- the
# claim is NOT re-classified (see #12072: re-reading an off-marker prose line
# as the machine clause would make the scope depend on an heuristic).
_OFF_MARKER_SCOPE_RE = re.compile(
    r"(?im)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*paths?\s*:\s*([^\n]+?)\s*$"
)


class ClaimEvent(dict):
    """Typed-ish view over a parsed claim event.

    Keys: lane (str|None), action ("open"|"close"|"override"), marker (str upper),
    created_at (str ISO, server UTC), author (str|None), url (str|None),
    intent (str|None). `created_at` comes from the comment's server field, never
    from the body. `intent` is the marker line without the bracket prefix --
    the human-readable scope announcement that turns a BLOCKED verdict
    (otherwise opaque) into an actionable list of disjoint intentions (#10395
    Variante 2).
    """

    @property
    def lane(self) -> str | None:
        return self.get("lane")

    @property
    def is_open(self) -> bool:
        return self.get("action") == "open"

    @property
    def is_delivered(self) -> bool:
        """True on a `[DELIVERED]` marker (#12320).

        The reducer treats it like any other close marker (the lane is popped
        from `state`), but the predicate is the readable form for consumers
        that want to distinguish "abandoned" from "delivered to a PR". The
        `pr_ref` attribute (int | None) holds the captured PR number when
        the marker line carried `PR #N`; otherwise None.
        """
        return self.get("marker") == "DELIVERED"

    @property
    def pr_ref(self) -> int | None:
        """The PR number captured from a `[DELIVERED] … PR #N` marker (#12320).

        None on every non-DELIVERED marker, and on a DELIVERED marker whose
        line carried no `PR #N` (a legal but unreferenced close). Future v2
        conditional logic (PR OPEN = block, PR MERGED = lock) reads this
        field to drive its gate; v1 only surfaces it in the JSON summary.
        """
        return self.get("pr_ref")

    @property
    def is_override(self) -> bool:
        return self.get("action") == "override"

    @property
    def intent(self) -> str | None:
        """Marker-line body excerpt (#10395 Variante 2).

        The portion of the comment AFTER the bracketed marker, with leading
        punctuation / spaces stripped, capped at ~120 characters. The point
        is to give a BLOCKED message enough context to discriminate "two
        lanes working on disjoint notebooks of the same EPIC" (legitimate
        collision detection) from "two lanes working on the same file"
        (real collision). The marker is stripped so the excerpt reads
        naturally -- `lanes myia-po-2025:CoursIA-2 — taxonomy coverage
        analysis notebook` is the intent that justifies the claim.
        """
        return self.get("intent")

    @property
    def created_at(self) -> str | None:
        return self.get("created_at")

    @property
    def marker(self) -> str | None:
        return self.get("marker")

    @property
    def author(self) -> str | None:
        return self.get("author")

    @property
    def url(self) -> str | None:
        return self.get("url")

    @property
    def paths(self) -> list[str] | None:
        """Optional path scope (#10342 OVERRIDE, #10419 CLAIMED/RELEASED).

        None when the marker is epic-wide (no `paths:` clause). A non-None value
        on an [OVERRIDE] binds its "close all others" effect to the listed globs;
        on a [CLAIMED] it SCOPES the claim, so two lanes whose paths do NOT
        intersect (fnmatch, `_path_matches`) are free to work the same issue in
        parallel. The reducer preserves the full `paths` payload; the check
        filters `others` by scope intersection (`_filter_by_claim_scope`).
        """
        return self.get("paths")

    @property
    def scope_declared_off_marker(self) -> list[str]:
        """#12072 -- scope-declaration lines found OFF the marker line.

        Non-empty ONLY on an epic-wide event (`paths is None`) whose comment
        nevertheless contains a line-start `paths?` clause elsewhere (e.g. a
        `Paths: ...` paragraph under the `[CLAIMED]` line). The reducer could
        not read that clause (`_PATHS_CLAUSE_RE` is marker-line-anchored), so
        the claim reduced to EPIC-WIDE while the declaring lane believed it
        scoped. This field is a SIGNAL, not a re-classification: the claim is
        NOT lifted back to a scoped state (that would make the scope depend on
        a heuristic). Consumers (JSON summary, lint WARN) use it to say so
        explicitly instead of staying silent.
        """
        return self.get("scope_declared_off_marker") or []

    @property
    def unparseable_scope(self) -> list[str]:
        """Subset of `paths` that survived parse but still contain `{` or `}`.

        #10597 hardener: a lane that writes `paths: foo-{a,b-*.yaml`
        (unclosed brace) yields fnmatch-garbage on expansion. The safe read
        is to treat the claim as EPIC-WIDE (`conservateur: in case of doubt,
        block rather than let through`) -- `_run_check` reads this list and
        lifts the scope back to epic-wide when non-empty.
        """
        return self.get("unparseable_scope") or []

    @property
    def lane_scope_residue(self) -> list[str]:
        """Malformed-lane residues on the marker line (#12719).

        A bare date after the token (`myia-po-2023:CoursIA 2026-08-23`) or a
        trailing sentence period (`myia-po-2023:CoursIA.`). The lane regex
        fix makes both parse to the bare lane, so the claim is NOT blocked
        anymore; this witness lists the residue so the declaring lane can SEE
        its marker was malformed instead of the organ silently reinterpreting
        it. Report-only -- a malformed marker that parses is functional.
        """
        return self.get("lane_scope_residue") or []

    @property
    def empty_scope(self) -> list[str]:
        """Subset of `paths` matching ZERO tracked files in the repo (#10958).

        Unlike `unparseable_scope` (pure parse residue, computable without
        the repo), this witness requires a `git ls-files` walk, so it is
        attached at the CHECK layer (`_run_check`), not at parse. Empty when
        every glob locks at least one real file, or when the walk failed
        (best-effort: we cannot prove deadness, so we do not lift).
        """
        return self.get("empty_scope") or []


def _line_for_match(body: str, m: re.Match) -> str:
    """Return the verbatim source line carrying a marker match (marker included).

    Walks from the end of the match to the end of its line so the caller sees
    any trailing content (e.g. `[CLAIMED] #9764 - myia-po-2025:CoursIA`). This
    is the per-marker generalisation of the old `_last_marker_line`: the
    #10881 addendum fix reads EACH marker line, not just the last one.
    """
    tail = body[m.end():]
    nl = tail.find("\n")
    return (m.group(0) + (tail if nl == -1 else tail[:nl])).rstrip("\r")


def _intent_from_line(line: str | None) -> str | None:
    """Marker-line excerpt with the bracketed marker stripped (#10395 V2).

    The per-marker variant of the old `_extract_marker_intent`: strips the
    `[MARKER]` from a single line, trims leading punctuation, caps at 120
    chars. Returns None for a bare `[CLAIMED]` (nothing after the bracket).
    """
    if not line:
        return None
    text = _MARKER_RE.sub("", line, count=1)
    text = text.strip().lstrip(":—-•| ").strip()
    if not text:
        return None
    if len(text) > 120:
        text = text[:120].rstrip() + "…"
    return text


# #24824 -- la memo est trop petille (8192) pour le volume de corps d'une
# fenetre de claims : elle evictait et recalcule. Elargie pour tenir le
# working set ; le verdict est une fonction pure du corps.
@lru_cache(maxsize=65536)
def _unwrap_trapped_body(body: str) -> str:
    """Le corps REEL quand la publication a piege son propre payload (#19971).

    La classe de transport #16866/#17270 a une victime que l'organe ne voyait
    pas : quand le corps publie est l'objet `{"body": "..."}` COMPLET, le
    marqueur `[CLAIMED]` vit dans une VALEUR de chaine -- precede de
    `  "body": "`, ses sauts de ligne echappes en `\\n` litteraux. `_MARKER_RE`
    est ancre en debut de ligne (`(?m)^`) : il n'existe alors aucune ligne ou
    ancrer le marqueur, l'organe rend `CLEAR` et le lecteur croit le grain
    libre. Trois instances mesurees (#19727, #19796, #19915), dont deux grains
    reellement en cours de traitement (po-2024 sur #19727, po-2023 sur #19796).

    Ce n'est PAS un elargissement de `_MARKER_RE` : le contrat de l'organe
    reste cote EMISSION (`.claude/rules/gh-posting-hygiene.md`), la lecture
    DEFENSIVE du transport appartient a l'ENTREE. Le corps unwrape -- la
    valeur de la cle `body`, exactement ce que l'auteur a ecrit -- est celui
    que `_MARKER_RE` ET la clause `paths:` doivent lire ; sans lui, un claim
    scope reduit a epic-wide par accident.

    Organe-first : le predicat n'est pas re-ecrit ici, il est REUTILISE de
    `scripts/ci/check_gh_comment_traps.py::classify_payload_body` -- l'organe
    qui nomme deja ce payload `TRAPPED [json-payload]`. Un corps d'une autre
    forme traverse inchange (la fonction rend `None`, jamais une devinette).
    Import tardif et defensif : si le module est injoignable, le comportement
    d'avant ce correctif est preserve -- une exception ici ferait passer un
    blocage pour une absence, ce qui est precisement le defaut repare.
    """
    if not body:
        return body
    try:
        ci_dir = Path(__file__).resolve().parent / "ci"
        if str(ci_dir) not in sys.path:
            sys.path.insert(0, str(ci_dir))
        from check_gh_comment_traps import classify_payload_body  # noqa: PLC0415
    except Exception:  # noqa: BLE001 -- organe optionnel : repli sur le corps brut
        return body
    inner = classify_payload_body(body)
    return inner if inner is not None else body


def _parse_claim_events(comment: dict,
                        tracked: list[str] | None = None) -> list[ClaimEvent]:
    """One ClaimEvent per bracketed marker line -- the #10881 reducer fix.

    A comment can LEGITIMATELY carry markers for several lanes: the natural
    shape of a coordinator arbitration is `[RELEASED] lane A` then
    `[CLAIMED] lane B -- paths: X`. The legacy single-event reader kept only
    the LAST marker (final intent): every marker of the comment was attributed
    to ONE lane (the first `lane <token>` in the whole body) with the LAST
    marker's paths clause, and intermediate `[RELEASED]`s were lost. Measured
    on #10678 2026-08-14 (ai-01's 07:30:08Z comment): po-2024:CoursIA-2 was
    credited with ai-01's gate-file scope while its own two notebooks were
    claimed by no one, and ai-01's epic-wide 07:06:23Z claim stayed active
    against every other lane.

    This function treats each marker line independently, with the lane ITS
    OWN LINE names (marker line first, whole body as fallback), its own
    paths clause, its own intent. `compute_active_claims` walks these events
    in order, so a comment can release one lane and open another, and a
    `[CLAIMED]\n[DONE]` sequence on separate lines still reduces to inactive
    (open then close). Per-marker fields keep the #10342/#10419 scope, the
    #10395 Variante-1 fallback and the #10597 hardener semantics.
    """
    # #19971 -- lecture defensive du transport AVANT tout parsing : un corps
    # publie sous forme de payload JSON est unwrape une fois, ici, et c'est le
    # corps REEL qui alimente `_MARKER_RE`, la clause `paths:` et `_body`.
    body = _unwrap_trapped_body(comment.get("body") or "")
    author = (comment.get("author") or {}).get("login")
    created_at = comment.get("createdAt")
    url = comment.get("url")
    events: list[ClaimEvent] = []
    # Les blocs fences sont de la citation, jamais un acte (voir
    # `_mask_fenced_blocks`). Le masque preserve les longueurs, donc les
    # offsets restent valides sur `body` -- que `_line_for_match` relit.
    masked_body = _mask_fenced_blocks(body)
    # #12072 -- pre-computed off-marker scope declaration lines. `_PATHS_CLAUSE_RE`
    # only ever reads the marker's OWN line, so a `paths:`/`Paths:`/`Path :`
    # clause written on a separate line of the same comment is dead prose from
    # the reducer's point of view (epic-wide, silently). We scan the fenced-masked
    # body once and hand each event its own matching lines: the masked body
    # preserves offsets, so `_line_for_match` can still resolve verbatim text on
    # the real `body`. The clause regex is line-anchored to a line STARTING with
    # `paths?`, so it can never match the marker line itself (which starts with
    # the bracket after decoration) -- no overlap with the marker's own clause.
    off_marker_scope_lines = [
        _line_for_match(body, om).strip() for om in _OFF_MARKER_SCOPE_RE.finditer(masked_body)
    ]
    for m in _MARKER_RE.finditer(masked_body):
        marker = m.group(1).upper()
        line = _line_for_match(body, m)
        if marker in _OPEN:
            action = "open"
        elif marker in _OVERRIDE:
            action = "override"
        else:
            action = "close"
        paths = _extract_paths_clause(line) if line else None
        # #30136 -- une `[OVERRIDE]` de LEVEE B.0 n'est pas un acte de claim :
        # lue comme un arbitrage epic-wide, elle verrouillait toute la surface
        # aux autres lanes (5 PRs ouvertes bloquees au 03/12). Le predicat
        # (`scripts/coordination/lift_grammar.py`) est fail-CLOSED : sans preuve (surface
        # PR + absence de clause `paths:` + forme de levee dans la tete), le
        # marqueur reste un arbitrage et son effet est conserve.
        if marker in _OVERRIDE and est_levee_b0(masked_body, url, paths):
            continue
        # #12320 -- [DELIVERED] carries an optional `PR #N` reference on the
        # same marker line. Parse it here so downstream consumers (the JSON
        # summary, future v2 conditional logic) can read the PR number without
        # re-walking the body. `pr_ref` is the integer number (e.g. 12271), or
        # None when absent or on a non-DELIVERED marker. The PR state itself
        # (OPEN/CLOSED/MERGED) is left to the consumer to fetch via `gh` --
        # the reducer stays pure and side-effect-free, by design.
        pr_ref = _extract_delivered_pr_ref(line) if marker == "DELIVERED" else None
        # Lane attribution per marker line: the marker's OWN line first, then
        # the whole body as fallback. The line-first order is the fix -- the
        # legacy whole-body search always picked the FIRST `lane <token>` of
        # the comment, mis-attributing every later marker to that lane.
        lane = extract_lane(line, marker_line=line)
        if lane is None:
            lane = extract_lane(body, marker_line=line)
        # #12719 -- malformed-lane witness (bare date / trailing period).
        # Report-only: the claim is attributed to the bare lane either way.
        lane_residue = lane_marker_residues(line)
        events.append(ClaimEvent(
            lane=lane,
            lane_scope_residue=lane_residue,
            action=action,
            marker=marker,
            created_at=created_at,
            author=author,
            url=url,
            paths=paths,
            # #12320 -- pr_ref is populated ONLY for DELIVERED markers (the
            # rest keep None). The summary exposes it so a consumer reading
            # "my_active_claim: false" can still surface the historical PR
            # reference for forensics, and so a v2 conditional reducer can
            # gate the close on the PR state.
            pr_ref=pr_ref,
            # #10597 hardener -- preserve the unparseable subset of the scope
            # (residual `{` or `}` after `_expand_brace_groups`). The reducer
            # and check layer use this to lift the claim back to EPIC-WIDE
            # when the scope cannot be matched by fnmatch. Without this field
            # an unclosed-brace scope would silently degrade to "non-blocking
            # accidental empty" -- the exact defect that motivated #10597.
            unparseable_scope=_unparseable_scope_in(paths, tracked) if paths else [],
            intent=_intent_from_line(line),
            # #12072 -- structured signal for a scope declared OFF the marker
            # line (line-start `paths?` elsewhere in the comment, e.g. a
            # `Paths: ...` paragraph below the `[CLAIMED]` line). The reducer
            # read `paths is None` -> the claim reduced to EPIC-WIDE while the
            # declaring lane believed it scoped. The field only exists when
            # the marker's OWN line carried no clause (a captured scope needs
            # no warning); the lint layer decides how loudly to say so.
            scope_declared_off_marker=off_marker_scope_lines if paths is None else [],
            # #11755: the body is needed downstream by `_lint_claim_events`
            # to mine for an inferred `Path:` clause when the marker has no
            # `paths:` field. Carrying it on the event (one extra reference)
            # avoids re-walking the comments list at lint time and keeps the
            # per-marker attribution accurate (a comment with N markers
            # yields N events all pointing at the same body).
            _body=body,
        ))
    return events


def parse_claim_event(comment: dict,
                     tracked: list[str] | None = None) -> ClaimEvent | None:
    """Classify one issue comment into a claim event, or None if not a marker.

    Legacy single-event view: the LAST bracketed marker of the comment is the
    final intent (backward-compatible with every existing caller and the
    Defaut-2 / lane / scope semantics). The full reader is `_parse_claim_events`
    -- one event per marker line (#10881 addendum), used by `_sort_events`; for
    a single-marker comment the two views are identical. The lane is read by
    `extract_lane`; None when the body carries no lane token (surfaced as
    "unattributed", never guessed). The timestamp is the comment's server
    `createdAt` -- the Defaut-2 fix: body stamps are not trusted.

    `tracked` is forwarded to `_unparseable_scope_in` so a bare word that is
    a tracked filename at the repo root (#19435) is accepted as a valid glob.
    """
    events = _parse_claim_events(comment, tracked=tracked)
    return events[-1] if events else None


# #23720 -- les wrappers d'un jeton de chemin. Une lane qui ecrit son chemin
# entre backticks ou guillemets (`paths: \`a/b.py\``) produisait un glob qui
# ne matche AUCUN fichier suivi : la portee etait lue morte, donc la claim
# devenait epic-wide (fail-closed #10958/#11098) et verrouillait l'issue
# entiere au lieu du fichier vise. Le retrait des wrappers est fait ICI, a la
# lecture, ce qui repare aussi les claims DEJA poses -- aucune re-emission
# du claim n'est demandee a la lane.
_PATH_TOKEN_WRAPPERS = ("`", '"', "'")


def _normalize_path_token(token: str) -> str:
    r"""Strip the surrounding backticks/quotes of a declared path token.

    `paths: \`a/b.py\`` and `paths: a/b.py` must denote the SAME scope:
    otherwise the claim's scope and the caller's `--paths` are compared as
    two spellings of one path, and the comparison yields nothing.

    The wrappers are removed only when they are **paired** (`\\`a/b.py\\``,
    `"a/b.py"`, `'a/b.py'`), and the stripping repeats so a doubly-wrapped
    token (`\\`\\`a/b.py\\`\\``) is unwrapped too. A quote in the MIDDLE of a
    filename is left untouched -- only the edges are decoration.

    A token that carried nothing but wrappers normalises to the empty
    string; the caller drops it (a scope made only of decoration was dead
    before as well -- it simply said so more clearly).
    """
    t = token.strip()
    unwrapped = True
    while unwrapped and len(t) >= 2:
        unwrapped = False
        head, tail = t[0], t[-1]
        if head in _PATH_TOKEN_WRAPPERS and head == tail:
            t = t[1:-1].strip()
            unwrapped = True
    # Unbalanced leftovers (a single stray quote at one edge) are decoration
    # too -- `fnmatch` would never match them.
    return t.strip("`\"'").strip()


def _split_paths_brace_aware(raw: str) -> list[str]:
    """Split a comma-separated path list on commas OUTSIDE `{...}` groups.

    A scope like `search-{6,8,9}-*.yaml` uses commas as brace alternatives,
    not as list separators. A naive `raw.split(",")` fragments it into
    `["search-{6", "8", "9}-*.yaml"]` -- three invalid globs that `fnmatch`
    will never match, so the claim silently ends up EPIC-WIDE by accident
    (#10597). This splitter tracks brace depth and only splits on depth-0
    commas, keeping each brace group intact. Empty fragments from stray
    commas are dropped (`paths: a, , b` -> `["a", "b"]`).

    #23720 -- each fragment is then NORMALIZED (`_normalize_path_token`):
    the backticks/quotes a lane wrapped its path in are decoration, not part
    of the path. The normalization runs AFTER the brace-aware split, so a
    wrapped brace group (`` `search-{6,8,9}-*.yaml` ``) is first kept whole
    and then unwrapped -- it still expands into three matchable globs
    (#10597 preserved).
    """
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in raw:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        if ch == "," and depth == 0:
            parts.append("".join(buf).strip())
            buf = []
        else:
            buf.append(ch)
    parts.append("".join(buf).strip())
    return [t for t in (_normalize_path_token(p) for p in parts) if t]


def _expand_brace_groups(pattern: str) -> list[str]:
    """Expand a single `{a,b,c}` group into plain globs.

    fnmatch supports `*`, `?`, `[seq]`, `[!seq]` but NOT `{a,b}`. A pattern
    like `search-{6,8,9}-*.yaml` therefore matches nothing via fnmatch.
    This expands the FIRST brace group into sibling globs
    (`search-6-*.yaml`, `search-8-*.yaml`, `search-9-*.yaml`); nested
    groups would need recursion, but no scope in the fleet uses nesting.
    Patterns without braces are returned unchanged.
    """
    m = re.search(r"\{([^{}]*)\}", pattern)
    if not m:
        return [pattern]
    alts = [a for a in m.group(1).split(",") if a]
    if not alts:
        return [pattern]
    return [
        f"{pattern[:m.start()]}{alt}{pattern[m.end():]}" for alt in alts
    ]


def _extract_paths_clause(text: str | None) -> list[str] | None:
    """Parse the optional `paths: <comma-list>` clause from a marker line.

    Recognised on [CLAIMED], [RELEASED], [DELIVERED], [OVERRIDE], and
    [CLAIMED-AMEND] marker lines (#10342 introduced the clause for [OVERRIDE];
    #10419 extended it to [CLAIMED] and [RELEASED] so disjoint scoped claims no
    longer false-block each other on a multi-instance issue; #13022 added
    [CLAIMED-AMEND], where the clause names the replacement scope; #22445 added
    [DELIVERED], whose v2 re-marking as an active claim while its PR is
    OPEN/MERGED otherwise re-locked the whole umbrella epic-wide -- a bounded
    delivery must not narrow back into a full-lane lock). Returns
    the trimmed path list, or None when the
    clause is absent -- the marker is then EPIC-WIDE (legacy semantics: an
    unscoped [CLAIMED] blocks every other lane, an unscoped [OVERRIDE] closes
    every other lane). Brace groups are expanded to sibling globs so that
    `paths: search-{6,8,9}-*.yaml` yields three matchable patterns instead of
    one silently-EPIC-WIDE accident (#10597).

    #10597 -- hardener: a scope containing UNCLOSED braces (e.g.
    `paths: foo-{a,b-*.yaml`) cannot be parsed to a matchable glob set.
    After expansion, any pattern still containing `{` or `}` is reported
    via `_unparseable_scope_in`; the caller MUST treat such a claim as
    EPIC-WIDE (conservateur: in case of doubt, block rather than let
    through). See `_run_check` for the integration.

    #10958 -- annotation suffix: a trailing ` -- <rest>` (or ` — <rest>`)
    after the glob list is TRUNCATED before the split. The clause regex
    captures to end of line, so `paths: a/** -- 2026-08-11T18:10Z` used to
    yield the single glob `a/** -- 2026-08-11T18:10Z` -- which matches no
    tracked file, so the scoped claim never blocked anyone (fail-open). The
    separator is whitespace-delimited on both sides, so an INTERNAL unspaced
    dash sequence (`foo--bar.py`) survives untouched; the truncation cuts at
    the FIRST separator, so glob content after it stays out regardless of
    how the annotation is punctuated.

    #23720 -- the clause is read from the LAST unquoted occurrence of the
    keyword on the marker line (see `_PATHS_CLAUSE_RE`), and each resulting
    token is NORMALIZED (`_normalize_path_token`): a path wrapped in
    backticks or quotes denotes the same scope as the bare path. Without
    both, a claim written in a natural sentence could end up with a DEAD
    scope -- and a dead scope is read as epic-wide, which locks the whole
    issue instead of the file the lane meant to hold.
    """
    m = _PATHS_CLAUSE_RE.search(text or "")
    if not m:
        return None
    raw = m.group(1)
    m_suffix = _ANNOTATION_SUFFIX_RE.search(raw)
    if m_suffix:
        raw = raw[:m_suffix.start()]
    # #12052 -- cut a trailing parenthetical annotation off the glob list.
    # Mirrors the `_ANNOTATION_SUFFIX_RE` discipline: a ` (` (space +
    # opening paren) introduces prose, not a glob. Cutting at the FIRST one
    # keeps the entire prose annotation (whatever's between the parens) out
    # of the split. An internal paren (no leading space) is left untouched
    # -- legitimate filename characters.
    m_paren = _PAREN_ANNOTATION_RE.search(raw)
    if m_paren:
        raw = raw[:m_paren.start()]
    parts = _split_paths_brace_aware(raw)
    expanded: list[str] = []
    for p in parts:
        for e in _expand_brace_groups(p):
            expanded.append(e)
    return expanded or None


def _extract_delivered_pr_ref(line: str | None) -> int | None:
    """Return the integer PR number from a `[DELIVERED] ... PR #N` line (#12320).

    `None` when the line carries no `PR #N` reference (a legal but
    unreferenced DELIVERED). The marker word must already have been
    matched (this helper is a pure extractor; it does NOT validate the
    marker itself). The `PR` prefix is required so a stray `#1234` in
    the body cannot be mistaken for a PR reference -- the writer must
    explicitly name `PR #N` for the close to record the linkage.
    """
    if not line:
        return None
    m = _DELIVERED_PR_REF_RE.search(line)
    return int(m.group(1)) if m else None


def _unparseable_scope_in(parts: list[str] | None,
                           tracked: list[str] | None = None) -> list[str]:
    """Return the subset of `parts` that look UNMATCHABLE: brace residue
    (`{` / `}`) OR a glob-free prose fragment (no `/`, no fnmatch meta).

    After `_extract_paths_clause` and `_expand_brace_groups`, any pattern
    residue containing braces is a SCOPE THAT FNMATCH WILL NEVER MATCH
    (fnmatch knows `*` `?` `[seq]` `[!seq]` -- not `{a,b}`). The safe
    read is to treat the claim as epic-wide (conservateur -- #10597
    acceptance #2). The list returned here is the witness, so the
    reducer and the JSON audit can surface it without re-parsing.

    #12052 -- a second class of unparseable residue: PROSE WITHOUT SLASHES OR
    METACHARACTERS (e.g. `tranche A)` after a parenthetical annotation split).
    Such a fragment survives the brace-aware comma split because it carries no
    `{` and no `,` at depth 0, but fnmatch still will not match it (fnmatch
    uses the entire string as a glob; a bare word like `tranche` matches only
    files literally named `tranche`). Pre-#12052 the witness silently skipped
    these and the dead-glob hardener (`_empty_scope_in`) was the only line of
    defence -- but `_empty_scope_in` requires a `git ls-files` walk and
    surfaces the problem AFTER the lift has already fired. This witness
    surfaces the FRAGMENT in the JSON so the declaring lane can SEE the
    truncation was incomplete. Empty when the scope is fully parseable.
    Empty on `parts is None` (no clause -> epic-wide semantics handled by
    the caller).

    #19435 -- a THIRD class accepted: a bare word (no `/`, no fnmatch meta)
    that is the LITERAL NAME of a tracked file at the repo root (e.g.
    `_quarto.yml`, `Makefile`, `LICENSE`). The fnmatch semantics treat a
    bare word as a literal filename; if the word matches a tracked file,
    the glob is well-formed. The check accepts these when `tracked` is
    provided (caller has done a `git ls-files` walk); without `tracked`,
    the bare word is still residue (fail-CLOSED outside a git repo).
    Empty `parts` -> empty witness (caller semantics).
    """
    if not parts:
        return []
    fnmatch_metas = set("*?[!")
    tracked_set = set(tracked) if tracked else None
    residue: list[str] = []
    for p in parts:
        if "{" in p or "}" in p:
            residue.append(p)
            continue
        # A glob contains at least one path separator OR one fnmatch meta.
        # A bare word without either is prose that fnmatch will treat as a
        # literal filename (matching only the literal string). Two cases
        # are accepted as well-formed:
        #   1. the bare word is a TRACKED FILE at the repo root (#19435) --
        #      fnmatch will match it against the literal filename.
        #   2. (n/a) the glob is genuinely unmatchable: any other bare
        #      word is residue and lifts the claim to epic-wide (#12052).
        if "/" not in p and not any(m in p for m in fnmatch_metas):
            if tracked_set is not None and p in tracked_set:
                continue
            residue.append(p)
    return residue


def _empty_scope_in(parts: list[str] | None,
                    tracked: list[str] | None) -> list[str]:
    """Return the subset of `parts` matching ZERO tracked files (#10958).

    The dead-glob witness: unlike `_unparseable_scope_in` (a parse residue),
    this requires the `git ls-files` walk, so the caller passes `tracked`
    (fetched once per check). Returns [] when `tracked` is None -- the walk
    failed (not a repo, git missing): we cannot prove deadness, so the
    fail-safe lift does NOT fire (best-effort, mirroring the lint). A
    NON-empty result means the glob locks nothing; `_filter_by_claim_scope`
    treats an ENTIRELY-dead scope as epic-wide (a broken claim is not a
    permissive claim).
    """
    if not parts or tracked is None:
        return []
    return [p for p in parts if not _glob_matches_tracked(p, tracked)]


def _claim_scope_effectively_epic_wide(ev: ClaimEvent) -> bool:
    """Return True if `ev`'s declared scope locks ZERO tracked files (#11098).

    Mirrors the #10958 fail-safe used by `_filter_by_claim_scope`: a claim
    whose `paths:` clause globs ALL fail to match any tracked file is broken,
    not permissive -- the safe hypothesis is that the lane meant something.
    An effectively-epic-wide claim intersects any override scope (epic-wide
    semantics), so the override closes it just like a plain `[CLAIMED]`
    without a `paths:` clause.

    The witness `empty_scope` is attached by `_run_check` after the tracked
    walk; reducer-direct callers (unit tests passing events straight in)
    carry no witness and the helper degrades to False -- no lift, no
    behaviour change for the unit-test paths. This is the read-side mirror
    of `_filter_by_claim_scope`'s caller-side lift (#10958 + #11098).
    """
    paths = ev.get("paths")
    if not paths:
        return False  # the no-`paths` branch is handled by the caller
    empty = ev.get("empty_scope")
    if empty is None:
        return False  # reducer-direct / no witness -> no lift
    return len(empty) >= len(paths)


def _claim_live_paths(ev: ClaimEvent) -> list[str] | None:
    """#25873 -- the LIVE paths a claim occupies, or None when it is
    effectively epic-wide (no live scope).

    A bounded claim (a `paths:` clause with at least one live glob) occupies
    exactly the files it names: it must NOT freeze the whole issue, so the
    belt serves the issue and hands the caller those paths to work outside.
    A plain `[CLAIMED]` (no `paths:`), an unparseable scope (#10597) or an
    entirely-dead non-creation scope (#10958 / #11098) has no live scope and
    is epic-wide: it keeps the fail-CLOSED block.

    This is the read-side mirror of the epic-wide lift in
    `_filter_by_claim_scope`, so the two can never disagree about which
    other-lane claims are bounded.
    """
    scope = ev.get("paths")
    if not scope:
        return None  # no `paths:` clause -> epic-wide
    if ev.get("unparseable_scope"):
        return None  # #10597 -- parse residue, not a live scope
    if _claim_scope_effectively_epic_wide(ev):
        return None  # #10958/#11098 -- every glob dead -> epic-wide
    # #26657 -- le scope VIVANT est le scope resolu : quand un glob mort a
    # ete resolu (PR ouverte, renommage, basename unique), ce sont les
    # chemins resolus que la claim verrouille -- pas le glob mort.
    live = ev.get("live_paths")
    return list(live) if live else scope


# =====================================================================
# #26657 -- l'UNIVERS des fichiers d'un scope
# =====================================================================
#
# `git ls-files` ne voit ni les fichiers d'une PR OUVERTE, ni un chemin
# RENOMME. Dans les deux cas l'organe lisait le scope comme MORT, et le
# garde-fou #10958/#11098 levait le claim en epic-wide : le claim ne
# verrouillait plus rien de reel, mais bloquait l'issue entiere (verrou
# DEAD-SCOPE).
#
# Mesure sur #20298 (15/11) : `empty_scope` non vide sur des claims
# livres, `locked: false` sur une livraison, `free_paths_size: 0`, et deux
# lanes en epic-wide sur une issue entiere alors que leurs scopes etaient
# precis et disjoints.
#
# Le correctif n'ecrit PAS la semantique du claim : il elargit l'univers
# des fichiers (arbre local + fichiers des PRs ouvertes citees) et RESOUT
# les globs dont la position vivante est PROUVEE (registre des
# renommages, basename unique). Un scope non resolvable reste mort : le
# fail-CLOSED #10958/#11098 reste intact.
#
# Le reseau reste HORS de l'organe : les fichiers des PRs sont lus par
# l'appelant et injectes (`pr_files`), comme `pr_states`. Sans injection,
# l'univers est l'arbre local -- aucun verdict ne change.

LEDGER_RELPATH = rename_ledger_io.FROZEN_RELPATH
_RENAME_LEDGER_CACHE: dict[str, dict[str, str]] = {}


def _rename_ledger_map(repo_root: str | None = None) -> dict[str, str]:
    """Le registre des renommages : `ancien` -> `nouveau`.

    #26657 -- quatre autres outils le lisent deja (`scripts/ci/
    creation_budget.py`, `scripts/notebook_tools/check_external_consumer_
    links.py`, `scripts/notebook_tools/check_subseries_descent.py`,
    `scripts/notebook_tools/generate_catalog.py`) ; l'organe de claims, lui,
    lisait un scope renomme comme MORT. Le registre est le seul temoin
    cense du deplacement : sans lui, un glob mort n'a pas de resolution.

    Depuis #30717, la lecture passe par le lecteur PARTAGE
    (`scripts/notebook_tools/rename_ledger_io.py`) : fichier gele
    `docs/reference/rename-ledger.tsv` puis `rename-ledger.d/*.tsv`. TSV
    `ancien<TAB>nouveau<TAB>date<TAB>lane`, en-tete saute. Lecture
    best-effort : registre absent ou illisible -> dict VIDE (aucune
    resolution, donc le fail-CLOSED reste).
    """
    root = os.path.abspath(repo_root or os.getcwd())
    cached = _RENAME_LEDGER_CACHE.get(root)
    if cached is not None:
        return cached
    mapping: dict[str, str] = {}
    try:
        for row in rename_ledger_io.iter_rows(root):
            if not row.ancien or not row.nouveau or row.ancien == row.nouveau:
                continue
            mapping[row.ancien] = row.nouveau
    except (OSError, ValueError):
        mapping = {}
    _RENAME_LEDGER_CACHE[root] = mapping
    return mapping


def _full_path_matches(path: str, glob: str) -> bool:
    """fnmatch sur le chemin COMPLET (jamais sur le nom de base).

    Le matcher general de l'organe teste aussi le NOM DE BASE : `*.ipynb`
    matche donc n'importe quel carnet. Pour resoudre un glob mort vers un
    chemin precis, ce comportement rendrait la resolution non bornee (le
    registre des renommages porte des centaines de `.ipynb`). Ici, seul le
    chemin complet compte.
    """
    try:
        rx = _compiled_path_pattern(glob)
    except re.error:
        return False
    return rx.match(_normcase_path(path)) is not None


def _unique_basename_path(glob: str, tracked: list[str]) -> str | None:
    """Le chemin vivant d'un glob mort, si son BASENAME est UNIQUE.

    #26657 -- version STRICTE du « did you mean » #13129 : celui-ci accepte
    2 a 5 occurrences et tranche par prefixe, ce qui n'est pas une preuve.
    Ici, une seule occurrence => le chemin est etabli ; deux ou plus =>
    aucune resolution (le fail-CLOSED reste).
    """
    if not glob or "/" not in glob:
        return None
    basename = glob.rsplit("/", 1)[-1]
    if not basename:
        return None
    matches = [t for t in tracked if t.rsplit("/", 1)[-1] == basename]
    if len(matches) != 1:
        return None
    return matches[0]


def _resolve_ledger_scope(glob: str, tracked: list[str],
                          ledger: dict[str, str]) -> list[str]:
    """Les positions vivantes des fichiers renomes que le glob designe.

    Le registre est un historique : une chaine est possible (`A` -> `B` ->
    `C`). On suit la chaine tant que le maillon suivant est connu ET suivi
    (3 sauts maximum : au-dela, on ne resout pas -- une resolution non
    prouvee vaut mieux qu'une resolution fausse).
    """
    if not ledger:
        return []
    out: list[str] = []
    for old in ledger:
        if not _full_path_matches(old, glob):
            continue
        current = old
        for _ in range(3):
            nxt = ledger.get(current)
            if not nxt:
                break
            current = nxt
        if current == old:
            continue
        if _glob_matches_tracked(current, tracked):
            out.append(current)
    return sorted(set(out))


def _resolve_in_flight_scope(glob: str, own_files: list[str]) -> list[str]:
    """Les fichiers que la PROPRE PR de la claim apporte sous ce glob.

    #26657 -- un `[DELIVERED] ... PR #N` dont le scope est le dossier que
    sa propre PR cree : ce scope est VIVANT (la tranche est livree, pas
    encore mergee). L'arbre local ne le voit pas ; la PR, si.
    """
    if not own_files:
        return []
    return sorted(f for f in own_files if _full_path_matches(f, glob))


def _resolve_dead_scope(paths: list[str], tracked: list[str],
                         universe: list[str], own_files: list[str],
                         ledger: dict[str, str]) -> tuple[list[str], list[dict]]:
    """Resout les globs morts vers des chemins VIVANTS.

    Rend `(live_paths, notes)`. `live_paths` est la liste des chemins
    effectifs que le scope verrouille ; `notes` journalise chaque resolution
    (`{glob, resolved_to, how}`), pour que la lane voie la correction a
    faire.

    `tracked` est l'arbre local, `universe` l'arbre local PLUS les fichiers
    apportes par les PRs ouvertes citees. Un glob qui matche l'arbre local
    est vivant tel quel ; un glob qui ne matche que l'univers est vivant
    par une PR en cours.

    Trois resolutions, toutes NON AMBIGUES :
      - `pr-en-cours` : les fichiers que la PROPRE PR de la claim apporte
        sous ce glob -- le scope d'un `[DELIVERED] ... PR #N` qui nomme le
        dossier cree par sa propre PR ;
      - `rename-ledger` : le glob designe un fichier renomme dont la
        position vivante est prouvee par le registre (chaine suivie,
        3 sauts maximum) ;
      - `basename-unique` : le basename du glob existe EXACTEMENT UNE fois
        dans l'arbre suivi (version stricte du « did you mean » #13129).

    Un glob que rien ne resout reste MORT : il est conserve tel quel, et le
    fail-CLOSED #10958/#11098 s'applique toujours.
    """
    live: list[str] = []
    notes: list[dict] = []
    dirs = _tracked_dirs(tracked) if tracked is not None else set()
    for part in paths:
        if _glob_matches_tracked(part, tracked):
            live.append(part)
            continue
        hit = _resolve_in_flight_scope(part, own_files)
        if hit:
            live.extend(hit)
            notes.append({"glob": part, "resolved_to": hit,
                          "how": "pr-en-cours"})
            continue
        if _glob_matches_tracked(part, universe):
            # Vivant par une PR ouverte (pas la sienne) : le glob reste le
            # perimetre, seul le temoin de mort change.
            live.append(part)
            continue
        # #26657 -- une resolution par le registre ou par le basename n'est
        # credible que si le REPERTOIRE du glob existe : un glob dont le
        # parent n'existe pas est un typo (#21431 (c)), pas un chemin
        # renomme. Sans ce garde, un scope de creation (`x/**`, `y/01.ipynb`
        # dans un dossier qui n'existe pas) serait resolu vers un fichier
        # sans rapport, et le claim cesserait de bloquer (fail-OPEN).
        parent = _glob_parent_dir(part)
        if parent and parent not in dirs:
            live.append(part)
            continue
        hit = _resolve_ledger_scope(part, tracked, ledger)
        if hit:
            live.extend(hit)
            notes.append({"glob": part, "resolved_to": hit,
                          "how": "rename-ledger"})
            continue
        cand = _unique_basename_path(part, tracked)
        if cand:
            live.append(cand)
            notes.append({"glob": part, "resolved_to": [cand],
                          "how": "basename-unique"})
            continue
        live.append(part)
    return live, notes


def _scope_in_flight(pr_files: dict[int, list[str]] | None) -> list[str]:
    """L'union des fichiers apportes par les PRs ouvertes citees."""
    if not pr_files:
        return []
    out: list[str] = []
    seen: set[str] = set()
    for files in pr_files.values():
        for f in files or []:
            if f not in seen:
                seen.add(f)
                out.append(f)
    return out


def _scope_universe(tracked: list[str] | None,
                    in_flight: list[str]) -> list[str] | None:
    """L'arbre suivi + les fichiers en cours (PRs ouvertes citees).

    L'univers remplace l'arbre local partout ou une scope est mesuree :
    c'est lui qui dit si un glob est mort. Hors PR ouverte citee,
    l'univers EST l'arbre local : aucun verdict ne change.
    """
    if tracked is None:
        return None
    if not in_flight:
        return tracked
    return _TrackedFiles(list(tracked) + list(in_flight))


def compute_active_claims(
    events: list[ClaimEvent],
    pr_states: dict[int, str] | None = None,
) -> tuple[dict, list[ClaimEvent]]:
    """Reduce a chronologically-ordered event list to active claims per lane.

    Returns `(active_by_lane, unattributed)`:
      - `active_by_lane`: {lane: ClaimEvent} for lanes whose LATEST event is an
        open (or the lane named by the latest override). Computed by walking
        events in order (caller sorts); later events overwrite earlier ones, a
        close removes the lane, and an **override** (#10223) grants the claim to
        its named lane while closing every other lane -- the only event type
        that touches more than one lane at once.
      - `unattributed`: events whose body carried a marker but no lane token --
        the tool surfaces them for manual verification, it does not guess.
        An override with no lane token is unattributed (an adjudication must
        name its beneficiary).
    """
    state: dict[str, ClaimEvent] = {}
    unattributed: list[ClaimEvent] = []
    for ev in events:
        if ev.lane is None:
            unattributed.append(ev)
            continue
        if ev.is_override:
            # Coordinator adjudication (#10223): grant to this lane. The
            # optional `paths:` clause (#10342, #10505) BOUNDS the "close
            # others" effect to the override's scope instead of closing every
            # other lane unconditionally. An unscoped override keeps the legacy
            # epic-wide semantics (closes all). A scoped override closes every
            # claim that does NOT survive its scope test -- the same test as
            # `_filter_by_claim_scope`: a claim is epic-wide (intersects any
            # override scope, hence closed) if it carries no `paths:` clause
            # OR every declared glob fails to match any tracked file (the
            # `empty_scope` witness attached by `_run_check`, #10958). A
            # scoped claim with at least one live glob stays scoped and is
            # closed iff its live paths intersect the override's. The symmetry
            # with `_filter_by_claim_scope` is deliberate: disjointness must
            # require BOTH sides to declare a LIVE scope, at the reducer just
            # as at the filter. (#11098 -- the reducer previously ignored
            # `empty_scope` entirely, leaving a clause-but-dead claim
            # uncloseable by any scoped override; the only escape was an
            # epic-wide override, which swept legitimate scoped claims of
            # sibling lanes along with the broken one.)
            # Later events (open/close) still apply on top in walk order.
            scope = ev.get("paths")
            if not scope:
                state = {ev.lane: ev}
            else:
                state = {
                    ln: e for ln, e in state.items()
                    if ln == ev.lane
                    or (
                        # scoped claim with at least one live glob AND
                        # disjoint from the override's scope -> keep.
                        # _scopes_intersect (not _path_matches_any): the
                        # operand order of the old read was inverted when the
                        # override's scope carried a joker, so a concrete
                        # claim it covered was never closed (#12656).
                        e.get("paths") is not None
                        and not _claim_scope_effectively_epic_wide(e)
                        and not _scopes_intersect(scope, e.get("paths") or [])
                    )
                }
                state[ev.lane] = ev
        elif ev.is_open:
            state[ev.lane] = ev
        elif ev.is_delivered:
            # #12386 -- v2 conditional gate. `is_delivered` already separated
            # `[DELIVERED]` from `[RELEASED]` (close markers in v1); v2 keeps
            # the close behaviour for two of the three branches (CLOSED /
            # lookup-failed) and re-marks the event as `open` for OPEN / MERGED.
            # `locked: True` on the MERGED branch is the cross-check the
            # #10223 `[OVERRIDE]` machinery can read to refuse a plain
            # re-claim (the override branch in `_run_check` honours it).
            v2_action = _resolve_delivered_v2(ev, pr_states)
            if v2_action == "open":
                state[ev.lane] = ev
            elif v2_action == "open_locked":
                ev["locked"] = True
                state[ev.lane] = ev
            else:  # "close" -- legacy v1 behaviour preserved on this branch
                state.pop(ev.lane, None)
        else:
            state.pop(ev.lane, None)
    return state, unattributed


# --- gh plumbing -------------------------------------------------------------

def _repo_slug() -> str:
    """Slug `owner/repo` depuis le remote `origin` -- local, hors transport.

    #17038 -- le repli REST a besoin du slug explicite (`gh api repos/...`),
    la ou `gh issue view` l'infere du cwd. Le resoudre par git local evite
    d'appeler un transport *pour* pouvoir appeler l'autre : sous panne GraphQL,
    `gh repo view --json nameWithOwner` serait mort aussi.
    """
    proc = subprocess.run(
        ["git", "remote", "get-url", "origin"],
        capture_output=True, text=True, shell=False, encoding="utf-8",
        errors="replace",
    )
    url = proc.stdout.strip() if proc.returncode == 0 else ""
    # git@github.com:owner/repo.git OU https://github.com/owner/repo.git
    # (+ variantes .git/ slash final) : le slug est les DEUX derniers
    # segments de chemin, sans suffixe .git.
    m = re.search(r"[:/]([^/:]+/[^/]+?)(?:\.git)?/?$", url) if url else None
    if not m:
        raise RuntimeError(
            f"slug de repo illisible depuis origin ({url!r}) -- "
            f"repli REST impossible"
        )
    return m.group(1)


def _rest_issue_payload(issue: str, repo: str | None = None) -> dict:
    """Meme forme que `_gh_issue_comments`, lue par REST (`gh api`).

    #17038 -- `gh issue view` passe par GraphQL ; `gh api repos/...` passe par
    REST, et leurs quotas sont DISTINCTS. Sous 403 secondary rate-limit du
    bucket GraphQL, cette voie sert le meme contenu. Reutilisee par la sonde
    de tete du picker (`latest_claim_stamp`) : une seule implementation du
    mapping REST -> forme `gh issue view --json`.

    Cartographie des champs : le parser (`_parse_claim_events`) lit
    `body`, `author.login`, `createdAt`, `url` ; REST rend `body`,
    `user.login`, `created_at`, `html_url`. `--paginate` couvre les fils
    longs, comme `--json comments` le fait cote GraphQL.

    ``repo`` -- slug `owner/repo` explicite (reserve NanoClaw du 2026-10-10
    sur #20248). Les deux transports d'un meme appelant doivent viser le MEME
    depot : le picker passe `--repo REPO` sur sa voie GraphQL, donc son repli
    REST doit recevoir le meme slug. Sans cet argument le slug est infere du
    remote `origin` du **cwd** (`_repo_slug`), ce qui sert silencieusement les
    claims d'un autre depot quand le picker tourne depuis un worktree ou un
    clone etranger -- la panne serait alors un mauvais verdict, pas une absence
    de verdict. Les appelants qui n'epinglent pas de cible (la CLI de
    `check_lane_claim`, dont la voie GraphQL inferre aussi le slug du cwd)
    gardent le defaut, et restent donc coherents entre leurs deux transports.
    """
    slug = repo or _repo_slug()
    def _api(path: str, paginate: bool = False) -> object:
        cmd = ["gh", "api"]
        if paginate:
            # Flag CLI de gh : pagination cote client, pages concatenees.
            cmd.append("--paginate")
        cmd.append(f"repos/{slug}/{path}")
        # LECTURE (#17437) : seau de l'App de la lane.
        proc = subprocess.run(
            cmd,
            capture_output=True, text=True, shell=False,
            encoding="utf-8", errors="replace", env=_read_env(),
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"gh api {path} failed (exit {proc.returncode}): "
                f"{proc.stderr.strip()}"
            )
        return json.loads(proc.stdout)

    core = _api(f"issues/{issue}")
    if not isinstance(core, dict):
        raise RuntimeError(f"gh api issues/{issue}: payload inattendu")
    raw_comments = _api(f"issues/{issue}/comments?per_page=100", paginate=True)
    if not isinstance(raw_comments, list):
        raise RuntimeError(
            f"gh api issues/{issue}/comments: payload inattendu")
    comments = [
        {
            "body": c.get("body") or "",
            "createdAt": c.get("created_at"),
            "author": {"login": (c.get("user") or {}).get("login")},
            "url": c.get("html_url"),
        }
        for c in raw_comments
        if isinstance(c, dict)
    ]
    return {
        "number": core.get("number"),
        "title": core.get("title") or "",
        # #22500 point 3 -- meme champ que la voie GraphQL : `parent_refs`
        # (picker) lit le lien `Part of #N` dans le corps de l'issue.
        "body": core.get("body") or "",
        "labels": [
            {"name": (lb or {}).get("name")}
            for lb in core.get("labels") or []
            if isinstance(lb, dict)
        ],
        "comments": comments,
    }


# --- #22630 : seam d'instantane local ------------------------------------------
#
# L'instantane (`scripts/coordination/gh_snapshot.py`) remplace le TRANSPORT
# des lectures GitHub, pas leur semantique : le code de reduction reste le
# meme, seule la source des payloads change. C'est ce qui rend la sortie
# identique entre l'ancienne voie (sous-processus + `gh issue view`) et la
# nouvelle (instantane + calcul en processus).
#
# Le seam est OPT-IN : sans instantane installe, le module lit GitHub
# exactement comme avant. Aucun comportement par defaut n'est modifie.

_SNAPSHOT: dict | None = None


def set_snapshot(snapshot: dict | None) -> None:
    """Installe (ou retire) l'instantane local lu par ce module.

    `snapshot` porte la cle `issues` et, en option, la cle `prs` (numero ->
    etat de la PR). Deux formes sont servies pour `issues` (#22684) : le
    payload complet par numero (forme `gh issue view --json
    number,title,labels,comments`, cle `comments` incluse), ou la forme
    **separee** de `gh_snapshot` (metadonnees dans `issues[n]`,
    commentaires dans `comments[n]`) -- fusionnes a la lecture. Sans
    instantane, ce module lit GitHub comme avant.
    """
    global _SNAPSHOT
    _SNAPSHOT = snapshot if isinstance(snapshot, dict) else None


def _snapshot_comments_list(issue: str) -> list | None:
    """Liste de commentaires `comments[issue]` de l'instantane, ou None."""
    if not _SNAPSHOT:
        return None
    comments = _SNAPSHOT.get("comments") or {}
    entry = comments.get(str(issue))
    if entry is None:
        try:
            entry = comments.get(int(issue))
        except (TypeError, ValueError):
            entry = None
    return entry if isinstance(entry, list) else None


def _snapshot_issue_payload(issue: str) -> dict | None:
    """Payload d'issue servi par l'instantane, ou None s'il n'y en a pas.

    Deux formes d'instantane sont servies -- toutes deux produites en
    production :

    - forme **fusionnee** : l'entree `issues[n]` porte elle-meme sa cle
      `comments` (forme `gh issue view --json number,title,labels,comments`,
      celle des payloads injectes directement). Servie telle quelle.
    - forme **separee** : `issues[n]` ne porte que les metadonnees et les
      commentaires vivent dans `comments[n]` -- la forme que fabrique
      `gh_snapshot.ensure_issue_payloads` (deux fichiers disque). Les
      commentaires sont fusionnes dans une COPIE servie au reducteur.

    #22684 -- sans cette fusion, la voie en processus servait l'entree
    telle quelle : `_sort_events` lisait `payload.get("comments", [])`,
    voyait zero evenement et rendait FREE pour TOUTE issue, meme claimee
    par une autre lane (review ai-01 2026-10-27T04:38Z). Une entree sans
    cle `comments` ET sans liste dans `comments[n]` n'est PAS servie :
    l'instantane n'etablit pas l'absence de commentaires, et le lecteur
    retombe sur la voie reseau (fail-closed) plutot que de fabriquer un
    FREE de zero lu.
    """
    if not _SNAPSHOT:
        return None
    issues = _SNAPSHOT.get("issues") or {}
    entry = issues.get(str(issue))
    if entry is None:
        try:
            entry = issues.get(int(issue))
        except (TypeError, ValueError):
            entry = None
    if not isinstance(entry, dict):
        return None
    if "comments" in entry:
        return entry
    comments = _snapshot_comments_list(issue)
    if comments is None:
        return None
    payload = dict(entry)
    payload["comments"] = comments
    return payload


def _snapshot_pr_state(pr_ref: int) -> str | None:
    """Etat d'une PR servi par l'instantane, ou None s'il n'y en a pas."""
    if not _SNAPSHOT:
        return None
    prs = _SNAPSHOT.get("prs") or {}
    entry = prs.get(str(pr_ref))
    if entry is None:
        try:
            entry = prs.get(int(pr_ref))
        except (TypeError, ValueError):
            entry = None
    if isinstance(entry, dict):
        state = entry.get("state")
        return state if isinstance(state, str) else None
    if isinstance(entry, str):
        return entry
    return None


def _gh_issue_comments(issue: str) -> dict:
    """Fetch issue metadata + comments as JSON via `gh`. Raises on failure.

    #17038 -- deux transports, un seul contrat. GraphQL d'abord (chemin
    historique) ; s'il tombe, bascule REST en NOMMANT le transport. Si les
    deux tombent, l'erreur nomme les DEUX : une lecture morte ne doit jamais
    se confondre avec un verdict lu (le message porte ``NON MESURABLE``,
    vocabulaire distinct de tout verdict de claim -- le picker propage cette
    distinction jusqu'au bandeau du tapis).
    """
    # #22630 -- l'instantane local remplace la LECTURE, pas la semantique :
    # le payload rendu a la forme attendue (`number`, `title`, `labels`,
    # `comments`), et tout le reste du module s'execute a l'identique.
    snapshot_payload = _snapshot_issue_payload(issue)
    if snapshot_payload is not None:
        return snapshot_payload
    # LECTURE (#17437) : seau de l'App de la lane.
    proc = subprocess.run(
        [
            "gh", "issue", "view", str(issue),
            # #12156 -- `labels` added so the umbrella classifier
            # (`_is_umbrella_issue`) can read the canonical `EPIC` label the
            # picker hydrates from. The label-route is the authoritative one;
            # the title-route stays a fallback for the historic pre-label
            # inventory.
            # #22500 point 3 -- `body` added for the SAME reason: `parent_refs`
            # (picker, l. 5904) reads the `Part of #N` link in the body. Asking
            # for the field costs no extra request (same GraphQL query), and
            # the plafond would otherwise need a second read of the very issue
            # we already have.
            "--json", "number,title,labels,body,comments",
        ],
        # #12811 -- gh emits UTF-8; text=True alone decodes with the Windows
        # locale (cp1252), which raises UnicodeDecodeError on issue bodies
        # carrying bytes at cp1252-undefined positions (0x81/0x8D/0x8F/0x90/
        # 0x9D -- common in the UTF-8 of ICT symbols) and kills the guard.
        capture_output=True, text=True, shell=False, env=_read_env(),
        encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        graphql_err = proc.stderr.strip().splitlines()[0][:120] if proc.stderr.strip() else f"exit {proc.returncode}"
        print(
            f"[TRANSPORT] gh issue view (GraphQL) indisponible ({graphql_err})"
            f" -- bascule REST, quota distinct.",
            file=sys.stderr,
        )
        try:
            return _rest_issue_payload(issue)
        except Exception as rest_exc:  # noqa: BLE001 - on nomme les deux morts
            raise RuntimeError(
                f"gh issue view {issue}: GraphQL puis REST tous deux tombes "
                f"(GraphQL: {graphql_err} ; REST: {rest_exc}) -- claim NON "
                f"MESURABLE, ce n'est pas un verdict libre"
            ) from rest_exc
    return json.loads(proc.stdout)


def _sort_events(payload: dict,
                 tracked: list[str] | None = None) -> list[ClaimEvent]:
    """Parse + chronologically sort claim events from a `gh issue view` payload.

    Uses `_parse_claim_events` -- one event per marker line (#10881) -- so a
    comment carrying markers for several lanes reduces correctly instead of
    collapsing to a single (mis-attributed) event. Events from the same comment
    share the server `createdAt`; the stable sort preserves their in-comment
    marker order, so the walk-order reducer sees `[CLAIMED] X\n[DONE] X` as
    open-then-close (final state inactive), exactly as before.

    `tracked` is forwarded to each `_parse_claim_events` so a bare word that
    is a tracked filename at the repo root (#19435) is accepted as a valid
    glob. Without `tracked` (e.g. --from-json offline mode), the legacy
    fail-CLOSED behaviour holds: bare words remain residue.
    """
    events = [
        ev
        for c in payload.get("comments", [])
        for ev in _parse_claim_events(c, tracked=tracked)
    ]
    # Server createdAt, ISO 8601 UTC -> lexicographic order == chronological.
    events.sort(key=lambda e: e.created_at or "")
    return events


# #12386 -- PR-state lookup for the `[DELIVERED]` v2 conditional reducer.
#
# A `[DELIVERED] lane X -- PR #N` carries a PR reference, and the v2 conditional
# gate binds the marker's effective action to the LIVE PR state:
#
#   - PR OPEN       -> DELIVERED is re-marked as `action: open` (the substance
#                      is in flight; the lane stays blocked). A second lane
#                      arriving at this issue MUST NOT re-claim -- this closes
#                      the 10 h 24 window measured on #12213 where the deliverer
#                      released the lock and another lane re-shipped the same work.
#   - PR MERGED      -> DELIVERED is re-marked as `action: open` AND the event
#                      carries `locked: True`. Re-claiming demands a written
#                      `[OVERRIDE]` from a coordinator; the substance has been
#                      accepted by main and the issue is considered resolved.
#   - PR CLOSED (not merged) -> legacy v1 behaviour: DELIVERED pops the lane.
#                      The attempt failed, the lane is free.
#
# The reducer was deliberately built without side effects (#12320 in the v1
# docstring: "the fetch itself (state of PR N) is left to consumers: the
# reducer stays pure"). v2 walks that line by passing an injected `pr_states`
# map (testability + opt-out) -- the default path reads from `gh` lazily, only
# for `[DELIVERED]` events that carry a `pr_ref`. Callers that already know the
# state (replay of an audit log, an offline test) can pass the map directly.
#
# Failures are surfaced as `pr_state: None` (the reducer falls back to legacy
# v1 close-on-DELIVERED). The previous v1 semantics are PRESERVED on a fetch
# failure -- an unreachable `gh` MUST NOT cause a `[DELIVERED]` to suddenly
# start blocking. The failure is visible in `delivered_claims_failed` so an
# operator can see which lookups were silently degraded.
#
# #13336 -- that fail-open is now scoped to TRANSIENT failures only. A gh
# schema break (`Unknown JSON field`) is PERMANENT: while it lasts, every
# lookup returns None and the v2 gate degenerates to v1 wholesale -- the
# exact silence that let #13216 be written twice (both lanes passed their
# guard, the signal was `null`). A permanent failure keeps the claim
# BLOCKING (fail-CLOSED, the organ's default posture); a network/auth
# hiccup keeps the documented fail-open.
_PR_STATE_CACHE: dict[int, tuple[str | None, str | None]] = {}
# value shape: (pr_state, error_message) where pr_state in
# {"OPEN","MERGED","CLOSED",None} and error_message is None on success.

# #13336 -- environmental failures (network, auth, gh binary absent) are
# transient: retryable, orthogonal to the claim protocol, and the documented
# fail-open applies. Everything else (schema break, non-JSON, unexpected
# payload, PR not found) is permanent for the lifetime of the process.
_TRANSIENT_ERROR_MARKERS = (
    "timed out", "timeout", "could not resolve host", "connection",
    "dial tcp", "temporary failure", "network", "rate limit",
    "http 429", "http 5", "502", "503", "504",
    "gh auth", "not logged in", "authentication required",
    "gh exec failed",
)


def _is_transient_error(err: str | None) -> bool:
    """#13336 -- True when a `_fetch_pr_state` error is environmental."""
    if not err:
        return False
    e = err.lower()
    return any(m in e for m in _TRANSIENT_ERROR_MARKERS)


def _prefetch_pr_states(pr_refs: list[int]) -> dict[int, str]:
    """Etats de PR pour plusieurs PRs, en UN appel GraphQL.

    #22983 -- le lecteur lisait l'etat de chaque PR livree par son propre
    `gh pr view` : mesure du 2026-11-05 (profil sur la voie en
    processus, 40 numeros), **17 appels seriels pour 9,6 s**, soit la
    moitie du cout du batch. Une seule requete GraphQL rend le meme
    etat pour toute la fenetre.

    Rend les etats **lus** (`OPEN` / `CLOSED` / `MERGED`). Une PR que
    GraphQL ne rend pas (inconnue, noeud muet) est ABSENTE du resultat :
    elle part alors sur son chemin historique (`gh pr view`), et le
    fail-CLOSED de #13336 reste valable.

    En cas d'echec du transport, rend un dict VIDE : le caller ne verse
    rien dans le cache, et le lecteur lit chaque PR comme avant.
    """
    wanted = [n for n in dict.fromkeys(pr_refs) if n > 0]
    if len(wanted) < 2:
        # Un seul numero : l'appel unitaire est plus simple et evite un
        # aller-retour GraphQL pour une seule PR.
        return {}
    try:
        slug = _repo_slug()
    except RuntimeError:
        return {}
    owner, name = slug.split("/", 1)
    # Une requete par lot de 50 alias -- au-dela, la requete devient
    # enorme et le parse JSON lent. Un lot non couvert rend un dict
    # VIDE pour ce lot (les PRs du lot restent au chemin historique).
    states: dict[int, str] = {}
    for start in range(0, len(wanted), 50):
        chunk = wanted[start:start + 50]
        # Alias par PR : `p0: pullRequest(number: 123) { ... }`. Un alias
        # evite le calcul du node id global (base64 du type et du
        # numero), qui depend du depot et evolue avec l'API.
        parts = []
        for i, number in enumerate(chunk):
            parts.append(
                f'p{i}: pullRequest(number: {number}) '
                f'{{ number state mergedAt }}'
            )
        query = ("query($owner:String!,$name:String!){"
                 "repository(owner:$owner,name:$name){" + " ".join(parts) + "}}")
        try:
            payload = _gh_graphql(query, {"owner": owner, "name": name})
        except Exception:  # noqa: BLE001 - le repli unitaire reste valable
            continue
        data = ((payload or {}).get("data") or {}).get("repository") or {}
        for i, number in enumerate(chunk):
            node = data.get(f"p{i}")
            if not isinstance(node, dict):
                # PR non rendue (inconnue, noeud muet) : elle reste au
                # chemin historique.
                continue
            # Meme traduction que `_fetch_pr_state` : `mergedAt` non nul
            # => MERGED, sinon l'etat GraphQL.
            if node.get("mergedAt") is not None or node.get("state") == "MERGED":
                states[number] = "MERGED"
            elif node.get("state") == "CLOSED":
                states[number] = "CLOSED"
            elif node.get("state") == "OPEN":
                states[number] = "OPEN"
    return states


# #26657 -- les FICHIERS des PRs ouvertes citees par les marqueurs.
#
# Une PR ouverte APPORTE des fichiers que l'arbre local ne contient pas :
# le scope d'un `[DELIVERED] ... PR #N` qui nomme le dossier cree par sa
# propre PR est vivant, meme si `git ls-files` ne le voit pas. Sans cette
# lecture, l'organe lisait ce scope comme MORT et levait le claim en
# epic-wide (verrou DEAD-SCOPE, mesure sur #20298).
#
# Le reseau reste HORS de l'organe : ces lectures sont faites par
# l'appelant et injectees dans `_run_check(pr_files=...)`, comme
# `pr_states`. Sans injection, aucun verdict ne change.
_PR_FILES_CACHE: dict[int, list[str] | None] = {}


def _fetch_pr_files(pr_ref: int) -> list[str] | None:
    """Les fichiers modifies par la PR `pr_ref` (None si la lecture echoue).

    Best-effort : None = « fichiers inconnus », donc le scope reste tel que
    l'arbre local le voyait (fail-CLOSED). Le cache evite deux lectures de
    la meme PR dans un meme processus.
    """
    if pr_ref in _PR_FILES_CACHE:
        return _PR_FILES_CACHE[pr_ref]
    files: list[str] | None = None
    try:
        # LECTURE (#17437) : seau de l'App de la lane.
        proc = subprocess.run(
            ["gh", "pr", "view", str(pr_ref), "--json", "files"],
            capture_output=True, text=True, shell=False,
            encoding="utf-8", errors="replace", env=_read_env(),  # #12811
        )
        if proc.returncode == 0:
            payload = json.loads(proc.stdout)
            files = [f.get("path") for f in (payload.get("files") or [])
                     if f.get("path")]
    except Exception:  # noqa: BLE001 - l'echec degrade en « inconnu »
        files = None
    _PR_FILES_CACHE[pr_ref] = files
    return files


def _prefetch_pr_files(pr_refs: list[int]) -> dict[int, list[str]]:
    """Fichiers de plusieurs PRs, en UN appel GraphQL.

    #22983 a mesure le cout du lecteur d'etats (17 appels seriels, 9,6 s
    pour 40 numeros) ; la meme economies vaut pour les fichiers : une
    issue comme #20298 cite 18 livraisons, dont 8 PRs ouvertes. Un lot de
    50 alias couvre la fenetre.

    Une PR que GraphQL ne rend pas reste sur le chemin unitaire
    (`_fetch_pr_files`) ; le cache reste la source de verite.
    """
    wanted = [n for n in dict.fromkeys(pr_refs) if n > 0]
    if len(wanted) < 2:
        return {}
    try:
        slug = _repo_slug()
    except RuntimeError:
        return {}
    owner, name = slug.split("/", 1)
    files_by_pr: dict[int, list[str]] = {}
    for start in range(0, len(wanted), 50):
        chunk = wanted[start:start + 50]
        parts = []
        for i, number in enumerate(chunk):
            parts.append(
                f"p{i}: pullRequest(number: {number}) "
                f"{{ files(first: 100) {{ nodes {{ path }} }} }}"
            )
        query = ("query($owner:String!,$name:String!){"
                 "repository(owner:$owner,name:$name){" + " ".join(parts) + "}}")
        try:
            payload = _gh_graphql(query, {"owner": owner, "name": name})
        except Exception:  # noqa: BLE001 - le repli unitaire reste valable
            continue
        data = ((payload or {}).get("data") or {}).get("repository") or {}
        for i, number in enumerate(chunk):
            node = data.get(f"p{i}")
            if not isinstance(node, dict):
                continue
            nodes = ((node.get("files") or {}).get("nodes") or [])
            paths = [n.get("path") for n in nodes
                     if isinstance(n, dict) and n.get("path")]
            if paths:
                files_by_pr[number] = paths
    return files_by_pr


def _scope_pr_files(pr_refs: list[int]) -> dict[int, list[str]]:
    """Les fichiers des PRs OUVERTES citees (`pr_ref` -> chemins).

    Seule une PR OUVERTE apporte des fichiers : une PR mergee a depose les
    siens sur `main` (l'arbre local les voit), une PR fermee sans merge
    n'apporte rien. Les etats sont lus par le cache des etats (deja
    peuple par `_prefetch_pr_states`), sinon par `_fetch_pr_state`.
    """
    if not pr_refs:
        return {}
    # Les etats : un lot GraphQL quand plusieurs PRs sont citees (le
    # chemin unitaire `gh pr view` par PR est le repli).
    missing_states = [r for r in dict.fromkeys(pr_refs)
                       if r > 0 and r not in _PR_STATE_CACHE]
    if len(missing_states) >= 2:
        for ref, state in _prefetch_pr_states(missing_states).items():
            _PR_STATE_CACHE.setdefault(ref, (state, None))
    open_refs: list[int] = []
    for ref in dict.fromkeys(pr_refs):
        if ref <= 0:
            continue
        state = _PR_STATE_CACHE.get(ref, (None, None))[0]
        if state is None:
            state, _err = _fetch_pr_state(ref)
        if state == "OPEN":
            open_refs.append(ref)
    if not open_refs:
        return {}
    missing = [r for r in open_refs if r not in _PR_FILES_CACHE]
    if len(missing) >= 2:
        for ref, files in _prefetch_pr_files(missing).items():
            _PR_FILES_CACHE.setdefault(ref, files)
    out: dict[int, list[str]] = {}
    for ref in open_refs:
        files = _fetch_pr_files(ref)
        if files:
            out[ref] = files
    return out


def _delivered_pr_refs_in_payload(payload: dict) -> list[int]:
    """Numeros de PR cites par les marqueurs `[DELIVERED]` d'un payload.

    Meme lecture que `_collect_delivered_pr_refs` (fenetre), mais sur un
    payload deja servi : aucune lecture reseau propre.
    """
    refs: list[int] = []
    for comment in (payload or {}).get("comments") or []:
        body = comment.get("body") or ""
        if "[DELIVERED]" not in body:
            continue
        for line in body.splitlines():
            if "[DELIVERED]" not in line:
                continue
            ref = _extract_delivered_pr_ref(line)
            if ref and ref not in refs:
                refs.append(ref)
    return refs


def _fetch_pr_state(pr_ref: int) -> tuple[str | None, str | None]:
    """Return (pr_state, error) for a PR number, with a per-process cache.

    `pr_state` is one of:
      - "OPEN"    : the PR is still mergeable / not yet closed or merged
      - "CLOSED"  : closed WITHOUT being merged
      - "MERGED"  : closed AND merged (the substance reached main)
      - None      : the lookup failed (no network, gh error, PR not found)

    `error` is a short string on failure, None on success. The cache prevents
    repeated `gh pr view` calls when a single check visit processes several
    DELIVERED events on the same PR (rare but seen on audit issues with
    multiple deliveries from different lanes).

    The function is NOT called from the parser: parse_claim_event stays pure,
    per the #12320 contract. The reducer (`compute_active_claims`) is the only
    caller, and only for events that already have `pr_ref != None`.
    """
    # #22630 -- l'instantane local peut porter l'etat de la PR : la lecture
    # REST la remplace, la semantique (OPEN/CLOSED/MERGED) reste celle du
    # reducteur.
    snap_state = _snapshot_pr_state(pr_ref)
    if snap_state is not None:
        result = (snap_state, None)
        _PR_STATE_CACHE[pr_ref] = result
        return result
    if pr_ref in _PR_STATE_CACHE:
        return _PR_STATE_CACHE[pr_ref]
    try:
        # LECTURE (#17437) : seau de l'App de la lane.
        proc = subprocess.run(
            [
                "gh", "pr", "view", str(pr_ref),
                "--json", "state,mergedAt",
            ],
            capture_output=True, text=True, shell=False, env=_read_env(),
            encoding="utf-8", errors="replace",  # #12811
        )
    except Exception as exc:  # pragma: no cover -- defensive
        result = (None, f"gh exec failed: {exc}")
        _PR_STATE_CACHE[pr_ref] = result
        return result
    if proc.returncode != 0:
        result = (None, f"gh pr view {pr_ref} exit {proc.returncode}: {proc.stderr.strip()[:200]}")
        _PR_STATE_CACHE[pr_ref] = result
        return result
    try:
        d = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        result = (None, f"gh pr view {pr_ref} non-JSON: {exc}")
        _PR_STATE_CACHE[pr_ref] = result
        return result
    # GH field model (#13336): `state` in {OPEN, CLOSED, MERGED}, `mergedAt`
    # is an ISO timestamp (null until merged). The bool field `merged` was
    # REMOVED from `gh pr view --json` (gh 2.83+): querying it exits 1 on the
    # WHOLE request, which made every lookup fail and silently reverted the
    # reducer to v1 (every [DELIVERED] released its claim, #13216 duplicated).
    # When `state == "MERGED"`, the reducer treats the substance as locked --
    # the PR reached main. A non-null `mergedAt` alone also locks, defence in
    # depth against a raced `state`.
    if d.get("mergedAt") is not None or d.get("state") == "MERGED":
        result = ("MERGED", None)
    elif d.get("state") == "CLOSED":
        result = ("CLOSED", None)
    elif d.get("state") == "OPEN":
        result = ("OPEN", None)
    else:
        result = (None, f"unexpected gh state payload: {d!r}")
    _PR_STATE_CACHE[pr_ref] = result
    return result


def _resolve_delivered_v2(
    ev: ClaimEvent,
    pr_states: dict[int, str] | None,
) -> str:
    """Compute the effective action for a `[DELIVERED]` event under the v2 semantics.

    Returns one of:
      - "open"          : the PR is OPEN; the substance is in flight; the lane
                          MUST stay blocked. Equivalent to re-marking the event
                          as a `[CLAIMED]`.
      - "open_locked"   : the PR is MERGED; the substance has been accepted;
                          the lane MUST stay blocked AND cannot be re-claimed
                          without a coordinator `[OVERRIDE]`.
      - "close"         : the PR is CLOSED without merge, OR the PR state could
                          not be resolved, OR the event carries no `pr_ref`.
                          Equivalent to legacy v1 behaviour (lane pops from state).

    Side effect (#12386, JSON summary): when a `pr_ref` is present, the resolved
    state is attached to the event as `ev["pr_state"]` so the JSON summary can
    surface it to consumers (the `delivered_claims_pr_states` map and the
    per-active-claim `pr_state` field both read this attribute). On a
    `pr_ref is None` event, no `pr_state` is attached -- the legacy v1 path
    is unchanged for unreferenced deliveries.

    `pr_states` is an optional injection map (testable): if supplied, the
    reducer does NOT call `gh`. If absent or the pr_ref is unknown to the map,
    the reducer calls `gh pr view` via `_fetch_pr_state`. The map and the live
    fetch are mutually exclusive -- a test that provides the map can run
    offline, an end-to-end test can omit it.
    """
    pr_ref = ev.get("pr_ref")
    if pr_ref is None:
        return "close"  # legacy: a DELIVERED without a PR ref is a close
    if pr_states is not None:
        st = pr_states.get(pr_ref)
        err = None
    else:
        st, err = _fetch_pr_state(pr_ref)
    # Attach the resolved state to the event for the JSON summary. On a None
    # state (lookup failed) we still attach None so the consumer sees that we
    # TRIED -- the absence of the key would otherwise be indistinguishable from
    # a non-DELIVERED event.
    ev["pr_state"] = st
    if st == "OPEN":
        return "open"
    if st == "MERGED":
        return "open_locked"
    if (st is None and pr_states is None
            and err is not None and not _is_transient_error(err)):
        # #13336 -- PERMANENT lookup failure (gh schema break, non-JSON
        # payload, PR not found): fail-CLOSED. Releasing the claim here is
        # what silently reverted v2 to v1 while the `merged` field was dead
        # (#13216: the same 49 lines written twice, both guards CLEAR).
        # The lane keeps its lock until a human or a working gh resolves it.
        ev["pr_state_error"] = err
        return "open"
    return "close"


def _issue_comment_count(issue: str, repo: str | None = None) -> int:
    """Nombre de commentaires de l'issue, mesure NEUVE (#22758).

    L'instantane (#22630) sert la LECTURE d'un verdict de claim. Une
    verification d'ecriture qui le consulterait comparerait l'etat d'avant a
    lui-meme et validerait une ecriture qui n'a pas eu lieu : d'ou une mesure
    hors cache, REST d'abord (quota distinct du GraphQL qui porte l'ecriture),
    GraphQL non cache ensuite.

    Les deux transports morts -> `RuntimeError`, jamais un compte invente :
    un appelant qui ne peut pas compter ne peut pas constater un succes.
    """
    slug = repo or _repo_slug()
    # LECTURE (#17437) : seau de l'App de la lane, sur les deux transports.
    proc = subprocess.run(
        ["gh", "api", f"repos/{slug}/issues/{issue}", "--jq", ".comments"],
        capture_output=True, text=True, shell=False,
        encoding="utf-8", errors="replace", env=_read_env(),
    )
    if proc.returncode == 0:
        try:
            return int((proc.stdout or "").strip())
        except ValueError:
            rest_err = f"valeur illisible {proc.stdout.strip()[:40]!r}"
    else:
        rest_err = (
            (proc.stderr.strip().splitlines() or [f"exit {proc.returncode}"])[0][:120]
        )
        print(
            f"[TRANSPORT] comptage REST indisponible ({rest_err})"
            f" -- bascule GraphQL non cache.",
            file=sys.stderr,
        )
    cmd = ["gh", "issue", "view", str(issue), "--json", "comments"]
    if repo:
        # Meme depot sur les deux transports (reserve #20248) : sans ce
        # `--repo`, la voie GraphQL infererait le slug du cwd et pourrait
        # compter les commentaires d'un autre depot.
        cmd[3:3] = ["--repo", repo]
    proc = subprocess.run(
        cmd,
        capture_output=True, text=True, shell=False,
        encoding="utf-8", errors="replace", env=_read_env(),
    )
    if proc.returncode == 0:
        try:
            payload = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            raise RuntimeError(
                f"comptage des commentaires de #{issue} : GraphQL rendu "
                f"illisible ({exc})"
            ) from exc
        return len(payload.get("comments") or [])
    gql_err = (proc.stderr.strip().splitlines() or [f"exit {proc.returncode}"])[0][:120]
    raise RuntimeError(
        f"comptage des commentaires de #{issue} : REST puis GraphQL tous deux "
        f"tombes (REST: {rest_err} ; GraphQL: {gql_err}) -- ecriture NON "
        f"VERIFIABLE, ce n'est pas un succes"
    )


def _post_comment_rest(issue: str, body: str, repo: str | None = None) -> None:
    """Ecriture de repli par REST (`gh api ... --input`), quota distinct (#22758).

    La LECTURE basculait deja en REST sous panne GraphQL (#17038) ; l'ECRITURE
    ne le faisait pas, donc un quota GraphQL epuise rendait toute claim
    impossible. `--input` porte le JSON complet (`{"body": ...}`) : c'est la
    forme sure de gh-posting-hygiene, jamais `-f body=@fichier` qui publie le
    chemin au lieu du corps.
    """
    slug = repo or _repo_slug()
    with tempfile.NamedTemporaryFile(
        "w", suffix=".json", delete=False, encoding="utf-8"
    ) as fh:
        json.dump({"body": body}, fh)
        payload_path = fh.name
    try:
        # ECRITURE (#17437) : jeton du compte, jamais celui de l'App.
        proc = subprocess.run(
            [
                "gh", "api", f"repos/{slug}/issues/{issue}/comments",
                "--method", "POST", "--input", payload_path,
            ],
            capture_output=True, text=True, shell=False,
            encoding="utf-8", errors="replace", env=_write_env(),
        )
    finally:
        Path(payload_path).unlink(missing_ok=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh api issues/{issue}/comments (REST) failed "
            f"(exit {proc.returncode}): {proc.stderr.strip()[:200]}"
        )


def _post_comment(issue: str, body: str, repo: str | None = None) -> None:
    """Poste un commentaire et CONSTATE qu'il existe (#22758).

    Trois garanties, dans cet ordre :

    1. **comptage AVANT** par une mesure neuve (jamais l'instantane) -- sans
       etat de reference, un compte d'apres ne prouve rien ;
    2. **GraphQL d'abord, puis bascule REST de l'ECRITURE** en nommant le
       transport, comme la lecture le fait depuis #17038 ;
    3. **comptage APRES** : le nombre doit avoir augmente d'exactement un.
       Sinon `RuntimeError` -- un organe ne rend jamais un succes qu'il n'a
       pas constate (#22758 : une claim « posee » alors que 0 commentaire
       existait).

    Le corps passe par un fichier (jamais `--body`) : le marqueur, le tiret
    cadratin et les guillemets restent byte-exacts, et rien ne fuit dans un
    commit (cf L677-L4 body-file discipline).
    """
    try:
        before = _issue_comment_count(issue, repo)
    except RuntimeError as exc:
        raise RuntimeError(
            f"{exc} -- refus d'ecrire sans pouvoir verifier l'ecriture "
            f"(un succes non constatable n'est pas un succes)"
        ) from exc
    with tempfile.NamedTemporaryFile(
        "w", suffix=".md", delete=False, encoding="utf-8"
    ) as fh:
        fh.write(body)
        path = fh.name
    # ECRITURE (#17437) : jeton du compte, jamais celui de l'App -- un jeton
    # d'installation ne peut pas commenter (403 mesure sur `/user` & co).
    proc = subprocess.run(
        ["gh", "issue", "comment", str(issue), "--body-file", path],
        capture_output=True, text=True, shell=False,
        encoding="utf-8", errors="replace", env=_write_env(),  # #12811
    )
    Path(path).unlink(missing_ok=True)
    if proc.returncode != 0:
        graphql_err = (
            (proc.stderr.strip().splitlines() or [f"exit {proc.returncode}"])[0][:120]
            if proc.stderr.strip() else f"exit {proc.returncode}"
        )
        print(
            f"[TRANSPORT] gh issue comment (GraphQL) indisponible ({graphql_err})"
            f" -- bascule REST de l'ECRITURE, quota distinct.",
            file=sys.stderr,
        )
        try:
            _post_comment_rest(issue, body, repo)
        except RuntimeError as rest_exc:
            raise RuntimeError(
                f"gh issue comment {issue} : GraphQL puis REST tous deux "
                f"tombes (GraphQL: {graphql_err} ; REST: {rest_exc}) -- "
                f"ecriture NON POSEE"
            ) from rest_exc
    after = _issue_comment_count(issue, repo)
    if after != before + 1:
        raise RuntimeError(
            f"gh issue comment {issue} : le transport a rendu succes mais le "
            f"compte de commentaires n'a pas augmente ({before} -> {after}) -- "
            f"ecriture NON CONSTATEE, la claim n'est pas posee"
        )


class OpenPrsIncompleteError(RuntimeError):
    """L'enumeration des PRs ouvertes n'est pas complete (#21742).

    Distincte d'un echec `gh` (`RuntimeError`) : ici, l'appel a reussi mais
    la reponse ne couvre pas TOUT l'ouvert -- liste tronquee, fichiers d'une
    PR plafonnes, delai atteint, plafond de securite franchi. Dans les deux
    cas le verdict doit etre fail-closed : une enumeration incomplete ne
    prouve PAS la liberte d'un chemin.

    Elle herite de `RuntimeError` pour que les handlers existants la
    rattrapent (fail-closed par defaut) ; les appelants la captent
    explicitement AVANT `RuntimeError` pour rendre un verdict `UNKNOWN`
    (motif + incompletude nommes) plutot qu'une erreur de plomberie.
    """

    def __init__(self, reason: str, detail: str = ""):
        self.reason = reason
        self.detail = detail
        super().__init__(f"{reason}: {detail}" if detail else reason)


# Les deux requetes GraphQL de l'enumeration. `first` est plafonne a 100 par
# l'API GraphQL -- c'est la pagination qui couvre le reste, et
# `pageInfo.hasNextPage` dit exactement quand s'arreter. Le placeholder
# `@OWNER@`/`@NAME@` vient de `gh repo view` (meme resolution de depot que
# `gh pr list`), pas d'une saisie utilisateur.
_OPEN_PRS_QUERY_FIRST = """
query {
  repository(owner:"@OWNER@", name:"@NAME@") {
    defaultBranchRef { name }
    pullRequests(states:OPEN, first:100, orderBy:{field:UPDATED_AT, direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number title headRefName baseRefName body additions deletions createdAt
        headRefOid
        headRepository { nameWithOwner }
        files(first:100) { totalCount nodes { path changeType } }
      }
    }
  }
}
"""

_OPEN_PRS_QUERY_NEXT = """
query($cursor: String) {
  repository(owner:"@OWNER@", name:"@NAME@") {
    defaultBranchRef { name }
    pullRequests(states:OPEN, first:100, after:$cursor, orderBy:{field:UPDATED_AT, direction:ASC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number title headRefName baseRefName body additions deletions createdAt
        headRefOid
        headRepository { nameWithOwner }
        files(first:100) { totalCount nodes { path changeType } }
      }
    }
  }
}
"""


def _run_bounded(cmd, *, timeout, env=None):
    """Lance `gh` (ou `git`) borne pour de VRAI : fichiers, pas de pipe.

    Sur Windows, `subprocess.run(capture_output=True, timeout=T)` peut ne
    JAMAIS rendre la main. A l'expiration il tue l'enfant, puis appelle
    `communicate()` une seconde fois pour recuperer la sortie -- sans
    `timeout` (Lib/subprocess.py, `run()`, branche `_mswindows`). Ce second
    appel joint les threads lecteurs avec `join(None)`, soit une attente
    infinie, et il suffit qu'un descendant ait herite du handle du pipe pour
    que ces threads ne finissent jamais.

    Mesure du 2026-11-15 sur ce siege (pile `faulthandler`, tapis `--belt` a
    `--belt-time-budget 240` sous `timeout 400`) : le thread principal passe
    de `_gh_graphql` a `communicate` puis `join` a l'etat bloque, et le run
    est tue par sa borne externe sans avoir servi un grain (#21436). Le
    `timeout=60` de l'appel avait pourtant ete respecte une premiere fois --
    c'est sa reprise sur erreur qui le defait.

    On redirige donc la sortie vers des FICHIERS temporaires : `_communicate`
    n'a alors aucun thread lecteur a joindre, et l'echeance redevient une
    borne reelle. `subprocess.run` reste la surface d'appel (les tests le
    simulent ; le correctif porte sur le transport, pas sur le seam).

    Rend un `CompletedProcess` de meme forme que `subprocess.run`, et propage
    `subprocess.TimeoutExpired` comme lui -- les appelants continuent de
    convertir ce timeout en `OpenPrsIncompleteError` ou `RuntimeError`.

    Ce transport est le meme que `pick_idle_grain._run_bounded` (ecrit le
    2026-10-24 pour la meme classe) : le picker l'avait recu, le lecteur non.
    """
    out_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8",
                                      errors="replace")
    err_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8",
                                      errors="replace")
    try:
        try:
            # `encoding=`/`errors=` sont INERTES sur un descripteur de
            # fichier (Popen n'enveloppe que les PIPE) : le decodage reel est
            # fait par les fichiers ci-dessus, eux aussi epingles UTF-8. On
            # les repete quand meme, parce que c'est le contrat que le test
            # #12811 lit, et qu'il redeviendrait vrai si le transport
            # repassait un jour par un PIPE. Sans ce pin, `text=True` decode
            # avec le locale de l'OS (cp1252 sous Windows) et la garde meurt.
            proc = subprocess.run(cmd, stdout=out_file, stderr=err_file,
                                  stdin=subprocess.DEVNULL, env=env,
                                  shell=False, timeout=timeout,
                                  encoding="utf-8", errors="replace")
        except subprocess.TimeoutExpired:
            # Pas de nettoyage d'arbre ici : `taskkill /T` exigerait le pid
            # que `run` ne rend pas sur expiration, et un `gh` orphelin
            # s'arrete seul. Ce qui compte est que l'APPELANT ne soit plus
            # retenu -- c'est ce que la redirection fichier garantit.
            raise
        rc = proc.returncode
        out_file.seek(0)
        err_file.seek(0)
        out = out_file.read()
        err = err_file.read()
        # Seam de simulation : un `subprocess.run` simule ne connait pas les
        # descripteurs qu'on lui passe et rend son texte dans `.stdout` au
        # lieu de l'ecrire. Le fichier reste VIDE dans ce cas -- jamais en
        # production, ou `run` n'alimente pas `.stdout` quand `stdout=` est
        # redirige.
        if not out:
            fallback = getattr(proc, "stdout", None)
            if isinstance(fallback, str):
                out = fallback
        if not err:
            fallback_err = getattr(proc, "stderr", None)
            if isinstance(fallback_err, str):
                err = fallback_err
        return subprocess.CompletedProcess(cmd, rc, out, err)
    finally:
        out_file.close()
        err_file.close()


def _gh_repo_name_with_owner() -> str:
    """`owner/name` du depot dont on lit le fil : `GH_REPO` d'abord, cwd sinon.

    `GH_REPO` passe AVANT `gh repo view` (mesure 27/11) : `gh repo view` ne le
    lit pas -- il resout le depot depuis le remote du repertoire COURANT -- alors
    que `gh issue view` / `gh api` de la jambe ISSUE l'honorent. Lance depuis un
    autre checkout avec `GH_REPO=jsboige/CoursIA`, l'organe lisait donc l'issue
    dans CoursIA et les PRs ouvertes dans le depot du cwd : plus aucune PR ne
    citait le grain, `implicit_occupation: []` avec
    `implicit_occupation_measured: true` -- un CLEAR qui ne prouve rien
    (#28097 : un tirage reporte, 0 token, sur ce faux CLEAR).

    L'enumeration GraphQL a besoin de l'identifiant du depot ; le CLI ne le
    resout pas tout seul pour une requete `gh api graphql`. La forme rendue
    est validee par motif : la chaine part dans une requete GraphQL, donc un
    `GH_REPO` mal forme est refuse plutot que propage.
    """
    override = (os.environ.get("GH_REPO") or "").strip()
    if override:
        if not re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", override):
            raise RuntimeError(
                f"GH_REPO n'est pas un slug owner/name : {override!r}"
            )
        return override
    try:
        # #21436 -- `_run_bounded` et non `subprocess.run` : sur Windows, ce
        # dernier perd sa borne a la premiere expiration (join infini sur les
        # threads lecteurs). Voir la docstring du transport.
        proc = _run_bounded(
            ["gh", "repo", "view", "--json", "nameWithOwner",
             "-q", ".nameWithOwner"],
            timeout=_GH_OPEN_PRS_TIMEOUT_S,
            env=_read_env(),  # LECTURE (#17437)
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(
            f"gh repo view timed out after {_GH_OPEN_PRS_TIMEOUT_S}s "
            f"(set CHECK_LANE_CLAIM_GH_TIMEOUT to override)"
        ) from exc
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh repo view failed (exit {proc.returncode}): "
            f"{proc.stderr.strip()[:300]}"
        )
    name = proc.stdout.strip()
    if not re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", name):
        raise RuntimeError(f"gh repo view returned an unexpected repo: {name!r}")
    return name


def _gh_graphql(query: str, variables: dict[str, str] | None = None) -> dict:
    """Un appel `gh api graphql` ; leve RuntimeError / OpenPrsIncompleteError.

    Le timeout est traite comme une INCOMPLETUDE (une reponse arrivee trop
    tard ne couvre pas tout l'ouvert) ; les autres echecs `gh` (auth, reseau,
    quota) restent des RuntimeError.
    """
    cmd = ["gh", "api", "graphql", "-f", "query=" + query]
    for key, value in (variables or {}).items():
        # `-f` (chaine brute) et non `-F` : `-F` interprete un `@` initial
        # comme un fichier. Un curseur GraphQL est base64 (`A...=`), jamais
        # un `@` initial, mais la forme brute evite la question.
        cmd += ["-f", f"{key}={value}"]
    try:
        # #21436 -- transport borne : la pile du tapis bloquait ICI, dans la
        # reprise sur expiration de `subprocess.run` (Windows).
        proc = _run_bounded(cmd, timeout=_GH_OPEN_PRS_TIMEOUT_S,
                            env=_read_env())  # LECTURE (#17437)
    except subprocess.TimeoutExpired as exc:
        raise OpenPrsIncompleteError(
            "delai de l'appel GraphQL depasse",
            f"{_GH_OPEN_PRS_TIMEOUT_S}s",
        ) from exc
    if proc.returncode != 0:
        raise RuntimeError(
            f"gh api graphql failed (exit {proc.returncode}): "
            f"{proc.stderr.strip()[:300]}"
        )
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(f"gh api graphql returned non-JSON: {exc}") from exc
    if payload.get("errors"):
        raise OpenPrsIncompleteError(
            "GraphQL a retourne des erreurs",
            json.dumps(payload["errors"], ensure_ascii=False)[:300],
        )
    return payload


def _gh_pr_files_rest(owner: str, name: str, number: int,
                       expected: int) -> tuple[list[str], list[str]]:
    """Liste COMPLETE des fichiers d'une PR (REST, paginee) + ANCIENS CHEMINS.

    Utilisee pour les PRs dont la liste de fichiers est plafonnee par
    GraphQL (`files(first:100)`) -- mesure : 3 PRs ouvertes au 2026-10-21,
    jusqu'a 1070 fichiers -- et, depuis #25910, pour les PRs qui portent un
    RENOMMAGE. L'endpoint REST `/pulls/{n}/files` n'a pas ce plafond ;
    `--paginate` suit toutes les pages.

    Le champ REST est `filename` (pas `path`). On NE passe PAS `--jq` : mesure
    du 2026-10-21, `gh api --paginate ... --jq '.[].path'` rend un tableau de
    lignes VIDES (323 lignes vides pour 323 fichiers) -- le filtre est
    applique a une entree vide. On parse donc le JSON et on extrait
    `filename` nous-memes.

    Rend `(chemins_de_tete, chemins_de_base_des_renommages)`. Le second
    membre lit `previous_filename`, que REST expose SEULEMENT pour un
    fichier renomme (le schema GraphQL `PullRequestChangedFile` ne porte
    que `additions, changeType, deletions, path, viewerViewedState` -- pas
    d'ancien chemin, cf. #25910). Motif deja eprouve dans le depot :
    `scripts/notebook_tools/credited_examples_sweep.py::_previous_filenames`.

    Le nombre de chemins de tete lus est compare a `expected` (le
    `totalCount` GraphQL) : un ecart rend l'enumeration incomplete. Les
    ANCIENS chemins ne sont pas comptes dans ce total -- ce sont des
    chemins supplementaires, pas des fichiers de la PR.
    """
    try:
        # #21436 -- meme classe que `_gh_graphql` : transport borne.
        proc = _run_bounded(
            [
                "gh", "api", "--paginate",
                f"repos/{owner}/{name}/pulls/{number}/files?per_page=100",
            ],
            timeout=_GH_OPEN_PRS_TIMEOUT_S,
            env=_read_env(),  # LECTURE (#17437)
        )
    except subprocess.TimeoutExpired as exc:
        # #21742 -- un delai ici EST une incompletude (la liste des fichiers
        # n'a pas ete entierement lue) : la convertir en
        # `OpenPrsIncompleteError` pour que l'appelant rende le verdict
        # `UNKNOWN`, et non une traceback `TimeoutExpired` qui echappe aux
        # handlers (mesure : le timeout depasse, pas une erreur de
        # plomberie).
        raise OpenPrsIncompleteError(
            f"delai du refetch des fichiers de la PR #{number} depasse",
            f"{_GH_OPEN_PRS_TIMEOUT_S}s",
        ) from exc
    if proc.returncode != 0:
        raise OpenPrsIncompleteError(
            f"liste de fichiers illisible pour la PR #{number}",
            f"exit {proc.returncode}: {proc.stderr.strip()[:200]}",
        )
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        raise OpenPrsIncompleteError(
            f"liste de fichiers non-JSON pour la PR #{number}", str(exc)[:200],
        ) from exc
    if not isinstance(payload, list):
        raise OpenPrsIncompleteError(
            f"liste de fichiers inattendue pour la PR #{number}",
            type(payload).__name__,
        )
    paths = [
        entry.get("filename") for entry in payload
        if isinstance(entry, dict) and entry.get("filename")
    ]
    # #25910 -- l'ancien chemin d'un renommage. Il n'est PAS un fichier de
    # la PR : il ne compte donc pas dans le total compare a `expected`.
    previous: list[str] = []
    for entry in payload:
        if not isinstance(entry, dict):
            continue
        old = entry.get("previous_filename")
        new = entry.get("filename")
        if old and old != new and old not in previous:
            previous.append(old)
    if len(paths) != expected:
        raise OpenPrsIncompleteError(
            f"liste de fichiers incomplete pour la PR #{number}",
            f"{len(paths)} chemins lus pour {expected} attendus",
        )
    return paths, previous


def _reduce_stacked_pr_files(entries: list[dict],
                             default_branch: str | None) -> None:
    """#26725 -- une PR empilee n'occupe que ce qu'elle change.

    `/pulls/{n}/files` (et le `files(first:100)` de GraphQL) decrit la
    diff de la branche CONTRE SA BASE declaree. Pour une PR empilee -- base
    = branche de feature, pas la branche par defaut -- la liste contient
    donc tout l'avancement de `main` que la base n'a pas encore integre.

    Instance fondatrice, mesuree le 2026-11-15 : #25029 (base
    `feature/25013-chaines-07`, posee sur un `main` du 06/11) annoncait
    4326 fichiers la ou elle n'en change que 7 ; deux lanes ont ete
    bloquees le meme matin sur un fichier (`ICT-25b`, `SW-04`) qu'elle ne
    touche pas.

    Le remede est le **diff de contenu** de la PR : `origin/main...<tete>`,
    soit la diff du point de divergence a la tete -- exactement les 7
    chemins de #25029, contre 707 pour la diff a deux points (qui compte
    aussi ce que `main` a change depuis) et 4171 pour l'union des commits
    de la PR (`_pr_files_against_main`, #25243 : un de ses merges n'a aucun
    parent sur `main` et se compare alors a une branche de feature). Le
    resultat est intersecte avec la liste de l'API, comme le demande
    l'issue. Trois gardes :

      - base == branche par defaut, ou base inconnue : **aucun changement**
        (exigence explicite de l'issue -- la liste de l'API reste la
        reference pour une PR ordinaire) ;
      - provenance non etablie (`None`) : la liste de l'API reste
        l'occupation -- fail-CLOSED, une panne Git ne libere jamais un
        chemin ;
      - les ANCIENS chemins des renommages restent occupes : `git diff
        --name-only` ne les rend pas, et un renommage est justement le
        geste qui rend le chemin de base dangereux a editer ailleurs.

    Mutation en place : l'appelant ecrit ensuite le cache, qui portera donc
    la liste reduite (format v3).
    """
    if not default_branch:
        return
    for entry in entries:
        base = entry.get("baseRefName")
        if not isinstance(base, str) or not base or base == default_branch:
            continue
        changed = _pr_files_changed_against_main(entry)
        if changed is None:
            continue
        api_paths = {
            node.get("path") for node in entry.get("files") or []
            if isinstance(node, dict) and node.get("path")
        }
        own = [path for path in changed if not api_paths or path in api_paths]
        known = set(own)
        for previous in entry.get("renames") or []:
            if previous and previous not in known:
                own.append(previous)
                known.add(previous)
        entry["files"] = [{"path": path} for path in own]


def _gh_open_prs_complete() -> list[dict]:
    """Enumeration COMPLETE des PRs ouvertes.

    Deux completudes etablies, pas supposees :

      - la LISTE : pagination GraphQL jusqu'a `hasNextPage == false` (plus
        aucune borne `--limit` susceptible de tronquer en silence) ;
      - les FICHIERS de chaque PR : `files(first:100).totalCount` dit
        exactement si la liste de chemins est plafonnee ; les PRs concernees
        sont refetches en REST (pagination sans plafond), en parallele ;
      - les ANCIENS CHEMINS des renommages (#25910) : GraphQL expose
        `changeType == "RENAMED"` mais PAS l'ancien chemin ; la seule source
        est le champ REST `previous_filename`. Les PRs qui portent un
        renommage (et celles dont la liste de fichiers est plafonnee, ou le
        renommage peut se cacher au-dela du 100e noeud) sont donc refetches
        en REST, et l'ancien chemin rejoint l'index des chemins occupes.

    Leve `OpenPrsIncompleteError` si l'une des deux completudes ne peut pas
    etre etablie (plafond de securite, delai, reponse GraphQL en erreur).
    """
    repo = _gh_repo_name_with_owner()
    owner, name = repo.split("/", 1)
    deadline = time.monotonic() + _OPEN_PRS_TOTAL_TIMEOUT_S
    prs: list[dict] = []
    by_number: dict[int, dict] = {}
    cursor: str | None = None
    while True:
        if time.monotonic() > deadline:
            raise OpenPrsIncompleteError(
                "budget de temps depasse pendant l'enumeration des PRs ouvertes",
                f"{_OPEN_PRS_TOTAL_TIMEOUT_S}s pour {len(prs)} PRs",
            )
        if cursor is None:
            query = (_OPEN_PRS_QUERY_FIRST
                     .replace("@OWNER@", owner).replace("@NAME@", name))
            variables = None
        else:
            query = (_OPEN_PRS_QUERY_NEXT
                     .replace("@OWNER@", owner).replace("@NAME@", name))
            variables = {"cursor": cursor}
        payload = _gh_graphql(query, variables)
        repository = (payload.get("data") or {}).get("repository")
        if not repository:
            raise OpenPrsIncompleteError(
                "depot introuvable dans la reponse GraphQL", repo)
        connection = repository.get("pullRequests") or {}
        # #26725 -- la branche par defaut du depot, lue dans la MEME reponse
        # que la liste : pas d'appel supplementaire, et la valeur decrit le
        # depot au moment de l'enumeration.
        default_branch = (repository.get("defaultBranchRef") or {}).get("name")
        if not isinstance(default_branch, str) or not default_branch:
            default_branch = None
        # PRs a relire en REST : plafonnees (liste de fichiers tronquee) ou
        # porteuses d'un renommage (ancien chemin invisible cote GraphQL).
        rest_needed: list[tuple[int, int]] = []
        page_entries: list[dict] = []
        for node in connection.get("nodes") or []:
            files = node.get("files") or {}
            file_nodes = files.get("nodes") or []
            paths = [f["path"] for f in file_nodes if f.get("path")]
            total = int(files.get("totalCount") or 0)
            number = int(node["number"])
            has_rename = any(
                f.get("changeType") == "RENAMED" for f in file_nodes
            )
            if total > len(paths) or has_rename:
                rest_needed.append((number, total))
            entry = {
                "number": number,
                "title": node.get("title"),
                "headRefName": node.get("headRefName"),
                # #28347 -- la PROVENANCE de la tete : le depot qui porte la
                # branche. Sans elle, l'exemption de la PR du catalogue ne
                # pourrait distinguer la branche du workflow d'une branche
                # homonyme dans un fork (une PR de travail reel).
                "headRepository": (
                    (node.get("headRepository") or {}).get("nameWithOwner")
                ),
                # #26725 -- la base declaree decide si la liste `files`
                # ci-dessous est la diff de la PR ou celle de sa pile.
                "baseRefName": node.get("baseRefName"),
                "headRefOid": node.get("headRefOid"),
                "body": node.get("body"),
                "additions": node.get("additions"),
                "deletions": node.get("deletions"),
                # #26751 -- la date de creation serveur de la PR : elle dit si
                # la PR est ANTERIEURE au claim de la lane appelante (une
                # livraison en cours que le claim a recouvre).
                "created_at": node.get("createdAt"),
                "files": [{"path": p} for p in paths],
                # #25910 -- anciens chemins des renommages (liste vide si la
                # PR n'en porte pas). La cle est aussi la preuve que cette
                # enumeration a ete produite par la version qui indexe les
                # renommages (cf. `_read_open_prs_cache`).
                "renames": [],
            }
            prs.append(entry)
            page_entries.append(entry)
            by_number[number] = entry
        if len(prs) > _OPEN_PRS_HARD_CAP:
            raise OpenPrsIncompleteError(
                "enumeration des PRs ouvertes au-dela du plafond de securite",
                f"{len(prs)} > {_OPEN_PRS_HARD_CAP}",
            )
        if rest_needed:
            # Refetch des seules PRs concernees, en parallele : les 3 PRs
            # mesurees coutent ~11s en serie, ~7s en parallele.
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                futures = {
                    pool.submit(_gh_pr_files_rest, owner, name, num, tot): num
                    for num, tot in rest_needed
                }
                for future in concurrent.futures.as_completed(futures):
                    num = futures[future]
                    paths, previous = future.result()
                    entry = by_number[num]
                    entry["files"] = [{"path": p} for p in paths]
                    entry["renames"] = previous
                    # #25910 -- l'ancien chemin d'un renommage est OCCUPE :
                    # il rejoint l'index (fail-CLOSED -- l'ensemble des
                    # chemins occupes s'elargit, il ne se restreint jamais).
                    known = {f["path"] for f in entry["files"]}
                    for old in previous:
                        if old not in known:
                            entry["files"].append({"path": old})
                            known.add(old)
        # #26725 -- la liste ci-dessus est base-relative ; pour une PR
        # empilee elle est reduite a ce que la PR change. Apres le refetch :
        # c'est la liste COMPLETE que l'intersection doit reduire, pas la
        # preview GraphQL de 100 chemins.
        _reduce_stacked_pr_files(page_entries, default_branch)
        page_info = connection.get("pageInfo") or {}
        if not page_info.get("hasNextPage"):
            break
        cursor = page_info.get("endCursor")
        if not cursor:
            raise OpenPrsIncompleteError(
                "cursor de pagination absent alors que hasNextPage=true", "")
    return prs


def _read_open_prs_cache() -> list[dict] | None:
    """Cache de session (#19643) ; `None` = absent, corrompu ou heritage.

    Le format courant (`_OPEN_PRS_CACHE_FORMAT`, v3 depuis #26725) porte la
    completude : un cache marque `complete: true` est une preuve ; un cache
    marque incomplet leve `OpenPrsIncompleteError` (on ne pretend pas avoir
    la liste).

    Une liste NUE (format heritage, produit par le picker belt) ne porte
    AUCUNE preuve de completude : elle vient de `gh pr list --limit 200`,
    donc elle est tronquee des que le depot compte plus de 200 PRs ouvertes
    (mesure : 362). Elle est donc traitee comme absente -- et le fetch
    complet qui suit la REECRIT le fichier au format courant.
    """
    if not _OPEN_PRS_CACHE_PATH:
        return None
    try:
        with open(_OPEN_PRS_CACHE_PATH, "r", encoding="utf-8") as handle:
            cached = json.load(handle)
    except (OSError, json.JSONDecodeError):
        return None
    if isinstance(cached, dict) and cached.get("format") == _OPEN_PRS_CACHE_FORMAT:
        if cached.get("complete") is True:
            prs = cached.get("prs")
            if not isinstance(prs, list):
                return None
            # #25910 -- un cache ecrit par une version ANTERIEURE ne porte
            # pas l'index des renommages (`renames`) : le lire reviendrait a
            # rapporter LIBRE un chemin qu'une PR ouverte est en train de
            # renommer. Il est donc traite comme absent -- le fetch complet
            # qui suit le REECRIT au format courant.
            if any("renames" not in pr for pr in prs if isinstance(pr, dict)):
                return None
            # #26751 -- meme traitement pour la date de creation : sans elle,
            # la jambe IMPLICIT ne peut pas dire si une PR est ANTERIEURE au
            # claim de la lane appelante, et le filtre par date (le cas
            # #26597) deviendrait un verdict fabrique. Un cache ecrit par une
            # version anterieure est donc traite comme absent : le fetch
            # complet qui suit le REECRIT au format courant. Les DEUX
            # graphies sont acceptees (`created_at` du fetch GraphQL de cet
            # organe, `createdAt` du `gh pr list` du picker) -- meme chose,
            # deux ecrivains.
            if any("created_at" not in pr and "createdAt" not in pr
                   for pr in prs if isinstance(pr, dict)):
                return None
            # #28347 -- meme traitement pour la PROVENANCE de la tete : sans
            # `headRepository`, l'exemption de la PR du catalogue s'appuierait
            # sur le seul nom de la branche (une branche homonyme d'un fork
            # serait exemptee a tort). Un cache ecrit par une version
            # anterieure est donc traite comme absent : le fetch complet qui
            # suit le REECRIT au format courant.
            if any("headRepository" not in pr for pr in prs
                   if isinstance(pr, dict)):
                return None
            return prs
        raise OpenPrsIncompleteError(
            "cache des PRs ouvertes marque incomplet",
            str(cached.get("reason") or "")[:200],
        )
    return None


def _write_open_prs_cache(prs: list[dict]) -> None:
    """Reecrit le cache de session au format v2 (completude explicite).

    Best-effort : un echec d'ecriture ne doit pas faire echouer la lecture.
    L'ecriture est ATOMIQUE (fichier temporaire + `os.replace`) pour qu'un
    lecteur concurrent (le picker belt peut appeler l'organe en parallele)
    ne lise jamais un fichier a moitie ecrit.
    """
    if not _OPEN_PRS_CACHE_PATH:
        return
    payload = {
        "format": _OPEN_PRS_CACHE_FORMAT,
        "complete": True,
        "count": len(prs),
        "prs": prs,
    }
    tmp_path = f"{_OPEN_PRS_CACHE_PATH}.{os.getpid()}.tmp"
    try:
        with open(tmp_path, "w", encoding="utf-8") as handle:
            json.dump(payload, handle, ensure_ascii=False)
        os.replace(tmp_path, _OPEN_PRS_CACHE_PATH)
    except OSError:
        try:
            Path(tmp_path).unlink(missing_ok=True)
        except OSError:
            pass


def _gh_open_prs_with_files() -> list[dict]:
    """Fetch ALL open PRs (number, title, headRefName, body, files).

    Used by `--paths` mode to intersect PR file lists with caller-provided
    patterns. Returns a list of dicts; each PR dict is {number, title,
    headRefName, body, files: [{path, ...}, ...], lane: str|None}. The `lane`
    key is filled by the caller -- `_run_check_paths` -- via the shared
    `extract_lane` reader, NOT here, so the lane-detection rule lives in
    exactly one place (#9485 single-reader discipline).

    #21742 -- la liste rendue est COMPLETE, et sa completude est etablie :

      - la LISTE des PRs est paginee jusqu'a `hasNextPage == false` (le
        `--limit 200` d'avant tronquait silencieusement a 200 sur 362
        ouvertes) ;
      - la liste de FICHIERS de chaque PR est complete (`totalCount` vs
        chemins lus ; refetch REST pour les PRs plafonnees a 100).

    Si la completude ne peut pas etre etablie, leve `OpenPrsIncompleteError`
    : l'appelant rend un verdict `UNKNOWN` (fail-closed) plutot qu'un
    "CLEAR" qui ne prouve rien. Un echec `gh` reste un `RuntimeError`.

    #19643 -- si l'env `CHECK_LANE_CLAIM_OPEN_PRS_JSON` pointe sur un cache
    v2 complet, il est lu directement (le picker belt fetch une fois par
    tirage). Un cache au format heritage (liste nue) n'est PAS une preuve
    de completude : il est ignore, et le fetch complet le reecrit au format
    v2.
    """
    global _OPEN_PRS_MEMO
    # Memo de processus : le mode batch boucle sur N issues, chacune
    # re-demande la liste des PRs ouvertes -> sans memo, N fetches.
    if _OPEN_PRS_MEMO is not None:
        return _OPEN_PRS_MEMO
    cached = _read_open_prs_cache()
    if cached is not None:
        _OPEN_PRS_MEMO = cached
        return cached
    prs = _gh_open_prs_complete()
    _OPEN_PRS_MEMO = prs
    _write_open_prs_cache(prs)
    return prs


# #14300 -- the PR-body -> issue reference predicate, extracted from
# `_find_open_pr_for_issue_by_lane` so the implicit-occupation leg reads the
# SAME rule instead of forking a stricter twin that would drift (#9485
# single-reader). The leniency (bare `#N`) is a deliberate choice of the
# DELIVERED binder -- a PR body that mentions the issue informally still
# evidences work on it -- and the implicit leg inherits it: over-matching
# withholds a grain (fail-closed), under-matching serves a collision.
_PR_ISSUE_REF_RE = re.compile(
    r"(?i)\b(?:closes|fixes|refs|see|resolves|part\s+of|part-of)\s*"
    r"#(\d+)\b|\B#(\d+)\b"
)

# --- #24788 -- « mentionner » n'est pas « travailler sur » ---------------------
#
# La jambe IMPLICIT (#14300) lit une correspondance TEXTUELLE sur le corps
# ENTIER de la PR : tout numero cite occupe l'issue. Une PR qui ENUMERE des
# numeros -- la liste des issues ecartees du tapis, livrable legitime destine
# a l'urne de l'adjoint -- declarait donc occupees TOUTES les issues listees.
# Mesure du 2026-11-05 (corps de #24482) : 172 numeros cites, 162 encore
# ouverts, soit 162 des 595 issues ouvertes du depot (27 %) declarees occupees
# par une PR qui n'y travaille pas.
#
# Remede = les DEUX formes que l'issue dit combinables. Elles ne se compensent
# pas : elles s'appliquent a des populations de corps differentes.
#
#   - corps ORDINAIRE (<= seuil de numeros DISTINCTS cites) : predicat
#     inchange. C'est ce qui preserve #14300 SANS cout -- une PR qui travaille
#     une issue sans la fermer continue de la proteger (le corps de l'incident
#     fondateur #14259 ne portait qu'un `See #14259`, un seul numero).
#   - corps ENUMERATIF (> seuil) : seules les references FORTES occupent --
#     verbe de livraison (`Closes`/`Fixes`/`Resolves`, qui ferment l'issue) ou
#     marqueur de lane sur la MEME ligne que le numero. La forme 1 appliquee
#     partout aurait le cout que l'issue decrit ; appliquee aux seuls corps
#     enumeratifs, elle rend la jambe exacte la ou l'enumeration l'aveuglait.
#
# Le seuil est un parametre, pas une observation : `--enum-threshold` ou
# `CHECK_LANE_CLAIM_ENUM_THRESHOLD`. Il ne change RIEN a un corps ordinaire.
_ENUM_DISTINCT_ISSUES_DEFAULT = 10

# Le verbe de livraison doit preceder IMMEDIATEMENT la reference (regle de
# syntaxe sure de `git-workflow.md` : tout ce qui s'intercale entre les deux
# fait de la phrase du texte). D'ou `[ \t]+` et non `\s+` : meme ligne, rien
# d'autre que des espaces.
_STRONG_DELIVERY_REF_RE = re.compile(
    r"(?i)\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)[ \t]+#(\d+)\b"
)

# Marqueurs qui affirment une occupation ou une livraison. Volontairement plus
# etroit que `_MARKER_RE` : `[DONE]` ferme un cycle, il ne dit pas « cette PR
# travaille cette issue ». Non ancre en debut de ligne -- dans un corps de PR
# le marqueur vit souvent au milieu d'une phrase (`[DELIVERED] lane X -- PR #N`).
_STRONG_MARKER_RE = re.compile(
    r"(?i)\[\s*(CLAIMED-AMEND|CLAIMED|DELIVERED|RELEASED)\s*\]"
)


def _pr_body_references_issue(body: str, issue_number: int) -> bool:
    """True when `body` carries any reference form of `issue_number`.

    ATTENTION -- deux lecteurs de « reference » coexistent, et ils ne sont PAS
    interchangeables :

    - ce predicat : « le corps mentionne l'issue », sans seuil. Il reste appele
      par `_lane_open_prs_referencing` (« la lane bouge-t-elle encore ? », ou
      un faux positif ne coute rien) et par l'appariement `--release` /
      `[DELIVERED]` (#24788, review Hermes du 2026-11-08) ;
    - `_occupying_issue_numbers` : « la PR travaille cette issue », avec le
      seuil d'enumeration. C'est lui qui decide d'une OCCUPATION, donc d'un
      BLOCKED pour une autre lane.

    Sur un corps enumeratif, le premier rend `True` pour CHACUN des numeros
    cites : l'employer la ou l'on veut « cette PR occupe-t-elle cette issue »
    rouvrirait exactement le defaut que #24788 ferme.
    """
    for m in _PR_ISSUE_REF_RE.finditer(body):
        captured = m.group(1) or m.group(2)
        if captured is None:
            continue
        try:
            if int(captured) == issue_number:
                return True
        except ValueError:
            continue
    return False


def _enumeration_threshold() -> int:
    """Seuil de numeros DISTINCTS au-dela duquel un corps est une enumeration.

    Env `CHECK_LANE_CLAIM_ENUM_THRESHOLD` pour le diagnostic et les tests ; le
    defaut est la valeur que #24788 propose (« N a fixer, 10 par exemple »).
    Une valeur illisible retombe sur le defaut : un seuil de mesure ne doit
    jamais changer le verdict par accident de transport.
    """
    raw = os.environ.get("CHECK_LANE_CLAIM_ENUM_THRESHOLD")
    if raw is None or not raw.strip():
        return _ENUM_DISTINCT_ISSUES_DEFAULT
    try:
        value = int(raw.strip())
    except ValueError:
        return _ENUM_DISTINCT_ISSUES_DEFAULT
    return value if value > 0 else _ENUM_DISTINCT_ISSUES_DEFAULT


def _referenced_issue_numbers(body: str) -> set[int]:
    """Tous les numeros cites par `body` -- le predicat de #14300, inchange."""
    out: set[int] = set()
    for m in _PR_ISSUE_REF_RE.finditer(body):
        captured = m.group(1) or m.group(2)
        if captured is None:
            continue
        try:
            out.add(int(captured))
        except ValueError:
            continue
    return out


def _strong_reference_numbers(body: str) -> set[int]:
    """Numeros portes par une reference FORTE (#24788, forme 1).

    Forte = verbe de livraison immediatement devant le numero, ou numero sur
    une ligne qui porte un marqueur d'occupation/livraison de lane. Un
    `See #N` isole, un `Part of #N` et une enumeration nue restent des
    mentions : ils ne prouvent pas que la PR travaille l'issue.
    """
    out: set[int] = set()
    for m in _STRONG_DELIVERY_REF_RE.finditer(body):
        try:
            out.add(int(m.group(1)))
        except ValueError:
            continue
    for line in body.splitlines():
        if _STRONG_MARKER_RE.search(line) is None:
            continue
        out |= _referenced_issue_numbers(line)
    return out


def _occupying_issue_numbers(
    body: str, threshold: int | None = None,
) -> set[int]:
    """Les numeros que ce corps OCCUPE, apres la garde d'enumeration.

    Sous le seuil (corps ordinaire) : tout numero cite occupe -- #14300 est
    preserve sans cout. Au-dessus : seules les references fortes occupent, la
    ou l'enumeration rendait la jambe aveugle. La frontiere est INCLUSIVE
    (exactement `threshold` numeros = corps ordinaire) : un corps n'est pas
    declare enumeratif pour etre tombe pile sur la valeur.
    """
    cited = _referenced_issue_numbers(body)
    limit = _ENUM_DISTINCT_ISSUES_DEFAULT if threshold is None else threshold
    if len(cited) <= limit:
        return cited
    return cited & _strong_reference_numbers(body)


# #14300 -- the implicit-occupation finder (issue mode, no --paths). The
# claim record only sees [CLAIMED] markers; the incident the issue documents
# (#14259, 2026-09-02) had two lanes converging on one file with ZERO
# markers posted -- the organ said CLEAR and was "right": nobody had
# claimed. The strongest signal of occupation -- an OPEN PR of another lane
# already referencing the issue -- lived one `gh pr list` away.
def _open_prs_by_referenced_issue(
    prs: list[dict], threshold: int | None = None,
) -> dict[int, list[dict]]:
    """Indexe, en UNE passe, les PRs ouvertes par numero d'issue OCCUPEE.

    #22983 -- la jambe IMPLICIT (#14300) demandait, pour CHAQUE candidat, un
    balayage de TOUS les bodies de PRs ouvertes : mesure du 27/10, ~0,6 s par
    candidat (366 PRs ouvertes x un corps de quelques kilo-octets), soit
    ~105 s pour la fenetre de service de 150 numeros -- le cout dominant du
    tapis. L'index remplace N balayages par UN : on extrait tous les numeros
    cites une seule fois, puis on consulte un dict.

    #24788 -- l'index porte desormais les numeros **occupes**, pas les numeros
    **cites** : pour un corps ordininaire c'est le meme ensemble, pour un
    corps enumeratif seules les references fortes restent (cf
    `_occupying_issue_numbers`). Le predicat de lecture (`_PR_ISSUE_REF_RE`)
    est inchange ; c'est le SEUIL qui decide de la forme retenue.
    """
    global _OPEN_PRS_INDEX_MEMO
    index: dict[int, list[dict]] = {}
    limit = _enumeration_threshold() if threshold is None else threshold
    memo = _OPEN_PRS_INDEX_MEMO
    # La memo porte la LISTE elle-meme (pas son `id()`) et le SEUIL : la liste
    # reste vivante, donc l'identite ne peut pas etre reattribuee par le
    # collecteur a une autre liste, et un index calcule sous un seuil ne se
    # sert pas sous un autre.
    if memo is not None and memo[0] is prs and memo[1] == limit:
        return memo[2]
    for pr in prs:
        # #19971 -- meme lecture defensive du transport qu'a l'entree des
        # commentaires : un body de PR piege en payload JSON cache le `lane`
        # et la reference `#N` exactement de la meme facon (instance fondatrice
        # #17270, mesuree sur un body de PR).
        body = _unwrap_trapped_body(pr.get("body") or "")
        for number in _occupying_issue_numbers(body, limit):
            index.setdefault(number, []).append(pr)
    _OPEN_PRS_INDEX_MEMO = (prs, limit, index)
    return index


def _pr_head_commit(pr: dict) -> str | None:
    """OID de tete de la PR, ou `None` si l'objet n'est pas etablissable.

    Delegue a `scripts/pr_provenance.py` (#21436) : l'objet est cherche dans
    le depot local, puis ramene par sa ref de pull quand il manque (#25243).
    `None` est un echec de provenance, jamais une preuve : les appelants
    conservent alors leur mesure de repli.
    """
    return pr_provenance.head_commit(pr, _GH_OPEN_PRS_TIMEOUT_S)


def _pr_files_changed_against_main(pr: dict) -> list[str] | None:
    """#26725 -- chemins ou la PR change, du point de divergence a sa tete.

    `git diff --name-only origin/main...<tete>`, l'equivalent local du
    `compare/main...<tete>` de GitHub : la reference est le point de
    divergence, pas la tete de `main`, donc ce que `main` a change depuis
    ne compte pas. Le calcul et son contrat vivent dans
    `scripts/pr_provenance.py` (#21436).
    """
    return pr_provenance.files_changed_against_main(pr, _GH_OPEN_PRS_TIMEOUT_S)


def _pr_files_against_main(pr: dict) -> list[str] | None:
    """Chemins touches par les commits de premier parent de la PR, hors `main`.

    Le calcul vit dans `scripts/pr_provenance.py` (#21436) : un log combine,
    une lecture des ancetres de `main` et un lot de diffs de fusion y
    remplacent les `4 + 4m` processus Git d'origine, sur le meme resultat.
    `None` = provenance non etablie (l'appelant garde les chemins de l'API,
    fail-CLOSED) ; une liste vide = aucun chemin touche hors de `main`.
    """
    return pr_provenance.files_against_main(pr, _GH_OPEN_PRS_TIMEOUT_S)


def _open_prs_by_issue_and_lane(
    prs: list[dict],
) -> dict[tuple[int, str | None], list[dict]]:
    """Indexe references et lanes, en invalidant sur tout changement visible.

    La liste de PRs est mutable. Le fingerprint capture l'ordre, l'identite
    de chaque dictionnaire, son numero et la valeur du body; il est recalcule
    a chaque lecture pour voir aussi les modifications en place. La racine
    courante fait partie de la cle, car le cache ouvert peut changer avec le
    depot de travail.
    """
    global _OPEN_PRS_LANE_INDEX_MEMO
    fingerprint = tuple(
        (id(pr), repr(pr.get("number")), repr(pr.get("body") or ""))
        for pr in prs
    )
    root = os.getcwd()
    memo = _OPEN_PRS_LANE_INDEX_MEMO
    if (memo is not None and memo[0] is prs and memo[1] == root
            and memo[2] == fingerprint):
        return memo[3]

    index: dict[tuple[int, str | None], list[dict]] = {}
    for pr in prs:
        body = _unwrap_trapped_body(pr.get("body") or "")
        lane = extract_lane(body)
        for issue_number in _referenced_issue_numbers(body):
            index.setdefault((issue_number, lane), []).append(pr)
    _OPEN_PRS_LANE_INDEX_MEMO = (prs, root, fingerprint, index)
    return index


def _find_open_prs_referencing_issue(
    issue_number: int,
    my_lane: str,
    prs: list[dict] | None = None,
    threshold: int | None = None,
) -> list[dict]:
    """Open PRs of OTHER lanes whose body references `issue_number`.

    Own-lane PRs are omitted (a lane does not collide with itself -- the
    same exclusion the `--paths` leg applies). When Git can establish the
    head's non-merge first-parent commits absent from `origin/main`, an empty
    path set is omitted and the reported paths are complete (not the API's
    100-path preview). Unresolvable provenance keeps API paths and occupation.
    A PR whose lane tag is unreadable counts as another lane
    (`extract_lane` returns None, None != my_lane): fail-closed, mirroring
    `--paths`, where an unreadable lane tag also counts as a collision.
    Sorted by PR number
    (deterministic verdict order). Test injection: pass `prs` to avoid the
    `gh` round-trip; pass `threshold` to pin the enumeration guard (#24788).

    #24788 -- the index now answers « quelles PRs OCCUPENT ce numero », not
    « lesquelles le citent ». `enumerative`/`cited_issues` travel with the
    finding so the verdict can say WHY a delivery-verb reference inside a long
    list still occupies, instead of leaving the reader to guess.
    """
    limit = _enumeration_threshold() if threshold is None else threshold
    if prs is None:
        prs = _gh_open_prs_with_files()
    out: list[dict] = []
    for pr in _open_prs_by_referenced_issue(prs, limit).get(issue_number, []):
        body = _unwrap_trapped_body(pr.get("body") or "")
        lane = extract_lane(body)
        if lane == my_lane:
            continue
        files = _pr_files_against_main(pr)
        if files is None:
            # Transport, SHA, or local object failure: preserve legacy paths
            # and therefore the conservative occupation verdict.
            files = [f.get("path") for f in (pr.get("files") or [])
                     if f.get("path")]
        elif not files:
            # No file changed by a PR-line commit absent from main: inherited
            # main changes cannot occupy this grain. The fallback above is
            # intentionally unavailable once Git proved the empty diff.
            continue
        cited = len(_referenced_issue_numbers(body))
        out.append({
            "number": pr.get("number"),
            "lane": lane,
            "title": pr.get("title"),
            "files": files,
            "additions": pr.get("additions"),
            "deletions": pr.get("deletions"),
            # #26751 -- la date de creation serveur de la PR, comparee au
            # `createdAt` serveur du claim de la lane appelante. Deux
            # graphies acceptees (voir `_read_open_prs_cache`).
            "created_at": pr.get("created_at") or pr.get("createdAt"),
            "enumerative": cited > limit,
            "cited_issues": cited,
        })
    out.sort(key=lambda d: d["number"] or 0)
    return out


# --- #22408 -- un claim age n'est pas un claim mort ---------------------------
#
# Le filtre de peremption ne regardait que l'horloge du `[CLAIMED]`. Instance
# fondatrice #21881 (2026-10-24) : po-2023 avait claim le 2026-10-21T18:39Z,
# ouvert #21884 (`closes #21881`) a 18:59Z et pousse jusqu'au 2026-10-23T06:29Z ;
# a 73,8 h l'organe a rendu STALE, et po-2024 a repris le grain (#22251). Deux
# carnets DEEP livres pour un seul grain, une PR fermee.
#
# Ce que l'age du claim ne dit pas, c'est si la lane LIVRE. Une PR OUVERTE de
# la meme lane, qui reference l'issue et qui a recu un commit ou un commentaire
# porte par cette lane dans la fenetre du seuil, prouve que le claim est vivant :
# l'age apparent vient du fait qu'un `[CLAIMED]` n'est poste qu'une fois, alors
# qu'une livraison dure des jours.
#
# Posture de mesure : quand l'activite ne peut pas etre lue (gh indisponible,
# payload illisible), on garde le verdict d'avant #22408 (STALE) et on le dit --
# une lecture qui echoue ne devient jamais une preuve d'inactivite.

_GH_PR_ACTIVITY_TIMEOUT_S = int(
    os.environ.get("CHECK_LANE_CLAIM_PR_ACTIVITY_TIMEOUT", "60")
)


def _iso_utc(value):
    """Parse a `gh` ISO-8601 UTC timestamp; None when unreadable."""
    if not isinstance(value, str) or not value:
        return None
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None


def _lane_open_prs_referencing(
    issue_number: int,
    lane: str,
    prs: list[dict] | None = None,
) -> list[int]:
    """OPEN PR numbers of `lane` whose body references `issue_number`.

    Same body reader as `_find_open_prs_referencing_issue` / `_find_open_pr_
    for_issue_by_lane` (unwrap + shared `extract_lane`), but filtered on the
    CLAIMANT lane instead of excluding it -- here the question is "does the
    holder still work?", not "does someone else collide?".
    """
    if prs is None:
        prs = _gh_open_prs_with_files()
    out: list[int] = []
    candidates = _open_prs_by_issue_and_lane(prs).get(
        (issue_number, lane), [])
    for pr in candidates:
        try:
            out.append(int(pr["number"]))
        except (KeyError, ValueError, TypeError):
            continue
    return sorted(out)


# #22983 -- cache d'ACTIVITE de PR. `_pr_last_lane_activity` etait appele
# UNE FOIS PAR ISSUE que la PR reference : la meme PR revenait donc
# autant de fois qu'elle citait des issues. Mesure du 2026-11-05 (fenetre
# de claims de 300 numeros, voie en processus) : 25 appels `gh pr view`
# pour un petit nombre de PRs distinctes.
#
# Le cache est rempli par le PREFETCH (`prefetch_pr_activity`), que la
# phase reseau du tapis declenche : il rend alors la lecture des claims
# SANS reseau. Seules les PRs prechargees y figurent -- le chemin
# historique n'y laisse pas de trace (cf. `_pr_last_lane_activity`).
# Une entree `None` signifie « mesure impossible » (transport en echec) :
# elle est conservee pour que le verdict reste celui d'avant (fail-CLOSED
# de #22408).
_PR_ACTIVITY_CACHE: dict[int, dict | None] = {}
_MISS = object()


def _lane_activity_from_payload(data: dict | None, lane: str):
    """Date du dernier commit ou commentaire marque la lane, depuis un payload.

    Deux formes de payload sont acceptees, et rendent le meme resultat :
    celle du CLI (`gh pr view --json commits,comments` : listes) et celle
    du prefetch GraphQL (memes cles, apres conversion).
    """
    if not isinstance(data, dict):
        return None
    stamps = []
    for commit in data.get("commits") or []:
        ts = _iso_utc(commit.get("committedDate"))
        if ts is not None:
            stamps.append(ts)
    for comment in data.get("comments") or []:
        body = _unwrap_trapped_body(comment.get("body") or "")
        if extract_lane(body) != lane:
            continue
        ts = _iso_utc(comment.get("createdAt"))
        if ts is not None:
            stamps.append(ts)
    return max(stamps) if stamps else None


def prefetch_pr_activity(pr_numbers: list[int]) -> int:
    """Activite (commits + commentaires) de plusieurs PRs, en UN appel GraphQL.

    #22983 -- la lecture des claims doit etre SANS reseau : c'est
    l'activite des PRs de la lane qui l'exigeait (`gh pr view` par PR, donc
    par issue referencee). Une seule requete GraphQL rend la meme
    activite pour toute la fenetre, et le LECTEUR la lit ensuite dans son
    cache.

    La fenetre lue est BORNEE aux 100 derniers commits et 100 derniers
    commentaires de chaque PR. La date MAXIMALE est identique a celle du
    chemin historique dans les deux sens : un tag de lane plus ancien que
    la borne donne « non mesurable » des deux cotes, donc le meme verdict
    (la lane ne travaille plus le grain).

    En cas d'echec du transport, rend 0 et ne remplit rien : le LECTEUR
    repart alors sur son chemin historique, inchange.
    """
    wanted = [int(n) for n in dict.fromkeys(pr_numbers) if int(n) > 0]
    wanted = [n for n in wanted if n not in _PR_ACTIVITY_CACHE]
    if len(wanted) < 2:
        # Un seul numero : l'appel unitaire est plus simple et evite un
        # aller-retour GraphQL pour une seule PR.
        return 0
    try:
        slug = _repo_slug()
    except RuntimeError:
        return 0
    owner, name = slug.split("/", 1)
    filled = 0
    for start in range(0, len(wanted), 25):
        chunk = wanted[start:start + 25]
        parts = []
        for i, number in enumerate(chunk):
            parts.append(
                f'p{i}: pullRequest(number: {number}) '
                f'{{ commits(last:100){{nodes{{commit{{committedDate}}}}}} '
                f'comments(last:100){{nodes{{body createdAt}}}} }}'
            )
        query = ("query($owner:String!,$name:String!){"
                 "repository(owner:$owner,name:$name){" + " ".join(parts) + "}}")
        try:
            payload = _gh_graphql(query, {"owner": owner, "name": name})
        except Exception:  # noqa: BLE001 - le repli unitaire reste valable
            continue
        data = ((payload or {}).get("data") or {}).get("repository") or {}
        for i, number in enumerate(chunk):
            node = data.get(f"p{i}")
            if not isinstance(node, dict):
                continue
            # `PullRequestCommit` porte la date dans `commit.committedDate` ;
            # on l'aplatit a la forme du CLI (`gh pr view --json commits`),
            # pour que le calcul de l'activite soit le meme des deux cotes.
            commits = []
            for node_commit in ((node.get("commits") or {}).get("nodes") or []):
                if not isinstance(node_commit, dict):
                    continue
                inner = node_commit.get("commit")
                if isinstance(inner, dict):
                    commits.append({"committedDate": inner.get("committedDate")})
            comments = [c for c in ((node.get("comments") or {}).get("nodes") or [])
                        if isinstance(c, dict)]
            _PR_ACTIVITY_CACHE[number] = {"commits": commits,
                                          "comments": comments}
            filled += 1
    return filled


def open_prs_from_cache(cache_path: str | None = None) -> list[dict]:
    """PRs ouvertes du cache v2 COMPLET. AUCUN appel reseau.

    Un cache absent, heritee (liste nue) ou marque incomplet rend une
    liste VIDE : la completude est une preuve, son absence n'en est pas
    une.
    """
    path = cache_path or _OPEN_PRS_CACHE_PATH
    if not path:
        return []
    try:
        with open(path, "r", encoding="utf-8") as handle:
            cached = json.load(handle)
    except (OSError, json.JSONDecodeError):
        return []
    if not (isinstance(cached, dict)
            and cached.get("format") == _OPEN_PRS_CACHE_FORMAT
            and cached.get("complete") is True):
        return []
    prs = cached.get("prs")
    return prs if isinstance(prs, list) else []


def lane_open_pr_numbers(lane: str | None,
                          cache_path: str | None = None) -> list[int]:
    """Numeros des PRs ouvertes dont le BODY porte le tag de la lane."""
    if not lane:
        return []
    out: list[int] = []
    for pr in open_prs_from_cache(cache_path):
        body = _unwrap_trapped_body(pr.get("body") or "")
        if extract_lane(body) != lane:
            continue
        try:
            out.append(int(pr["number"]))
        except (KeyError, ValueError, TypeError):
            continue
    return sorted(set(out))


def claim_activity_pr_numbers(issue_numbers, open_prs: list[dict],
                              threshold_h: float = 48.0,
                              my_lane: str | None = None) -> list[int]:
    """PRs dont l'ACTIVITE sera demandee pour la fenetre de claims.

    #22983 -- le LECTEUR ne demande une activite que pour un claim
    **perime** (#22408) : le claim est vieux, et la question posee est
    « la lane titulaire travaille-t-elle encore ce grain ? ». Les PRs
    concernees sont donc celles des lanes qui detiennent un claim perime
    et qui referencent l'issue.

    Cette PREDICTION est ce qui rend le prefetch possible : sans elle, le
    lecteur decouvre les PRs au fur et a mesure et demande `gh pr view`
    pour chacune -- une requete par PR **par issue referencee** (25
    appels mesures le 2026-11-05 sur la fenetre de claims de 300
    numeros).

    La prediction est une SUR-prediction possible : une PR prevue a tort
    est prechargee pour rien (un cout), une PR non prevue fait retomber
    le lecteur sur son chemin historique (un appel). La premiere est
    benigne, la seconde aussi -- le verdict ne change jamais.
    """
    now = datetime.now(timezone.utc)
    out: set[int] = set()
    for number in issue_numbers:
        payload = _snapshot_issue_payload(str(number))
        if not isinstance(payload, dict):
            continue
        issue_no = payload.get("number")
        if issue_no is None:
            continue
        try:
            events = _sort_events(payload, tracked=None)
            active, _unattributed = compute_active_claims(events, pr_states=None)
        except Exception:  # noqa: BLE001 - une prediction ratee reste sans
            continue          # consequence : le lecteur garde son chemin
        for ln, ev in active.items():
            if my_lane is not None and ln == my_lane:
                continue
            age = _claim_age_hours(ev.created_at, now)
            if age is None or age < threshold_h:
                continue
            for pr in _lane_open_prs_referencing(int(issue_no), ln,
                                                 prs=open_prs):
                out.add(pr)
    return sorted(out)


def prefetch_claim_activity(issue_numbers, open_prs_cache_path: str | None = None,
                            threshold_h: float = 48.0,
                            my_lane: str | None = None) -> int:
    """Prefetch de l'activite des PRs que la lecture des claims va demander.

    Point d'entree du tapis : une seule requete GraphQL pour toute la
    fenetre, au lieu d'un `gh pr view` par PR **par issue referencee**.
    """
    open_prs = open_prs_from_cache(open_prs_cache_path)
    if not open_prs:
        return 0
    numbers = claim_activity_pr_numbers(issue_numbers, open_prs,
                                        threshold_h, my_lane)
    if not numbers:
        return 0
    return prefetch_pr_activity(numbers)


def _pr_last_lane_activity(pr_number: int, lane: str):
    """Latest commit / lane-tagged comment of an OPEN PR, or None.

    None means NOT MEASURED (gh failure, timeout, unreadable payload) -- the
    caller keeps the pre-#22408 verdict. A commit counts whoever pushed it (the
    PR is the lane's); a comment counts only when its body carries the lane tag,
    because every agent posts under the shared `jsboige` login and the login
    cannot tell lanes apart.

    #22983 -- le cache d'activite est consulte AVANT toute requete : la
    phase reseau du tapis precharge l'activite des PRs de la lane, et la
    lecture des claims devient alors sans reseau.

    Le cache ne contient QUE ce que le prefetch y verse : le chemin
    historique n'y laisse pas de trace. Une memoisation du chemin CLI
    changerait le comportement observable de l'appel (deux lectures de la
    meme PR a des instants differents rendraient la meme valeur) -- et
    elle contaminerait les charges utiles de test, qui-font-varient-le
    payload pour un meme numero.
    """
    cached = _PR_ACTIVITY_CACHE.get(pr_number, _MISS)
    if cached is not _MISS:
        return _lane_activity_from_payload(cached, lane)
    try:
        proc = subprocess.run(
            ["gh", "pr", "view", str(pr_number), "--json", "commits,comments"],
            capture_output=True, text=True, shell=False,
            encoding="utf-8", errors="replace", env=_read_env(),  # LECTURE (#17437)
            timeout=_GH_PR_ACTIVITY_TIMEOUT_S,
        )
    except subprocess.TimeoutExpired:
        return None
    if proc.returncode != 0:
        return None
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    return _lane_activity_from_payload(data, lane)


def _claim_still_being_delivered(
    issue_number: int,
    lane: str,
    threshold_h: float,
    now,
    prs: list[dict] | None = None,
):
    """`(pr_number, activity_age_h)` proving `lane` still works the grain.

    None when no OPEN PR of `lane` references the issue, or when the last
    measurable activity is older than `threshold_h`, or when activity could not
    be measured at all.
    """
    for pr_number in _lane_open_prs_referencing(issue_number, lane, prs=prs):
        last = _pr_last_lane_activity(pr_number, lane)
        if last is None:
            continue
        age_h = (now - last).total_seconds() / 3600.0
        if age_h < threshold_h:
            return pr_number, age_h
    return None


# #12386 v2 -- `_find_open_pr_for_issue_by_lane` returns the unique OPEN PR
# in `lane` whose body references `issue_number` (case insensitive
# `Closes #N` / `Fixes #N` / `Refs #N` / `See #N` / plain `#N`), OR `None`
# when no match (caller falls back to plain `[RELEASED]`).
#
# Why the helper is here and not in `main`: callers (`--release` smart
# branch) want ONE function that returns "the PR to bind", and we want
# the predicate (open + same-lane + references-the-issue) to live in
# exactly one place. The legacy `_gh_open_prs_with_files()` is reused
# because it already enumerates the OPEN PRs (now COMPLETELY -- #21742
# replaced the truncating `--limit 200` window with a paginated
# enumeration) and we already consume its body field elsewhere.
#
# Test injection: callers may pre-fetch the PRs once and pass `prs` to
# avoid double `gh pr list` round-trips in tests; otherwise we fetch
# here. The lane-tag reading uses the SHARED `extract_lane` helper --
# never a private regex -- so the rule stays single-sourced (#9485).
def _find_open_pr_for_issue_by_lane(
    issue_number: int,
    lane: str,
    prs: list[dict] | None = None,
) -> int | None:
    """Return the unique OPEN PR number in `lane` referencing `issue_number`.

    The matcher accepts any of: `Closes #N` / `Fixes #N` / `Refs #N` / `See
    #N` / `Resolves #N` / a bare `#N` token in the PR body. The
    `Refs #N` / `See #N` forms are the dispatch style (#10555) where a PR
    only partially closes an epic. The bare `#N` form covers PRs that
    mention the issue informally -- we keep it lenient because the
    `[DELIVERED]` marker is itself the binding attestation; the PR-body
    match just surfaces WHICH PR to record.
    """
    if prs is None:
        prs = _gh_open_prs_with_files()
    matches: list[int] = []
    for pr in prs:
        # #19971 -- meme unwrap qu'a l'entree des commentaires et qu'a la
        # lecture de collision : le `lane` d'un body de PR piege n'est lisible
        # qu'apres unwrap.
        body = _unwrap_trapped_body(pr.get("body") or "")
        # Per #9485 single-reader: use the SAME `extract_lane` the rest
        # of the file uses. `extract_lane(body)` returns the first lane
        # token it finds, accepting both `lane myia-po-2023:CoursIA-2`
        # and `<!-- lane: ... -->` forms.
        pr_lane = extract_lane(body)
        if pr_lane != lane:
            continue
        if _pr_body_references_issue(body, issue_number):
            try:
                matches.append(int(pr["number"]))
            except (KeyError, ValueError, TypeError):
                continue
    if len(matches) == 0:
        return None
    if len(matches) > 1:
        # Multiple OPEN PRs in the same lane reference the issue -- the
        # caller has been racing themselves. We pick the lowest number
        # (deterministic, oldest PR wins) and emit a stderr warning so
        # the dashboard [DONE] can flag the ambiguity. We do NOT post
        # DELIVERED silently here: a misleading PR reference would
        # LOCK the wrong PR. Callers should fall back to plain
        # `[RELEASED]` in this case.
        print(
            f"WARN: {len(matches)} OPEN PRs in lane {lane} reference "
            f"#{issue_number}; refusing to pick one to bind to "
            f"[DELIVERED]. Use --release with --note 'delivered:#N' to "
            f"force a specific PR, or close/merge the others first.",
            file=sys.stderr,
        )
        return None
    return matches[0]


@lru_cache(maxsize=8192)
def _compiled_path_pattern(pattern: str) -> re.Pattern[str]:
    """fnmatch regex for one raw pattern under the current platform rules."""
    from fnmatch import translate
    return re.compile(translate(os.path.normcase(pattern)))


@lru_cache(maxsize=65536)
def _normcase_path(path: str) -> str:
    return os.path.normcase(path)


@lru_cache(maxsize=262144)
def _path_matches_pair(path: str, pattern: str) -> bool:
    """Match one immutable (path, pattern) pair, memoized above.

    The glob is compiled to a regex by ``_compiled_path_pattern`` and matched
    with ``re.match`` against the ``os.path.normcase``-normalized FULL path
    AND against the normalized BASENAME, so ``*.lean`` matches both
    ``knot_lean/Foo.lean`` and a bare ``Foo.lean``. The verdict is a pure
    function of its two immutable ``str`` arguments, so the (bounded,
    ``maxsize=262144``) memo can never change it; the compiled-regex and
    normcase helpers are cached separately. Windows normcase and separator
    behavior are retained.
    """
    basename = path.rsplit("/", 1)[-1]
    regex = _compiled_path_pattern(pattern)
    return (regex.match(_normcase_path(path)) is not None
            or regex.match(_normcase_path(basename)) is not None)


@lru_cache(maxsize=8192)
def _expanded_path_pattern(pattern: str) -> tuple[str, ...]:
    """Brace expansion for one immutable caller pattern."""
    return tuple(_expand_brace_groups(pattern))


def _path_matches(path: str, patterns: list[str]) -> bool:
    """Return True if `path` matches any of the caller-provided patterns.

    Each pattern is a glob (fnmatch.fnmatch case-sensitive, `*` / `?` /
    `[abc]`); plain substrings without glob meta are also matched (covers
    the common dispatch form `path/to/file.py`). Symmetric with how GitHub
    UI's PR-files search treats "filter" input -- a worker who filters the
    web UI by filename and pastes the result here gets the same matches.

    Brace groups (`{a,b}`) are expanded first, so `--paths
    'sel/{6,8}-*.yaml'` behaves like the fs-shell glob a worker means
    (#10597) instead of silently matching nothing.

    The fnmatch patterns are anchored to the basename of the path AND to
    the full path, so a pattern like `*.lean` matches `knot_lean/Foo.lean`
    AND `Foo.lean` alone. This is the same convenience offered by the
    existing `grep`/git commands used in the cluster for "where does this
    file live" queries.
    """
    return _path_matches_cached(path, tuple(patterns))


@lru_cache(maxsize=262144)
def _path_matches_cached(path: str, patterns: tuple[str, ...]) -> bool:
    """#24824 -- memoise le verdict par (chemin, motifs) : les deux sont
    invariants d'une issue a l'autre dans le batch, seule la liste suivie
    change (memoisee par racine). Fonction pure de ses deux arguments, donc
    la memoisation ne peut changer aucun verdict."""
    for pat in patterns:
        for p in _expanded_path_pattern(pat):
            if _path_matches_pair(path, p):
                return True
    return False


# #24824 -- memoise le croisement par (motifs, identite + generation de la
# liste suivie). La liste est l'objet _TrackedFiles memoise par racine dans
# _TRACKED_FILES_MEMO (jamais mute en place en production). La cle porte la
# generation _gen, que _TrackedFiles._invalidate() incrémente a chaque
# mutation : un resultat ne peut donc jamais etre servi stale contre une
# liste mutee (contrat test 3031/3040). On garde une reference FORTe vers la
# liste dans la valeur : son id() n'est pas reutilise tant que l'entree vit.
# Seules les listes _TrackedFiles sont memoisees ; une liste brute (mutable)
# ne l'est pas. Le bornage efface (re-calcule) : jamais un verdict faux.
_MATCHING_INDICES_MEMO: dict[tuple, tuple[object, frozenset[int]]] = {}
# #25913 (reponse a la reserve Hermes #4) -- double borne : en NOMBRE d'entrees
# (MAX) et en VOLUME (MAX_INDICES, somme des indices sur tous les frozensets).
# La borne en nombre seule laissait 1024 entrees pleines (chacune jusqu'a la
# liste suivie entiere, ~16k indices) tenir en memoire (~44 Mo de frozensets
# mesurés) ; la borne en indices cumulés plafonne le volume. _SIZE est le
# compteur correspondant, réinitialisé a chaque clear.
_MATCHING_INDICES_MEMO_MAX = 1024
_MATCHING_INDICES_MEMO_MAX_INDICES = 131072  # ~8 listes suivies completes
_MATCHING_INDICES_MEMO_SIZE = 0


def _matching_indices_store(
    key: tuple, tracked: object, indices: frozenset[int]
) -> None:
    """Insère dans ``_MATCHING_INDICES_MEMO`` sous double borne.

    #25913 (reponse a la reserve Hermes #4) : au-dela de la borne en nombre
    d'entrees, la borne en indices cumulés plafonne le volume de frozensets.
    A la limite, la memo entiere est effacée ; c'est une cache pure, l'effacement
    force un re-calcul mais ne change aucun verdict.
    """
    global _MATCHING_INDICES_MEMO_SIZE
    if (len(_MATCHING_INDICES_MEMO) >= _MATCHING_INDICES_MEMO_MAX
            or _MATCHING_INDICES_MEMO_SIZE + len(indices)
            > _MATCHING_INDICES_MEMO_MAX_INDICES):
        _MATCHING_INDICES_MEMO.clear()
        _MATCHING_INDICES_MEMO_SIZE = 0
    _MATCHING_INDICES_MEMO[key] = (tracked, indices)
    _MATCHING_INDICES_MEMO_SIZE += len(indices)


def _matching_tracked_indices(
    patterns: list[str], tracked: list[str]
) -> set[int]:
    """Indices des chemins suivis qui correspondent aux motifs.

    Cette forme en lot est utilisee par `_scopes_intersect`: les motifs
    sont developpes/normalises/compiles une fois par scope, puis chaque
    chemin est normalise une seule fois (par `_TrackedFiles`) et teste
    contre ces regex. La separation du basename se fait toujours sur le
    chemin brut, avant `normcase`, comme dans `fnmatch(path, pattern)` sous
    Windows.

    #24824 -- memoise par (motifs, identite de la liste suivie) : dans le
    batch, les memes perimetres sont recroises a chaque issue sur la meme
    liste suivie. La reference forte vers `tracked` rend l'`id()` stable,
    donc la memoisation ne change aucun verdict (fonction pure).
    """
    # #24824 -- la memo ne porte que sur les listes _TrackedFiles ; la cle
    # porte leur generation _gen, donc toute mutation force le re-calcule
    # (jamais un verdict stale). Une liste brute n'est pas memoisee.
    is_tf = isinstance(tracked, _TrackedFiles)
    if is_tf:
        key = (tuple(patterns), id(tracked), tracked._gen)
        hit = _MATCHING_INDICES_MEMO.get(key)
        if hit is not None:
            return set(hit[1])
    expanded = [p for pattern in patterns
                for p in _expanded_path_pattern(pattern)]
    regexes = [_compiled_path_pattern(p) for p in expanded]
    if not regexes:
        if is_tf:
            _matching_indices_store(key, tracked, frozenset())
        return set()
    pairs = _norm_pairs(tracked)
    result = {
        index for index, (path, basename) in enumerate(pairs)
        if any(rx.match(path) or rx.match(basename) for rx in regexes)
    }
    if is_tf:
        _matching_indices_store(key, tracked, frozenset(result))
    return result


def _compute_scope_intersection_paths(
    my_scope: list[str] | None,
    claim_scope: list[str] | None,
    tracked: list[str] | None,
    limit: int = 25,
) -> tuple[list[str], bool]:
    """Return paths matching BOTH the query scope and the claim's scope.

    #14187 -- a `blocked: true` on a wide `--paths` glob is BINARY today: the
    caller learns WHO blocks but not WHICH files are contested. The lane
    that owns the contested files is the one that wants to act; the others
    are free to write freely (their work does not intersect). Materialising
    the intersection per blocker lets the caller re-scope to lift the block
    without a dashboard round-trip.

    `my_scope` is the caller's `--paths` glob list (None = epic-wide =
    intersects all claim scopes). `claim_scope` is the active claim's
    declared `paths:` (None = epic-wide). `tracked` is the repo's
    git-ls-files output (None = no walk available; intersection becomes
    empty, fail-closed the same way `_filter_by_claim_scope` does on a
    missing tree).

    Returns `(paths, is_complete)`: the list of tracked files matching
    BOTH sides, and a boolean saying whether the list was TRUNCATED at
    `limit` (caller should warn on stderr so a lane knows it sees a
    sample, not the full intersection). Empty list means either side is
    empty in practice (no tracked files matched both) OR `tracked is
    None` (no walk possible). Epic-wide on either side = full
    intersection of the OTHER side against `tracked`.
    """
    if tracked is None:
        return [], False
    if not my_scope or not claim_scope:
        # Epic-wide on either side -> no scope intersection to enumerate.
        # The claim (or the caller) is wildcards-free, so the BLOCKED
        # verdict stays binary from the file-list perspective.
        return [], False
    common = (_matching_tracked_indices(my_scope, tracked)
              & _matching_tracked_indices(claim_scope, tracked))
    matches: list[str] = []
    for index, path in enumerate(tracked):
        if index in common:
            matches.append(path)
            if len(matches) > limit:
                return matches[:-1], True
    return matches, False


def _compute_free_paths(
    my_scope: list[str] | None,
    blocking_claims: dict[str, ClaimEvent],
    tracked: list[str] | None,
    limit: int = 25,
) -> tuple[list[str], bool]:
    """Return paths in `my_scope` that intersect NO active blocker claim.

    #14187 -- the dual of `_compute_scope_intersection_paths`: a lane that
    sees 3 blockers across 12 files in the scope needs to know which 9 are
    free, not just which 3 are locked. The list is the FILES THAT THE LANE
    CAN EDIT WITHOUT WAITING for any blocker to release or re-scope.

    `blocking_claims` is the post-filter `others` dict (already scoped to
    the caller's `my_scope` by `_filter_by_claim_scope`). Each claim's
    scope is checked; a path is "free" iff no claim's `_path_matches`
    says yes. Epic-wide claims (no `paths:`) make the entire `my_scope`
    non-free, so the function returns `([], False)` when any blocker is
    epic-wide -- the human verdict "all files blocked" is then exact, not
    a sample.
    """
    if tracked is None:
        return [], False
    if not my_scope:
        return [], False
    claim_scopes = [ev.get("paths") for ev in blocking_claims.values()]
    if any(scopes is None for scopes in claim_scopes):
        # Epic-wide blocker locks the whole `my_scope`.
        return [], False
    scoped_claims = [scopes for scopes in claim_scopes if scopes]
    # Empty blocker set after scope-filter -> the entire `my_scope` is
    # free. Walk the tracked files (constrained by `my_scope`) and
    # collect the matches. This is the disjoint case the lane-claim
    # guard relies on: rc=0 (clear), free_paths = the whole caller scope.
    if not scoped_claims:
        blockers: set[int] = set()
    else:
        blockers = set()
        for scopes in scoped_claims:
            blockers.update(_matching_tracked_indices(scopes, tracked))
    in_scope = _matching_tracked_indices(my_scope, tracked)
    free: list[str] = []
    for index, path in enumerate(tracked):
        if index not in in_scope or index in blockers:
            continue
        free.append(path)
        if len(free) > limit:
            return free[:-1], True
    return free, False


# --- formatted output --------------------------------------------------------

_CLAIM_BODY_TMPL = (
    "[CLAIMED] lane {lane} -- {intention}{paths_clause}\n\n"
    "(check_lane_claim #9774 -- server-stamped UTC; body timestamps are NOT "
    "authoritative. Release with `[RELEASED]` when your PR lands.)\n"
)
_RELEASE_BODY_TMPL = (
    "[RELEASED] lane {lane} -- {note}{paths_clause}\n"
)
# #12386 v2 -- `[DELIVERED]` carries an explicit PR reference. The `locked:
# True` reducer branch on `_fetch_pr_state(pr_ref) == "MERGED"` is the
# v2 gate; a plain `[RELEASED]` would only free the active_claims slot,
# losing the merged-link that powers the LOCKED verdict above. The
# `--release` flow in `main` chooses DELIVERED when (a) the caller has
# exactly one OPEN PR in their lane referencing the issue (body or
# refs/closes), and (b) the PR number parses; otherwise it falls back to
# RELEASED for backwards compat (caller can be releasing without an OPEN
# PR -- the "released" plain form still applies).
_DELIVERED_BODY_TMPL = (
    "[DELIVERED] lane {lane} -- PR #{pr_ref}{paths_clause}\n\n"
    "(#12386 v2: PR state-bound. While the PR is OPEN the lane keeps an "
    "active claim that blocks cross-lane claims; once the PR is MERGED on "
    "main the claim is `locked: True` and a `[OVERRIDE]` is required to "
    "re-open. A `Closes #N` in the next PR body or `gh issue close --reason "
    "COMPLETED` will retire the claim.)\n"
)


def _paths_clause(paths: list[str] | None) -> str:
    """Render a `paths:` scope clause for a claim/release marker (#11064).

    The reader (`_PATHS_CLAUSE_RE`) parses the clause at END OF LINE
    (`paths\\s*:\\s*([^\\n]+?)\\s*$`), so the clause is always the LAST element
    of the marker line. Empty when `paths` is None -- the marker stays
    epic-wide (legacy semantics, preserved). `--paths` provided on a posting
    path was previously DROPPED SILENTLY: the caller believed the claim was
    scoped while the organ read it epic-wide (maximally blocking). This
    function is the fix that makes the scope survive the round-trip.

    #23720 -- the tokens are NORMALIZED before being rendered: the clause
    that leaves this function is the one the reader will parse, so it must
    already be in the normalized spelling (a path wrapped in backticks is
    written back bare). The reader normalizes too -- this is the write-side
    half of the same contract, so a claim READS the same as it was WRITTEN.
    """
    if not paths:
        return ""
    normalized = [t for t in (_normalize_path_token(p) for p in paths) if t]
    if not normalized:
        return ""
    return " -- paths: " + ", ".join(normalized)


def _fmt_utc(iso: str | None) -> str:
    return (iso or "?").replace("T", " ").replace("Z", " UTC")


def _scope_zero_coverage_warning(
    scope: list[str] | None,
    repo_root: str | None = None,
) -> dict | None:
    """Return a warning dict if `scope` matches zero tracked files. None otherwise.

    #10597 bonus -- a lane declaring a scope that matches nothing is
    INDISTINGUISHABLE from a legitimately-empty scope (both read "the
    globs do not cover any file"). Without a positive control the lane
    never learns its lock is empty until the next round of arbitration.
    Walk the tracked files under `repo_root` (default: cwd) and return
    a structured warning when none match. Non-blocking by design: the
    gate is the structured claim, this is a usability hint.

    The walk is best-effort: when not in a git repo, or when the walk
    fails for any reason, return None. The warning is a polite nudge,
    not a structural guarantee.
    """
    if not scope:
        return None  # unscoped -> nothing to warn about
    if repo_root is None:
        repo_root = os.getcwd()
    try:
        proc = subprocess.run(
            ["git", "-C", repo_root, "ls-files"],
            capture_output=True, text=True, timeout=10,
            encoding="utf-8", errors="replace",  # #12811
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    tracked = [ln for ln in proc.stdout.splitlines() if ln]
    if not tracked:
        return None
    # Apply fnmatch (with brace expansion) per file. The first hit
    # short-circuits -- we only need to know "at least one file matches".
    for path in tracked:
        if _path_matches(path, scope):
            return None
    return {"scope": scope, "tracked_count": len(tracked)}


# --- #10881 lint: malformed paths: clauses -----------------------------------
# 2026-08-14 morning on #10678: four markers, all misread SILENTLY, two lanes
# blocked 1.5h. The lint fires on stderr when a marker is READ -- visible to
# any lane running the check, NEVER changing a verdict. Three checks:
#   1. marker without a `paths:` clause -> INFO naming the epic-wide effect
#      (the information that was missing in all four cases).
#   2. implausible glob (em-dash, colon-space, escaped comma, >120 chars) ->
#      WARN "glob suspect (prose avalée ?)" -- the prose-after-clause trap.
#   3. glob matching zero tracked files -> WARN "glob sans correspondance".
#      A dead glob is almost always a typo or prose. Best-effort: when the
#      git walk fails (not a repo), the no-match check silently skips.
# Selectivity is the acceptance's core ("la moitié qui compte"): a well-formed
# marker (`paths: a/b.lean, a/c.lean`, two existing files) produces NOTHING.

_IMPLAUSIBLE_SUBSTRINGS = ("—", "–", "\\,")


def _glob_implausible(glob: str) -> bool:
    """True when a `paths:` entry cannot plausibly be a repo path (prose)."""
    if len(glob) > 120:
        return True
    if any(s in glob for s in _IMPLAUSIBLE_SUBSTRINGS):
        return True
    if re.search(r":\s", glob):  # colon followed by whitespace = prose
        return True
    return False


class _TrackedFiles(list):
    """Liste des fichiers suivis, avec ses formes normalisees en cache.

    #22983 -- `normcase` etait appele deux fois par chemin compare, et le
    chemin etait compare a chaque glob : ~5,2 M appels pour 40 numeros.
    Les formes normalisees sont calculees ici, UNE FOIS par liste.
    """

    __slots__ = ("_norm", "_exact", "_bases", "_gen")

    def __init__(self, items):
        super().__init__(items)
        self._norm = None
        self._exact = None
        self._bases = None
        self._gen = 0

    def _invalidate(self):
        self._norm = self._exact = self._bases = None
        # #24824 -- toute mutation change la generation : la memo de
        # _matching_tracked_indices (clee sur _gen) ne sert donc jamais un
        # resultat stale contre une liste mutee (contrat test 3031/3040).
        self._gen += 1

    def __setitem__(self, key, value):
        super().__setitem__(key, value)
        self._invalidate()

    def __delitem__(self, key):
        super().__delitem__(key)
        self._invalidate()

    def append(self, item):
        super().append(item)
        self._invalidate()

    def extend(self, items):
        # An iterator can fail after partially extending the list.
        try:
            super().extend(items)
        finally:
            self._invalidate()

    def insert(self, index, item):
        super().insert(index, item)
        self._invalidate()

    def pop(self, index=-1):
        item = super().pop(index)
        self._invalidate()
        return item

    def remove(self, item):
        super().remove(item)
        self._invalidate()

    def clear(self):
        super().clear()
        self._invalidate()

    def reverse(self):
        super().reverse()
        self._invalidate()

    def sort(self, *args, **kwargs):
        try:
            super().sort(*args, **kwargs)
        finally:
            self._invalidate()

    def __iadd__(self, items):
        self.extend(items)
        return self

    def __imul__(self, count):
        super().__imul__(count)
        self._invalidate()
        return self

    @property
    def norm_pairs(self) -> list[tuple[str, str]]:
        """Paires (chemin normalise, nom de base normalise)."""
        if self._norm is None:
            self._norm = [
                (os.path.normcase(p), os.path.normcase(p.rsplit("/", 1)[-1]))
                for p in self
            ]
        return self._norm

    @property
    def exact_paths(self) -> set[str]:
        """Chemins normalises, pour la resolution O(1) des motifs litteraux."""
        if self._exact is None:
            self._exact = {npath for npath, _ in self.norm_pairs}
        return self._exact

    @property
    def exact_bases(self) -> set[str]:
        """Noms de base normalises, pour la resolution O(1) des litteraux."""
        if self._bases is None:
            self._bases = {nbase for _, nbase in self.norm_pairs}
        return self._bases


# #22983 -- memo de processus de la liste des fichiers suivis, par racine.
# Le batch de claims demande la liste pour CHAQUE issue ; sans memo, le
# `git ls-files` (~15 172 chemins) est relance par issue. Mesure du
# 2026-11-05 (profil sur `_run_check`) : apres l'optimisation du matching
# de globs, la lecture de la sortie des sous-processus representait 84 %
# du temps restant du check.
#
# Seuls les SUCCES sont memoisees : un echec (liste `None`) reste
# re-tente au check suivant et reste fail-CLOSED a chaque appel.
_TRACKED_FILES_MEMO: dict[str, list[str]] = {}


def _git_tracked_files(repo_root: str | None = None) -> list[str] | None:
    """Best-effort `git ls-files` under repo_root (cwd default). None on failure.

    Mirrors the walk of `_scope_zero_coverage_warning` -- the one source of
    "which files does the repo track" for both callers.

    #22983 -- le resultat reussi est memoise par racine de depot (le batch
    de claims relancait `git ls-files` sur les memes ~15 172 chemins pour
    chaque issue).
    """
    if repo_root is None:
        repo_root = os.getcwd()
    memo = _TRACKED_FILES_MEMO.get(repo_root)
    if memo is not None:
        return memo
    try:
        proc = subprocess.run(
            ["git", "-C", repo_root, "ls-files"],
            capture_output=True, text=True, timeout=10,
            encoding="utf-8", errors="replace",  # #12811
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    tracked = [ln for ln in proc.stdout.splitlines() if ln]
    if not tracked:
        return None
    # #22983 -- les formes normalisees (chemin + nom de base) sont
    # attachees a la liste : elles ne dependent que de la liste, et la
    # liste est deja memoisee par racine. Le matching de globs les
    # reutilise au lieu de normaliser chaque chemin a chaque glob.
    tracked = _TrackedFiles(tracked)
    _TRACKED_FILES_MEMO[repo_root] = tracked
    return tracked


# #22983 -- les caracteres qui rendent un motif non litteral pour `fnmatch`
# (`*`, `?`, `[...]`). `{`/`}` sont exclus : les groupes d'accolades sont
# deployes par `_expand_brace_groups` AVANT ce test, donc un motif porte
# de `{` a ce stade est deja deploye en litteraux.
_GLOB_META = re.compile(r"[*?\[]")


def _norm_pairs(tracked) -> list[tuple[str, str]]:
    """Paires (chemin normalise, nom de base normalise) de la liste donnee."""
    if isinstance(tracked, _TrackedFiles):
        return tracked.norm_pairs
    return [(os.path.normcase(p), os.path.normcase(p.rsplit("/", 1)[-1]))
            for p in tracked]


# #24824 -- memo par (charge, identite + generation de la liste suivie) pour
# les fonctions pures de (charge, tracked). `tracked` est l'objet
# _TrackedFiles memoise par racine (_TRACKED_FILES_MEMO), jamais mute en
# place en production ; la cle porte _gen, que _TrackedFiles._invalidate()
# incremente a chaque mutation, donc un resultat ne peut jamais etre servi
# stale contre une liste mutee (contrat test 3031/3040). Reference FORTe vers
# la liste dans la valeur : son id() n'est pas reutilise tant que l'entree
# vit. Une liste brute (mutable) n'est jamais memoisee ; le bornage efface
# (re-calcule). Jamais un verdict faux.
_MISS = object()


class _TrackedScopedMemo:
    """Memo bornee des fonctions pures de (charge, liste suivie)."""

    __slots__ = ("_d", "_max")

    def __init__(self, maxsize: int) -> None:
        self._d: dict = {}
        self._max = maxsize

    def get(self, payload, tracked):
        if isinstance(tracked, _TrackedFiles):
            hit = self._d.get((payload, id(tracked), tracked._gen), _MISS)
            if hit is not _MISS:
                return hit[1]
        return _MISS

    def put(self, payload, tracked, value) -> None:
        if not isinstance(tracked, _TrackedFiles):
            return
        if len(self._d) >= self._max:
            self._d.clear()
        self._d[(payload, id(tracked), tracked._gen)] = (tracked, value)


_GLOB_TRACKED_MEMO = _TrackedScopedMemo(16384)
_CORRECTION_MEMO = _TrackedScopedMemo(16384)


def _glob_matches_tracked(glob: str, tracked: list[str]) -> bool:
    """True when at least one tracked file matches the glob (fnmatch, basename-or-full).

    #22983 -- le motif est compile UNE FOIS par glob, et non une fois par
    chemin compare. Mesure du 2026-11-05 (profil sur `_run_check`) : le
    check d'un issue coutait 0,94 s, dont 87 % dans ce matching --
    731 448 `normcase` et 365 352 `translate` pour trois checks, parce que
    `fnmatch.fnmatch` normalise et retranscrit le motif a chaque chemin.
    La correction compile le motif une fois et normalise le chemin une
    fois.

    **La semantique est inchangee** : `fnmatch.fnmatch(n, p)` vaut
    exactement `re.match(translate(normcase(p)), normcase(n))`, et le nom
    de base reste calcule sur le chemin BRUT separe par `/` -- le separer
    apres `normcase` serait faux sous Windows, ou `normcase` transforme
    les separateurs de chemin en antislash et le nom de base ne serait
    plus extrait.
    """
    cached = _GLOB_TRACKED_MEMO.get(glob, tracked)
    if cached is not _MISS:
        return cached
    result = _glob_matches_tracked_uncached(glob, tracked)
    _GLOB_TRACKED_MEMO.put(glob, tracked, result)
    return result


def _glob_matches_tracked_uncached(glob: str, tracked: list[str]) -> bool:
    """Corps de `_glob_matches_tracked`, sans memo (balayage par glob)."""
    from fnmatch import translate
    patterns = _expand_brace_groups(glob)
    if not patterns:
        return False

    # #22983 -- motif LITTERAL (aucun caractere special de `fnmatch`) :
    # resolution par table de hachage, sans balayer les chemins. Un
    # litteral n'a pas de caractere special, donc `fnmatch` le traite
    # comme une comparaison d'egalite -- sur le chemin complet OU sur le
    # nom de base, comme le matching general.
    if all(not _GLOB_META.search(p) for p in patterns):
        norm = [os.path.normcase(p) for p in patterns]
        if isinstance(tracked, _TrackedFiles):
            if any(p in tracked.exact_paths for p in norm):
                return True
            return any(p in tracked.exact_bases for p in norm)
        for path in tracked:
            npath = os.path.normcase(path)
            nbase = os.path.normcase(path.rsplit("/", 1)[-1])
            if npath in norm or nbase in norm:
                return True
        return False

    regexes = []
    for pat in patterns:
        regexes.append(re.compile(translate(os.path.normcase(pat))))
    for npath, nbase in _norm_pairs(tracked):
        for rx in regexes:
            if rx.match(npath) or rx.match(nbase):
                return True
    return False


# #13129 -- proximity suggestion for dead globs. When a declared glob matches
# ZERO tracked files AND the glob's basename exists UNIQUE elsewhere in the
# tracked tree, suggest the real path so the writer can fix the typo at the
# call site. The threshold prevents the false-positive on README.md /
# MANIFEST.md / __init__.py (basenames that legitimately appear hundreds of
# times). Returns None when the suggestion would be ambiguous or noise-prone.
_PROXIMITY_BASENAME_LIMIT = 5  # > N occurrences => basename is too generic.


def _suggest_path_correction(glob: str, tracked: list[str]) -> str | None:
    """Best-effort 'did you mean ... ?' suggestion for a dead glob (#13129).

    The glob's BASENAME must appear EXACTLY once in the tracked tree for a
    suggestion to be returned. Multiple matches = ambiguous (the writer must
    pick by intent, not by basename). Zero matches = no candidate (a brand
    new file -- the legitimate future case the warn was never meant to
    block, see #12740).

    The threshold (_PROXIMITY_BASENAME_LIMIT = 5) caps the suggestion at
    basenames that survive as legitimate identifiers: README.md, MANIFEST.md
    and __init__.py each have hundreds of occurrences across the repo and
    would mislead more often than they would help. A basename that appears
    between 1 and 5 times IS likely a typo (the writer meant one specific
    file and the regex did not pick the right one).
    """
    cached = _CORRECTION_MEMO.get(glob, tracked)
    if cached is not _MISS:
        return cached
    result = _suggest_path_correction_uncached(glob, tracked)
    _CORRECTION_MEMO.put(glob, tracked, result)
    return result


def _suggest_path_correction_uncached(glob: str, tracked: list[str]) -> str | None:
    """Corps de `_suggest_path_correction`, sans memo (balayage des chemins)."""
    if not glob or "/" not in glob:
        return None
    basename = glob.rsplit("/", 1)[-1]
    if not basename or basename.startswith(".") and len(basename) <= 2:
        return None
    matches = [t for t in tracked if t.endswith("/" + basename)]
    if not matches or len(matches) > _PROXIMITY_BASENAME_LIMIT:
        return None
    if len(matches) == 1:
        return matches[0]
    # 2..5 matches: pick the one sharing the LONGEST prefix with the dead glob
    # (directory proximity beats basename uniqueness). Return it only when the
    # picked candidate is strictly closer than the runner-up.
    matches.sort(key=lambda t: -len(_common_prefix(glob, t)))
    best, second = matches[0], matches[1] if len(matches) > 1 else ""
    if _common_prefix(best, glob) > _common_prefix(second, glob):
        return best
    return None


def _common_prefix(a: str, b: str) -> str:
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return a[:n]


# #13129 motif B -- detect missing-comma in a glob. The mistake pattern is
# `paths: a.py b.py` where the writer forgot the comma; the parser treats
# the whole thing as ONE glob that matches nothing. We flag when a glob
# contains a SPACE and at least two SPACE-separated tokens each LOOK like a
# path (contain a `/` OR end with a tracked-file extension).
#
# #13486: SINGLE machinerie. The canonical implementation lives in
# `scripts/ci/emit_dead_scope_warnings.py` (the CI helper that emits
# `::notice::` annotations and the `dead_scope_suggestions` JSON line).
# This module DELEGATES -- the regex + heuristic are imported from there.
# Do not re-implement them here; if you need to change motif B detection,
# change the helper and re-export.
_PATHLIKE_TOKEN_RE = None  # back-compat alias (lazy-resolved on first call)


def _looks_like_missing_comma(glob: str) -> list[str] | None:
    """Delegate to the SINGLE motif-B machinerie (#13486).

    The canonical implementation lives in `emit_dead_scope_warnings.py`
    (`_missing_comma_tokens`). We import it lazily so `import check_lane_claim`
    does not require the helper to be on sys.path (the helper sits in
    `scripts/ci/`, imported only by the CI advisory job).
    """
    try:
        from scripts.ci.emit_dead_scope_warnings import _missing_comma_tokens  # type: ignore  # noqa: E501
    except Exception:
        try:
            # Fallback path when this module is invoked as `python -m scripts.check_lane_claim`
            from scripts.ci.emit_dead_scope_warnings import _missing_comma_tokens  # type: ignore  # noqa: E501,F811
        except Exception:
            return None
    return _missing_comma_tokens(glob)


_INFERRED_PATH_PATTERNS = (
    # French/English label keywords fleet uses to advertise intent in prose.
    # The patterns match the LABEL token followed by a colon and the path; the
    # path is captured (group 1) and stripped of trailing punctuation. The
    # regex is anchored at the start of the comment (`(?im)`) so a `Path:`
    # mentioned MID-sentence (the "discussion" form, not the "announcement"
    # form) does not feed the inference. The first hit wins -- the comment is
    # expected to name ONE path per label, the same way `--paths` takes one
    # file per argument. (#11755 acceptance #2.)
    re.compile(r"(?im)^\s*Path\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Paths\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Fichier\s*:\s*([^\n]+?)\s*$"),
    re.compile(r"(?im)^\s*Notebook\s*:\s*([^\n]+?)\s*$"),
    # Inline label form: `[CLAIMED] lane <...> — Path: GenAI/foo.ipynb`. The
    # marker line itself is allowed to carry the announcement -- the body of
    # the marker line is what feeds the reducer, so it is also where the
    # announcement lives in the #11112 corpus. The regex is line-anchored but
    # accepts any text before the label, so the marker decoration (`- **[`,
    # `> [`, `## [`) does not void the match.
    re.compile(r"(?im)^\s*.*?Path\s*:\s*([^\n]+?)\s*$"),
)


def _infer_paths_from_body(body: str | None) -> list[str]:
    """Best-effort extraction of a `paths:` clause from prose (#11755 Piste 2).

    A lane that writes `Path : MyIA.AI.Notebooks/...ipynb` in the BODY of its
    comment has the right intent but the wrong syntax: the organ reads the
    `paths:` MACHINE clause only, sees None, and promotes the claim to
    epic-wide silently. We mine the body for a plausible path and surface it
    on stderr as a SUGGESTION, never as a verdict: the lane keeps its
    epic-wide semantics and must reissue the claim with the explicit `paths:`
    clause to bind it. The mine is a hint, not a guess -- guessing a scope
    would be the mirror image of the current defect.

    Returns the list of unique inferred paths (empty list when none of the
    labels appear). Order is the body order so the first hit is the first
    advertised intent (the natural reading order).
    """
    if not body:
        return []
    seen: set[str] = set()
    out: list[str] = []
    for pat in _INFERRED_PATH_PATTERNS:
        for m in pat.finditer(body):
            raw = m.group(1).strip().rstrip(".,;:")
            if not raw or raw in seen:
                continue
            seen.add(raw)
            out.append(raw)
    return out


def _lint_claim_events(
    events: list[ClaimEvent],
    issue_number: int | None,
    repo_root: str | None = None,
    tracked: list[str] | None = None,
    active_claims: dict[str, ClaimEvent] | None = None,
    others_verdict: dict[str, ClaimEvent] | None = None,
    my_lane: str | None = None,
) -> None:
    """Emit WARN/INFO lines for malformed claim markers (#10881). Non-blocking.

    Runs on OPEN and OVERRIDE markers only: a close marker is always a full
    lane-close (its scope is informational, #10419), so an epic-wide release
    is semantically identical to a scoped one -- nothing to warn about. The
    lint only prints to stderr; verdicts are untouched. `tracked` lets a
    caller that already walked the repo (#10958 empty-scope witness) reuse
    the list instead of paying the walk twice.

    #11755: when an OPEN marker has no `paths:` clause AND its body advertises
    a plausible path via `Path:` / `Paths:` / `Fichier:` / `Notebook:`, the
    WARN echoes the inferred path AND the expected shape. The marker is NOT
    re-classified (legacy semantics preserved -- see #11755 Piste 1 rationale).
    The lane keeps its epic-wide read; the warning is a usability nudge to
    reissue with the explicit clause.

    #12072: distinct from the #11755 nudge, when the event carries the
    structured `scope_declared_off_marker` signal (a line-start `paths?`
    clause on a SEPARATE line of the comment), an explicit WARN names the
    faulty line and the expected marker-line syntax. Fires only on the
    signal -- an intentional epic-wide declaration (no off-marker clause)
    stays silent, so the lint never penalises a deliberate full-lane lock.

    #12327 (verdict qualifier): when `active_claims` and `others_verdict` are
    provided (caller has already reduced), each epic-wide marker is qualified
    by its EFFECTIVE state at the time of the verdict:
    - **superseded** by a later claim of the same lane (the marker exists as
      legacy noise, the active claim supersedes it -- print as hygiene debt,
      not as a blocker);
    - **hors scope declare** when the lane's claim does NOT intersect the
      verdict's `others` set (the claim was epic-wide in form but did not
      actually block the caller -- print as informational, never as `il bloque`);
    - **il bloque** ONLY when the lane IS in `others_verdict` (the claim is
      what the reducer actually kept against the caller).
    Without these args, the lint falls back to the legacy behaviour (every
    epic-wide marker prints `il bloque`), which is the bug #12327 names.

    #28669 (scoped liveness): the SCOPED branch below used to WARN on every
    dead glob of every open/override marker, including markers their lane has
    since superseded or released -- 90 of the 99 dead globs on the recorded
    batch (`scripts/tests/fixtures/claim_grammar/batch.json`, 14 issues) were
    carried by a marker that no longer holds anything. When `active_claims`
    is provided, a dead glob WARNs only when the marker IS its lane's active
    claim; the others are counted and restated as ONE `INFO:` line at the end
    of the function (observability: the organ says what it withheld). Without
    `active_claims` the branch is unchanged, exactly like #12327's fallback.
    A marker with no lane token cannot be proven inactive and keeps its WARN.
    """
    if tracked is None:
        tracked = _git_tracked_files(repo_root)
    # #11755: build a comment-body lookup keyed by the comment url so the lint
    # can mine the body of the marker line for an inferred `Path:` clause and
    # echo it on stderr next to the WARN. One walk per check is cheap, and the
    # lookup is bounded by the comments list (not the events list, which can
    # share a body across multiple marker lines -- one comment = many events).
    body_by_url: dict[str, str] = {}
    for ev in events:
        url = ev.get("url")
        if url and url not in body_by_url:
            # The event dict carries no body; pull it from the events we
            # already walked (events are built from `comment` dicts that have
            # both body and url -- see `_parse_claim_events`).
            pass  # the real source of bodies is `payload["comments"]` below
    # #28669 -- compteur des globs morts ETENDUS (marqueur non actif). Une
    # bride silencieuse doit se dire : l'organe nomme en une ligne ce qu'il
    # n'a pas signale, sinon la qualification ressemble a une reparation du
    # defaut qu'elle masque.
    silenced_dead_globs: dict[str, int] = {}
    silenced_superseded = 0
    silenced_released = 0
    for ev in events:
        if ev.get("action") not in ("open", "override"):
            continue
        if ev.paths is None:
            # #12072 -- the structured off-marker signal. Fires ONLY when the
            # comment declares a scope somewhere other than the marker line
            # (a `Paths:`/`path:`/`Path :` line in a separate paragraph): the
            # reducer could not read it, so the claim reduced to EPIC-WIDE
            # while the writer believed it scoped. Explicit intent stays
            # legitimate (no signal -> no noise); the claim is NOT re-scoped.
            off_marker = ev.scope_declared_off_marker
            if off_marker:
                print(
                    f"WARN: scope declare hors ligne de marqueur -- cette "
                    f"declaration n'est PAS lue (#12072) : "
                    f"{off_marker[0]!r} (lane {ev.lane or '?'}). "
                    f"La clause paths: doit etre SUR la ligne du marqueur : "
                    f"`[CLAIMED] lane <machine:workspace> -- paths: <g1>, <g2>`.",
                    file=sys.stderr,
                )
            inferred = _infer_paths_from_body(ev.get("_body"))
            inferred_str = (
                " ; chemin(s) inféré(s) du body : "
                + ", ".join(inferred)
                if inferred
                else ""
            )
            # #12327 -- qualify the epic-wide lint by the verdict the reducer
            # actually reached. Three buckets (others_verdict may be None when
            # the caller has not yet reduced -- legacy path keeps the old
            # `il bloque` wording for back-compat):
            ev_lane = ev.lane or "?"
            ev_active = active_claims.get(ev_lane) if active_claims else None
            in_others = (others_verdict is not None
                         and ev_lane in others_verdict)
            if (active_claims is not None
                    and ev_active is not None
                    and ev_active is not ev
                    and _event_is_active_for(ev, ev_active)):
                # The marker is shadowed by a later active claim of the SAME
                # lane -- superseded, sans effet. Hygiene debt: the lane should
                # [RELEASED] the old marker, but the organ never blocks on it.
                print(
                    f"INFO: marqueur {ev.marker} epic-wide SUPERSEDED "
                    f"(lane {ev_lane}) -- un claim actif ulterieur de la "
                    f"meme lane tient le verrou (scope: {ev_active.get('paths') or 'epic-wide'}). "
                    f"Sans effet sur le verdict. Hygiene: "
                    f"`[RELEASED]` l'ancien marqueur (cf. #12327).{inferred_str}",
                    file=sys.stderr,
                )
                continue
            if others_verdict is not None and not in_others and ev_lane != my_lane:
                # Epic-wide form, but the lane did NOT survive the reducer's
                # scope filter: either the lane re-posted a scoped claim, or
                # the caller declared `--paths` and the claim does not
                # intersect. The lint must NOT say `il bloque`.
                print(
                    f"INFO: marqueur {ev.marker} epic-wide (lane {ev_lane}) "
                    f"-- SANS effet sur #{issue_number} "
                    f"(claim de la lane filtre par scope ou re-poste depuis). "
                    f"Forme attendue : `[CLAIMED] lane <machine:workspace> "
                    f"-- paths: <g1>, <g2>` (cf. #11755).{inferred_str}",
                    file=sys.stderr,
                )
                continue
            # Legacy wording: the marker IS in `others_verdict` (real blocker)
            # OR the caller has not reduced yet (back-compat). Keep the
            # original `il bloque toutes les autres lanes` text.
            print(
                f"INFO: marqueur {ev.marker} epic-wide (pas de clause paths:) "
                f"-- il bloque toutes les autres lanes sur #{issue_number} "
                f"(lane {ev_lane}).{inferred_str} "
                f"Forme attendue : `[CLAIMED] lane <machine:workspace> "
                f"-- paths: <g1>, <g2>` (cf. #11755).",
                file=sys.stderr,
            )
            continue
        # #28669 -- la branche SCOPEE n'avait aucune qualification de
        # vivacite : tout evenement open/override portant un glob mort
        # produisait son WARN, y compris un marqueur que sa lane a depuis
        # superseded ou libere. Le WARN ne parle que sur le claim ACTIF de sa
        # lane -- le seul cas ou l'auteur peut encore corriger sa clause, et
        # le seul ou le glob mort decrit un perimetre courant. Mesure sur le
        # lot enregistre (14 issues) : 90 des 99 globs morts portaient un
        # marqueur non actif. Sans `active_claims` (appelant qui n'a pas
        # reduit), la branche garde son comportement d'origine, comme la
        # branche epic-wide de #12327. Un marqueur SANS lane ne peut pas etre
        # prouve non actif : il garde son WARN.
        ev_lane = ev.lane or "?"
        ev_active = (active_claims.get(ev.lane)
                     if (active_claims is not None and ev.lane) else None)
        marker_is_live = (active_claims is None or ev.lane is None
                          or ev_active is ev)
        # #26657 -- les resolutions de scope de l'evenement (calculees par
        # l'appelant), indexees par glob mort.
        resolved_map = {note["glob"]: note
                        for note in (ev.get("scope_resolution") or [])}
        for g in ev.paths:
            if _glob_implausible(g):
                print(
                    f'WARN: glob suspect (prose avalée ?) : "{g}" '
                    f"(lane {ev.lane or '?'})",
                    file=sys.stderr,
                )
            # #26657 -- un glob RESOLU (PR ouverte, renommage, basename
            # unique) n'est pas un glob sans correspondance : le scope est
            # vivant, et le WARN desornerait une lane dont le perimetre est
            # correct. On le dit, on nomme la resolution.
            resolution = resolved_map.get(g)
            if resolution is not None:
                print(
                    f'INFO: glob resolu : "{g}" -> '
                    f'{", ".join(resolution["resolved_to"])} '
                    f'(lane {ev.lane or "?"}, {resolution["how"]}) -- '
                    f"l'organe resout ce perimetre ; le WARN porte sur le "
                    f"glob DECLARE, qui ne matche toujours rien (#26657).",
                    file=sys.stderr,
                )
            if tracked is not None and not _glob_matches_tracked(g, tracked):
                if not marker_is_live:
                    # #28669 -- marqueur superseded ou libere : le glob mort
                    # ne decrit plus aucun perimetre courant. On compte pour
                    # le dire en une ligne a la fin, on ne WARN pas.
                    silenced_dead_globs[ev_lane] = (
                        silenced_dead_globs.get(ev_lane, 0) + 1)
                    if ev_active is None:
                        silenced_released += 1
                    else:
                        silenced_superseded += 1
                    continue
                print(
                    f'WARN: glob sans correspondance : "{g}" '
                    f"(lane {ev.lane or '?'})",
                    file=sys.stderr,
                )
                # #13129 motif B -- missing comma between paths. Fires when
                # the glob contains whitespace AND >=2 tokens each look path-
                # shaped. The classic typo is `paths: a.py b.py` which the
                # parser treats as a single glob that matches nothing.
                pathlike_tokens = _looks_like_missing_comma(g)
                if pathlike_tokens:
                    candidates = ", ".join(repr(t) for t in pathlike_tokens)
                    print(
                        f'WARN: glob ressemble a plusieurs chemins separes '
                        f"par ESPACE au lieu d'une virgule : {candidates}. "
                        f"Le parser n'a vu qu'un seul glob (motif B, #13129).",
                        file=sys.stderr,
                    )
                # #13129 motif A/C -- proximity suggestion. When the basename
                # of the dead glob exists UNIQUE elsewhere in the tree,
                # suggest the real path. Best-effort, non-blocking.
                elif (suggestion := _suggest_path_correction(g, tracked)) is not None:
                    print(
                        f"WARN: glob sans correspondance : \"{g}\" -- "
                        f"did you mean {suggestion!r} ? (basename unique, "
                        f"#13129 motif A/C)",
                        file=sys.stderr,
                    )
    # #28669 -- restitution de la bride. Le WARN ne parle plus sur un
    # marqueur non actif, mais l'organe ne se tait pas : il dit combien de
    # globs morts il a etendus, sur quelles lanes, et pourquoi. Un lecteur
    # qui voit disparaitre 90 WARN doit pouvoir verifier que rien n'est
    # cache ; un marqueur superseded reste une dette d'hygiene
    # (`[RELEASED]` l'ancien), pas une alerte de perimetre.
    if silenced_dead_globs:
        total_silenced = sum(silenced_dead_globs.values())
        detail = ", ".join(
            f"{lane}: {n}" for lane, n in sorted(silenced_dead_globs.items())
        )
        print(
            f"INFO: {total_silenced} glob(s) mort(s) porte(s) par des "
            f"marqueurs NON ACTIFS, non signale(s) "
            f"({silenced_superseded} superseded, {silenced_released} sans "
            f"claim actif) -- le WARN ne parle que sur le claim actif de sa "
            f"lane (#28669). Par lane : {detail}.",
            file=sys.stderr,
        )


def _event_is_active_for(legacy: ClaimEvent, active: ClaimEvent) -> bool:
    """True when `active` is the live claim that supersedes `legacy`.

    Two markers from the SAME lane supersede each other when the active one
    was posted LATER (later `created_at`) OR carries a `paths:` clause (the
    legacy was epic-wide, the active is scoped -- the scoped form is more
    precise and replaces the legacy intent). If the active marker is OLDER
    than the legacy one, this is a sequence anomaly -- the legacy was
    INTENDED to supersede the active, and the active is itself legacy
    noise; in that case the caller wants the SHARED verdict to surface.
    """
    if active is None or active is legacy:
        return False
    # A scoped marker always supersedes an epic-wide one of the same lane.
    if active.get("paths") is not None and legacy.get("paths") is None:
        return True
    # Two markers of the same lane, both epic-wide: the LATER one wins.
    legacy_at = legacy.get("created_at")
    active_at = active.get("created_at")
    if legacy_at and active_at and active_at > legacy_at:
        return True
    return False


def _find_malformed_markers(payload: dict) -> list[dict]:
    """Bare-marker lines that look like claims but will never be read (#11239).

    `_parse_claim_events` keys off `_MARKER_RE`, which REQUIRES the brackets:
    a `CLAIMED #N -- lane ...` line written without them is invisible to the
    organ (`unattributed_markers: 0`, CLEAR to every other lane) yet the
    writer believes their lock is posted. Returns one dict per matching line
    (marker word, capped verbatim line, author, comment url). WARN-only by
    design: never changes a verdict, never touches `blocked` -- the lint
    exists to tell the writer they were not read, not to re-interpret their
    text as a claim.
    """
    found: list[dict] = []
    for c in payload.get("comments", []):
        body = c.get("body") or ""
        author = (c.get("author") or {}).get("login")
        # Meme raison que dans `_parse_claim_events` : une ligne citee dans un
        # bloc fence n'est pas une tentative de claim mal formee, c'est une
        # citation. La signaler enverrait son auteur corriger une prose saine.
        for m in _MALFORMED_MARKER_RE.finditer(_mask_fenced_blocks(body)):
            line = _line_for_match(body, m)
            found.append({
                "marker": m.group(1).upper(),
                "line": line if len(line) <= 160 else line[:160] + "…",
                "author": author,
                "url": c.get("url"),
            })
    return found


def _levenshtein(a: str, b: str) -> int:
    """Plain Levenshtein distance (small strings -- keyword-length inputs)."""
    if a == b:
        return 0
    if not a or not b:
        return len(a) + len(b)
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(
                prev[j] + 1,          # deletion
                cur[j - 1] + 1,       # insertion
                prev[j - 1] + (ca != cb),  # substitution
            ))
        prev = cur
    return prev[-1]


def _nearest_keyword(word: str) -> tuple[str | None, int]:
    """Return (nearest known keyword, distance) for an upper-cased token."""
    best: str | None = None
    best_d = 99
    for k in _KEYWORDS:
        d = _levenshtein(word, k)
        if d < best_d:
            best, best_d = k, d
    return best, best_d


def _close_keyword(quasi: dict) -> "str | None":
    """Mot-cle de FERMETURE porte par le token quasi, ou None (#15982).

    Teste TOUS les composants du token, pas seulement sa tete : le cas fondateur
    `[CLAIMED-RELEASED]` a pour tete `CLAIMED` (famille « prise ») alors que son
    sens est une levee. Une regle par la tete seule manquerait precisement le cas
    qu'elle doit attraper -- et pire, recommanderait de reposter `[CLAIMED]`, donc
    de reprendre le grain que l'auteur vient de rendre.

    Le vocabulaire est `_CLOSE_SHAPED`, et non `_CLOSE` : un SYNONYME de levee
    (`RETRACT`) doit produire le meme avertissement que la forme canonique, sinon
    l'auteur n'apprend jamais que son geste n'a pas ete lu (#20128). La liste reste
    UNE seule source pour la reconnaissance -- c'est l'appelant qui ramene le mot
    reconnu a une forme que le reduceur lit (`_canonical_release_form`), de sorte
    que reconnaitre large ne puisse pas recommander une forme large.

    Distinguer une quasi-LEVEE d'une quasi-PRISE
    sert au BLOCAGE -- les deux sont invisibles a l'organe, mais seule la
    premiere explique qu'une lane attende ; lui conseiller de « lever » sur une
    quasi-prise serait un conseil que son auteur n'a pas a suivre.
    """
    for part in re.split(r"[-_\s]+", quasi.get("token") or ""):
        if part.upper() in _CLOSE_SHAPED:
            return part.upper()
    nearest = (quasi.get("nearest") or "").upper()
    return nearest if nearest in _CLOSE_SHAPED else None


def is_release_shaped(quasi: dict) -> bool:
    """Ce quasi-marqueur ressemble-t-il a une LEVEE plutot qu'a une prise ?"""
    return _close_keyword(quasi) is not None


def _canonical_release_form(seen: "str | None") -> "str | None":
    """Ramene un mot de fermeture RECONNU a une forme que le reduceur LIT (#20128).

    Reconnaitre large ne doit pas faire recommander large : conseiller `[RETRACT]`
    a l'auteur de `[CLAIMED-RETRACT]` lui ferait reposter une forme tout aussi
    invisible que la sienne. Le seul mot de levee que `_MARKER_RE` enacte est
    `RELEASED`, donc tout synonyme reconnu est ramene a lui.

    `None` (aucun mot de fermeture reconnu) est rendu tel quel : l'appelant
    retombe alors sur `nearest`, comportement inchange des quasi-marqueurs de
    PRISE.
    """
    if seen is None:
        return None
    return seen if seen in _CLOSE else "RELEASED"


def _composed_keyword(word: str) -> "str | None":
    """Mot-cle de tete d'un token COMPOSE, ou None (#15982).

    ``[CLAIMED-RELEASED]`` esquivait les trois lecteurs a la fois : `_MARKER_RE`
    exige le mot-cle seul, `_MALFORMED_MARKER_RE` exige l'absence de crochets, et
    la classification quasi tombait dans la branche « distance <= 2 » parce que
    `_QUASI_MARKER_RE` capture son premier groupe avec la classe
    `[A-Za-z][A-Za-z_-]{2,}` -- **qui contient le tiret**. Le groupe valait donc
    le token entier, la partie « suffixe » etait vide, et un token de 16
    caracteres n'est proche d'aucun mot-cle.

    Mesure 2026-09-13 : po-2023 a leve son claim sur #15835 avec
    ``[CLAIMED-RELEASED]`` ; l'organe a continue de le dire vivant et la PR
    #15846 d'une autre lane est restee bloquee 48 h, alors que la levee etait
    ecrite.

    Renvoie le mot-cle de TETE : c'est lui qui dit la FAMILLE du marqueur, et
    l'appelant en fait le `nearest` du WARN. La TETE ne dit PAS le sens -- le cas
    fondateur est justement un ``CLAIMED-*`` qui leve ; c'est ``_close_keyword``
    qui tranche le sens et fournit la forme a recommander. Doctrine #12624 : on
    SIGNALE, on n'enacte pas.
    """
    if word in _ENACTED_MARKERS:
        return None  # deja lu par `_MARKER_RE` -- le signaler serait un faux positif
    head = re.split(r"[-_]", word, maxsplit=1)[0]
    return head if head in _KEYWORDS else None


def _find_suspected_typo_markers(payload: dict) -> list[dict]:
    """Bracketed line-head tokens that ALMOST form a marker (#12624 Defaut 1).

    Covers the gap between `_MARKER_RE` (exact keyword, alone in brackets)
    and `_MALFORMED_MARKER_RE` (bare keyword, no brackets): a bracketed
    `[CLAGED]` / `[RELEASED claim-malformed]` at line head is read by
    NEITHER, so the writer's gesture enacts nothing while they believe their
    lock is posted. Same for a COMPOSED token (`[CLAIMED-RELEASED]`, #15982):
    `_QUASI_MARKER_RE` matches it whole -- hyphen included -- leaving the
    suffix group empty, so BOTH classification branches below (`suffix` and
    "distance <= 2") used to miss it. WARN-only, never enacted, never
    auto-corrected -- the signal tells the writer to re-post the canonical
    form. Fenced blocks are masked (a quoted quasi marker is a citation, not
    a gesture).
    """
    found: list[dict] = []
    for c in payload.get("comments", []):
        body = c.get("body") or ""
        author = (c.get("author") or {}).get("login")
        for m in _QUASI_MARKER_RE.finditer(_mask_fenced_blocks(body)):
            word = m.group(1).upper()
            suffix = (m.group(2) or "").strip()
            if word in _KEYWORDS and not suffix:
                continue  # real marker -- `_MARKER_RE` already enacted it
            line = _line_for_match(body, m)
            if not _CLAIM_MOTIF_RE.search(line):
                continue  # prose mention, not a claim attempt (#11239 gate)
            if word in _KEYWORDS:
                kind, nearest = "suffix", word
            else:
                composed = _composed_keyword(word)
                if composed is not None:
                    kind, nearest = "compose", composed
                else:
                    nearest, dist = _nearest_keyword(word)
                    # len >= 4: a 3-letter token is within distance 2 of DONE for
                    # almost any input -- the motif gate alone would not save us.
                    if nearest is None or dist > 2 or len(word) < 4:
                        continue
                    kind = "typo"
            # Forme a RECOMMANDER dans le WARN : pour un compose c'est le mot de
            # fermeture porte par le token, jamais sa tete -- conseiller
            # `[CLAIMED]` a l'auteur de `[CLAIMED-RELEASED]` lui ferait reprendre
            # le grain qu'il vient de rendre (#15982). Et ce mot est lui-meme
            # ramene a une forme LUE par le reduceur (#20128) : reconnaitre le
            # synonyme `RETRACT` ne doit pas le recommander tel quel.
            canonical = _canonical_release_form(
                _close_keyword({"token": m.group(1), "nearest": nearest})
            ) or nearest
            found.append({
                "nearest": nearest,
                "canonical": canonical,
                "token": m.group(1),
                "kind": kind,
                "line": line if len(line) <= 160 else line[:160] + "…",
                "author": author,
                "url": c.get("url"),
            })
    return found


def _find_single_line_composites(payload: dict) -> list[dict]:
    """Head marker + later exact keyword bracket on the SAME line (#12624 Defaut 2).

    The incident's repair comment was ONE line: `[RELEASED claim-malformed]
    ignore ... Re-claim ici : [CLAIMED] lane X -- paths: ...`. Only the head
    token is line-anchored, so the mid-line `[CLAIMED]` is NOT an event (by
    the #10228 mid-prose protection, which must stand -- the claim template
    itself carries a mid-line `[RELEASED]` citation). The net effect: the
    repair gesture enacted nothing, the re-claim never registered, and the
    lane worked uncovered. This lint names the line so the writer re-posts
    ONE COMMENT PER MARKER. Multi-LINE composites stay legal ("dernier
    marqueur gagne" -- walk order, documented in the module docstring); only
    the single-line shape is flagged, because only it silently swallows the
    second marker.
    """
    found: list[dict] = []
    for c in payload.get("comments", []):
        body = c.get("body") or ""
        author = (c.get("author") or {}).get("login")
        masked = _mask_fenced_blocks(body)
        for m in _QUASI_MARKER_RE.finditer(masked):
            line = _line_for_match(body, m)
            # masked preserves offsets, so m.end() is valid on `body`; the
            # remainder of the SAME line is what can carry a swallowed marker.
            tail = body[m.end():]
            nl = tail.find("\n")
            after_head = tail if nl == -1 else tail[:nl]
            for k in _MIDLINE_KEYWORD_RE.finditer(after_head):
                rest = after_head[k.end():]
                if _CLAIM_MOTIF_RE.search(rest):
                    found.append({
                        "head": m.group(1).upper(),
                        "swallowed": k.group(1).upper(),
                        "line": line if len(line) <= 160 else line[:160] + "…",
                        "author": author,
                        "url": c.get("url"),
                    })
                    break  # one signal per line is enough
    return found


def _warn_bare_integer_paths(paths: list[str]) -> list[str]:
    """Return the `--paths` entries that are bare integers (#10881 trap).

    `--paths` uses `nargs='+'` and swallows a TRAILING positional issue
    number: `--lane X --paths a b 10678` puts `"10678"` into the paths list,
    switches to path mode, and prints a reassuring CLEAR that measured
    nothing. A bare integer in the list is almost always that trap -- the
    correct form is `check_lane_claim.py 10678 --lane X --paths a b`
    (positional FIRST).
    """
    return [p for p in paths if p.isdigit()]


# --- modes -------------------------------------------------------------------

def _claim_age_hours(created_at: str | None, now: datetime) -> float | None:
    """Age of a claim in hours, from the server `createdAt` field.

    Returns None when `created_at` is missing or unparseable -- conservatively
    treated as NOT stale (we cannot prove an age, so we do not silently lift a
    block on a claim we cannot date). `now` is injected for testability.
    """
    if not created_at:
        return None
    parsed = _parse_iso_utc(created_at)
    if parsed is None:
        return None
    return (now - parsed).total_seconds() / 3600.0


#: #22983 -- un titre d'EPIC qui nomme un PARENT (`[EPIC #10355] Phase 3`,
#: `[Epic Origami #19742 - Pli 3]`, `Epic #21424 T3 : ...`) designe une
#: TRANCHE, pas un conteneur. Mesure du 27/10 (615 issues ouvertes) : 41
#: issues portent un titre `EPIC...` sans le label `EPIC` ; 10 d'entre elles
#: nomment un parent, et les 10 sont des tranches (`Phase 2/5`, `Pli 3`,
#: `Tranche C etape 3`, `T3`, `T5`). Les 31 autres sont de vrais
#: conteneurs (`[EPIC] Consolidation...`, `[Epic Origami] ...`).
#:
#: Pourquoi cela compte : sur une UMBRELLA, le filtre de livraison ne
#: cherche que le MARQUEUR DE CONTENEUR (`[INFO] candidate-delivered`), pas
#: le marqueur de grain (`[DELIVERED] lane ... -- motif`). Une tranche
#: livree et classee umbrella reste donc servable -- mesure du 27/10 sur
#: #21435 (`[DELIVERED] lane myia-po-2028:CoursIA` present, issue servie
#: quand meme avec un `[CLAIMED]` fantome).
EPIC_PARENT_TITLE_RE = re.compile(r"^\s*\[?EPIC\b[^\]]{0,40}#\d+", re.IGNORECASE)


def _is_umbrella_issue(payload: dict) -> bool:
    """Return True if `payload` describes an umbrella / EPIC-style issue (#12156).

    Mirrors `scripts/pick_idle_grain.py:130` so the two organs speak the same
    language: an issue is classified as an umbrella when (a) one of its labels
    is the literal string `EPIC` (case-sensitive -- that is the label the picker
    hydrates from `gh issue list --label EPIC`), OR (b) the title starts with
    `[EPIC` / `EPIC` after stripping the leading `[`. The label-route is the
    authoritative one; the title-route catches the historic pre-label inventory
    that the picker also accepts.

    #22983 -- la route par TITRE exclut les TRANCHES : un titre qui nomme
    un parent (`[EPIC #10355] Phase 3`) designe une tranche, pas un
    conteneur. Le label reste autoritaire : une issue explicitement
    labelisee `EPIC` reste une umbrella, quoi que son titre.

    Returns False on missing keys (defensive: the from-json path may carry a
    subset of fields). Never raises -- a malformed payload should degrade to
    the pre-#12156 behaviour (no umbrella flag) rather than crash.
    """
    try:
        labels = payload.get("labels") or []
        for lab in labels:
            name = lab.get("name") if isinstance(lab, dict) else None
            if isinstance(name, str) and name == "EPIC":
                return True
        title = payload.get("title") or ""
        if EPIC_PARENT_TITLE_RE.match(title.lstrip("[")):
            # Route par titre, mais le titre nomme un parent : TRANCHE.
            return False
        upper = title.upper().lstrip("[")
        return upper.startswith("EPIC")
    except (AttributeError, TypeError):
        return False


def _parse_iso_utc(iso: str) -> datetime | None:
    """Parse a GitHub server `createdAt` (ISO 8601 UTC, trailing 'Z').

    Tolerates a fractional second component and an explicit +00:00 offset.
    Returns None on any parse failure rather than raising.
    """
    try:
        s = iso.strip()
        if s.endswith("Z"):
            s = s[:-1] + "+00:00"
        dt = datetime.fromisoformat(s)
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt
    except (ValueError, TypeError):
        return None


# --- #22500 point 3 -- le plafond hebdomadaire des EPICs s'applique au claim ---
#
# Demande (commentaire 6409466826 du 2026-10-26T06:10:07Z sur #22500), verbatim :
#
#   « `umbrella_visit_cause` agit au tirage : il retire l'EPIC du tapis. Mais
#     #22609 (creee 01:45Z, claimee 01:45Z), #22617 et #22618 (03:41Z) n'ont
#     jamais ete tirees : chaque lane cree l'issue fille « Part of #16334 » et
#     la claime aussitot. `scripts/check_lane_claim.py`, que chaque lane lance
#     avant d'editer, ne connait pas le plafond (0 occurrence de
#     `umbrella_visit_cause` ni de `parent_refs`).
#     **Attendu** : `check_lane_claim.py N` rend `BLOCKED` avec la cause
#     `PLAFOND EPIC (#22500)` quand un parent de N (au sens de `parent_refs`)
#     est une `umbrella` hors classe `consolidation` dont une AUTRE issue
#     fille a ete creee, ou dont un claim a ete pose, il y a moins de 7 jours.
#     L'issue N elle-meme ne compte pas, sinon le premier claim legitime de la
#     semaine se bloquerait. Meme regle pour un claim pose directement sur
#     l'EPIC. »
#
# #26414 (decision ai-01 du 2026-11-13, option 1 « filles existantes hors
# plafond, pas du tout ») : la demande ci-dessus est CORRIGEE sur un point --
# les parents de N ne sont plus des sujets. Une claim sur une fille DEJA
# OUVERTE est le SERVICE d'un sous-grain existant, permis par #22500 point 2
# et par `.claude/rules/proactive-coordination.md` (« piocher un sous-grain
# ouvert, ou en creer un seul par visite ») ; le plafond gate la CREATION
# (cote picker, `umbrella_visit_cause` au tirage), pas le service. Reste
# sujet : N lui-meme quand c'est un umbrella (claim pose directement sur
# l'EPIC, demande explicite conservee).
#
# ORGANE-FIRST : la semantique du plafond n'est PAS re-ecrite ici. Tout vient de
# `scripts/pick_idle_grain.py`, importe a la demande (`_epic_cap_picker`) :
#   - `parent_refs(it)` (l. 5904) : la definition d'un parent (prefixe de titre
#     `[#N`, `Part of #N` en corps, forme `kind(zone,#EPIC):`) ;
#   - `claim_visit_stamp(comments)` (l. 5987) : la date du dernier marqueur de
#     lane, lue par la grammaire de CE module (`_sort_events`) -- jamais une
#     regex propre ;
#   - `is_consolidation(it)` (l. 5809) : la classe exemptee, lue au label seul ;
#   - `apply_child_visits(pool, targets)` (l. 5966) : la date de la plus recente
#     sous-issue creee qui nomme le parent ;
#   - `umbrella_visit_cause(it)` (l. 5927) : LE LITTERAL de la cause, rendu tel
#     quel -- aucune seconde ecriture du prefixe `PLAFOND EPIC (#22500)` dans ce
#     module ; les tests l'epinglent, le code de production ne le reconstruit
#     pas (une copie divergerait au premier amendement de l'organe) ;
#   - `fetch_pool()` (l. 1087) : le pool ouvert, une seule requete.
# `_is_umbrella_issue` (ce module, l. 2928) tient le role du classifieur
# `klass == "umbrella"` du picker (il documente deja qu'il en est le miroir).
#
# COUT -- la contrainte du coordinateur est explicite (274 s pour la commande
# des lanes, dont 45 s pour 8 sondes de claims) :
#   - toute issue qui n'est pas elle-meme un umbrella (grain ordinaire, fille
#     d'EPIC comprise depuis #26414) : **zero appel, zero seconde** -- c'est
#     le cas le plus frequent ;
#   - N umbrella hors consolidation : le pool seul (1 appel, 8,6 s mesure le
#     2026-10-26 sur 555 issues ouvertes) ; depuis #26414 plus AUCUN
#     `gh issue view` de parent ;
#   - le pool est memoise par processus (`_EPIC_CAP_POOL_MEMO`) : le mode batch
#     le paie une fois pour N issues ;
#   - si une autre lane bloque deja (verdict exit 1 acquis), le plafond n'est
#     pas mesure du tout : le detour serait paye pour un verdict deja rendu.
#
# PORTEE -- `_run_check(epic_cap=True)` est pose par les deux modes de
# LECTURE/ECRITURE unitaires de la CLI (`check` et `--claim`), c'est-a-dire le
# geste L898 qu'une lane lance avant d'editer. Le mode **batch** garde
# `epic_cap=False` : c'est la sonde du tapis roulant, et le point 3 de #22500
# est un gate de claim, pas un changement de tirage (#22630 possede le tirage).
# Consequence annoncee : `_summarize_claim` du picker ne lit que
# `blocking_lanes`/`my_active_claim`/`implicit_occupation`/`stale_claims`, donc
# une sonde `check_claims([n])` sur une fille plafonnee rend encore FREE tant
# qu'un suivi n'enseigne pas au picker la cle `epic_visit_cap`. Le gate de la
# lane, lui, est rendu.
# #22687 -- deux corrections depuis cette annonce : (a) le plafond SAUTE quand
# la lane appelante tient deja un claim actif sur une FILLE N (arbitrage ai-01
# du 2026-11-08, cas #23499 : la reprise d'un chantier ouvert n'est pas une
# nouvelle visite ; depuis #26414 les filles ne sont de toute facon plus
# sujet du plafond -- le saut reste, il evite la mesure) ;
# JAMAIS sur l'EPIC lui-meme, la demande du 09/11 reste entiere) ;
# (b) la voie unitaire EN PROCESSUS du picker cable desormais `epic_cap=True`
# et son reducteur lit la cle : la sonde solitaire d'une fille plafonnee rend
# BLOCKED, alignee sur le gate L898 et sur le plafond bulk que le tapis mesure
# deja lui-meme. Le mode batch reste `epic_cap=False` (#22630 possede le
# tirage).
#
# ECHEC DE LECTURE -- le plafond est une discipline de visite, pas une garantie
# anti-collision (celle-ci reste portee, fail-CLOSED, par `blocking_lanes`).
# Un pool illisible ne bloque donc PAS : il est NOMME dans
# `epic_visit_cap_error` et sur stderr. Un plafond non mesurable ne doit jamais
# se lire comme un plafond respecte, ni fermer la voie a une lane sur une panne
# de transport.
# Memo de processus : le pool coute 1 requete (~8,6 s mesure), le mode batch
# boucle sur N issues -- sans memo, N requetes.
_EPIC_CAP_POOL_MEMO: list[dict] | None = None
_EPIC_CAP_POOL_ERROR: str | None = None
# Memo des charges parent par numero : deux filles du meme EPIC dans un meme
# processus ne paient qu'une lecture du parent.
_EPIC_CAP_PARENT_MEMO: dict[int, dict | None] = {}


def _epic_cap_picker():
    """Le module organe `pick_idle_grain`, importe a la demande.

    Import TARDIF et non un `import` de tete : le picker importe ce module
    (dans `claim_visit_stamp`, `latest_claim_lane`, ...), donc un import de tete
    des deux cotes ferait dependre l'ordre de chargement d'un cycle. Tardif, il
    ne coute rien au chemin courant (issue sans parent), qui n'importe jamais.
    """
    scripts_dir = Path(__file__).resolve().parent
    if str(scripts_dir) not in sys.path:
        sys.path.insert(0, str(scripts_dir))
    import pick_idle_grain  # tardif assume : cf la docstring ci-dessus
    return pick_idle_grain


def _epic_cap_parent_payload(number: int) -> dict:
    """Charge d'un parent : meme forme que `_gh_issue_comments` (1 appel)."""
    cached = _EPIC_CAP_PARENT_MEMO.get(number)
    if cached is not None:
        return cached
    payload = _gh_issue_comments(str(number))
    _EPIC_CAP_PARENT_MEMO[number] = payload
    return payload


def _epic_cap_pool() -> tuple[list[dict], str | None]:
    """Le pool ouvert du picker, une fois par processus.

    Rend `(pool, read_error)`. `read_error` est la chaine nommee par
    `fetch_pool` quand les deux transports sont tombes ; le pool est alors vide
    et la mesure est PARTIELLE (le signal `last_child_stamp` manque, le signal
    `last_claim_stamp` reste lisible sur la charge du parent). L'echec est
    memoise avec le pool : un processus de CLI est court, et le mode batch ne
    doit pas repayer N fois une panne.
    """
    global _EPIC_CAP_POOL_MEMO, _EPIC_CAP_POOL_ERROR
    if _EPIC_CAP_POOL_MEMO is not None:
        return _EPIC_CAP_POOL_MEMO, _EPIC_CAP_POOL_ERROR
    try:
        pool, read_error = _epic_cap_picker().fetch_pool(probe=None)
    except Exception as exc:  # noqa: BLE001 -- mesure best-effort, nommee
        pool, read_error = [], f"{type(exc).__name__}: {exc}"
    _EPIC_CAP_POOL_MEMO = pool
    _EPIC_CAP_POOL_ERROR = read_error
    return pool, read_error


def _without_in_progress_visit(events: list, lane: str) -> list:
    """Retire de `events` la visite EN COURS de `lane`.

    Une visite est **close** par un marqueur de cloture -- `_CLOSE` du module
    (`[DELIVERED]`, `[RELEASED]`, `[CANCELLED]`, `[ABANDONED]`, `[DONE]`) :
    c'est le vocabulaire que l'organe des claims lit deja pour reduire une
    prise en une absence de prise.

    Ce qui est retire : les evenements de `lane` posterieurs a son dernier
    marqueur de cloture -- le `[CLAIMED]` de la minute, l'`[OVERRIDE]` que le
    coordinateur vient de lui rendre. Ce qui reste : tout ce qui precede ou
    coincide avec la cloture, y compris la cloture elle-meme -- une visite
    passee et close continue d'armer le plafond, datee par son marqueur.

    Sans marqueur de cloture, toute la visite de la lane est en cours : rien
    n'est retire pour elle, et le filtre n'a plus rien a dire.
    """
    closes = [ev.created_at for ev in events
              if ev.lane == lane
              and (ev.get("marker") or "").upper() in _CLOSE]
    if not closes:
        # Pas de cloture : toute la visite de la lane est en cours.
        return [ev for ev in events if ev.lane != lane]
    last_close = max(closes)
    return [ev for ev in events
            if not (ev.lane == lane and ev.created_at > last_close)]


def _claim_visit_excluding(comments: list[dict],
                            exclude_lane: str | None,
                            ) -> tuple[str | None, str | None]:
    """Paire ``(date, marqueur)`` de la visite la plus recente, HORS la visite en cours d'une lane.

    #25443 : le plafond hebdomadaire des EPICs se lisait sur le dernier
    marqueur du fil, **y compris ceux de la lane qui interroge** et ceux du
    coordinateur qui arbitre. Deux self-bloquages en decoulaient :

      - une lane qui pose son ``[CLAIMED]`` sur l'EPIC puis relance le
        controle AVANT d'editier (sequence permise par le protocole : le
        controle precede l'edition, pas le claim) se bloquait sur son propre
        marqueur -- instance mesuree : po-2027 sur #12051, claim de 06:42:59Z,
        verdict ``PLAFOND EPIC (#22500) ... il y a 0.0 j`` trois minutes
        plus tard ;
      - l'``[OVERRIDE] lane <m:w>`` du coordinateur, qui rend le grain a
        cette lane, rearme le plafond de la meme facon -- relu a 07:52Z, le
        meme controle rendait ``override sur l'EPIC il y a 0.0 j`` et seul
        ``--force`` passait.

    Ce qui est ecarte n'est donc que la visite **en cours** de la lane qui
    interroge : ses evenements posterieurs a son dernier marqueur de
    cloture, et l'``[OVERRIDE] lane <lane>`` qui lui rend le grain s'il est
    posterieur lui aussi. Le filtre porte sur le champ ``lane`` de
    l'evenement : un ``[OVERRIDE] lane <lane>`` nomme la lane a qui le
    coordinateur rend le grain, il est donc ecarte pour cette lane-la et
    compte pour les autres.

    #25443 tranche 2 : la premiere version ecartait **tous** les evenements
    de la lane qui interroge, ses visites passees et closes comprise. Le
    plafond devenait « une visite par semaine et par AUTRE lane » au lieu de
    « un EPIC hors consolidation se visite au plus une fois par semaine »
    (`docs/reference/variation-protocol-detail.md`, #22500) : une lane seule
    sur un EPIC pouvait le reprendre chaque jour -- livrer une tranche le
    lundi, en claimer une autre le mardi, et lire ``CLEAR``. Une visite
    passee et close de la meme lane continue donc d'armer le plafond, datee
    par son marqueur de cloture.

    Grammaire : celle de l'organe des claims (`_sort_events` -- decorations
    markdown et non-ASCII tolerees, blocs fence neutralises, mentions en
    milieu de ligne ignorees), jamais une regex propre. Date ET marqueur
    sortent du MEME evenement : la cause nomme ce que la lane a fait (prise,
    rendu de main, livraison...) au lieu d'appeler « claim » un `[RELEASED]`
    (#22687 constat 1).
    """
    events = [ev for ev in _sort_events(
        {"comments": [c for c in comments if isinstance(c, dict)]})
        if ev.lane and ev.created_at]
    if exclude_lane:
        events = _without_in_progress_visit(events, exclude_lane)
    if not events:
        return None, None
    ev = max(events, key=lambda e: e.created_at)
    return ev.created_at, ((ev.get("marker") or "").upper() or None)


# --- #22500 point 3 -- exemption du grain DISPATCHE par le coordinateur ---
#
# Le plafond hebdomadaire des EPICs refuse une lane que le coordinateur a
# dispatchee PAR SON NOM : le claim de dispatch est pose au moment du
# dispatch (lane-claim-protocol, point 5), et la lane servie se trouve ensuite
# refusee par le plafond qu'arme la visite d'une AUTRE lane. Le coordinateur a
# tranche ; le plafond ne peut pas le contredire.
#
# Ce qui distingue le claim de dispatch du claim ordinaire : l'AUTEUR. Le
# coordinateur poste sous SON login (`myia-ai-01`) ; une lane poste sous le
# login partage (`jsboige`). Le marqueur (`[CLAIMED]`) et le champ `lane` sont
# identiques dans les deux cas -- l'auteur est le seul discriminant.
#
# L'exemption est PERSONNELLE : elle vaut pour la lane NOMMEE par le claim de
# dispatch, jamais pour les autres. Et elle ne se donne pas : une lane qui
# pose elle-meme son `[CLAIMED]` ne s'exempte pas du plafond.

DISPATCH_CLAIM_AUTHORS = frozenset({"myia-ai-01"})
DISPATCH_CLAIM_MARKERS = frozenset({"CLAIMED", "CLAIMED-AMEND"})


def _coordinator_dispatch_claim(comments: list[dict] | None,
                                 my_lane: str | None,
                                 tracked: list[str] | None = None) -> dict | None:
    """Le claim de dispatch du coordinateur qui nomme `my_lane`, sinon None.

    Un claim de dispatch = un marqueur `[CLAIMED]` / `[CLAIMED-AMEND]` dont la
    ligne nomme la lane servie, pose par le coordinateur (login dans
    `DISPATCH_CLAIM_AUTHORS`). La grammaire est celle de l'organe
    (`_sort_events`), jamais une regex propre : un claim de lane pose par la
    lane elle-meme sous le login partage n'est pas un claim de dispatch.
    """
    if not my_lane:
        return None
    payload = {"comments": [c for c in (comments or []) if isinstance(c, dict)]}
    for ev in _sort_events(payload, tracked=tracked):
        if (ev.get("marker") or "").upper() not in DISPATCH_CLAIM_MARKERS:
            continue
        if ev.get("lane") != my_lane:
            continue
        if (ev.get("author") or "") not in DISPATCH_CLAIM_AUTHORS:
            continue
        return {"author": ev.get("author"), "created_at": ev.get("created_at"),
                "url": ev.get("url"), "marker": ev.get("marker")}
    return None


def epic_visit_cap(payload: dict, *, now: datetime | None = None,
                   parent_loader=None,
                   pool_loader=None,
                   my_lane: str | None = None) -> dict:
    """#22500 point 3 -- verdict du plafond hebdomadaire pour un claim sur N.

    Rend un dict a quatre cles, toutes serialisables dans le rapport JSON :

      - ``cause`` : la cause **rendue par l'organe** (`umbrella_visit_cause`,
        litteral inchange) ou ``None`` ;
      - ``epic`` : le numero de l'EPIC qui plafonne (ou ``None``) ;
      - ``calls`` : ``{"parent_payloads": n, "pool": 0|1}`` -- le cout reseau de
        CETTE mesure, pour que la borne se verifie au lieu de se croire ;
      - ``error`` : les lectures qui ont echoue (``None`` si tout a ete lu).

    Sujets examines : l'issue N elle-meme, et elle seule, quand c'est un
    umbrella (demande explicite : « Meme regle pour un claim pose directement
    sur l'EPIC »), hors classe `consolidation`. Les parents de N ne sont plus
    des sujets (#26414, decision ai-01 du 2026-11-13, option 1 « filles
    existantes hors plafond, pas du tout ») : une claim sur une fille DEJA
    OUVERTE est le SERVICE d'un sous-grain existant -- permis par #22500
    point 2 et par `.claude/rules/proactive-coordination.md` (« piocher un
    sous-grain ouvert, ou en creer un seul par visite ») -- pas une nouvelle
    visite de l'EPIC. Le plafond porte la CREATION, qui reste cappee cote
    picker (`umbrella_visit_cause` au tirage) ; les filles existantes se
    servent librement ici.

    L'issue N **ne se compte pas comme sa propre visite** : `apply_child_visits`
    recoit le pool prive de N, sinon la fille creee puis claimee dans la minute
    -- le scenario fondateur de #22500 -- bloquerait son propre premier claim.

    #25443 : quand N est lui-meme l'EPIC, la visite qui arme le plafond est
    celle d'une **autre** lane que `my_lane`. Sans cette exclusion, une lane
    qui pose son `[CLAIMED]` sur l'EPIC puis relance le controle (sequence
    permise par le protocole : le controle precede l'edition, pas le claim) se
    bloquait sur son propre marqueur, et l'`[OVERRIDE]` du coordinateur qui
    rend le grain a cette lane rearmait le plafond de la meme facon. Le filtre
    est porte par l'organe (`_claim_visit_excluding`), jamais reecrit ici ; il
    s'applique au sujet N lui-meme, pas aux parents -- la semantique du
    plafond pour les filles, qui est juste, reste hors scope.

    `parent_loader`/`pool_loader` sont injectables (tests hors reseau) ; par
    defaut ils lisent GitHub et memoisent par processus.
    """
    parent_loader = parent_loader or _epic_cap_parent_payload
    pool_loader = pool_loader or _epic_cap_pool
    picker = _epic_cap_picker()
    calls = {"parent_payloads": 0, "pool": 0}
    errors: list[str] = []
    verdict = {"cause": None, "epic": None, "calls": calls,
               "error": None, "skipped": None}

    number = payload.get("number")
    number = int(number) if isinstance(number, int) else None

    # (1) le sujet candidat, sans reseau : N lui-meme si c'est un umbrella.
    # #26414 : les parents ne sont plus sujets -- servir une fille DEJA
    # OUVERTE n'est pas une nouvelle visite de l'EPIC (#22500 point 2) ; la
    # creation reste cappee cote picker.
    subjects: list[tuple[int, dict | None]] = []
    if number is not None and _is_umbrella_issue(payload):
        subjects.append((number, payload))
    if not subjects:
        return verdict  # zero appel : le cas le plus frequent (fille ou grain)

    # (2) ne garder que les EPICs hors consolidation (le sujet N est deja
    # charge ; `parent_loader` ne sert plus qu'aux sondes injectees).
    # AUCUN pool tant qu'aucun sujet n'est retenu.
    capped: list[tuple[int, dict]] = []
    for epic, body in subjects:
        if body is None:
            try:
                body = parent_loader(epic)
                calls["parent_payloads"] += 1
            except Exception as exc:  # noqa: BLE001 -- nomme, ne bloque pas
                errors.append(f"#{epic}: {type(exc).__name__}: {exc}")
                continue
            if not isinstance(body, dict):
                errors.append(f"#{epic}: payload inattendu")
                continue
        if not _is_umbrella_issue(body):
            continue
        if picker.is_consolidation(body):
            continue  # exemption : une consolidation REVIENT souvent, c'est son travail
        capped.append((epic, body))
    if not capped:
        verdict["error"] = "; ".join(errors) or None
        return verdict

    # (2 bis) Le grain a ete DISPATCHE par le coordinateur a CETTE lane : le
    # plafond hebdomadaire ne s'y applique pas. La dispense est PERSONNELLE
    # (la lane nommee par le claim de dispatch) et elle se LIT dans le
    # rapport -- le plafond n'est pas « respecte », il est ecarte par un
    # arbitrage. Elle est posee AVANT le pool : une dispense connue ne se
    # paie pas.
    dispatch = None
    for _epic, _body in capped:
        dispatch = _coordinator_dispatch_claim(
            _body.get("comments"), my_lane)
        if dispatch:
            break
    if dispatch:
        verdict["dispatch"] = dispatch
        verdict["skipped"] = (
            "the coordinator dispatched this grain to the calling lane "
            "-- the weekly EPIC cap does not apply to it"
        )
        verdict["error"] = "; ".join(errors) or None
        return verdict

    # (3) le pool, paye UNE fois, seulement parce qu'un sujet est retenu.
    pool, pool_error = pool_loader()
    calls["pool"] = 1
    if pool_error:
        errors.append(f"pool: {pool_error}")
    targets: list[dict] = []
    for epic, body in capped:
        comments = [c for c in (body.get("comments") or [])
                    if isinstance(c, dict)]
        # Date ET marqueur sortent du MEME evenement (`picker.claim_visit`) :
        # la cause du plafond nomme ce que la lane a fait (prise, rendu de
        # main, livraison...) au lieu d'appeler « claim » un `[RELEASED]`
        # (#22687 constat 1). Deux appels separes pourraient designer deux
        # evenements differents.
        if my_lane and epic == number:
            # #25443 : le sujet est N lui-meme -- la visite qui arme le
            # plafond exclut la lane qui interroge (son propre claim, et
            # l'override qui lui rend le grain).
            stamp, marker = _claim_visit_excluding(comments, my_lane)
        else:
            stamp, marker = picker.claim_visit(comments)
        targets.append({
            "number": epic,
            "title": body.get("title"),
            "labels": body.get("labels"),
            # `klass` est la cle que lit `umbrella_visit_cause` ; `_is_umbrella_issue`
            # vient de la trancher, donc la valeur est celle de l'organe.
            "klass": "umbrella",
            "last_claim_stamp": stamp,
            "last_claim_marker": marker,
        })
    if pool:
        # N ne compte pas parmi les filles visitees (demande explicite).
        daughters = [c for c in pool if c.get("number") != number]
        picker.apply_child_visits(daughters, targets)

    # (4) la cause de l'organe, telle quelle : aucune seconde ecriture du
    # litteral, qui divergerait au premier amendement de l'organe. Le prefixe
    # attendu (`PLAFOND EPIC (#22500)`) est epingle par les TESTS, pas par une
    # assertion de production -- un gate de claim ne s'arrete pas sur un
    # renommage de litteral chez l'organe.
    for target in targets:
        cause = picker.umbrella_visit_cause(target, now=now)
        if cause:
            verdict.update(cause=cause, epic=target["number"])
            break
    if verdict.get("cause") and pool:  # #27012 : filles reelles de l'EPIC
        verdict["daughters"] = open_daughters(pool, verdict.get("epic"), picker.parent_refs)
    verdict["error"] = "; ".join(errors) or None
    return verdict


def _qualification_grain(payload: dict, my_lane: str, now: datetime | None = None) -> tuple[str, str] | None:
    """Shim : la qualification du grain est portee par `coordination.tapis_qualification_fil`
    (module dedie).

    Les `--paths` de l'appelant n'y entrent PLUS : la seule regle de la
    qualification qui les lisait -- la remise de main, bornee a sa clause
    `paths:` (#28899) -- est retiree le 30/11 (#27726)."""
    from coordination import tapis_qualification_fil  # import tardif : pas de cycle
    return tapis_qualification_fil.qualification_grain(payload, my_lane, now)


def _run_check(payload: dict, my_lane: str, stale_threshold=None,
               now: datetime | None = None,
               my_paths: list[str] | None = None,
               pr_states: dict[int, str] | None = None,
               pr_files: dict[int, list[str]] | None = None,
               check_open_pr_paths: bool = False,
               epic_cap: bool = False,
               epic_cap_probe=None,
               serve_bounded: bool = False) -> int:
    """Issue-claim check: exit 1 if another lane blocks, 0 if clear.

    Exit 3 (#14300): IMPLICIT -- no [CLAIMED] marker blocks, but an OPEN PR
    of ANOTHER lane references this issue. Implicit occupation has no
    marker authority, so it neither reuses BLOCKED (exit 1) nor the
    io/gh-error exit 2 that check_grain_free.py documents for this mode.
    #26751 -- the leg is now read AND write: `--claim` calls this function
    with `check_open_pr_paths=True`, and a rc=3 REFUSES the post (a marker
    posted over an untagged OPEN PR of another lane deconflicts nothing).
    When the caller already HOLDS its claim, the leg is restricted to the
    PRs opened BEFORE that claim (the server `createdAt` of each): a PR
    opened after it stays subsumed by the claim (review 5429946072).

    Args:
        payload: `gh issue view --json ...` payload (or `from-json`).
        my_lane: caller lane `machine:workspace`.
        stale_threshold: optional hours; claims older than this DO NOT block
            (but a warning is printed, #9812). None = legacy epic-wide block.
        now: injected `datetime` for stale calc (testability).
        my_paths: optional list of files the caller intends to edit (#10342).
            Merged with the caller's OWN active-claim `paths:` clause (#10419)
            to form `my_scope`. An `[OVERRIDE]` or `[CLAIMED]` whose `paths:`
            clause does NOT intersect `my_scope` is treated as if it does not
            exist for the blocker test -- the claim only locks the paths it
            names. Without any declared scope (no `my_paths` AND no `paths:` on
            the caller's own claim), behaviour is unchanged: every other active
            claim blocks, regardless of its scope clause (we cannot prove
            disjointness, so we conservatively over-block).
        pr_files: fichiers apportes par les PRs OUVERTES citees par les
            marqueurs de l'issue (`pr_ref` -> chemins), injectes par
            l'appelant comme `pr_states` (#26657). Ces fichiers n'existent
            pas dans l'arbre local : sans eux, le scope d'un `[DELIVERED]`
            qui nomme le dossier cree par sa propre PR est lu MORT, et le
            claim est leve en epic-wide (verrou DEAD-SCOPE). Sans
            injection, l'univers reste l'arbre local : aucun verdict ne
            change.
        check_open_pr_paths: when True AND `my_paths` is set, ALSO run the
            #9959 open-PR leg on `my_paths` (#16570). The claim record only
            sees markers; the strongest signal of occupation -- code already
            pushed on another lane's branch -- lives in OPEN PRs, and
            `--paths` was reachable ONLY without an issue number, i.e. never
            in the form L898 prescribes (issue + paths). The leg is
            best-effort: on `gh` failure it warns and leaves the primary
            verdict untouched rather than failing the whole check.
        epic_cap: when True, ALSO apply the #22500 point 3 weekly cap on the
            EPICs this issue belongs to (see `epic_visit_cap`). Off by default
            so a direct call -- and every pre-#22500 unit test -- stays
            network-free; the report then gains only ADDITIVE keys
            (`epic_visit_cap*`, null), never a changed verdict. The CLI enables
            it on the two unitary paths (`check`, `--claim`), never on batch
            (see the region comment above `epic_visit_cap` for why).
        epic_cap_probe: injectable `(payload) -> verdict dict` seam (tests).
            Defaults to `epic_visit_cap`, which reads GitHub. A probe injectee
            est responsable de sa propre lane : `epic_visit_cap` prend
            `my_lane` (#25443) pour exclure du plafond le propre marqueur de
            la lane qui interroge.
    """
    # La QUALIFICATION, cote CONSOMMATEUR : un grain ecarte par la
    # qualification n'est ni reclame ni edite. La decision vient du meme
    # organe que le tirage (`tapis_rapide.etats`), applique au FIL COMPLET
    # que cette lecture a deja rendu -- pas d'appel reseau supplementaire.
    code_motif = _qualification_grain(payload, my_lane, now)
    if code_motif:
        code, motif = code_motif
        print(f"[QUALIFICATION] {code} : {motif} -- grain non qualifie : "
              f"ni reclame, ni edite (la qualification est prealable a "
              f"l'action).", file=sys.stderr)
        return 1
    # One shared tracked-files walk feeds the #10958 empty-scope witness AND
    # the #19435 root-filename acceptance (best-effort: None outside a git
    # repo, in which case the empty-scope witness degrades to its pre-#10958
    # behaviour AND the root-filename acceptance is fail-CLOSED).
    tracked = _git_tracked_files()
    events = _sort_events(payload, tracked=tracked)
    # #26657 -- l'UNIVERS des fichiers d'un scope. L'arbre local ne voit ni
    # les fichiers d'une PR ouverte, ni un chemin renomme : sans cet
    # elargissement, un scope VIVANT est lu mort, et le garde-fou #10958
    # leve le claim en epic-wide (verrou DEAD-SCOPE, mesure sur #20298 :
    # `empty_scope` non vide, `locked: false`, `free_paths_size: 0`).
    in_flight = _scope_in_flight(pr_files)
    universe = _scope_universe(tracked, in_flight)
    ledger = _rename_ledger_map() if tracked is not None else {}
    for ev in events:
        paths = ev.get("paths")
        if not paths or universe is None:
            continue
        own = (pr_files or {}).get(ev.get("pr_ref") or -1, [])
        live, notes = _resolve_dead_scope(paths, tracked, universe, own, ledger)
        ev["live_paths"] = live
        if notes:
            ev["scope_resolution"] = notes
    # #11239 lint -- bare markers without brackets (invisible to the organ).
    # Same non-blocking spirit as the #10881 lint above: the writer learns at
    # the call site that their lock was never registered, instead of two lanes
    # discovering it via collision. Also mirrored into the JSON summary so a
    # coordinator's sweep can grep `malformed_markers` across issues.
    malformed = _find_malformed_markers(payload)
    for mm in malformed:
        who = f" by @{mm['author']}" if mm["author"] else ""
        print(
            f'WARN: marqueur sans crochets "{mm["marker"]}"{who} -- la forme '
            f'attendue est "[{mm["marker"]}]" ; sans crochets, l\'organe ne '
            f"le lit pas (unattributed_markers reste 0). {mm['line']}",
            file=sys.stderr,
        )
    # #12624 Defaut 1 -- quasi-marker lint (bracketed almost-keyword at line
    # head: `[CLAGED]`, `[RELEASED claim-malformed]`). Invisible to BOTH the
    # marker regex and the #11239 bare lint -- the gesture enacts nothing
    # while the writer believes their lock is posted. WARN-only.
    suspected = _find_suspected_typo_markers(payload)
    for s in suspected:
        who = f" by @{s['author']}" if s["author"] else ""
        if s["kind"] == "typo":
            why = f'"{s["token"]}" (distance <= 2 de {s["nearest"]})'
        elif s["kind"] == "compose":
            why = (f'"{s["token"]}" (deux mots-cles joints ; tete {s["nearest"]} '
                   f'-- l\'organe ne lit QUE le mot-cle seul entre crochets)')
        else:
            why = f'"{s["token"]}..." ({s["nearest"]} + suffixe dans les crochets)'
        print(
            f"WARN: quasi-marqueur {why}{who} -- l'organe ne le lit PAS "
            f'(ni evenement, ni malformed_markers). Reposter la forme '
            f'canonique "[{s["canonical"]}] lane <machine:workspace>" dans un '
            f"commentaire neuf ; ne jamais corriger a la main le marqueur "
            f"existant (le createdAt serveur fait foi). {s['line']}",
            file=sys.stderr,
        )
    # #12624 Defaut 2 -- single-line composite lint. Only the HEAD token of
    # a line is line-anchored, so a second marker later on the SAME line is
    # never an event; the repair-gesture trap is the measured incident shape.
    composites = _find_single_line_composites(payload)
    for s in composites:
        who = f" by @{s['author']}" if s["author"] else ""
        print(
            f"WARN: marqueur compose sur une seule ligne{who} -- seul le "
            f'marqueur de TETE ({s["head"]}) est lu ; le [{s["swallowed"]}] '
            f"mid-line n'est PAS un evenement (protection mid-prose #10228). "
            f"Si l'intention etait un re-claim, il n'a PAS ete enregistre : "
            f"reposter UN commentaire par marqueur (cf. geste de reparation "
            f"#12624 dans .claude/rules/lane-claim-protocol.md). {s['line']}",
            file=sys.stderr,
        )
    # #10958 -- attach the dead-glob witness to every scoped event (own and
    # others): a glob that matches zero tracked files is surfaced in the
    # JSON (`empty_scope`) and, when it covers the WHOLE scope, lifts the
    # claim to epic-wide in `_filter_by_claim_scope` (fail-safe).
    if tracked is not None:
        for ev in events:
            if ev.get("paths"):
                # #26657 -- le temoin porte sur les chemins RESOLUS : un
                # glob resolu (PR ouverte, renommage, basename unique) n'est
                # pas mort, meme si le glob lui-meme ne matche rien.
                ev["empty_scope"] = _empty_scope_in(
                    ev.get("live_paths") or ev["paths"], universe)
    # #12740 -- dead-scope aggregate, lane-keyed, over ALL claim events.
    #
    # The #10881/#10958 witnesses surface a dead glob to a consumer that
    # reads them, but only for the ACTIVE claims (`active_claims.<lane>
    # .empty_scope`) and for the CALLER's own scope (`caller_empty_scope`).
    # A claim whose `paths:` glob is a typo and is then RELEASED/CLOSED leaves
    # the typo invisible to a JSON sweep -- the stderr WARN in
    # `_lint_claim_events` is the only channel, and it goes to STDERR, which
    # the CI gate, `pick_idle_grain` and the lane scripts do not consume.
    # That is exactly the fail-open #12740 names: a `[CLAIMED] -- paths:
    # scripts/notebook_tools/check_code_in_markdown.py` (real file:
    # detect_code_in_markdown_cells.py) claimed #12620, yet both lanes
    # worked the same real file -- the dead glob never surfaced in the JSON.
    #
    # Policy (chosen, #12740): SIGNAL, not re-block. We do NOT re-open the
    # #10958 fail-open: an ACTIVE claim whose entire scope is dead is STILL
    # lifted to epic-wide (a broken claim is not a permissive claim, and
    # lifting it back to scoped would re-create the #9764-style false CLEAR).
    # We ADD the signal -- a lane-keyed map of dead globs across every claim
    # event (open, override AND close) -- so a sweep can grep ONE key and a
    # released-claim typo still surfaces. A coordinator wanting full (a)
    # fail-CLOSED for the legitimate new-file case can address the semantic
    # deviation separately; the mechanism here is the visibility half.
    dead_scope_globs: dict[str, list[str]] = {}
    if tracked is not None:
        for ev in events:
            lane = ev.lane
            dead = ev.get("empty_scope") or []
            if not lane or not dead:
                continue
            bucket = dead_scope_globs.setdefault(lane, [])
            for g in dead:
                if g not in bucket:
                    bucket.append(g)
    active, unattributed = compute_active_claims(events, pr_states=pr_states)
    others = {ln: ev for ln, ev in active.items() if ln != my_lane}
    mine = active.get(my_lane)

    # #12345 / #12322 v2 -- the caller's CARRYING scope is computed EARLY
    # (before `query_scope` classification) so the classifier can read it.
    # `my_scope` = `--paths` merged with the caller's OWN active-claim
    # `paths:` clause (#10419). When `my_paths is None` AND the caller has
    # no own active claim with a `paths:` clause, `my_scope` is None -- the
    # caller declared no intent at all (legacy case, unchanged).
    mine_paths = mine.get("paths") if mine else None
    # #26657 -- le scope du CALLER est resolu comme celui des autres lanes :
    # un chemin renomme, ou livre par une PR ouverte, ne doit pas etre lu
    # mort. `mine_live` est le scope RESOLU du claim propre (la clause
    # `paths:` du caller) ; `my_paths` (le `--paths` de la commande) est
    # resolu de la meme facon.
    mine_live = (mine.get("live_paths") if mine else None) or mine_paths
    caller_scope = my_paths or []
    if caller_scope and universe is not None:
        caller_scope, _notes = _resolve_dead_scope(
            caller_scope, tracked, universe, in_flight, ledger)
    my_scope = list(dict.fromkeys(caller_scope + (mine_live or []))) or None

    # #16570 -- the OPEN-PR leg, run in the READ path only (never while
    # posting: a `[CLAIMED]` must not be refused by a leg the writer did not
    # ask for). Without this call, `--paths` was reachable ONLY when no issue
    # number was given, so the exact invocation L898 prescribes
    # (`check_lane_claim.py N --lane L --paths p`) silently skipped the guard
    # and printed `free_paths` -- a list that describes the CLAIM scope, never
    # the open-PR space -- reading as an all-clear on an occupied file.
    # #18341 -- the leg reads `--paths` U `paths:` du claim propre, so a lane
    # that has already declared `paths:` on its active claim gets the OPEN-PR
    # check without having to pass `--paths` on the call.
    # #25082 -- SAUF quand ce « claim propre » est un perimetre deja LIVRE et
    # MERGE : ce n'est plus une intention d'editer (`_open_pr_leg_scope`).
    # `my_scope` garde le perimetre livre pour la confrontation aux claims des
    # autres lanes : seule la jambe PR-ouverte change de perimetre.
    open_pr_scope = _open_pr_leg_scope(my_paths, mine)
    # #29837 -- le perimetre LARGE du claim actif, pour un conflit nomme
    # (information) quand un `--paths` explicite a restreint la jambe.
    wide_scope = _open_pr_leg_wide_scope(my_paths, mine)
    if (check_open_pr_paths and mine is not None and mine.get("locked")
            and mine.get("paths")):
        print(
            f"INFO: le perimetre livre de {my_lane} (PR "
            f"#{mine.get('pr_ref')} MERGEE) n'est pas confronte aux PRs "
            f"ouvertes : une tranche mergee n'est pas une intention d'editer "
            f"(#25082). Pour la tranche suivante, passer `--paths` ou poser "
            f"un nouveau [CLAIMED] a perimetre etroit.",
            file=sys.stderr,
        )
    open_pr_collisions: list[PathCollision] = []
    wide_collisions: list[PathCollision] = []
    if check_open_pr_paths and open_pr_scope:
        try:
            open_pr_collisions, _own = _compute_open_pr_collisions(
                open_pr_scope, my_lane)
            if wide_scope:
                # #29837 -- la liste des PRs ouvertes est memoisee en
                # processus : cette seconde lecture ne coute pas un appel
                # `gh` de plus.
                wide_collisions, _own_wide = _compute_open_pr_collisions(
                    wide_scope, my_lane)
        except OpenPrsIncompleteError as exc:
            # #21742 -- l'enumeration des PRs ouvertes n'a pas pu etre
            # completee : ce CLEAR ne dit rien des PRs OUVERTES, comme le
            # cas d'echec `gh` de #16570 dont il reprend la degrade. La
            # difference : ici l'appel a reussi, c'est la COUVERTURE qui
            # manque -- d'ou le libelle distinct.
            print(
                f"WARN: l'enumeration des PRs ouvertes n'est pas complete "
                f"({exc}) : ce CLEAR ne dit rien des PRs OUVERTES touchant "
                f"ces chemins. Verifier a la main avec "
                f"`check_lane_claim.py --lane {my_lane} --paths ...` "
                f"(sans numero d'issue) avant d'editer (cf. #16570, #21742).",
                file=sys.stderr,
            )
        except RuntimeError as exc:
            print(
                f"WARN: la jambe PR-ouverte n'a pas pu tourner sur "
                f"`--paths` ({exc}) : ce CLEAR ne dit rien des PRs OUVERTES "
                f"touchant ces chemins. Verifier a la main avec "
                f"`check_lane_claim.py --lane {my_lane} --paths ...` "
                f"(sans numero d'issue) avant d'editer (cf. #16570).",
                file=sys.stderr,
            )
    # Dead-glob witness on the CALLER side (mirror of `empty_scope` on the
    # claim side, #10958). `caller_empty_scope` lists the globs in `my_scope`
    # that match ZERO tracked files in the repo. Empty list when:
    # (a) `my_scope` is None (no declared scope -- legacy case),
    # (b) every glob in `my_scope` matches at least one tracked file,
    # (c) `tracked is None` (no git walk possible -- degrade silently).
    # The list is JSON-serialised in `caller_empty_scope` (#12345) so the
    # caller can see WHY a scope they thought is alive is being treated
    # as empty.
    caller_empty_scope = _empty_scope_in(my_scope, universe) if universe is not None else []
    # #12862 -- split the dead-scope verdict by CAUSE. A dead glob that is
    # SYNTACTICALLY VALID (survives `_unparseable_scope_in`: has a `/` or an
    # fnmatch metacharacter, braces closed) names files that do not exist
    # YET -- the expected state of a CREATION tranche (a notebook or lake to
    # be built). A dead glob that the parser flags as prose/fragment is a
    # typo and keeps the #12345 fail-CLOSED. Only the syntactically-valid
    # subset is eligible for the creation relaxation below.
    parse_residue = _unparseable_scope_in(my_scope)
    creation_scope_globs = ([g for g in caller_empty_scope
                             if g not in parse_residue]
                            if tracked is not None else [])

    # Override-scope filter (#10342): an `[OVERRIDE]` with a `paths:` clause
    # only locks lanes whose intended files intersect the scope. Without
    # `my_paths`, we conservatively treat every scoped override as blocking
    # (the caller's intent is unknown -- better to over-block than silently
    # merge a write that should have pinged a held lane). Note: `_filter_by_
    # claim_scope` already short-circuits when `my_scope` is entirely dead
    # (#10958 caller-side lift, line ~1614) so an entirely-dead MY scope
    # does not get to false-clear other lanes.
    others = _filter_by_claim_scope(others, caller_scope, mine, tracked=universe)

    # Stale-claim handling (#9812): a claim older than `stale_threshold` hours
    # (age from the server createdAt, NEVER the body) is treated as STALE -- it
    # no longer blocks, but a warning is printed and the new claimant MUST post
    # their own [CLAIMED] (this is not a silent bypass). Without the flag
    # (default None), behaviour is unchanged: every active claim blocks.
    stale_others: dict[str, ClaimEvent] = {}
    revived_claims: list[dict] = []
    if stale_threshold is not None:
        now = now or datetime.now(timezone.utc)
        for ln, ev in others.items():
            age = _claim_age_hours(ev.created_at, now)
            if age is not None and age >= stale_threshold:
                stale_others[ln] = ev
        # #22408 -- l'age du claim ne suffit pas : la lane titulaire peut etre
        # en train de livrer. Une PR ouverte de cette lane, qui reference
        # l'issue et qui a bouge dans la fenetre du seuil, ranime le claim (il
        # continue de bloquer) et la mesure est rendue dans `revived_claims`.
        # La lecture des PRs ouvertes n'est payee que s'il y a un candidat.
        if stale_others and payload.get("number") is not None:
            for ln, ev in list(stale_others.items()):
                # #22408 / review Hermes 5641325382 -- la lecture de l'activite
                # peut LEVER, pas seulement rendre None : `_lane_open_prs_
                # referencing` passe par `_gh_open_prs_with_files()`, qui leve
                # `RuntimeError` sur un `gh` en echec et `OpenPrsIncompleteError`
                # (sous-classe de RuntimeError) sur une enumeration partielle.
                # Sans ce filet, une enumeration morte faisait sortir l'exception
                # de `_run_check` -- traceback au lieu d'un verdict, et quatre
                # tests verts sur `main` (gh indisponible) rougissaient ici.
                # Une lecture impossible n'est pas une preuve de livraison : le
                # claim garde son verdict d'avant (STALE), et on le dit.
                try:
                    live = _claim_still_being_delivered(
                        int(payload["number"]), ln, stale_threshold, now)
                except (RuntimeError, ValueError, TypeError) as exc:
                    print(
                        f"WARN: activite de {ln} illisible "
                        f"({type(exc).__name__}: {exc}) -- le claim garde son "
                        f"verdict d'avant (perime) (#22408)",
                        file=sys.stderr,
                    )
                    continue
                if live is None:
                    continue
                pr_number, activity_age_h = live
                revived_claims.append({
                    "lane": ln,
                    "claim_age_h": round(
                        _claim_age_hours(ev.created_at, now) or 0.0, 1),
                    "pr": pr_number,
                    "last_activity_age_h": round(activity_age_h, 1),
                })
                print(
                    f"INFO: claim de {ln} age de "
                    f"{_claim_age_hours(ev.created_at, now):.1f}h, MAIS sa PR "
                    f"ouverte #{pr_number} a bouge il y a "
                    f"{activity_age_h:.1f}h (< {stale_threshold:g}h) -- le "
                    f"claim N'EST PAS perime (#22408).",
                    file=sys.stderr,
                )
                del stale_others[ln]
        others = {ln: ev for ln, ev in others.items() if ln not in stale_others}
    else:
        # #12751 -- a zero of absence-of-measurement must not re-read as a
        # zero of absence-of-claim. Say the detection is OFF on stderr (the
        # JSON `stale_detection` field is set to "disabled" alongside).
        print("STALE_DETECTION disabled -- claims are NOT age-filtered "
              "(--no-stale or threshold None). Old claims still block.",
              file=sys.stderr)

    # #14300 -- the IMPLICIT leg, issue mode (the incident's exact shape:
    # `check_lane_claim.py 14259 --lane ...` said CLEAR while PR #14293 of
    # another lane was already 79+/3- deep on the same file). Lazy by
    # outcome: it runs only when the registry carries NO active claim of
    # ANOTHER lane (`not others`, final post scope-filter and stale-filter),
    # because an explicit claim subsumes implicit occupation. Fail-open with
    # a loud WARN on gh failure, same posture as the #16570 paths leg: a leg
    # that cannot measure must not fabricate a verdict.
    #
    # #26751 -- deux trous fermes sur cette jambe :
    #   (a) le chemin d'ECRITURE (`--claim`) ne la lancait pas : poser le
    #       marqueur n'est PAS le geste de deconfliction face a une PR
    #       ouverte et SANS marqueur d'une session hors flotte (#26597).
    #   (b) une lane qui detient DEJA son claim recevait CLEAR pour toujours
    #       (`mine is None`), meme au-dessus d'une PR plus ancienne que son
    #       claim : c'est exactement le cas #26597 (deux PRs pour un grain).
    # La jambe tourne donc desormais pour la lane appelante. Le filtre
    # chronologique (le `createdAt` serveur du claim contre celui de la PR)
    # ne retient que les PRs ANTERIEURES au claim (review 5429946072) -- et il
    # ne s'applique qu'a une PR SANS tag de lane lisible, qui peut etre la
    # livraison de l'appelante : une lane tierce LISIBLE occupe le grain a
    # toute date (voir le site du filtre, plus bas). Le cout du round-trip
    # gh est le meme qu'avant (memo de processus + cache de session).
    implicit_occupation: list[dict] = []
    # #22408 (item 3) -- `[]` disait deux choses incompatibles : « mesure, et
    # personne n'occupe » et « jambe non demandee ». Instance #21881 : le
    # rapport de l'issue lisait `implicit_occupation: []` et en concluait que
    # l'organe n'avait pas vu la PR tierce, alors que la jambe est *lazy by
    # outcome* -- a cet instant le registre portait un claim actif, donc la
    # jambe n'a pas tourne. Le booleen separe la mesure de son absence.
    implicit_occupation_measured = False
    # #28869 -- la jambe a-t-elle ete DEMANDEE ? `measured: false` confondait
    # deux etats : « pas demandee » (lazy by outcome, aucun verdict du a la
    # jambe) et « demandee mais pas tournee » (l'organe doit refuser de
    # conclure). Le booleen les separe ; le verdict CLEAR ne sort plus dans le
    # second cas.
    implicit_leg_requested = False
    if (check_open_pr_paths and not others
            and payload.get("number") is not None):
        implicit_leg_requested = True
        implicit_occupation_measured = True
        try:
            implicit_occupation = _find_open_prs_referencing_issue(
                int(payload["number"]), my_lane)
            # c0180: on an issue-level request scoped to concrete paths, an
            # occupying PR only blocks when its changed files intersect that
            # declared scope. Unknown/empty path data remains conservative.
            if my_paths:
                filtered_occupation = []
                for finding in implicit_occupation:
                    files = finding.get("files")
                    if not isinstance(files, list) or not files:
                        filtered_occupation.append(finding)
                        continue
                    if any(_path_matches(path, my_paths) for path in files):
                        filtered_occupation.append(finding)
                implicit_occupation = filtered_occupation
            if mine is not None:
                # #26751 -- la lane appelante detient son claim : le filtre
                # chronologique ne vaut que pour une PR dont le tag de lane est
                # ILLISIBLE (`lane is None`). Une telle PR peut etre la
                # livraison de l'appelante elle-meme, et une PR posterieure a
                # son claim y reste subsumee (review 5429946072).
                #
                # Des que la lane tierce est LISIBLE, la date ne dit plus rien :
                # `_find_open_prs_referencing_issue` exclut deja les PR de
                # l'appelante (`lane == my_lane`, l. 3417), donc tout ce qui
                # reste occupe le grain, anterieur ou posterieur au claim.
                # Mesure du 25/11 14:42:43Z : `--paths
                # Search/Part1-Foundations/Search-11-Metaheuristics-Rust.ipynb`
                # rendait rc=0 avec `implicit_occupation: []` au-dessus de la PR
                # #28250 (lane `myia-ai-01:CoursIA-2` lisible, ouverte le 23/11
                # APRES le claim du 22/11 de `myia-po-2028:claudish`) : les cinq
                # grains de son lot ont failli etre dupliques, arretes au seul
                # controle d'instant du lanceur.
                claim_at = mine.get("created_at")
                kept: list[dict] = []
                for finding in implicit_occupation:
                    if finding.get("lane") is not None:
                        kept.append(finding)
                        continue
                    pr_at = finding.get("created_at")
                    if not claim_at or not pr_at:
                        # Mesure impossible : la jambe ne fabrique pas de
                        # verdict (fail-open + WARN), comme sur un `gh` mort.
                        print(
                            f"WARN: date de creation illisible (PR "
                            f"#{finding.get('number')} : {pr_at or 'absente'} ; "
                            f"claim de {my_lane} : {claim_at or 'absent'}) : "
                            f"le filtre chronologique de la jambe IMPLICIT "
                            f"(#26751) ne peut pas conclure -- verifier a la "
                            f"main avant d'editer.",
                            file=sys.stderr,
                        )
                        continue
                    if pr_at < claim_at:
                        kept.append(finding)
                implicit_occupation = kept
        except (RuntimeError, ValueError, TypeError) as exc:
            implicit_occupation_measured = False
            print(
                f"WARN: la jambe IMPLICIT (#14300) n'a pas pu tourner "
                f"({exc}) : le verdict ci-dessous ne dit rien des PRs "
                f"OUVERTES d'une autre lane referencant ce grain. "
                f"Verifier a la main avec "
                f"`gh pr list --state open --search \"<N>\"` avant d'editer.",
                file=sys.stderr,
            )

    # #12327 -- lint qualifier runs AFTER the reducer: the epic-wide marker
    # lint can no longer say `il bloque toutes les autres lanes` for a
    # marker whose lane did not survive the scope filter or whose lane
    # re-posted a scoped claim since. We pass `active` (claim-per-lane) and
    # the FINAL `others` dict so the lint can bucket each epic-wide marker
    # into `superseded` / `sans effet` / `il bloque`.
    _lint_claim_events(
        events,
        payload.get("number"),
        tracked=universe,
        active_claims=active,
        others_verdict=others,
        my_lane=my_lane,
    )

    # #12322 -- query_scope classifier (POST stale-filter, so the verdict
    # reflects the FINAL blocker set, not the pre-stale one). A call whose
    # CARRYING scope is empty (no `--paths` AND no `paths:` on the caller's
    # own claim) cannot prove disjointness from any FINAL blocker, so it
    # lands in `EPIC_WIDE_NO_PATHS_DECLARED`. #12345 v2: a call whose
    # declared scope is ENTIRELY dead (every glob matches zero tracked
    # files) is structurally indistinguishable from the no-scope case -- the
    # caller cannot prove disjointness because the claim they think they
    # made locks nothing. Same verdict (`EPIC_WIDE_NO_PATHS_DECLARED`),
    # same `exit 2`, plus a WARN stderr naming each dead glob so the caller
    # fixes the typo before re-running. The fail-CLOSED (the third property
    # of #12345's acceptance) lives at the verdict-emission point below --
    # a scope that is entirely dead does NOT clear to `exit 0`, it changes
    # verdict and acquires an explanation.
    occupied_paths: dict[str, list[str]] = {}
    if others and my_scope is None and serve_bounded:
        # #25873 -- the BELT calls the probe WITHOUT --paths (my_scope None)
        # and opts in to `serve_bounded`. A bounded claim (a live `paths:`)
        # from another lane occupies only the files it names; it must NOT
        # freeze the whole issue. Only an epic-wide claim (no live scope)
        # keeps the fail-CLOSED block. `occupied_paths` is empty outside this
        # branch, so a PATH_SCOPED / BLOCKED verdict never carries a stale
        # occupied list.
        # #25873 + CR #25906 -- servir UNIQUEMENT si TOUS les claims d'autrui
        # sont bornes (len(borne) == len(others)). Une seule claim epic-wide
        # dans le mix re-verrouille toute l'issue : le cas mixte borne +
        # epic-wide ne doit PAS clairer en SCOPED_OCCUPIED, sinon le verrou
        # epic-wide d'une lane est silencieusement droppe (l'issue serait
        # servie malgre le verrou de la lane epic-wide).
        bounded = {
            ln: ev.get("paths") for ln, ev in others.items()
            if _claim_live_paths(ev)
        }
        if len(bounded) == len(others):
            occupied_paths = bounded
            query_scope = "SCOPED_OCCUPIED"
        else:
            occupied_paths = {}
            query_scope = "EPIC_WIDE_NO_PATHS_DECLARED"
    elif others and my_scope is None:
        # #25873 -- a non-belt no-`--paths` call: keep the fail-CLOSED
        # NOT_SCOPED. A manual probe that declared no scope cannot prove
        # disjointness from a bounded claim; the belt fix does not relax it.
        query_scope = "EPIC_WIDE_NO_PATHS_DECLARED"
    elif caller_empty_scope and my_scope and len(caller_empty_scope) >= len(my_scope):
        # #12345 -- every glob in `my_scope` is dead: the caller declared a
        # scope they believe is alive, but it matches zero tracked files.
        # Cannot prove disjointness -> same verdict as the no-scope case.
        # #12862 -- UNLESS every dead glob is syntactically valid: then the
        # deadness is the EXPECTED state of a creation tranche, not a typo.
        # Such a scope stays `PATH_SCOPED`: it clears at exit 0 when no lane
        # blocks (the #12844 partition shape) and takes the normal BLOCKED
        # exit 1 when one does (the relaxation never opens a disputed
        # scope -- disjointness from a not-yet-existing tree is unprovable,
        # so any other active claim keeps blocking).
        if len(creation_scope_globs) == len(caller_empty_scope):
            query_scope = "PATH_SCOPED"
        else:
            query_scope = "EPIC_WIDE_NO_PATHS_DECLARED"
    else:
        query_scope = "PATH_SCOPED"

    # #12156 -- umbrella signal. Two booleans surface the diagnostic that
    # the body of #12156 asks to expose in `check_lane_claim.py`'s JSON:
    # (a) `is_umbrella` mirrors `pick_idle_grain.py:130` (label `EPIC` or
    #     title prefix `[EPIC`/`EPIC`), so a caller can know which urn an
    #     issue would have come from; (b) `epic_wide_on_umbrella` flags the
    #     pathology the body names -- an umbrella whose blocking claims
    #     are all epic-wide (no `paths:` or every glob dead per #10958 /
    #     #12072). The flag is True ONLY when an umbrella is held
    #     effectively-epic-wide by another lane AND the umbrella has no
    #     scoped claim; on a CLEAR issue or on a unit issue the flag stays
    #     False (the umbrella umbrellas nothing, or there is nothing to
    #     umbrella).
    is_umbrella = _is_umbrella_issue(payload)
    if is_umbrella and others:
        epic_wide_on_umbrella = all(
            (ev.get("paths") is None)
            or _claim_scope_effectively_epic_wide(ev)
            or bool(ev.scope_declared_off_marker)
            for ev in others.values()
        )
    else:
        epic_wide_on_umbrella = False

    # #14187 -- per-claim scope intersection with the caller's `--paths`.
    # Computed once on the FINAL `others` dict (post-stale-filter, post-
    # scope-filter) so the values surfaced in `active_claims` reflect the
    # verdict set, not a transient pre-filter state. Returns a list +
    # truncated-flag tuple so the JSON consumer knows if the list is a
    # sample (callers on a deep repo may hit the 25-entry cap).
    scope_intersections: dict[str, tuple[list[str], bool]] = {}
    for ln, ev in others.items():
        paths, truncated = _compute_scope_intersection_paths(
            my_scope, ev.get("live_paths") or ev.get("paths"), universe,
        )
        scope_intersections[ln] = (paths, truncated)
    # #14187 -- free-paths (dual of the intersection): the files in the
    # caller's `--paths` that intersect NO blocker claim. Surfaced when
    # the caller is scoped (`my_scope` non-empty). On a CLEAR verdict
    # (no blockers) the entire `my_scope` is free; on BLOCKED the helper
    # strips the intersect of each blocker. Epic-wide blockers make the
    # whole `my_scope` non-free (the helper returns `[]`); a single
    # epic-wide blocker on an umbrella sets `epic_wide_on_umbrella` so
    # the empty list is correct.
    free_paths: list[str] = []
    free_truncated = False
    if my_scope:
        free_paths, free_truncated = _compute_free_paths(
            my_scope, others, universe,
        )

    # #22500 point 3 -- plafond hebdomadaire des EPICs. Mesure APRES les
    # filtres (un verdict deja bloque par une lane ne paie pas le detour) et
    # AVANT la construction du rapport, qui doit le porter.
    epic_cap_verdict: dict = {"cause": None, "epic": None, "calls": None,
                              "error": None, "skipped": None}
    if epic_cap:
        if others:
            # Le verdict est deja exit 1 : payer 8,6 s de pool pour le dire une
            # seconde fois serait du cout sans information. On le DIT, pour que
            # `epic_visit_cap: null` ne se lise pas comme « plafond respecte ».
            epic_cap_verdict["skipped"] = (
                "another lane already blocks -- verdict is exit 1 without the cap"
            )
        elif mine and not _is_umbrella_issue(payload):
            # #22687 (arbitrage ai-01, cas mesure 2026-11-08 sur #23499) : la
            # lane qui interroge tient DEJA un claim actif sur la FILLE N --
            # elle repare un travail en vol (PR ouverte), elle ne fait pas une
            # NOUVELLE visite de l'umbrella. Le plafond gate l'ENTREE d'une
            # fille, pas la reprise du claim qui la porte : sans ce saut, un
            # [RELEASED] pose sur l'EPIC par une autre lane 0,7 j avant
            # bloquait la lane sur son propre chantier ouvert depuis 9 j.
            # JAMAIS sur l'EPIC lui-meme : la demande coordinateur du 09/11
            # (une visite PASSEE ET CLOSE de la lane arme le plafond, claim en
            # cours compris) reste entiere -- les regles #25443 (marqueur
            # propre exclut) et 09/11 (visite close arme) gouvernent seules
            # les marqueurs propres sur l'EPIC ; ce saut ne les touche pas.
            # (#26414 : les filles ne sont de toute facon plus sujet du
            # plafond -- le saut reste, il evite de payer la mesure.)
            epic_cap_verdict["skipped"] = (
                "calling lane already holds an active claim on this issue "
                "-- resuming an open claim is not a new umbrella visit"
            )
        else:
            probe = epic_cap_probe
            try:
                if probe is None:
                    # La lane qui interroge est passee a l'organe : #25443
                    # exclut son propre marqueur de la visite qui arme le
                    # plafond quand N est l'EPIC lui-meme.
                    epic_cap_verdict = epic_visit_cap(
                        payload, my_lane=my_lane) or epic_cap_verdict
                else:
                    epic_cap_verdict = probe(payload) or epic_cap_verdict
            except Exception as exc:  # noqa: BLE001 -- mesure best-effort, nommee
                epic_cap_verdict["error"] = f"{type(exc).__name__}: {exc}"

    summary = {
        "issue": payload.get("number"),
        "title": payload.get("title"),
        "my_lane": my_lane,
        "my_active_claim": bool(mine),
        "blocking_lanes": sorted(others),
        # #25873 -- the belt's no-`--paths` call: when every other-lane claim is
        # bounded, the issue is SERVED (SCOPED_OCCUPIED, exit 0) and this carries
        # the files those bounded claims occupy, so the caller works OUTSIDE that
        # perimeter. Empty outside the SCOPED_OCCUPIED verdict.
        "occupied_paths": occupied_paths,
        "stale_claims": sorted(stale_others) if stale_threshold is not None else None,
        # #22408 -- les claims dont l'age depassait le seuil mais dont la lane
        # livrait encore : ils BLOQUENT (ils sont dans `others`, donc dans
        # `blocking_lanes`) et la mesure qui les a ranimes est citee ici, pour
        # qu'un lecteur ne voie pas un BLOCKED inexplique.
        "revived_claims": revived_claims,
        # #12751 -- l'etat de la detection est nomme explicitement. "active" :
        # un seuil est pose, les claims plus vieux sont age-filtered (le
        # comportement par defaut, 48h). "disabled" : --no-stale / threshold
        # None -- rien n'est mesure du tout, un claim zombie de 415 h bloquerait
        # indefiniment. `stale_claims` vaut `null` quand disabled -- un zero
        # d'ABSENCE de mesure ne doit pas se relire comme un zero d'absence de
        # claim (avant, les deux rendaient `[]`).
        "stale_detection": "active" if stale_threshold is not None else "disabled",
        # #12156 -- umbrella classifier (`is_umbrella`) and the pathology it
        # describes (`epic_wide_on_umbrella`). Both default False: on a
        # unit-issue the umbrella flag stays False; on a CLEAR umbrella the
        # PATHOLOGY flag stays False too (the lock is empty, not held
        # wrong). The flags let a coordinator's sweep aggregate
        # `epic_wide_on_umbrella=True` across issues to count how many
        # umbrellas are stuck in the pattern #12156 names.
        "is_umbrella": is_umbrella,
        "epic_wide_on_umbrella": epic_wide_on_umbrella,
        "active_claims": {
            ln: {
                "claimed_at": ev.created_at,
                "by": ev.author,
                "marker": ev.marker,
                "url": ev.url,
                "paths": ev.get("paths"),
                # #14187 -- per-claim scope intersection with the caller's
                # `--paths`. Lets a lane see WHICH files a blocker claims
                # (and which it does NOT) without a dashboard round-trip.
                # Computed AFTER the stale + scope filters so the list
                # reflects the FINAL blocker set. `[]` when either side
                # is epic-wide (no glob scope to intersect) or when no
                # tracked file matched both (`tracked is None`).
                "scope_intersection_paths": (
                    scope_intersections.get(ln, ([], False))[0]
                    if isinstance(scope_intersections.get(ln), tuple)
                    else scope_intersections.get(ln, [])
                ),
                "scope_intersection_truncated": (
                    scope_intersections.get(ln, ([], False))[1]
                    if isinstance(scope_intersections.get(ln), tuple)
                    else False
                ),
                "scope_intersection_size": (
                    len(scope_intersections.get(ln, ([], False))[0])
                    if isinstance(scope_intersections.get(ln), tuple)
                    else (len(scope_intersections.get(ln, []))
                          if scope_intersections.get(ln) else 0)
                ),
                # #12320 -- PR reference on a `[DELIVERED]` marker. Surfaced
                # alongside the rest of the claim fields so a consumer that
                # reads "my_active_claim: false" can still pull the historical
                # PR for forensics, and so a v2 conditional reducer can drive
                # its gate on the live PR state. None on every non-DELIVERED
                # marker, and on a DELIVERED marker that did not name a PR.
                "pr_ref": ev.get("pr_ref"),
                # #12386 -- v2 conditional gate witness. Surfaces the live PR
                # state that the reducer used to bind the event's effective
                # action. None on a non-DELIVERED event, on a DELIVERED event
                # whose `pr_ref` is None, OR on a DELIVERED event whose PR
                # state could not be fetched (degraded to legacy v1 close).
                # Strings: "OPEN" (substance in flight), "MERGED" (locked),
                # "CLOSED" (attempt failed, lane free), or None (lookup-failed).
                "pr_state": ev.get("pr_state"),
                # #12386 -- locked witness for v2 MERGED branch. True ONLY on
                # an event the reducer re-marked as `open` because the PR is
                # MERGED: the substance reached main, the issue is resolved,
                # and re-claiming requires a coordinator `[OVERRIDE]`. None
                # on every other branch (legacy v1 close, OPEN, RELEASED,
                # etc.).
                "locked": ev.get("locked", False),
                # #10597 hardener -- surface the witness list of residual
                # `{`/`}` so a human reviewer can see WHY an unparseable claim
                # is being treated as epic-wide. The list may be empty (the
                # scope is fully parseable) or non-empty (the claim carries
                # patterns fnmatch cannot match).
                "unparseable_scope": ev.get("unparseable_scope") or [],
                # #12719 -- malformed-lane witness (bare date after the
                # token, trailing sentence period). The claim still parses to
                # the bare lane; the residue is surfaced so the declaring
                # lane sees its marker was malformed (report, not block).
                "lane_scope_residue": ev.get("lane_scope_residue") or [],
                # #10958 -- the dead-glob witness: globs of this claim that
                # match zero tracked files. Empty when every glob locks
                # something (or the walk was impossible). Non-empty means the
                # declaring lane should reissue the claim with valid globs;
                # when it covers the whole scope the claim is lifted to
                # epic-wide (a broken claim is not a permissive claim).
                "empty_scope": ev.get("empty_scope") or [],
                # #26657 -- the RESOLUTION of the scope: the globs that were
                # dead in the local tree and the living paths they were
                # resolved to (`pr-en-cours`, `rename-ledger`,
                # `basename-unique`). Empty when nothing had to be resolved.
                # The lane sees WHERE its perimeter really is.
                "scope_resolution": ev.get("scope_resolution") or [],
                # #26657 -- the paths the claim really locks (the resolved
                # scope). Empty when the claim carries no scope.
                "live_paths": ev.get("live_paths") or [],
                # #12072 -- the off-marker scope-declaration witness. Non-empty
                # ONLY on an epic-wide claim (`paths` is null) whose comment
                # still declares a `paths?` clause on a separate line (e.g. a
                # `Paths: ...` paragraph under the `[CLAIMED]` line). The
                # reducer could not read it (marker-line-anchored clause), so
                # the claim reduced to epic-wide while the writer believed it
                # scoped. Signal only -- never re-scopes the claim.
                "scope_declared_off_marker": ev.scope_declared_off_marker,
            }
            for ln, ev in sorted(active.items())
        },
        # #12320 -- `delivered_claims` is the forensic record of every lane
        # that CLOSED via `[DELIVERED]` on this issue. The reducer already
        # popped those lanes from `active_claims` (a DELIVERED closes), so
        # their history would otherwise be invisible to a lane that arrives
        # AFTER the close. Surfaced here so a `check` that returns
        # `my_active_claim: false` AND `blocking_lanes: []` still tells the
        # reader "another lane already delivered this, on PR #N -- verify
        # the PR state before you start work". v1 only exposes the captured
        # PR number; v2 (gated on coordinator sign-off) will look up the
        # LIVE PR state and add `pr_state: OPEN|CLOSED|MERGED`.
        "delivered_claims": sorted({
            ev.get("pr_ref")
            for ev in events
            if ev.marker == "DELIVERED" and ev.get("pr_ref")
        }),
        # #12386 -- v2 PR-state map for every historical `[DELIVERED]` close on
        # this issue. Keys = PR number, value = the LIVE state the reducer read
        # (`OPEN` / `MERGED` / `CLOSED`) or `None` when the lookup failed. A
        # consumer that needs to decide "should I re-claim?" looks up its
        # `delivered_claims` list here: any non-CLOSED value is information,
        # any CLOSED value is "free to re-claim" only if the original attempt
        # failed (no MERGED on the same number). The map is keyed by PR number
        # to match `delivered_claims`. An issue with NO deliveries has an
        # empty map.
        "delivered_claims_pr_states": {
            ev.get("pr_ref"): ev.get("pr_state")
            for ev in events
            if ev.marker == "DELIVERED" and ev.get("pr_ref") is not None
        },
        "unattributed_markers": len(unattributed),
        # #11239 -- bare-marker lines (no brackets) carrying a claim motif.
        # The organ does not read them (`_MARKER_RE` requires the brackets),
        # so they are invisible to `unattributed_markers` AND to the blocker
        # test; surfacing them here lets the writer and the coordinator see
        # the lock that never registered.
        "malformed_markers": len(malformed),
        "malformed_marker_lines": [m["line"] for m in malformed],
        # #12624 -- quasi-marker witnesses (Defaut 1). A bracketed line-head
        # token at edit distance <= 2 of a keyword (typo) or a keyword with a
        # suffix inside the brackets (`[RELEASED claim-malformed]`) is read
        # by neither the event parser nor the #11239 bare lint. Surfaced so
        # the writer learns their lock never registered.
        "suspected_typo_markers": len(suspected),
        "suspected_typo_marker_lines": [s["line"] for s in suspected],
        # #12624 -- single-line composite witnesses (Defaut 2). The head
        # marker is the only line-anchored event of its line; any second
        # bracketed keyword later on the same line is NOT an event. The
        # measured repair-trap shape (lift + re-claim in one line) shows up
        # here instead of silently swallowing the re-claim.
        "composite_single_line_markers": len(composites),
        "composite_single_line_marker_lines": [s["line"] for s in composites],
        "blocked": bool(others) or bool(epic_cap_verdict.get("cause")),
        # #22500 point 3 -- le plafond hebdomadaire des EPICs (voir
        # `epic_visit_cap`). `epic_visit_cap` porte le LITTERAL rendu par
        # l'organe (`PLAFOND EPIC (#22500) : ...`), jamais une reformulation ;
        # `epic_visit_cap_epic` nomme l'EPIC qui plafonne, pour que la lane
        # puisse aller lire ses sous-grains ouverts au lieu de re-tenter ;
        # `epic_visit_cap_calls` publie le cout reseau de CETTE mesure (la
        # borne du coordinateur se verifie, elle ne se croit pas) ;
        # `epic_visit_cap_error` nomme les lectures qui ont echoue -- un
        # plafond non mesurable ne doit pas se confondre avec un plafond
        # respecte ; `epic_visit_cap_skipped` dit pourquoi la mesure n'a pas
        # eu lieu (verdict deja bloque par une lane, ou plafond non demande).
        "epic_visit_cap": epic_cap_verdict.get("cause"),
        "epic_visit_cap_epic": epic_cap_verdict.get("epic"),
        "epic_visit_cap_calls": epic_cap_verdict.get("calls"),
        "epic_visit_cap_error": epic_cap_verdict.get("error"),
        "epic_visit_cap_skipped": epic_cap_verdict.get("skipped"),
        # La dispense de plafond eventuelle (grain dispatche par le
        # coordinateur a la lane qui interroge) : elle se lit dans le
        # rapport, comme le reste du verdict.
        "epic_visit_cap_dispatch": epic_cap_verdict.get("dispatch"),
        # #14187 -- free-paths counter: files in the caller's `--paths`
        # that intersect NO blocker. A lane with `--paths 'knot_lean/**'`
        # blocked by 3 lanes whose scopes intersect 3 of 12 sub-files can
        # see `free_paths_size` and `intersection_summary` and decide
        # whether to re-scope (re-run with the 9 free files) or wait.
        # `free_paths` is the verbatim list (truncated at 25); the
        # truncated flag warns the caller it sees a sample.
        "free_paths": free_paths,
        "free_paths_size": len(free_paths),
        "free_paths_truncated": free_truncated,
        # #14187 -- human-readable one-liner, only when caller scoped.
        # Empty when epic-wide blocker(s) lock the whole scope (no list
        # to summarise) or when caller did not pass `--paths`. The string
        # surfaces the contested count and the free count together so a
        # reader can see at a glance whether the block is partial
        # (re-scope) or total (wait or release).
        "intersection_summary": (
            f"{sum(len(intersection[0]) for intersection in scope_intersections.values())} "
            f"fichiers bloques / {len(free_paths)} libres dans le scope"
            if (my_scope and not epic_wide_on_umbrella and not (others and all(
                ev.get("paths") is None or _claim_scope_effectively_epic_wide(ev)
                for ev in others.values()
            )))
            else ""
        ),
        # #12322 -- query_scope is the read-mode classifier for THIS call.
        # `EPIC_WIDE_NO_PATHS_DECLARED` means the caller did not pass `--paths`
        # AND did not post an active scoped claim, so we cannot prove
        # disjointness from any blocker. `PATH_SCOPED` covers everything else
        # (the caller is scoped one way or another). Co-rolled with the
        # `exit 2` verdict (vs `exit 1`) below -- the difference is the
        # actionable next step for the caller (re-run with `--paths` to lift
        # the over-block).
        "query_scope": query_scope,
        # #12345 -- dead-glob witness on the CALLER side (mirror of
        # `empty_scope` on the claim side, #10958). Lists the globs in
        # `my_scope` that match zero tracked files in the repo. Empty
        # when (a) caller declared no scope, (b) every glob is live, or
        # (c) `tracked` was None (no git walk possible). Non-empty means
        # the caller reissued with a typo'd path or a deleted file -- the
        # verdict below has already routed the call to `NOT_SCOPED` when
        # the dead globs cover the whole scope, otherwise the live globs
        # continue to carry the disjointness test.
        "caller_empty_scope": caller_empty_scope,
        # #12862 -- the syntactically-valid subset of `caller_empty_scope`
        # (dead globs that are not parse residue). Non-empty with an empty
        # `blocking_lanes` and `query_scope == PATH_SCOPED` = a creation
        # scope, expected to stay dead until the tranche lands.
        "creation_scope_globs": creation_scope_globs,
        # #12740 -- lane-keyed dead-glob map, aggregated over EVERY claim
        # event (not just active claims). Empty (`{}`) when no glob of any
        # claim matches zero tracked files, or when the tracked walk was
        # impossible (`tracked is None` -> cannot prove deadness). Unlike the
        # per-active-claim `empty_scope` (which disappears when a claim is
        # released) and the stderr WARN (unread by the CI gate / picker /
        # lane scripts), this key survives a release so a typo'd scope is
        # always visible to a JSON sweep. Non-blocking by design -- it only
        # reports; it does not change the verdict.
        "dead_scope_globs": dead_scope_globs,
        # #16570 -- the OPEN-PR leg's finding, merged into the ONE report so
        # callers keep parsing a single JSON document. Empty when the caller
        # gave no `--paths`, or when no OPEN PR of another lane touches them
        # (PRs of the caller's own lane are not collisions and are omitted).
        # Non-empty means an occupied file: the verdict below routes to
        # `exit 2`, matching the contract `--paths` already carries (#9959).
        "open_pr_collisions": [
            _serialise_path_collision(c) for c in open_pr_collisions],
        # #25082 -- le perimetre que la jambe PR-ouverte a reellement
        # confronte (null = jambe sans objet). Il differe de `my_scope` quand
        # le claim propre est une tranche livree et mergee : sans cette cle,
        # un `open_pr_collisions: []` ne dit pas sur quels chemins il porte.
        "open_pr_scope": open_pr_scope,
        # #29837 -- le perimetre LARGE du claim actif, et les conflits
        # detectes la-dessus : ils sont NOMMES (stderr), pas bloquants.
        # Sans ces deux cles, un `open_pr_collisions: []` ne dirait pas que
        # la jambe a ete restreinte a l'intention immediate.
        "open_pr_wide_scope": wide_scope,
        "open_pr_wide_collisions": [
            _serialise_path_collision(c) for c in wide_collisions],
        # #14300 -- the IMPLICIT leg's finding, same single-report contract
        # as open_pr_collisions above. Non-empty routes the verdict below
        # to `IMPLICIT` at exit 3 -- distinct from claim-BLOCKED (exit 1)
        # and from the io/gh-error exit 2 that check_grain_free.py
        # documents for this mode.
        "implicit_occupation": implicit_occupation,
        # #22408 -- `[]` seul ne distinguait pas « mesure : personne » de
        # « jambe non demandee » (lazy by outcome) ni de « lecture echouee ».
        # Ce booleen porte la difference ; les lecteurs qui font
        # `data.get("implicit_occupation") or []` gardent leur comportement.
        "implicit_occupation_measured": implicit_occupation_measured,
    }
    print(json.dumps(summary, ensure_ascii=False, indent=2))

    # #12345 -- SCOPE_DEAD_GLOB warning. When the caller declared a scope
    # whose globs include at least one dead glob, surface the witness list
    # on stderr so the caller fixes the typo at the call site instead of
    # re-running with the same broken path. Best-effort: when the file walk
    # failed (`tracked is None`), `caller_empty_scope` is empty by
    # construction -- we never false-WARN outside a git repo. The warning
    # is non-blocking on purpose: a PARTIALLY-dead scope still carries
    # disjointness on its live part (`_filter_by_claim_scope` uses `my_scope`
    # as-is); only an ENTIRELY-dead scope fails-CLOSED to `NOT_SCOPED` at
    # `exit 2` via the verdict block below.
    if caller_empty_scope:
        dead = ", ".join(repr(g) for g in caller_empty_scope)
        creation_note = (
            " Those are syntactically valid -- read as a CREATION scope "
            "(#12862): the paths are expected not to exist yet. The verdict "
            "below clears if no lane blocks."
            if creation_scope_globs else
            " Reissue with valid paths to lift this hint."
        )
        print(
            f"SCOPE_DEAD_GLOB: your declared scope contains globs that "
            f"match zero tracked files in this repo: {dead}. The live "
            f"globs (if any) continue to carry disjointness."
            + creation_note,
            file=sys.stderr,
        )

    # #10597 bonus -- SCOPE_ZERO_COVERAGE warning. When a lane declares a
    # SCOPED claim whose expanded globs do not match any tracked file in
    # the repo, the declaring lane gets a loud-but-non-blocking warning.
    # The motivation is the same as the positive control: a glob that
    # matches nothing is INDISTINGUISHABLE from a legitimately-empty
    # scope, so the lane learns at the call site that its declared lock
    # is empty and reissues with a valid glob. Best-effort: when the
    # file walk fails (e.g. not in a git repo), we skip silently -- the
    # warning is a usability hint, not a gate.
    if not others and not stale_others and mine is not None:
        warn = _scope_zero_coverage_warning(mine.get("paths"))
        if warn is not None:
            print(
                f"SCOPE_ZERO_COVERAGE: your declared claim scope "
                f"{warn['scope']!r} matches zero tracked files in the "
                f"repo. The claim is recorded, but the lock is empty -- "
                f"reissue with valid globs.",
                file=sys.stderr,
            )

    # Stale warnings -- non-blocking, but loud enough to prompt a fresh claim.
    for ln, ev in sorted(stale_others.items()):
        age = _claim_age_hours(ev.created_at, now)
        age_h = f"{age:.1f}" if age is not None else "?"
        print(
            f"STALE_CLAIM {ln} ({age_h}h >= {stale_threshold:g}h threshold) -- "
            f"reprise autorisee, poster un nouveau [CLAIMED].",
            file=sys.stderr,
        )

    # #13336 -- a DELIVERED whose PR state could not be resolved must be
    # NAMED in the verdict, whatever the verdict. Before this, the JSON
    # carried `delivered_claims_pr_states: {"N": null}` while the human line
    # still said `CLEAR:` -- the second lane on #13216 read CLEAR and
    # duplicated 49 lines that were already in an OPEN PR.
    unresolved_delivered = [
        (ev.get("lane") or "?", ev.get("pr_ref"), ev.get("pr_state_error"))
        for ev in events
        if ev.marker == "DELIVERED" and ev.get("pr_ref") is not None
        and ev.get("pr_state") is None
    ]

    # #25873 -- the belt called without --paths and every other-lane claim is
    # bounded (live paths:). The issue is SERVABLE: serve it (exit 0) and hand
    # the caller the occupied paths so it works OUTSIDE that perimeter. An
    # epic-wide claim routes to NOT_SCOPED (exit 2) below -- unchanged.
    if query_scope == "SCOPED_OCCUPIED":
        lines = [
            f"SCOPED_OCCUPIED: #{payload.get('number')} est servable -- les "
            f"claims des autres lanes sont bornes a des chemins."
        ]
        for ln in sorted(occupied_paths):
            lines.append(
                f"chemins occupés par {ln} : {', '.join(occupied_paths[ln])}"
                f" -- travailler hors de ce périmètre"
            )
        print("\n".join(lines))
        return 0
    # Human verdict after the JSON.
    if others:
        who = ", ".join(
            f"{ln} (@{_fmt_active(ev)})" for ln, ev in sorted(others.items())
        )
        # #10395 Variante 2: display the intentions side-by-side when the
        # comments carry them. A bare `BLOCKED` is not actionable on a
        # multi-lane EPIC where two lanes might be working on disjoint
        # notebooks -- surfacing the marker-line excerpts lets a coordinator
        # (or the worker themselves) read disjoint intent at a glance and
        # either narrow the claim's scope, post a `[RELEASED]`, or escalate.
        intent_lines: list[str] = []
        for ln, ev in sorted(others.items()):
            tag = f"  - {ln}: "
            excerpt = (ev.get("intent") if hasattr(ev, "get") else None) or "(no intent)"
            intent_lines.append(f"{tag}{excerpt}")
        intent_block = "\n".join(intent_lines)
        # #12322 -- distinct verdict for EPIC_WIDE_NO_PATHS_DECLARED. The
        # caller is asking without scoping themselves -- this is a
        # `non-scope question` showing up as a `block`, which is the trap
        # measured on #11112 (1 ESCALATION HIGH + 1 ASK HIGH in one day,
        # both from the user, both rooted in the same `exit 1 + blocker names
        # without the "re-scope to lift" hint). We keep `exit 1` semantics
        # for the genuine-scope case (PATH_SCOPED with blockers, including
        # the case where the caller narrowed their own scope and it still
        # intersects a blocker), and split out `exit 2` for the call whose
        # answer changes when the caller re-runs with `--paths`.
        if query_scope == "EPIC_WIDE_NO_PATHS_DECLARED":
            print(
                f"\nNOT_SCOPED: this call did not pass `--paths` so we cannot "
                f"prove disjointness on #{payload.get('number')}. The blockers "
                f"below may not actually conflict with the files you intend to "
                f"edit.\n"
                f"  Blocked-by (legacy `blocking_lanes` field, taken at face value): "
                f"{who}\n"
                f"  Claimed scopes (marker-line excerpts -- #10395 Variante 2):\n"
                f"{intent_block}\n"
                f"  ACTION: re-run with `--paths <glob1> --paths <glob2> ...` "
                f"matching the files you intend to edit. If your files intersect "
                f"the blockers' scopes the call returns BLOCKED at `exit 1` "
                f"(real conflict); if they are disjoint the call returns CLEAR "
                f"at `exit 0`. Exiting with `exit 2` (distinct from real "
                f"`exit 1` conflicts) so callers can branch on the verdict "
                f"without false-alarming on a scope-typo.",
                file=sys.stderr,
            )
            return 2
        print(
            f"\nBLOCKED: another lane holds an active claim on "
            f"#{payload.get('number')}: {who}.\n"
            f"Claimed scopes (marker-line excerpts -- #10395 Variante 2):\n"
            f"{intent_block}\n"
            # #14187 -- per-blocker intersection enumeration. On a wide
            # `--paths` glob the caller may see N blockers but only M
            # files are actually contested; surfacing the intersection
            # per blocker (with a truncation warning past 25 entries)
            # lets the caller re-scope to lift the block without a
            # dashboard round-trip.
            + (
                "\n".join(
                    f"  - {ln}: scope_intersection_paths = "
                    f"{paths if not truncated else paths + ['...(truncated)']}"
                    for ln, (paths, truncated) in scope_intersections.items()
                    if paths
                ) + "\n"
                if scope_intersections and any(p for p, _ in scope_intersections.values())
                else ""
            )
            + (
                f"\n  Scope intersection: "
                f"{sum(len(p) for p, _ in scope_intersections.values())} "
                f"fichier(s) conteste(s) sur l'ensemble du scope. "
                f"Fichiers libres du scope (hors blockers): "
                f"{free_paths[:10]}{'...' if len(free_paths) > 10 else ''}"
                f"{' (truncated at 25)' if free_truncated else ''}\n"
                if (free_paths or any(p for p, _ in scope_intersections.values()))
                else ""
            )
            + f"Do not start -- pick another grain, post a scope-narrowing "
              f"`[CLAIMED] paths: ...`, or wait for release.",
            file=sys.stderr,
        )
        # #12905 -- name the dead-scope lock. A blocker whose declared scope
        # is ENTIRELY dead (every glob matches zero tracked files) was lifted
        # to epic-wide by the #10958 fail-safe: it locks the WHOLE issue for
        # every lane, including callers whose live scope is provably disjoint
        # (#12905's reproduction on #12844: lane A live on the GT-17b
        # notebook, blocked by lane B reserving asymmetric_information_lean/**
        # before the path exists). The fail-closed verdict stays -- a dead
        # scope must not DE-unlock -- but the blocking text now NAMES the
        # mechanism: `WARN: glob sans correspondance` alone reads as "stale
        # worktree", not as "this claim locks the whole umbrella". Same shape
        # as the LOCKED (v2) sub-message below: explainer only, no exit-code
        # change.
        dead_scope_blockers = [
            ev for ev in others.values()
            if ev.get("paths") and _claim_scope_effectively_epic_wide(ev)
        ]
        if dead_scope_blockers:
            lines = []
            for ev in dead_scope_blockers:
                dead = ", ".join(
                    repr(g) for g in (ev.get("empty_scope") or ev.get("paths") or [])
                )
                ln = ev.get("lane") or "?"
                lines.append(
                    f"  - lane {ln} -- declared scope matches zero tracked "
                    f"files ({dead})"
                )
            print(
                f"\nDEAD-SCOPE LOCK (#12905): the blocker(s) above hold a "
                f"`paths:` scope that matches NO tracked file yet. By the "
                f"#10958 fail-safe such a claim is treated as EPIC-WIDE and "
                f"locks the whole issue #{payload.get('number')} for every "
                f"lane -- including yours, even when your scope is provably "
                f"disjoint (the nominal case of a lane reserving a path it "
                f"is about to create). The lock lifts when the blocking lane "
                f"re-issues its claim once the path exists, posts "
                f"`[RELEASED]`, or a coordinator writes an "
                f"`[OVERRIDE] lane <m:w>` comment (cf #10223).\n"
                + "\n".join(lines),
                file=sys.stderr,
            )
        # #12386 -- v2 LOCKED verdict. When the blocker is a `[DELIVERED]`
        # whose PR reached main (`locked: True`), a plain re-claim is NOT a
        # path forward -- the issue is resolved. We surface a tailored message
        # naming the merged PR and pointing at the `[OVERRIDE]` lane-comment
        # machinery as the only escape (cf #10223, marker semantics: a
        # coordinator `[OVERRIDE]` is the documented way to re-open a locked
        # claim). Without this branch, a lane arriving on a CLEAR-summary
        # would still see `blocking_lanes` empty AND the merged PR in
        # `delivered_claims_pr_states` -- the message naming the lock is what
        # closes the loop. We do NOT raise the exit code: 1 stays the
        # `BLOCKED` verdict for both branches; the message discriminates.
        locked_blockers = [
            ev for ev in others.values() if ev.get("locked")
        ]
        if locked_blockers:
            lines = []
            for ev in locked_blockers:
                pr = ev.get("pr_ref")
                ln = ev.get("lane") or "?"
                lines.append(f"  - lane {ln} -- PR #{pr} MERGED on main")
            print(
                f"\nLOCKED (v2): the issue is resolved on main by a MERGED "
                f"PR. A plain re-claim is not a path forward -- the substance "
                f"has reached `main` and the issue is considered done. The "
                f"only mechanical escape is a coordinator `[OVERRIDE] lane "
                f"<m:w>` comment on #{payload.get('number')} (cf #10223); "
                f"the writer lane that delivered the merge (or any other "
                f"lane) can also close the issue R5 (`Closes #N` in the next "
                f"PR body, or `gh issue close --reason COMPLETED`).\n"
                + "\n".join(lines),
                file=sys.stderr,
            )
        # #13336 -- fail-CLOSED witness: a lane blocked HERE because its
        # DELIVERED could not be resolved (permanent gh/schema error) must
        # see the CAUSE, not just the block. The exit code is unchanged (1
        # is BLOCKED); the message explains why a visible [DELIVERED] did
        # not release the lane.
        for ln, pr, why in unresolved_delivered:
            reason = f" ({why})" if why else ""
            print(
                f"WARN: le [DELIVERED] lane {ln} -- PR #{pr} n'a pas libere "
                f"la voie : etat de PR NON RESOLU, echec non transitoire"
                f"{reason}. Fail-CLOSED #13336 -- la lane garde son lock "
                f"jusqu'a resolution (gh/schema) ou arbitrage coordinateur.",
                file=sys.stderr,
            )
        return 1
    # #22500 point 3 -- le plafond hebdomadaire des EPICs : exit 1, comme tout
    # BLOCKED. Il passe AVANT la branche `NOT_SCOPED` ci-dessous : celle-ci
    # invite a re-executer avec `--paths`, et re-scoper ne leve PAS un plafond
    # de visite -- le conseil serait faux. La cause imprimee est le litteral de
    # l'organe (`umbrella_visit_cause`), inchange. Depuis #26414, la cause ne
    # peut plus venir que d'un claim sur l'EPIC N lui-meme : les filles
    # existantes ne sont plus plafonnees.
    if epic_cap_verdict.get("cause"):
        epic_number = epic_cap_verdict.get("epic")
        where = (f"#{epic_number}" if epic_number is not None
                 else "un EPIC parent")
        print(
            f"\nBLOCKED: {epic_cap_verdict['cause']}\n"
            f"  #{payload.get('number')} EST l'EPIC {where}, deja visite "
            f"cette semaine : une sous-issue y a ete creee, ou un marqueur "
            f"de lane y a ete pose, il y a moins de 7 jours (#22500 point 3). "
            f"Le plafond exempte les EPICs de classe `consolidation`, et "
            f"l'issue elle-meme ne compte pas comme sa propre visite.\n"
            f"{cap_action_line(where, epic_cap_verdict.get('daughters') or [])}",
            file=sys.stderr,
        )
        return 1
    # #12345 -- fail-CLOSED on an entirely-dead scope, EVEN with no
    # blockers. Without this branch, a caller who typo'd every glob in
    # `--paths` would see CLEAR + `exit 0` on an issue no one else has
    # claimed, and the broken lock would authorise them to write anywhere.
    # The acceptance on #12345 names this explicitly: a scope that is
    # entirely dead "changes verdict and acquires an explanation; it
    # does not gain the authorisation to write." We route to the same
    # `NOT_SCOPED` + `exit 2` verdict the BLOCKED branch above emits,
    # minus the blocker names (there are none) -- the actionable next
    # step is the same: re-issue with valid globs.
    if query_scope == "EPIC_WIDE_NO_PATHS_DECLARED":
        dead = ", ".join(repr(g) for g in caller_empty_scope)
        print(
            f"\nNOT_SCOPED: this call's declared scope is entirely dead "
            f"on #{payload.get('number')}: every glob in `--paths` matches "
            f"zero tracked files ({dead}). The lock is empty -- the call "
            f"does NOT clear to `exit 0` because a broken scope is not a "
            f"permissive scope (#12345 fail-CLOSED). Re-run with valid "
            f"`--paths <glob>` matching the files you intend to edit; if "
            f"they intersect any blocker the call returns BLOCKED at "
            f"`exit 1`, otherwise CLEAR at `exit 0`. Exiting with `exit 2` "
            f"so callers can branch on the verdict without false-alarming "
            f"on a scope-typo.",
            file=sys.stderr,
        )
        return 2
    # #16570 -- an OPEN PR of another lane touching the caller's `--paths` is
    # an OCCUPIED file even though no marker was posted: the claim record is
    # marker-based, and the strongest occupation signal (code already pushed)
    # never reaches it. `exit 2` -- not `exit 1` -- because `BLOCKED` names a
    # marker the caller can go read and argue with, while this one names a
    # fact of the branch that no marker will confirm.
    if open_pr_collisions:
        tagged = [c for c in open_pr_collisions if c.lane is not None]
        untagged = [c for c in open_pr_collisions if c.lane is None]
        lines = [
            f"\nBLOCKED: OPEN PR(s) of other lanes touch this call's "
            f"`--paths` on #{payload.get('number')} -- no marker was posted, "
            f"so the claim record read CLEAR.",
            "",
        ]
        for c in tagged:
            lines.append(
                f"  - #{c.number} lane={c.lane} head={c.headRefName} "
                f"files=[{', '.join(c.files)}] -- {c.title}"
            )
        for c in untagged:
            lines.append(
                f"  - #{c.number} lane=UNREADABLE head={c.headRefName} "
                f"files=[{', '.join(c.files)}] -- {c.title}\n"
                f"    (no `Grain:` lane tag in body; cannot attribute. "
                f"Treat as a potential collision: coordinate before pushing.)"
            )
        lines.append(
            "\nCoordinate with the owner(s), re-scope to paths no OPEN PR "
            "touches, or pick another grain from the GLOBAL POOL "
            "(`python scripts/coordination/tapis_rapide.py --lane "
            "<machine:workspace>`)."
        )
        # Le renvoi porte sur le POOL, jamais sur un numero d'issue.
        # Mesure du 2026-10-26 (lane myia-ai-01:CoursIA-2) : ce message
        # pointait « (#16570) » -- l'issue qui a signale cette jambe-meme.
        # #16570 est LIVREE (fix #16572 MERGED le 2026-09-18, label
        # `candidate-delivered`) : un worker qui suit le repli atterrit sur
        # un conteneur livre et peut y poser un claim. Le repli doit
        # designer la SOURCE DU GRAIN (le pool global), pas un issue
        # historiquement liee.
        print("\n".join(lines), file=sys.stderr)
        return 2
    # #29837 -- le conflit HORS `--paths` est NOMME, pas bloquant : la jambe
    # PR-ouverte est restreinte a l'intention immediate (les `--paths` de
    # l'appel), mais la lane doit voir qu'une PR d'une autre lane touche un
    # fichier qu'elle revendique encore dans son claim actif.
    if wide_collisions:
        lines = [
            f"\nINFO: {len(wide_collisions)} PR(s) ouverte(s) d'autres lanes "
            f"touchent des fichiers de VOTRE claim actif, HORS des `--paths` "
            f"de cet appel. La jambe PR-ouverte est restreinte a vos "
            f"`--paths` (intention immediate de la tranche, #29837) : ce "
            f"conflit n'est PAS un blocage, mais il est a surveiller.",
            "",
        ]
        for c in wide_collisions:
            lines.append(
                f"  - #{c.number} lane={c.lane or 'UNREADABLE'} "
                f"head={c.headRefName} files=[{', '.join(c.files)}] -- {c.title}"
            )
        print("\n".join(lines), file=sys.stderr)
    # #14300 -- IMPLICIT: an OPEN PR of another lane references this issue
    # while no [CLAIMED] marker exists. Distinct verdict by mandate: the
    # occupation is real (code is already pushed on the other lane's
    # branch) but carries no marker authority, so it is neither CLEAR
    # (exit 0) nor BLOCKED (exit 1); it is also not the io/gh-error exit 2
    # that check_grain_free.py documents for this mode. Exit 3, its own
    # contract. Paths are named per the body's exigence 2 -- the collision
    # is a fact of FILE, not of issue.
    if implicit_occupation:
        lines = []
        for pr in implicit_occupation:
            files = pr.get("files") or []
            shown = ", ".join(files[:3]) + (
                f" (+{len(files) - 3} autres)" if len(files) > 3 else "")
            delta = ""
            if pr.get("additions") is not None:
                delta = f"{pr['additions']}+/{pr['deletions'] or 0}-, "
            lane = pr.get("lane") or "lane ILLISIBLE"
            # #24788 -- un corps enumeratif ne retient que les references
            # fortes ; le dire evite de lire l'occupation comme un simple
            # `#N` perdu dans une liste.
            why = ""
            if pr.get("enumerative"):
                why = (f" (corps enumeratif : {pr.get('cited_issues')} "
                       f"numeros cites, reference forte retenue)")
            lines.append(
                f"IMPLICIT: lane {lane} a une PR ouverte "
                f"(#{pr.get('number')}, {delta}sur {shown or 'fichiers inconnus'}) "
                f"sans [CLAIMED] pose.{why}"
            )
        print("\n" + "\n".join(lines))
        print(
            "          Traiter comme occupee. Poser le marqueur ou "
            "deconflicter avant d'editer (#14300)."
        )
        return 3
    # #28869 -- la jambe IMPLICIT a ete DEMANDEE et n'a pas tourne : ce n'est
    # pas un CLEAR, c'est une mesure ABSENTE. Jusqu'ici l'organe imprimait
    # `implicit_occupation_measured: false`, un WARN sur stderr, puis
    # `CLEAR` a `exit 0` -- un appelant qui lit le code de retour y voyait
    # l'autorisation d'editer sur un perimetre que l'organe n'avait pas lu
    # (#28097, 27/11 : un tirage reporte sur ce faux CLEAR, `GH_REPO` mal
    # forme). `exit 2`, la famille io/gh-error deja documentee pour ce mode :
    # ni BLOCKED (aucune lane n'est nommee) ni IMPLICIT (rien n'a ete lu).
    if implicit_leg_requested and not implicit_occupation_measured:
        print(
            f"\nIMPLICIT_UNMEASURED: la jambe IMPLICIT (#14300) a ete "
            f"demandee sur #{payload.get('number')} et n'a pas pu tourner : "
            f"l'organe ne dit rien des PRs OUVERTES d'une autre lane qui "
            f"referencent ce grain, et ne rend donc PAS CLEAR (#28869). Le "
            f"WARN ci-dessus nomme la cause (slug `GH_REPO`, `gh` "
            f"joignable) ; la corriger et relancer. `exit 2` : l'appelant "
            f"branche sur l'absence de mesure, sans la lire comme un "
            f"BLOCKED d'une autre lane.",
            file=sys.stderr,
        )
        return 2
    parts = []
    if mine:
        parts.append("resuming your own active claim")
    if stale_others:
        parts.append(f"{len(stale_others)} stale claim(s) bypassed")
    note = f" ({'; '.join(parts)})" if parts else ""
    print(f"\nCLEAR: no other lane claims #{payload.get('number')}{note}.")
    # #12862 -- the acceptance asks that one invocation surface BOTH the
    # dead-glob count AND the blocker set, so a CLEAR on a creation scope
    # can never be misread as a CLEAR on a live scope.
    if creation_scope_globs:
        print(
            f"  scope de creation : {len(creation_scope_globs)} glob(s) sans "
            f"correspondance sur les fichiers trackes, aucune lane bloquante "
            f"(blocking_lanes: []). Les chemins vises n'existent pas encore -- "
            f"etat attendu pour une tranche de creation (#12862)."
        )
    if unresolved_delivered:
        # #13336 -- CLEAR is not an all-clear when a delivery's PR could not
        # be resolved: the lane may still be holding an OPEN PR on this issue.
        for ln, pr, why in unresolved_delivered:
            reason = f" ({why})" if why else ""
            print(
                f"WARN: [DELIVERED] lane {ln} -- PR #{pr} non resolu{reason}: "
                f"l'etat vivant de la PR n'a pas pu etre lu, verifiez-la "
                f"avant de demarrer (#13336).",
                file=sys.stderr,
            )
    return 0


def _blocking_lanes_from_summary(stdout_text: str) -> list[str]:
    """Les lanes bloquantes portees par le resume JSON d'un `_run_check`.

    #22983 -- le resume JSON (`print(json.dumps(summary, ...))`) porte
    `blocking_lanes` ; le message `NOT_SCOPED:` va, lui, sur **stderr**
    (`file=sys.stderr`, l.3881). Le reduiteur du picker historique lit le
    JSON et rend BLOCKED des qu'`blocking_lanes` est non vide ; la voie
    batch, elle, ne lisait que le **stdout** a la recherche du mot
    `NOT_SCOPED` -- qui n'y est jamais. Mesure du 27/10 : 14 issues sur
    150 rendaient le verdict `ERROR` alors que 4 lanes en tenaient le
    grain.

    Consequence : `ERROR` est **servable** par le tapis (fail-OPEN assume,
    l.9438 du picker) quand `BLOCKED` est retenu. La voie batch servait
    donc des grains tenus par d'autres lanes -- exactement la collision que
    la jambe IMPLICIT (#14300) existe pour empecher.

    Le predicat est celui du reduiteur historique : `blocking_lanes`
    non vide -> BLOCKED. `raw_decode` (et non `loads`) parce que le stdout
    porte une phrase humaine APRES l'objet.
    """
    text = stdout_text or ""
    brace = text.find("{")
    if brace == -1:
        return []
    try:
        data, _ = json.JSONDecoder().raw_decode(text[brace:])
    except json.JSONDecodeError:
        return []
    if not isinstance(data, dict):
        return []
    blocking = data.get("blocking_lanes") or []
    if not isinstance(blocking, list):
        return []
    return [str(b) for b in blocking]


def _occupied_paths_from_summary(stdout_text: str) -> dict[str, list[str]]:
    """#25873 -- the `occupied_paths` field of a `_run_check` resume JSON.

    Sibling of `_blocking_lanes_from_summary`: the batch path reads the two
    flux (stdout JSON + stderr verdict) and the belt needs the occupied paths
    to tell the lane to work OUTSIDE that perimeter. Same `raw_decode` (the
    stdout carries a human phrase after the object). Empty when the JSON is
    absent, is not a dict, or the verdict is not SCOPED_OCCUPIED.
    """
    text = stdout_text or ""
    brace = text.find("{")
    if brace == -1:
        return {}
    try:
        data, _ = json.JSONDecoder().raw_decode(text[brace:])
    except json.JSONDecodeError:
        return {}
    if not isinstance(data, dict):
        return {}
    occ = data.get("occupied_paths")
    if not isinstance(occ, dict):
        return {}
    return {str(k): [str(p) for p in v] for k, v in occ.items() if v}


def _summarize_run_check_output(verdict_text: str, returncode: int) -> str:
    """Court libelle machine-consommable issu de la sortie d'un `_run_check`.

    Le code de retour de `_run_check`:
        0 -> CLEAR (libre)
        1 -> BLOCKED (autre lane tient un claim)
        2 -> NOT_SCOPED / path-collision / gh-error
        3 -> IMPLICIT (#14300, PR ouverte d'une autre lane)

    Le texte porte la phrase "CLEAR: no other lane claims #N" ou
    "BLOCKED: another lane holds an active claim on #N" ou
    "IMPLICIT: lane X a une PR ouverte ..." ou un WARN NOT_SCOPED.

    #22916 -- ce texte doit etre la CONCATENATION stdout + stderr, pas
    le seul stdout : les deux verdicts `NOT_SCOPED` (call sans
    `--paths`, et scope entierement mort #12345) partent sur **stderr**
    juste avant `return 2`. Un resume nourri du seul stdout ne trouvait
    donc jamais la phrase et classait tout scope mort en `ERROR`, alors
    que le verdict est `BLOCKED` pour un appelant -- c'est la meme
    famille d'echec que #22684 (le verdict existait, le resume ne le
    voyait pas). Le stream qui porte la phrase est un detail d'emission :
    un resume qui en depend n'est pas un resume, c'est un couplage.

    Pour le batch (#19643, c.1778) on s'en tient a 4 codes. Le picker
    (pick_idle_grain.check_claims) les remappe sur ses propres codes
    internes, et la nuance OWNED_BY_ME / FREE_STALE est portee par
    d'autres jambes -- le mode batch est une borne superieure du cout
    (1 subprocess.run au lieu de N), pas une degradation de la
    discrimination. Source: PR #21373 review ai-01 5571014393.
    """
    text = verdict_text or ""
    if returncode == 0:
        return "FREE"
    if returncode == 3:
        return "IMPLICIT"
    if returncode == 1:
        return "BLOCKED"
    if returncode == 2:
        # exit 2 = NOT_SCOPED, path-collision, ou gh-error. Le picker
        # n'agit pas sur un verdict 2 (sortie du chemin "free" du
        # picker), donc on le note sans le confondre avec un BLOCKED
        # d'une autre lane.
        #
        # #23098 : la classe `NOT_SCOPED` **nomme** son bloquant (le
        # champ `Blocked-by (legacy blocking_lanes field...)` et la
        # liste des scopes revendiques). Ce n'est donc pas un verdict
        # muet : le reducer doit le lire comme un blocage, sinon un
        # grain occupe reste servable (`ERROR` est servable par
        # defaut, cf pick_idle_grain.py). Le texte peut arriver sur
        # stdout OU stderr selon la branche -- les deux flux sont
        # concatenees par l'appelant.
        if "NOT_SCOPED" in text or "OPEN PR(s) of other lanes touch" in text:
            return "BLOCKED"
        return "ERROR"
    return f"EXIT_{returncode}"


# Prefixes des lignes-verdict de `_run_check`. Extraits ici parce que
# deux jambes les consultent (le resume machine et le champ `human`),
# et que #22916 a montre qu'une jambe qui en oublie une source rend un
# diagnostic faux sans jamais echouer.
_VERDICT_LINE_PREFIXES = (
    "CLEAR:", "BLOCKED:", "IMPLICIT:", "LOCKED",
    "DEAD-SCOPE", "NOT_SCOPED", "SCOPED_OCCUPIED", "DUMP",
    "IMPLICIT_UNMEASURED",  # #28869 : jambe demandee, non tournee (exit 2)
)


def _find_verdict_line(text: str) -> str:
    """Derniere ligne-verdict de `text`, ou chaine vide (#22916).

    Parcourt de la fin vers le debut pour eviter le bruit du JSON de
    synthese imprime avant le verdict. Ne regarde qu'un flux a la fois :
    l'appelant passe stdout puis stderr, dans cet ordre.
    """
    for line in reversed((text or "").splitlines()):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith(_VERDICT_LINE_PREFIXES):
            return stripped
    return ""


def _names_a_blocker(evidence: str, stdout_json: str = "") -> bool:
    """Le verdict nomme-t-il un bloquant ? (predicat #23098)

    `ERROR` est **servable par defaut** cote tapis : on ne refuse pas un
    grain faute d'avoir pu verifier son claim. Ce fail-open est assume et
    doit rester entier la ou l'organe est reellement muet.

    Mais un verdict qui **nomme** son bloquant n'est pas muet : `NOT_SCOPED`
    porte le champ `Blocked-by (legacy blocking_lanes field, taken at face
    value)` et les scopes revendiques ; `BLOCKED` porte la phrase
    `BLOCKED: another lane holds an active claim`. Traiter ces deux classes
    comme `ERROR` laissait un grain **occupe** au fond de l'urne -- mesure
    du 2026-10-30 (c.746) : #20035, #19741 et #14318 sortaient tous
    `code=ERROR, human=(ERROR)` du batch alors que le meme appel unitaire
    rendait `NOT_SCOPED` + `Blocked-by ...` (voir le test du depot
    `assert "NOT_SCOPED" in captured.err`).

    Ce predicat separe les deux classes : il ne dit PAS que le grain est
    libre, il dit que l'organe **a repondu** -- donc qu'il n'a pas le droit
    de le servir en fail-open.

    Sources de preuve :
    - le JSON de synthese porte `blocking_lanes` (liste non vide = bloquant
      nomme) ;
    - le texte porte `Blocked-by (legacy `blocking_lanes` field` ou la
      phrase `BLOCKED: another lane holds an active claim`.
    """
    text = evidence or ""
    if stdout_json:
        brace = stdout_json.find("{")
        if brace != -1:
            try:
                data, _ = json.JSONDecoder().raw_decode(stdout_json[brace:])
            except json.JSONDecodeError:
                data = None
            if isinstance(data, dict):
                if data.get("blocking_lanes"):
                    return True
                # Un claim actif d'une autre lane, meme sans
                # `blocking_lanes` (le champ legacy est parfois vide
                # alors que `active_claims` est peuple) : le verdict
                # `BLOCKED:` le dit aussi sur la sortie humaine.
                if data.get("blocked") is True and data.get("active_claims"):
                    return True
    if "Blocked-by (legacy `blocking_lanes` field" in text:
        return True
    if "BLOCKED: another lane holds an active claim" in text:
        return True
    if "OPEN PR(s) of other lanes touch" in text:
        return True
    return False


def _collect_delivered_pr_refs(issues: list[str]) -> list[int]:
    """Numeros de PR cites par les marqueurs `[DELIVERED]` de la fenetre.

    #22983 -- le prefetch groupe a besoin de la liste des PRs a lire AVANT
    la reduction. La collecte lit les commentaires deja servis par
    l'instantane (et, a defaut, par le transport historique) : elle ne
    fait AUCUNE lecture reseau propre.

    Rend la liste des numeros, sans doublon, dans l'ordre d'apparition.
    """
    refs: list[int] = []
    for issue in issues:
        try:
            payload = _snapshot_issue_payload(str(issue))
        except Exception:  # noqa: BLE001 - l'instantane est un confort
            payload = None
        if payload is None:
            continue
        for comment in payload.get("comments") or []:
            body = comment.get("body") or ""
            if "[DELIVERED]" not in body:
                continue
            for line in body.splitlines():
                if "[DELIVERED]" not in line:
                    continue
                ref = _extract_delivered_pr_ref(line)
                if ref and ref not in refs:
                    refs.append(ref)
    return refs


def check_issues_batch(
    issues: list[str],
    lane: str,
    stale_threshold: float | None = 48.0,
    from_json: str | None = None,
    my_paths: list[str] | None = None,
    serve_bounded: bool = False,
) -> dict:
    """Mode batch N issues -> JSON **rendu** au lieu d'imprime (#22630).

    Une seule invocation de check_lane_claim traite N issues et sort un
    JSON `{results: {N: {code, exit, human, duration, ...}}, total_wall,
    phases}` sur stdout. Le cout du tapis (N subprocess.run) descend a 1
    subprocess.run, et chaque phase est timestampsee sur stderr pour
    qu'un run tue dise ou il en etait (#19643, PR #21373 v3, piste 2
    demandee par ai-01 review 5571014393).

    Les verdicts par issue reprennent les 4 codes de sortie de
    `_run_check` (FREE, BLOCKED, IMPLICIT, ERROR) ; le remappage vers
    les codes internes du picker vit cote pick_idle_grain.

    Stderr au fil de l'eau : chaque phase importante (fetch payload,
    check, etc.) emet `[t={Ns}] {phase}` pour permettre un diagnostic
    a partir d'un run interrompu.
    """
    import contextlib
    import io
    import time as _time

    t0 = _time.monotonic()
    results: dict[str, dict] = {}
    phases: list[dict] = []

    def _phase(name: str) -> None:
        # Phase emit sur stderr. Format strict `[t={Ns}] {phase}` pour
        # permettre le grep ulterieur (#19643 c.1778).
        elapsed = _time.monotonic() - t0
        print(f"[t={elapsed:.2f}s] {name}", file=sys.stderr, flush=True)
        phases.append({"name": name, "t": round(elapsed, 4)})

    _phase(f"batch start: {len(issues)} issues, lane={lane}")

    # #22983 -- prefetch groupe des etats de PR. Le batch connait TOUS les
    # numeros de la fenetre : les `pr_ref` cites par les marqueurs
    # `[DELIVERED] ... PR #N` sont lus en UN appel GraphQL, au lieu d'un
    # `gh pr view` par PR (mesure : 17 appels seriels, 9,6 s, pour 40
    # numeros).
    #
    # Les etats lus sont verses dans `_PR_STATE_CACHE`, que
    # `_fetch_pr_state` consulte deja : le reducteur les sert sans
    # lecture, et toute PR NON lue part sur son chemin historique
    # (fail-CLOSED de #13336 intact). On n'injecte PAS de map
    # `pr_states` : elle serait fail-OPEN pour les PRs absentes.
    if len(issues) > 1:
        try:
            _refs = _collect_delivered_pr_refs(issues)
            # #22983 -- les etats deja en cache (precharges par la phase
            # reseau du tapis) ne sont pas relus : le tirage reste sans
            # appel GitHub. Le cache reste la source de verite ; une PR
            # absente du cache part sur son chemin historique.
            _refs = [r for r in _refs if r not in _PR_STATE_CACHE]
            if _refs:
                _states = _prefetch_pr_states(_refs)
                if _states:
                    for _ref, _state in _states.items():
                        _PR_STATE_CACHE.setdefault(_ref, (_state, None))
                    _phase(f"etats de PR: {len(_states)} lus en 1 appel "
                           f"(prefetch groupe)")
                else:
                    _phase("etats de PR: prefetch indisponible -- lecture "
                           "unitaire conservee")
            # #26657 -- les FICHIERS des PRs ouvertes citees, dans le meme
            # lot : une seule lecture GraphQL pour toute la fenetre. Ces
            # fichiers n'existent pas dans l'arbre local ; sans eux, le
            # scope d'un `[DELIVERED]` qui nomme le dossier cree par sa
            # propre PR est lu MORT (verrou DEAD-SCOPE).
            if _refs:
                _open = [r for r in _refs
                         if (_PR_STATE_CACHE.get(r, (None, None))[0] == "OPEN")]
                _files = _prefetch_pr_files(_open)
                for _ref, _f in _files.items():
                    _PR_FILES_CACHE.setdefault(_ref, _f)
                if _files:
                    _phase(f"fichiers de PR: {len(_files)} lus en 1 appel "
                           f"(prefetch groupe)")
        except Exception:  # noqa: BLE001 - le repli unitaire reste valable
            pass

    for idx, raw_issue in enumerate(issues):
        issue = str(raw_issue)
        issue_t0 = _time.monotonic()
        result: dict = {"issue": issue, "exit": None, "code": None,
                        "human": "", "duration": 0.0, "stderr_tail": ""}
        # Capture stdout+stderr du check unitaire, sans bruit sur le
        # stdout reel (le resultat sort en JSON, pas en texte).
        buf_out = io.StringIO()
        buf_err = io.StringIO()
        rc = 2  # default si la branche n'aboutit pas
        try:
            _phase(f"#{issue} fetch+check ({idx + 1}/{len(issues)})")
            if from_json:
                try:
                    payload = json.loads(
                        Path(from_json).read_text(encoding="utf-8"))
                except (OSError, json.JSONDecodeError) as exc:
                    result["code"] = "ERROR"
                    result["human"] = f"from-json: {exc}"
                    result["duration"] = round(
                        _time.monotonic() - issue_t0, 4)
                    results[issue] = result
                    continue
            else:
                # #22983 -- l'instantane sert le payload quand il le peut ;
                # sinon on retombe sur la lecture reseau. Sans cette branche,
                # la voie EN PROCESSUS (le tapis installe l'instantane puis
                # appelle cette fonction) reposait sur `gh issue view` pour
                # chaque issue : mesure du 27/10, 1,19 s par issue, soit
                # 179 s pour les 150 numeros de la fenetre de service -- la
                # totalite du cout de la boucle.
                payload = _snapshot_issue_payload(issue)
                if payload is None:
                    try:
                        payload = _gh_issue_comments(issue)
                    except (RuntimeError, ValueError) as exc:
                        result["code"] = "ERROR"
                        result["human"] = f"gh: {exc}"
                        result["duration"] = round(
                            _time.monotonic() - issue_t0, 4)
                        results[issue] = result
                        continue
            _phase(f"#{issue} check running")
            with contextlib.redirect_stdout(buf_out), \
                    contextlib.redirect_stderr(buf_err):
                rc = _run_check(
                    payload, lane,
                    stale_threshold=stale_threshold,
                    my_paths=my_paths,
                    # #26657 -- les fichiers des PRs ouvertes citees par les
                    # marqueurs de CETTE issue : le scope d'un `[DELIVERED]`
                    # qui nomme le dossier cree par sa propre PR est vivant,
                    # meme si l'arbre local ne le voit pas.
                    pr_files=_scope_pr_files(
                        _delivered_pr_refs_in_payload(payload)),
                    # Batch = read path only (L898), pas de posting
                    # leg.
                    check_open_pr_paths=True,
                    serve_bounded=serve_bounded,
                )
            result["exit"] = rc
            captured = buf_out.getvalue()
            err_captured = buf_err.getvalue()
            # #22916 / #23098 -- le resume lit les DEUX flux : les verdicts
            # `NOT_SCOPED` partent sur stderr (#12345, et le call sans
            # `--paths`), le JSON de synthese et les verdicts BLOCKED /
            # CLEAR sur stdout. Ne nourrir que stdout classait un scope
            # mort en ERROR.
            evidence = captured + "\n" + err_captured
            result["code"] = _summarize_run_check_output(evidence, rc)
            # Le bloquant est-il NOMME, quel que soit le code de sortie ?
            # C'est le predicat que le tapis consomme (#23098, acceptance
            # 2) : un `ERROR` muet reste servable (fail-open assume), un
            # `ERROR` qui nomme un bloquant ne l'est plus.
            result["blocker_named"] = _names_a_blocker(
                evidence, stdout_json=captured)
            # #25873 -- SCOPED_OCCUPIED: le belt lit les chemins occupés par les
            # claims bornes des autres lanes pour servir l'issue AVEC cette liste
            # (travailler hors de ce périmètre) au lieu de l'écarter. Vide hors
            # du verdict SCOPED_OCCUPIED.
            result["occupied_paths"] = _occupied_paths_from_summary(captured)
            # #22983 -- la voie batch doit rendre le MEME verdict que le
            # reduiteur historique du picker : `exit 2` + un resume JSON qui
            # nomme des lanes bloquantes = BLOCKED. Ce cas est distinct de
            # `NOT_SCOPED` (#23098, qui lit la mention litterale sur stdout
            # OU stderr) : ici, c'est le resume JSON sur stdout qui porte la
            # liste. La clause ne peut qu'ABAISSER `ERROR` vers `BLOCKED`,
            # jamais l'inverse.
            bloquantes = []
            if result["code"] == "ERROR" and rc == 2:
                bloquantes = _blocking_lanes_from_summary(captured)
                if bloquantes:
                    result["code"] = "BLOCKED"
            # Human: stdout d'abord (verdict canonique), stderr en repli --
            # jamais un melange, pour qu'une erreur de diagnostic sur stderr
            # ne puisse pas masquer le verdict rendu sur stdout (#22916).
            verdict_line = (_find_verdict_line(captured)
                            or _find_verdict_line(err_captured))
            if bloquantes:
                # #22983 -- meme libelle que le reduiteur historique du
                # picker (« BLOQUE par <lanes> ») : la voie batch et la
                # voie historique doivent se distinguer sur le VERDICT,
                # pas sur la phrase. La phrase lue dans le stdout
                # (« CLEAR: ... ») ne prime pas ici : le resume JSON
                # fait foi.
                result["human"] = "BLOQUE par " + ", ".join(bloquantes)
            elif verdict_line:
                result["human"] = verdict_line[:200]
            else:
                # Pas de ligne-verdict : ERROR (exit 2) ou sortie
                # minimale. Le `code` est deja informatif ; on le
                # garde comme reponse humaine. Le `stderr_tail`
                # contient le detail (scope typo, transport, etc).
                result["human"] = f"({result['code']})"
            if not result["human"]:
                result["human"] = result["code"]
        except Exception as exc:  # noqa: BLE001 - diagnostic best-effort
            result["code"] = "ERROR"
            result["human"] = f"(batch indisponible: {type(exc).__name__})"
        result["duration"] = round(_time.monotonic() - issue_t0, 4)
        # Stderr tail : 200 derniers chars (les WARN longs -- #11239,
        # #12624, scope dead -- sont diagnostiques sans inonder).
        err_text = buf_err.getvalue()
        if err_text:
            result["stderr_tail"] = err_text[-200:].strip()
        results[issue] = result
        _phase(f"#{issue} done code={result['code']} exit={rc} "
               f"dur={result['duration']}s")

    total_wall = round(_time.monotonic() - t0, 4)
    _phase(f"batch end: total_wall={total_wall}s")

    output = {
        "mode": "batch",
        "lane": lane,
        "n_issues": len(issues),
        "results": results,
        "phases": phases,
        "total_wall": total_wall,
    }
    return output


def _run_check_batch(
    issues: list[str],
    lane: str,
    stale_threshold: float | None = 48.0,
    from_json: str | None = None,
    my_paths: list[str] | None = None,
) -> int:
    """Mode batch **CLI** : `check_issues_batch` + impression du JSON sur stdout.

    Le corps est dans `check_issues_batch`, qui REND le meme dictionnaire : le
    tapis l'appelle en processus (#22630), la CLI l'imprime. Deux portes, un
    seul calcul -- la sortie est identique par construction.
    """
    output = check_issues_batch(
        issues, lane, stale_threshold=stale_threshold,
        from_json=from_json, my_paths=my_paths,
    )
    # Toujours ecrire le JSON final sur stdout, sans prefixe.
    print(json.dumps(output, ensure_ascii=False, indent=2))
    return 0


def _filter_by_claim_scope(
    others: dict[str, ClaimEvent],
    my_paths: list[str] | None,
    mine: ClaimEvent | None,
    tracked: list[str] | None = None,
) -> dict[str, ClaimEvent]:
    """Drop `others` lanes whose scoped claim does NOT intersect my scope.

    `my_scope` (#10419) = the caller's `--paths` intent MERGED with the
    `paths:` clause of the caller's OWN active claim (`mine`). When `my_scope`
    is empty (the caller declared no path intent at all), every other lane is
    kept -- we cannot prove disjointness, so we conservatively over-block
    (legacy behaviour, preserved).

    Per other lane:
      - No `paths:` clause (plain [CLAIMED], or epic-wide [OVERRIDE]) -> STAYS.
        Its epic-wide semantics predate the scope feature (#10342/#10419).
      - Has a `paths:` clause that INTERSECTS `my_scope` -> STAYS (real overlap).
      - Has a `paths:` clause DISJOINT from `my_scope` -> DROPPED (free). This
        is the #10419 fix: two lanes with disjoint scoped claims on the same
        multi-instance issue no longer false-block each other.
      - #10597 hardener: scope carries an `unparseable_scope` (residual `{` or
        `}` after brace expansion) -> STAYS. The read is conservative: an
        unparseable scope is fnmatch-garbage, so we cannot prove the lane's
        intent; better to over-block than to silently clear. The witness list
        is surfaced in the JSON summary under `unparseable_scopes` so the
        declaring lane sees the defect and reissues the claim with valid
        syntax.
      - #10958 fail-safe: scope is ENTIRELY dead (every glob matches zero
        tracked files, witness under `empty_scope`) -> STAYS, lifted to
        epic-wide. A claim whose scope matches nothing is not a permissive
        claim -- it is a BROKEN one (polluted suffix, typo'd path), and the
        safe hypothesis is that the lane meant something. A PARTIALLY dead
        scope (at least one live glob) stays scoped on its live part: the
        lock is real, the dead globs are surfaced in the JSON for the lane
        to fix. `tracked` None (no repo walk) -> no lift (cannot prove).
      - #21431: a scope that is entirely dead BUT is a CREATION scope (the
        files it names do not exist yet, in a directory that DOES exist) is
        not broken -- it is a tranche in progress. The tracked tree cannot
        decide a disjointness question about a file it does not contain,
        so the two scopes are compared BY PATTERN. The same relaxation
        applies to the caller's own scope (an entirely-dead creation scope
        no longer keeps every other lane) and to the other lane's scope (a
        creation scope is not lifted to epic-wide). A scope whose directory
        does not exist stays a typo and keeps the #10958 fail-CLOSED.

    The reducer `compute_active_claims` is untouched; this filter only prunes
    the `others` view. The active_claims summary keeps the full state, so the
    JSON output remains auditable.
    """
    mine_paths = ((mine.get("live_paths") or mine.get("paths"))
                  if mine else None) or []
    my_scope = list(dict.fromkeys((my_paths or []) + mine_paths)) or None
    if not my_scope:
        return others  # no declared scope -> cannot prove disjointness
    # #10958 fail-safe, caller side: an entirely-dead MY scope proves nothing
    # either. Dropping an other-lane claim as "disjoint" from globs that lock
    # no real file would be the same fail-open with the roles swapped, so the
    # caller keeps every other lane until its own scope is reissued clean.
    # #21431 -- UNLESS the scope is a CREATION scope: the files it names do
    # not exist yet (a new detector, a new notebook) and the tracked tree is
    # blind to them. There the disjointness IS provable -- by comparing the
    # patterns, which is what `_scopes_intersect` does for a creation scope.
    # A scope whose directory does not exist is a typo, not a creation: it
    # keeps the fail-CLOSED.
    if tracked is not None and _empty_scope_in(my_scope, tracked) == my_scope:
        if not _scope_is_creation(my_scope, tracked):
            return others
    filtered: dict[str, ClaimEvent] = {}
    for ln, ev in others.items():
        scope = ev.get("paths")
        if not scope:
            filtered[ln] = ev  # epic-wide (plain CLAIMED or unscoped OVERRIDE)
            continue
        # #10597 hardener -- unparseable scope (residual braces) lifts the
        # claim back to epic-wide BEFORE we attempt the disjointness test.
        # fnmatch on residual `{`/`}` is guaranteed to miss every file, so
        # a "scoped disjoint" read here would silently clear the lane. The
        # witness list is surfaced via `ev.get("unparseable_scope")` for
        # the JSON audit (see _run_check summary).
        if ev.get("unparseable_scope"):
            filtered[ln] = ev  # lifted to epic-wide -- always blocking
            continue
        # #10958 fail-safe -- an ENTIRELY dead scope (every glob matches zero
        # tracked files) is a broken claim, not a permissive one: lifted to
        # epic-wide before the disjointness test, mirroring #10597. The
        # witness is `ev.get("empty_scope")` (attached by `_run_check` when
        # the walk succeeded); a missing/empty witness never lifts.
        empty = ev.get("empty_scope") or []
        # #26657 -- le scope VIVANT de la lane est son scope RESOLU : c'est
        # lui que la claim verrouille, et c'est lui que l'intersection
        # mesure. Le temoin `empty_scope` a ete calcule sur cette meme
        # liste, donc la comparaison se fait sur elle.
        live = ev.get("live_paths") or scope
        if empty and len(empty) >= len(live):
            # #10958 fail-safe -- an ENTIRELY dead scope (every glob matches
            # zero tracked files) is a broken claim, not a permissive one:
            # lifted to epic-wide before the disjointness test, mirroring
            # #10597. The witness is `ev.get("empty_scope")` (attached by
            # `_run_check` when the walk succeeded); a missing/empty witness
            # never lifts.
            # #21431 -- a CREATION scope is not a broken claim: the files it
            # names will exist. It is compared BY PATTERN with the caller's
            # scope, like any other scoped claim. A scope whose directory
            # does not exist keeps the lift (a typo, not a creation).
            if not _scope_is_creation(live, tracked):
                filtered[ln] = ev  # lifted to epic-wide -- always blocking
                continue
        if _scopes_intersect(my_scope, live, tracked):
            filtered[ln] = ev  # scopes intersect -> real collision
        # else: both scoped, disjoint -> free, drop from others
    return filtered


def _path_matches_any(paths: list[str], patterns: list[str]) -> bool:
    """Return True if any of `paths` matches any of `patterns` (fnmatch glob)."""
    for p in paths:
        if _path_matches(p, patterns):
            return True
    return False


def _glob_has_meta(glob: str) -> bool:
    """True if `glob` carries fnmatch meta (`*`, `?`, `[`) beyond literals."""
    return any(c in glob for c in "*?[")


def _literal_prefix(glob: str) -> str:
    """Leading run of literal (non-meta) characters in `glob`."""
    i = 0
    while i < len(glob) and glob[i] not in "*?[":
        i += 1
    return glob[:i]


def _prefixes_compatible(pa: str, pb: str) -> bool:
    """True if two literal prefixes can both prefix a single common string.

    ``''`` (a glob that opens on meta, e.g. ``**``) proves nothing, so it is
    compatible with anything. Two non-empty prefixes are compatible when they
    agree on every shared position -- they can then be extended to a common
    string, so we cannot cheaply prove disjointness.
    """
    if not pa or not pb:
        return True
    n = min(len(pa), len(pb))
    return pa[:n] == pb[:n]


def _glob_overlap(ga: str, gb: str) -> bool:
    """Conservative ``True`` if globs `ga` and `gb` MAY match a common string.

    Sound in the disjoint direction: if their literal prefixes conflict, no
    string matches both. Otherwise we cannot cheaply prove disjointness, so
    we report overlap (over-block). The fleet's globs are overwhelmingly
    ``*`` / ``?`` / literal (paths-scoped claims and ``--paths``); character
    classes are rare and only ever over-approximated here, which is the safe
    direction for a collision guard.
    """
    pa, pb = _literal_prefix(ga), _literal_prefix(gb)
    if pa and pb and not _prefixes_compatible(pa, pb):
        return False
    return True


# #21436 -- le jeu de repertoires ne depend que de la liste suivie, deja
# memoisee par racine de depot (#22983). Sans ce cache, la phase de claims du
# tapis lourd le reconstruisait 2 235 fois (258 s sous profil, 162 M
# `set.add`) pour un resultat toujours identique. Les deux appelants ne font
# que tester l'appartenance : l'ensemble rendu n'est jamais mute.
_TRACKED_DIRS_MEMO = _TrackedScopedMemo(8)


def _tracked_dirs(tracked: list[str] | None) -> set[str]:
    """The set of directories that hold at least one tracked file.

    Derived from the same walk `_empty_scope_in` uses -- no second `git`
    call. The ancestors of every tracked path are the directories that
    exist on disk.
    """
    hit = _TRACKED_DIRS_MEMO.get(None, tracked)
    if hit is not _MISS:
        return hit
    dirs: set[str] = set()
    for path in tracked or []:
        parts = path.split("/")
        for i in range(1, len(parts)):
            dirs.add("/".join(parts[:i]))
    _TRACKED_DIRS_MEMO.put(None, tracked, dirs)
    return dirs


def _glob_parent_dir(glob: str) -> str:
    """The literal parent directory of a glob.

    The literal prefix of the glob (up to the first fnmatch meta) is the
    part of the path that is certain; its directory is the directory the
    glob lives in. A glob with no directory (`newfile.py`) lives at the
    repository root, whose parent is the empty string (always existing).
    """
    prefix = _literal_prefix(glob)
    if "/" not in prefix:
        return ""
    return prefix.rsplit("/", 1)[0]


def _glob_carries_prose(glob: str) -> bool:
    """True when a scope element carries PROSE instead of a path pattern.

    #27162 -- the claim grammar splits the `paths:` clause on its annotation
    separators (` -- `, ` — `, ` (...)`). A glob that STILL carries whitespace
    after that split is a FRAGMENT of a mis-split clause, not a path: the
    measured case is a coordinator claim that glued its rationale to the glob
    (`MyIA.AI.Notebooks/Sudoku/** ; claim pose au dispatch par le
    coordinateur`).

    Such a scope matches zero tracked file. The #21431 creation relaxation
    then read it as "a file to be created in an existing directory" -- the
    parent directory of the polluted glob DOES exist, so the tracked tree
    could not decide the disjointness question, the scope was compared BY
    PATTERN, the pattern missed the caller's path, and the lane was dropped
    from the blockers: a fail-open (measured case #27139).

    The creation relaxation therefore REFUSES a scope that carries prose: a
    creation scope names a path, and a path with a rationale glued to it is a
    broken claim -- which keeps the #10958 epic-wide lift (fail-CLOSED).
    """
    return any(ch.isspace() for ch in glob) or ";" in glob


def _scope_is_creation(scope: list[str] | None,
                       tracked: list[str] | None) -> bool:
    """True when every glob of `scope` names a file to be CREATED.

    #21431 -- a scope whose files do not exist YET is not a broken claim
    (the #10958 fail-safe reading): it is the normal state of a creation
    tranche (a new detector, a new notebook). The tracked tree cannot
    decide a disjointness question about a file it does not contain -- it
    would read "disjoint" for every creation scope -- so the two scopes
    are compared BY PATTERN instead (`_scopes_may_overlap_by_pattern`).

    Three conditions per glob, all required:
      (a) it matches ZERO tracked file -- it does not exist yet;
      (b) it is syntactically valid (`_unparseable_scope_in` says nothing)
          -- a prose residue is a typo, not a path;
      (c) its literal parent directory EXISTS in the tracked tree -- the
          file is a new file in a real directory. A path whose directory
          does not exist (`scripts/nowhere/typo.py`) is a typo: the
          #10958 fail-CLOSED stays, because the lane that wrote it meant
          something else. This is the discriminator the issue leaves to
          the implementation, and it is the one that keeps every existing
          fail-safe test green.
      (d) it does not carry PROSE (#27162) -- a glob with a rationale glued
          to it is a broken claim, not a file to be created. Without this
          condition the polluted glob of the measured case reads as a
          creation scope (its parent directory exists), is compared BY
          PATTERN, misses the caller's path and is dropped: the fail-open
          of #27139.
    """
    if not scope or tracked is None:
        return False
    dirs = _tracked_dirs(tracked)
    for glob in scope:
        if _glob_matches_tracked(glob, tracked):
            return False          # (a) the file already exists
        if _unparseable_scope_in([glob], tracked):
            return False          # (b) prose residue -- a typo
        if _glob_carries_prose(glob):
            return False          # (d) prose glued to the glob -- a typo
        parent = _glob_parent_dir(glob)
        if parent and parent not in dirs:
            return False          # (c) the directory does not exist -- a typo
    return True


def _scopes_may_overlap_by_pattern(a: list[str], b: list[str]) -> bool:
    """True if two path scopes MAY cover a common file, compared BY PATTERN.

    #21431 -- the pattern-wise reading of a scope: a glob is a glob, and
    two scopes overlap when one of them can match a string the other can
    also match. The concrete members of each side are matched against the
    other side's globs -- fnmatch in BOTH directions, because the loop
    walks both sides: the concrete path against the other side's glob,
    and (on the other turn) the other side's concrete path against this
    side's glob. The remaining glob-vs-glob pairs are decided by the
    conservative literal-prefix test of `_glob_overlap`, which over-blocks
    when unsure (the safe direction for a collision guard).

    This is the test the tracked walk cannot make for a creation scope: a
    file that does not exist yet is matched by no tracked file, so the
    walk would read "disjoint" for a scope whose whole point is to create
    that file.
    """
    if not a or not b:
        return False
    for side, other in ((a, b), (b, a)):
        for g in side:
            if not _glob_has_meta(g) and _path_matches(g, other):
                return True
    for ga in a:
        if not _glob_has_meta(ga):
            continue
        for gb in b:
            if not _glob_has_meta(gb):
                continue
            if _glob_overlap(ga, gb):
                return True
    return False


def _scopes_intersect(
    a: list[str], b: list[str], tracked: list[str] | None = None
) -> bool:
    """True if path-scope `a` and path-scope `b` may cover a common file.

    This is the symmetric fix for the operand-order bug that #12656 exposed.
    The old read was ``_path_matches_any(my_scope, scope)`` -- it fed the
    CALLER's glob as the ``filename`` operand and the other lane's concrete
    path as the ``pattern``, so ``fnmatch("dir/**", "dir/file.md")`` is False
    and a joker caller was told CLEAR against a claim that demonstrably
    covered its target (fail-OPEN).

    With a `tracked` walk (the normal ``_run_check`` path and every
    check-level test) the test is EXACT: two scopes intersect iff some real
    tracked file matches both. Without it (`compute_active_claims`, which has
    no repo walk) we fall back to a conservative provable-disjoint test:
    concrete members of either side are matched against the other side's
    globs, then remaining glob-vs-glob pairs are decided by the literal
    prefix test of `_glob_overlap`. The fallback never wrongly reports
    "disjoint" (it over-blocks when unsure), which is the safe direction for
    a collision guard.

    #21431 -- the walk is exact for the scopes that live on disk, but BLIND
    to a creation scope: a file that does not exist yet is matched by no
    tracked file, so the walk reads "disjoint" for a scope whose whole point
    is to create that file. When either side is a creation scope, the two
    scopes are compared BY PATTERN instead -- the same proof, on the
    patterns rather than on the tree.
    """
    if not a or not b:
        return False
    if tracked is not None:
        if (_matching_tracked_indices(a, tracked)
                & _matching_tracked_indices(b, tracked)):
            return True
        if _scope_is_creation(a, tracked) or _scope_is_creation(b, tracked):
            return _scopes_may_overlap_by_pattern(a, b)
        return False
    # no repo walk: concrete members of each side, matched against the other
    return _scopes_may_overlap_by_pattern(a, b)


def _fmt_active(ev: ClaimEvent) -> str:
    return f"{ev.author or '?'}, {_fmt_utc(ev.created_at)}"


# --- path-mode (--paths, #9959) -----------------------------------------------
#
# Complements -- not replaces -- the issue-claim check. The motivating
# incident (R3D 2026-08-08) had two lanes of the SAME machine colliding on
# `knot_lean/Knots/Reidemeister.lean` minutes apart, each having passed the
# issue-claim check (the other lane's issue comment was posted AFTER each
# push but BEFORE the dispatch landed). The fix is the missing leg of L898:
# "does an OPEN PR on this machine already touch the same files?"
#
# Two lanes of a SAME machine MUST trip each other. The comparison key is
# the full `machine:workspace` string -- comparing on `machine` alone
# would miss this case by construction, which is exactly the bug.

class PathCollision:
    """One OPEN PR that intersects the caller's paths on a different lane."""

    def __init__(self, pr: dict, lane: str | None, files: list[str]) -> None:
        self.pr = pr
        self.number = pr.get("number")
        self.title = pr.get("title", "")
        self.headRefName = pr.get("headRefName", "")
        self.lane = lane
        self.files = files  # the PR files that intersect the patterns


def _serialise_path_collision(c: PathCollision) -> dict:
    """Render a `PathCollision` as the JSON shape both callers publish."""
    return {
        "number": c.number,
        "title": c.title,
        "headRefName": c.headRefName,
        "lane": c.lane,
        "files_intersecting": c.files,
    }


def _open_pr_leg_scope(
    my_paths: list[str] | None,
    mine: ClaimEvent | None,
) -> list[str] | None:
    """Perimetre que la jambe PR-ouverte (#16570) confronte aux PRs ouvertes.

    C'est le perimetre d'INTENTION de l'appelant : les `--paths` de l'appel,
    plus la clause `paths:` de son propre claim actif (#18341).

    #25082 -- une exception, mesuree le 2026-11-13 sur #20298. Sous la
    semantique v2 (#12386, #22445), un `[DELIVERED] ... paths:` dont la PR est
    MERGEE reste « actif » (`locked`) : il dit aux AUTRES lanes que ce
    perimetre est livre. Lu comme l'intention de sa propre lane, il faisait
    tourner la jambe sur des fichiers deja merges, et toute PR ouverte d'une
    autre lane qui les touchait rendait `BLOCKED` a la lane porteuse -- sur sa
    tranche SUIVANTE, pour laquelle elle n'avait encore rien declare. Sur un
    chantier multi-tranches (classe `consolidation`), la lane porteuse ne
    revenait donc jamais.

    Un perimetre livre et merge n'est pas une intention d'editer : il sort du
    perimetre de la jambe. Les `--paths` de l'appel, eux, restent toujours
    confrontes. Un `[DELIVERED]` dont la PR est encore OUVERTE n'est pas
    `locked` : le travail est en vol, son perimetre reste confronte.

    Rend None quand il ne reste aucun chemin : la jambe est alors sans objet.

    #29837 -- un `--paths` EXPLICITE exprime l'intention IMMEDIATE de la
    tranche : il RESTREINT la jambe PR-ouverte a lui-meme. L'union avec la
    clause `paths:` du claim actif (introduite par #18341) elargissait le
    perimetre demande : une PR d'une autre lane sur un fichier DU claim mais
    HORS `--paths` bloquait l'appel, alors que le chemin demande etait
    libre. Mesure (2026-12-01, issue #29837) : reproduction sur #29608,
    `rc=2` et `BLOCKED` citant #29539 et #29629, dont aucun des deux
    fichiers n'etait dans le `--paths` demande.

    La portee LARGE n'est pas perdue : `_open_pr_leg_wide_scope` la rend
    pour un conflit NOMME (information, pas blocage), et la jambe
    claim-vs-claim continue de confronter le claim de la lane aux claims
    ACTIFS des autres lanes -- l'autre lane reste bloquee de son cote.
    """
    mine_paths = (mine.get("paths") if mine else None) or []
    if mine is not None and mine.get("locked"):
        mine_paths = []
    if my_paths:
        # `--paths` explicite : la jambe ne porte QUE sur lui.
        return list(dict.fromkeys(my_paths))
    return list(dict.fromkeys(mine_paths)) or None


def _open_pr_leg_wide_scope(
    my_paths: list[str] | None,
    mine: ClaimEvent | None,
) -> list[str] | None:
    """Perimetre LARGE du claim actif, pour un conflit NOMME (#29837).

    Rend la clause `paths:` du claim actif lorsqu'un `--paths` explicite a
    restreint la jambe PR-ouverte a lui-meme. Le conflit detecte la-dessus
    n'est pas bloquant -- il est hors du perimetre demande -- mais il est
    nomme : la lane sait qu'une PR d'une autre lane touche un fichier
    qu'elle revendique encore.

    Rend None quand rien ne sort du perimetre etroit (rien a nommer).
    """
    if not my_paths:
        return None
    mine_paths = (mine.get("paths") if mine else None) or []
    if mine is not None and mine.get("locked"):
        mine_paths = []
    etroits = set(my_paths)
    large = [p for p in dict.fromkeys(mine_paths) if p not in etroits]
    return large or None


def _compute_open_pr_collisions(
    paths: list[str],
    my_lane: str,
    prs: list[dict] | None = None,
) -> tuple[list[PathCollision], list[PathCollision]]:
    """Intersect OPEN PRs' `files[]` with `paths`, split by attribution.

    Pure computation -- no printing, no exit code -- so the two callers share
    one reader (#9485): the standalone `--paths` mode (#9959) and the issue
    mode, which must consult this leg too when `--paths` is supplied (#16570).

    Returns `(collisions, self_overlap)`:

      - `collisions`  -- PRs of ANOTHER lane, plus PRs whose `Grain:` lane tag
                         is unreadable (`lane is None`). The author is
                         `jsboige` on every PR of this repo, so the tag is the
                         only attribution signal; its absence is uncertainty,
                         treated as a potential collision rather than ignored.
      - `self_overlap` -- PRs of the caller's OWN lane. Resuming your own work
                         is not a collision; the path gate does not block it.

    Raises `RuntimeError` when `prs` is None and the `gh` call fails, so each
    caller keeps its own error policy (the guard mode fails closed at `exit 1`;
    the issue mode degrades to a warning so its primary verdict still lands).
    """
    if prs is None:
        prs = _gh_open_prs_with_files()
    collisions: list[PathCollision] = []
    self_overlap: list[PathCollision] = []
    for pr in prs:
        pr_files = pr.get("files") or []
        if not pr_files or est_catalogue(pr):
            continue
        intersecting = [
            f.get("path", "") for f in pr_files
            if f.get("path") and _path_matches(f["path"], paths)
        ]
        if not intersecting:
            continue
        lane = extract_lane(pr.get("body") or "")
        coll = PathCollision(
            pr=pr, lane=lane, files=[p for p in intersecting if p],
        )
        if lane == my_lane:
            self_overlap.append(coll)
        else:
            collisions.append(coll)
    return collisions, self_overlap


def _run_check_paths(
    paths: list[str],
    my_lane: str,
    prs: list[dict] | None = None,
) -> int:
    """Path-mode guard: exit 2 on cross-lane OPEN-PR collision, 0 if clear.

    Args:
        paths: file paths/globs from the caller. Each PR file is matched
            against the list (fnmatch, basename-OR-full-path), and a PR
            counts as intersecting when at least one file matches.
        my_lane: caller's full lane token (e.g. "myia-po-2024:CoursIA-2").
        prs: pre-fetched list of OPEN PRs (testability seam); default None
            triggers a real `gh pr list` call via `_gh_open_prs_with_files`.

    Returns:
        0 if no other-lane PR intersects the paths,
        2 if at least one OPEN PR of another lane (or with an unreadable
          lane tag) intersects -- the calling worker MUST pick another
          grain or wait for that PR to merge/close,
        1 on `gh` plumbing failure (raised RuntimeError is caught in
          `main` and turned into exit 1) AND on an INCOMPLETE enumeration
          of the open PRs (#21742) -- the verdict is then `UNKNOWN`, not
          "CLEAR": an incomplete enumeration proves nothing about the
          paths.

    Lane comparison is on the FULL `machine:workspace` string. Same
    machine + different workspace counts as a different lane (the
    motivating R3D incident). Same lane is reported as a non-issue
    ("your own PR is fine; it lands when it lands") even when the paths
    intersect, because the caller is resuming their own work.
    """
    if not paths:
        print("error: --paths requires at least one path/glob", file=sys.stderr)
        return 1
    try:
        collisions, self_overlap = _compute_open_pr_collisions(
            paths, my_lane, prs)
    except OpenPrsIncompleteError as exc:
        # #21742 -- fail-closed : l'enumeration des PRs ouvertes n'a pas pu
        # etre completee, donc elle ne prouve RIEN de la liberte des
        # chemins. Un "CLEAR" ici serait le meme mensonge que la
        # fenetre `--limit 200` qui tronquait a 200 sur 362 PRs ouvertes.
        # On rend `UNKNOWN` (motif nomme) et on sort en 1 -- jamais 0.
        summary = {
            "mode": "paths",
            "paths": list(paths),
            "my_lane": my_lane,
            "verdict": "UNKNOWN",
            "complete": False,
            "reason": str(exc),
            "other_lane_collisions": [],
            "self_overlap": [],
            "untagged_prs": [],
        }
        print(json.dumps(summary, ensure_ascii=False, indent=2))
        print(
            f"\nUNKNOWN: l'enumeration des PRs ouvertes n'est pas complete "
            f"({exc}). Ce resultat ne prouve NI que {paths!r} est libre, NI "
            f"qu'il est occupe : verifier a la main avec `gh pr list "
            f"--state open --limit 1000 --json number,files` avant d'editer "
            f"(#21742).",
            file=sys.stderr,
        )
        return 1
    except RuntimeError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1

    summary = {
        "mode": "paths",
        "paths": list(paths),
        "my_lane": my_lane,
        "other_lane_collisions": [
            _serialise_path_collision(c) for c in collisions],
        "self_overlap": [
            _serialise_path_collision(c) for c in self_overlap],
        "untagged_prs": [
            _serialise_path_collision(c) for c in collisions
            if c.lane is None
        ],
    }
    print(json.dumps(summary, ensure_ascii=False, indent=2))

    if collisions:
        tagged = [c for c in collisions if c.lane is not None]
        untagged = [c for c in collisions if c.lane is None]
        msg = [
            f"\nBLOCKED: OPEN PR(s) of other lanes touch the requested paths.",
            "",
        ]
        for c in tagged:
            inter = ", ".join(c.files)
            msg.append(
                f"  - #{c.number} lane={c.lane} head={c.headRefName} "
                f"files=[{inter}] -- {c.title}"
            )
        for c in untagged:
            inter = ", ".join(c.files)
            msg.append(
                f"  - #{c.number} lane=UNREADABLE head={c.headRefName} "
                f"files=[{inter}] -- {c.title}\n"
                f"    (no `Grain:` lane tag in body; cannot attribute. "
                f"Treat as a potential collision: coordinate before pushing.)"
            )
        msg.append(
            "\nDo not start -- coordinate with the owner(s), or pick "
            "another grain from the GLOBAL POOL "
            "(`python scripts/coordination/tapis_rapide.py --lane "
            "<machine:workspace>`) that does not intersect the open PR(s)."
        )
        print("\n".join(msg), file=sys.stderr)
        return 2

    if self_overlap:
        own_numbers = ", ".join(f"#{c.number}" for c in self_overlap)
        print(
            f"\nCLEAR for paths {paths!r} -- you already have an OPEN PR on "
            f"the same paths ({own_numbers}). Resuming your own work is fine; "
            f"the path gate does not block your own lane.",
            file=sys.stderr,
        )
        return 0

    print(f"\nCLEAR: no OPEN PR of another lane touches {paths!r}.")
    return 0


def _run_open_prs_on(
    paths: list[str],
    prs: list[dict] | None = None,
) -> int:
    """List OPEN PRs touching `paths` across ALL lanes (no lane filter).

    #13595: the `--paths` guard filters its result by *lane* -- an OPEN PR of
    the caller's OWN lane reads as "your own PR is fine" and is dropped from
    the verdict. That is exactly the blind spot of case A (one machine, same
    lane, two worktrees, 74 s apart): there is only one lane, so the guard
    finds no *other*-lane collision and concludes CLEAR while two branches of
    the same lane are racing on the same files.

    This mode drops the lane filter entirely: it lists EVERY OPEN PR whose
    files intersect `paths`, whatever the lane -- INCLUDING the caller's own.
    It is NON-BLOCKING (returns 0 always): the signal is broad enough to
    produce legitimate false positives (two PRs on a large notebook), so the
    lane decides, it is never summarily refused (#13595 point 3).

    Returns:
        0 always (list mode). A `RuntimeError` from `gh` is surfaced by the
          caller as exit 1; this mode itself carries no collision verdict.
    """
    if not paths:
        print("error: --open-prs-on requires at least one path/glob",
              file=sys.stderr)
        return 1
    if prs is None:
        try:
            prs = _gh_open_prs_with_files()
        except OpenPrsIncompleteError as exc:
            # #21742 -- fail-closed : "NO open PR intersects paths ... Path is
            # free." serait un faux liberte quand l'enumeration est
            # incomplete. On rend `UNKNOWN` et on sort en 1.
            print(
                f"\nUNKNOWN: l'enumeration des PRs ouvertes n'est pas complete "
                f"({exc}). Ce resultat ne prouve NI que {paths!r} est libre, "
                f"NI qu'il est occupe : verifier a la main avec `gh pr list "
                f"--state open --limit 1000 --json number,files` (#21742).",
                file=sys.stderr,
            )
            return 1
        except RuntimeError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1

    hits: list[dict] = []
    for pr in prs:
        pr_files = pr.get("files") or []
        intersecting = [
            f.get("path", "") for f in pr_files
            if f.get("path") and _path_matches(f["path"], paths)
        ]
        if not intersecting:
            continue
        lane = extract_lane(pr.get("body") or "")
        hits.append({
            "number": pr.get("number"),
            "headRefName": pr.get("headRefName"),
            "lane": lane,
            "lane_readable": lane is not None,
            "files": intersecting,
            "title": pr.get("title"),
        })

    if hits:
        print(
            f"OPEN PRs on paths {paths!r} "
            f"(mode open-prs-on -- NO lane filter, non-blocking):"
        )
        for h in hits:
            lane = h["lane"] if h["lane_readable"] else "UNREADABLE"
            print(
                f"  #{h['number']} lane={lane} head={h['headRefName']} "
                f"files=[{', '.join(h['files'])}] -- {h['title']}"
            )
        print(
            "\nNote: your OWN lane appearing here is the case-A signal "
            "(same lane, two worktrees). Re-check before opening a branch, "
            "or confirm the other PR is resolved/separate before pushing.\n"
            "Re-query equivalent (the geste from #13595):"
        )
        print(
            "  gh pr list --state open --json number,headRefName,files "
            "--jq '.[] | select(.files[].path | test(\"<chemin>\")) "
            "| \"#\\(.number) \\(.headRefName)\"'"
        )
    else:
        print(f"NO open PR intersects paths {paths!r}. Path is free.")
    return 0


def main(argv: list[str] | None = None) -> int:
    # Windows FR : stdout d'un tube prend locale.getpreferredencoding() =
    # cp1252. Les verdicts de ce script contiennent des fleches (U+2192) et du
    # francais accentue -- une fleche n'existe PAS dans cp1252, donc le print
    # leve UnicodeEncodeError et le script sort en **exit 1**.
    #
    # C'est le pire mode de defaillance possible ici : lane-claim-protocol.md
    # prescrit d'appeler ce script AVANT d'editer, et un exit non-nul s'y lit
    # "claim d'une autre lane, ne pas commencer". Un plantage d'encodage se
    # deguisait donc en verrou, et faisait sauter un grain pourtant libre.
    #
    # Le parent (pick_idle_grain.py) passe PYTHONIOENCODING=utf-8, mais cela ne
    # couvre que SON chemin d'appel : l'invocation directe -- celle que la regle
    # prescrit -- restait exposee. On se protege donc ici, a la source.
    for _stream in (sys.stdout, sys.stderr):
        if hasattr(_stream, "reconfigure"):
            _stream.reconfigure(encoding="utf-8", errors="replace")
    p = argparse.ArgumentParser(
        description=(
            "Lane-claim guard (#9774): check/post [CLAIMED] on an issue before "
            "editing. Defaut-2-safe: server UTC timestamps only."
        )
    )
    p.add_argument("issues", nargs="*", default=None,
                   help="issue number(s) (or URL). One = legacy single-issue "
                        "check. Multiple (>= 2) = batch mode (#19643, "
                        "PR #21373 v3) : un seul subprocess.run sort un JSON "
                        "{results, total_wall, phases} sur stdout ; chaque "
                        "phase est timestampsee sur stderr. Optional when "
                        "--paths is used (--paths does not need an issue "
                        "number, the dispatch cote coordinateur calls it "
                        "pre-claim to detect cross-lane PR collisions on the "
                        "same files).")
    p.add_argument("--lane", required=True,
                   help="your lane, e.g. myia-po-2024:CoursIA")
    p.add_argument("--from-json", metavar="FILE",
                   help="read `gh issue view` JSON from FILE (offline/test mode)")
    p.add_argument("--stale-threshold", type=float, metavar="HOURS", default=48.0,
                   help="treat OTHER lanes' claims older than HOURS as stale: "
                        "warn and do not block (age from server createdAt, never "
                        "the body). The new claimant must still post its own "
                        "[CLAIMED] -- this is not a silent bypass. Default 48 "
                        "(#12751): the canonical invocation now MEASURES. "
                        "`--no-stale` restores the legacy behaviour (every active "
                        "claim blocks).")
    p.add_argument("--no-stale", action="store_true", default=False,
                   help="#12751: disable staleness detection entirely (legacy "
                        "behaviour: every active claim blocks, nothing is "
                        "age-filtered). The detected state is reported as "
                        "`stale_detection: \"disabled\"`.")
    # #13057 -- repeated `--paths` occurrences form one union. argparse's
    # default `store` action kept only the LAST occurrence, so adding a disjoint
    # path could erase an earlier intersecting path and turn BLOCKED into CLEAR.
    # `extend` keeps a flat list across both accepted CLI forms:
    # `--paths a b` and `--paths a --paths b`.
    p.add_argument("--paths", metavar="PATH", nargs="+", action="extend",
                   default=None,
                   help="path-mode (#9959): one or more file paths/globs. "
                        "Repeated --paths occurrences are combined (#13057). "
                        "Exits 2 if any OPEN PR of a different lane (or with "
                        "an unreadable lane tag) has files[] intersecting. "
                        "Exits 0 if no collision, 1 on usage/`gh` failure. "
                        "Lane key is full `machine:workspace` (same-machine "
                        "different-workspace counts as different lane). "
                        "Complements the issue-claim check, does not replace. "
                        "When supplied TOGETHER with an issue number "
                        "(`check_lane_claim ISSUE --paths PATH ...`), the "
                        "scope is also applied to `[OVERRIDE]` markers that "
                        "carry a `paths:` clause (#10342): an override whose "
                        "scope does not intersect the caller's paths is "
                        "treated as if it did not exist for the blocker "
                        "decision. Without `--paths`, override scope is "
                        "ignored (legacy epic-wide behaviour, preserved).")
    p.add_argument("--open-prs-on", metavar="PATH", nargs="+", action="extend",
                   default=None,
                   help="list-mode (#13595): one or more file paths/globs. "
                        "List EVERY OPEN PR whose files[] intersect, "
                        "REGARDLESS of lane -- including the caller's own "
                        "(case A: same lane, two worktrees). NON-BLOCKING: "
                        "returns 0 always; the lane decides, it is never "
                        "refused. Use when a PATH may be raced by another "
                        "worktree of your own machine/lane, where the "
                        "lane-filtered `--paths` guard is structurally blind. "
                        "Mutually exclusive with `--paths`.")
    act = p.add_mutually_exclusive_group()
    act.add_argument("--claim", metavar="INTENTION",
                     help="post a [CLAIMED] comment for your lane. Runs the "
                          "issue-claim check FIRST and refuses to post when "
                          "another lane blocks (use --force only for "
                          "coordinator arbitration). A --paths scope is "
                          "rendered into the marker, never dropped (#11064).")
    act.add_argument("--release", nargs="?", const="", default=None,
                     metavar="NOTE", help="post a [RELEASED] comment")
    act.add_argument("--deliver", metavar="PR", default=None,
                     help="post a [DELIVERED] comment naming the PR that "
                          "carries the substance. An EXPLICIT gesture: the "
                          "release path never posts it (#28873).")
    p.add_argument("--force", action="store_true",
                   help="post a [CLAIMED] even when the pre-claim check is "
                        "blocked (#11064). Coordinator arbitration only -- "
                        "the reading side still honours [OVERRIDE] markers.")
    args = p.parse_args(argv)
    # #23720 -- the caller's own scope (`--paths`) is compared with the
    # claims' scopes: both sides must be spelled the same way, otherwise the
    # intersection is computed between two spellings of one path and yields
    # nothing. The reader normalizes the claims' side; the caller's side is
    # normalized here, at the boundary.
    if args.paths is not None:
        args.paths = [t for t in (_normalize_path_token(p) for p in args.paths) if t]
    # #12751 -- default is 48 (measuring). `--no-stale`/threshold=None restores
    # the legacy behaviour (every claim blocks, nothing age-filtered); the
    # disabled state is reported honestly as `stale_detection: "disabled"`.
    if args.no_stale:
        args.stale_threshold = None

    # #10881 -- `nargs='+'` on --paths swallows a TRAILING positional issue
    # number (`--lane X --paths a b 10678` puts "10678" into the paths list,
    # switches to path mode, and prints a reassuring CLEAR that measured
    # nothing). Warn loudly when a paths entry is a bare integer; the warning
    # is non-blocking (the caller may have meant a numeric path), but the
    # measured trap is precisely this shape.
    if args.paths is not None:
        for entry in _warn_bare_integer_paths(args.paths):
            print(
                f"WARN: --paths entry {entry!r} is a bare integer -- an issue "
                f"number swallowed by nargs='+' (#10881). Correct form: "
                f"`check_lane_claim.py {entry} --lane <lane> --paths ...` "
                f"(positional FIRST).",
                file=sys.stderr,
            )
    if args.open_prs_on is not None:
        for entry in _warn_bare_integer_paths(args.open_prs_on):
            print(
                f"WARN: --open-prs-on entry {entry!r} is a bare integer -- an "
                f"issue number swallowed by nargs='+' (#10881). Correct form: "
                f"`check_lane_claim.py {entry} --lane <lane> --open-prs-on ...` "
                f"(positional FIRST).",
                file=sys.stderr,
            )

    # #13595 -- `--open-prs-on` (list-mode) and `--paths` (guard-mode) are
    # mutually exclusive. The guard fires BEFORE either branch, else `--paths`
    # returns first and the caller never learns their `--open-prs-on` was
    # silently ignored.
    if args.open_prs_on is not None and args.paths is not None:
        print("error: --open-prs-on and --paths are mutually exclusive; "
              "run them separately", file=sys.stderr)
        return 1

    # Path-only mode (#9959) does NOT require an issue number -- it is the
    # missing leg of L898 dispatched pre-claim to detect cross-lane PR
    # collisions on the same files. We branch here when `--paths` is supplied
    # WITHOUT an issue; when both are present we go through the issue-claim
    # check with `my_paths` (the `--paths` are then used to scope-bind any
    # `[OVERRIDE]` markers, #10342).
    if args.paths is not None and not args.issues:
        return _run_check_paths(args.paths, args.lane)

    # #13595 -- list-mode: no lane filter, non-blocking. `--open-prs-on` is
    # its own mode and does not require an issue number.
    if args.open_prs_on is not None:
        return _run_open_prs_on(args.open_prs_on)

    # Posting modes: short-circuit before any read. Both require an issue.
    if not args.issues:
        print("error: an issue number is required (or use --paths PATH ...)",
              file=sys.stderr)
        return 1
    # #19643 / PR #21373 v3 -- batch mode: N issues positionnels, 1
    # subprocess.run, JSON sur stdout + phases timestampées sur stderr.
    # Le mode batch ne supporte QUE la lecture (check), pas --claim ni
    # --release (l'écriture reste unitaire, et l'asymétrie est documentée
    # dans la sortie : posting leg exige 1 issue).
    if len(args.issues) >= 2:
        if args.claim is not None or args.release is not None or args.deliver is not None:
            print("error: --claim and --release are not supported in batch "
                  "mode (>= 2 issues). Run posting modes per-issue.",
                  file=sys.stderr)
            return 1
        return _run_check_batch(
            args.issues, args.lane,
            stale_threshold=args.stale_threshold,
            from_json=args.from_json,
            my_paths=args.paths,
        )
    # Single-issue mode (legacy). The 8 references below (3 fn calls,
    # 2 prints, 2 prints with scope) all consume this local `issue` to
    # stay compatible with the legacy CLI.
    issue = args.issues[0]
    if args.claim is not None:
        # #11064: `--claim` must not short-circuit the check. The old path
        # posted FIRST (unchecked) and printed a reassuring "posted" line
        # while another lane held the claim -- the exact shape of the #11044
        # collision. Now: run the issue-claim check; a blocked issue REFUSES
        # to post (exit 1, nothing written). `--force` restores the old
        # bypass for coordinator arbitration (the reading side still honours
        # `[OVERRIDE]` markers).
        if not args.force:
            try:
                if args.from_json:
                    payload = json.loads(
                        Path(args.from_json).read_text(encoding="utf-8"))
                else:
                    payload = _gh_issue_comments(issue)
            except (RuntimeError, json.JSONDecodeError, OSError) as exc:
                print(f"error: {exc}", file=sys.stderr)
                return 2
            rc = _run_check(payload, args.lane,
                            stale_threshold=args.stale_threshold,
                            my_paths=args.paths,
                            # #26657 -- les fichiers des PRs ouvertes citees.
                            # `--from-json` est un contrat HORS RESEAU : rien
                            # n'est lu sur GitHub dans ce mode.
                            pr_files=(None if args.from_json else
                                      _scope_pr_files(
                                          _delivered_pr_refs_in_payload(payload))),
                            # #22500 point 3 -- le plafond des EPICs suit le
                            # chemin unitaire. `--from-json` est un contrat
                            # HORS RESEAU : on ne va pas chercher un parent ni
                            # un pool pour lui.
                            epic_cap=not args.from_json,
                            # #26751 -- le chemin d'ECRITURE lance les jambes
                            # PR-ouverte : poser le marqueur n'est PAS le geste
                            # de deconfliction face a une PR ouverte et SANS
                            # marqueur d'une session hors flotte (#26597). Un
                            # rc=3 (IMPLICIT) refuse donc de poster.
                            # `--from-json` reste un contrat HORS RESEAU :
                            # aucune PR n'y est lue, la jambe est sautee et
                            # le dit sur stderr.
                            check_open_pr_paths=not args.from_json)
            if args.from_json:
                print(
                    "WARN: --from-json : les jambes PR-ouverte sont sautees "
                    "(contrat hors reseau) -- une PR ouverte d'une autre lane "
                    "referencant ce grain NE PEUT PAS etre detectee ici. "
                    "Verifier a la main avec `gh pr list --state open "
                    "--search \"<N>\"` avant de claimer (#26751).",
                    file=sys.stderr,
                )
            if rc != 0:
                # #22500 point 3 -- le refus ne nomme plus une cause unique :
                # le check peut aussi rendre le plafond hebdomadaire d'un EPIC.
                print(f"BLOCKED: not posting [CLAIMED] on #{issue} "
                      f"-- the check above names the blocking cause (another "
                      f"lane's active claim, an OPEN PR of another lane "
                      f"referencing this grain -- IMPLICIT, #26751, or the "
                      f"weekly EPIC cap of #22500). Use --force only for "
                      f"coordinator arbitration.",
                      file=sys.stderr)
                return rc
        body = _CLAIM_BODY_TMPL.format(
            lane=args.lane, intention=args.claim,
            paths_clause=_paths_clause(args.paths),
        )
        try:
            _post_comment(issue, body)
        except RuntimeError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        scope = f" (paths: {', '.join(args.paths)})" if args.paths else ""
        print(f"posted [CLAIMED] lane {args.lane} on #{issue}{scope}")
        return 0
    if args.release is not None:
        # #28873 -- `--release` pose TOUJOURS le marqueur de levee simple.
        # La selection intelligente (un `[DELIVERED]` quand la lane avait une
        # PR ouverte citant l'issue) reverrouillait l'issue ENTIERE tant que
        # cette PR restait ouverte -- et meme apres son merge, faute de
        # clause `paths:` -- alors que la lane rendait la main (mesure du
        # coordinateur : #16231, commentaire 7213719654). Le marqueur de
        # livraison devient un geste NOMME (`--deliver <PR>`), jamais un
        # effet de bord du geste de levee.
        note = args.release or "released"
        if note.lower().startswith("delivered:"):
            print("WARN: le marqueur de livraison n'est plus pose par "
                  "--release ; la levee reste simple. Utilisez `--deliver "
                  "<PR>` pour poser `[DELIVERED]` (#28873).",
                  file=sys.stderr)
        body = _RELEASE_BODY_TMPL.format(
            lane=args.lane, note=note,
            paths_clause=_paths_clause(args.paths),
        )
        try:
            _post_comment(issue, body)
        except RuntimeError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        scope = f" (paths: {', '.join(args.paths)})" if args.paths else ""
        print(f"posted [RELEASED] lane {args.lane} on #{issue}{scope}")
        return 0

    if args.deliver is not None:
        # Le marqueur de livraison est un geste NOMME : la lane designe la PR
        # qui porte la substance. Il ne peut jamais etre la consequence d'une
        # levee (#28873) -- c'est ce qui reverrouillait l'issue.
        try:
            pr_ref = int(str(args.deliver).lstrip("#"))
        except ValueError:
            print(f"error: --deliver attend un numero de PR "
                  f"(recu {args.deliver!r})", file=sys.stderr)
            return 2
        body = _DELIVERED_BODY_TMPL.format(
            lane=args.lane, pr_ref=pr_ref,
            paths_clause=_paths_clause(args.paths),
        )
        try:
            _post_comment(issue, body)
        except RuntimeError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        scope = f" (paths: {', '.join(args.paths)})" if args.paths else ""
        print(f"posted [DELIVERED] lane {args.lane} -- PR #{pr_ref} "
              f"on #{issue}{scope}")
        return 0

    # Check mode (default). `--paths` (when supplied with an issue) threads
    # through to `_run_check` as `my_paths` -- it scopes `[OVERRIDE]` blockers
    # by intersection. Posting modes already returned above, so `args.paths`
    # here is unambiguously the scope-binding form.
    try:
        if args.from_json:
            payload = json.loads(Path(args.from_json).read_text(encoding="utf-8"))
        else:
            payload = _gh_issue_comments(issue)
    except (RuntimeError, json.JSONDecodeError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    return _run_check(
        payload,
        args.lane,
        stale_threshold=args.stale_threshold,
        my_paths=args.paths,
        # #26657 -- les fichiers des PRs ouvertes citees par les marqueurs de
        # l'issue. `--from-json` reste un contrat hors reseau.
        pr_files=(None if args.from_json else
                  _scope_pr_files(_delivered_pr_refs_in_payload(payload))),
        # #16570 -- read path only: the caller is asking "may I start?", so the
        # open-PR leg is exactly what they need and could not reach.
        check_open_pr_paths=True,
        # #22500 point 3 -- le geste L898 d'une lane. `--from-json` reste un
        # contrat hors reseau (aucun parent, aucun pool n'est lu).
        epic_cap=not args.from_json,
    )


if __name__ == "__main__":
    sys.exit(main())
