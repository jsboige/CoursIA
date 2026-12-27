#!/usr/bin/env python3
"""Grammaire des marqueurs de claim + automate -- module pur (T4 de #26364).

Extraction fidele de `scripts/check_lane_claim.py` (phase 1, "construire a
cote") : le decoupage est byte-exact, recits d'incidents compris. Le contrat :

  - AUCUN reseau : ni `gh`, ni HTTP. La lecture groupee appartient a
    l'appelant (`scripts/coordination/gh_bulk.py`) ; les etats de PR se
    INJECTENT via `pr_states` (la voie paresseuse par `gh pr view` reste a la
    CLI, cf `_resolve_delivered_v2`).
  - git LOCAL seulement (`_git_tracked_files`), jamais le reseau.
  - Tant que la phase 2 (bascule) n'a pas eu lieu, `check_lane_claim.py`
    reste l'organe qui fait autorite : ce module est son egal byte-a-byte sur
    les memes entrees, et l'equivalence est PIREE par
    `scripts/tests/test_claim_grammar.py` sur un lot reel enregistre --
    si l'ancien fichier change sans que le module suive, le test rougit.

Deux divergences documentees (et pirees par test) :
  1. `_unwrap_trapped_body` : le chemin vers `scripts/ci` est recalcule car le
     module vit un niveau plus bas que l'original ;
  2. `_resolve_delivered_v2` : sans `pr_states` injecte, le module ne fetch
     PAS -- il fail-CLOSE (#13336) : temoin `pr_state_error` + "open", le
     verrou de la lane n'est PAS libere par un oubli d'injection. La CLI
     injecte toujours la carte.

Les numeros d'issue (#NNNNN) cites dans les commentaires renvoient aux
incidents fondateurs mesures dans l'original -- ils sont la pour ne pas les
redecouvrir.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# #13737 tranche 4 : `lift_grammar` est reloge dans ce repertoire.
sys.path.insert(0, str(Path(__file__).resolve().parent))

# Lecteur de lane partage (#9485) -- meme lecteur que l'original.
from grain_tag import extract_lane, lane_marker_residues  # noqa: E402
# Predicat de discrimination levee B.0 / arbitrage de claim (#30136).
from lift_grammar import est_levee_b0  # noqa: E402
# #26364 tranche T7 : la DECISION du lint des marqueurs de claim sort dans un
# module pur (`claim_lint.py`) -- l'organe garde les EFFETS : il marche
# l'arbre suivi, mesure le monde, et emet les lignes decidees sur stderr.
from claim_lint import plan_claim_lint  # noqa: E402
# #24883 -- la regle du verrou d'une livraison MERGEE (un merge n'est une
# resolution que si le body porte une reference de FERMETURE) vit dans un
# module partage : l'organe et ce module pur doivent partager le MEME cache
# de bodies lus, sinon ils divergent sur le meme lot (#26364). L'import passe
# par le paquet `coordination` -- c'est ainsi que l'organe le charge, et
# c'est ce chemin qui garantit un seul objet en memoire.
from coordination import lane_claim_closing_ref  # noqa: E402


# #26364 tranche T7 : la LECTURE de la clause `paths:` sort dans un module
# pur (`claim_scope.py`) -- l'organe garde les EFFETS : il marche l'arbre
# suivi, mesure le monde, et émet les verdicts. L'organe RE-EXPOSE tous les
# noms déplacés (les quatre fonctions visées compris) : son espace de noms ne
# change pas, donc aucun appelant ne peut observer la scission.
from claim_scope import (  # noqa: E402,F401  (re-exposition : voir ci-dessus)
    _ANNOTATION_SUFFIX_RE,
    _DECOR,
    _GLOB_META,
    _GLOB_TRACKED_MEMO,
    _MISS,
    _MATCHING_INDICES_MEMO,
    _MATCHING_INDICES_MEMO_MAX,
    _MATCHING_INDICES_MEMO_MAX_INDICES,
    _MATCHING_INDICES_MEMO_SIZE,
    _PAREN_ANNOTATION_RE,
    _PATHS_CLAUSE_RE,
    _PATH_TOKEN_WRAPPERS,
    _TrackedFiles,
    _TrackedScopedMemo,
    _compiled_path_pattern,
    _empty_scope_in,
    _expand_brace_groups,
    _expanded_path_pattern,
    _extract_paths_clause,
    _filter_by_claim_scope,
    _glob_carries_prose,
    _glob_has_meta,
    _glob_matches_tracked,
    _glob_matches_tracked_uncached,
    _glob_overlap,
    _glob_parent_dir,
    _literal_prefix,
    _matching_indices_store,
    _matching_tracked_indices,
    _norm_pairs,
    _normalize_path_token,
    _normcase_path,
    _path_matches,
    _path_matches_cached,
    _path_matches_pair,
    _prefixes_compatible,
    _scope_is_creation,
    _scopes_intersect,
    _scopes_may_overlap_by_pattern,
    _split_paths_brace_aware,
    _tracked_dirs,
    _unparseable_scope_in,
)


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
# `_DECOR` est la classe de décoration partagée par les quatre motifs de
# marqueur ; la constante elle-même vit dans le module pur
# `scripts/coordination/claim_scope.py`, qui construit avec elle le motif de
# lecture de la clause `paths:` -- l'organe l'importe (une seule source).

_MARKER_RE = re.compile(
    r"(?m)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(CLAIMED-AMEND|CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\s*\]",
    re.IGNORECASE,
)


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
        ci_dir = Path(__file__).resolve().parents[1] / "ci"  # T4: module un niveau plus bas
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


def compute_active_claims(
    events: list[ClaimEvent],
    pr_states: dict[int, str] | None = None,
    pr_bodies: dict[int, str | None] | None = None,
    issue_number: int | None = None,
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
            v2_action = _resolve_delivered_v2(ev, pr_states, pr_bodies, issue_number)
            if v2_action == "open":
                state[ev.lane] = ev
            elif v2_action == "open_locked":
                ev["locked"] = True
                state[ev.lane] = ev
            else:  # "close" -- legacy v1 behaviour preserved on this branch
                state.pop(ev.lane, None)
            if v2_action != "open_locked" and ev.get("pr_body_read") is False:
                # #24883 -- body illisible : pas l'etat « non resolu » #13336.
                ev.pop("pr_state_error", None)
        else:
            state.pop(ev.lane, None)
    return state, unattributed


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


def _resolve_delivered_v2(
    ev: ClaimEvent,
    pr_states: dict[int, str] | None,
    pr_bodies: dict[int, str | None] | None = None,
    issue_number: int | None = None,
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
        # T4 (module pur) : aucun fetch ici -- la lecture groupee appartient a
        # l'appelant. Oubli d'injection => fail-CLOSED (#13336) : le temoin
        # pr_state_error est pose et l'evenement reste "open" -- un appelant
        # qui n'injecte pas ne libere pas le verrou d'une lane.
        st, err = None, "claim_grammar: pr_states non injecte (module pur, T4)"

    # Attach the resolved state to the event for the JSON summary. On a None
    # state (lookup failed) we still attach None so the consumer sees that we
    # TRIED -- the absence of the key would otherwise be indistinguishable from
    # a non-DELIVERED event.
    ev["pr_state"] = st
    if st == "OPEN":
        return "open"
    if st == "MERGED":
        # #24883 -- MERGE = RESOLUTION seulement si le body ferme l'issue ;
        # un `See #N` (tranche partielle) libere, un body illisible verrouille.
        # La regle est celle de l'organe (module partage) : les deux doivent
        # rendre le meme verdict sur le meme lot (#26364).
        return lane_claim_closing_ref.resolve_merged_delivery(
            ev, pr_ref, issue_number, pr_bodies)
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
            ["git", "-c", "core.quotePath=false", "-C", repo_root, "ls-files"],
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


_CORRECTION_MEMO = _TrackedScopedMemo(16384)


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


class _GlobMeasures:
    """L'organe MESURE le monde, le module DECIDE (#26364, tranche T7).

    Le lint consomme TROIS faits sur un glob -- est-il mort ? existe-t-il une
    correction ? ressemble-t-il a plusieurs chemins ? -- et les trois se
    mesurent ici, sur l'arbre suivi et sur la forme du glob. Les mesures sont
    demandees A LA DEMANDE : une correction n'est calculee que si le module
    la reclame, et le module ne la reclame que quand le WARN de proximite a
    sa place.
    """

    __slots__ = ("_tracked",)

    def __init__(self, tracked: list[str] | None) -> None:
        self._tracked = tracked

    def is_dead(self, glob: str) -> bool:
        """Vrai quand le glob ne correspond a AUCUN fichier suivi.

        `tracked` vaut None quand la marche git a echoue : on ne peut alors
        rien prouver du glob, et on ne le declare pas mort (fail-CLOSED, on
        se tait plutot que de crier faux).
        """
        if self._tracked is None:
            return False
        return not _glob_matches_tracked(glob, self._tracked)

    def correction(self, glob: str) -> str | None:
        """Le chemin propose pour un glob mort (#13129), ou None."""
        if self._tracked is None:
            return None
        return _suggest_path_correction(glob, self._tracked)

    def missing_comma_tokens(self, glob: str) -> list[str] | None:
        """Les jetons d'un glob qui ressemble a plusieurs chemins (#13129 B)."""
        return _looks_like_missing_comma(glob)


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

    La DECISION vit dans `scripts/coordination/claim_lint.py` (module pur) :
    quels avertissements, dans quel ORDRE, avec quel TEXTE EXACT. Ici,
    l'organe garde les EFFETS : il marche l'arbre suivi (`git ls-files`,
    local), MESURE le monde (un glob est-il mort ? une correction existe-t-il
    ?) et emet les lignes decidees sur stderr. Les verdicts ne changent pas :
    le lint ne parle que sur stderr.

    `tracked` laisse un appelant qui a deja marche l'arbre (#10958 empty-scope
    witness) reutiliser la liste au lieu de payer la marche deux fois.
    """
    if tracked is None:
        tracked = _git_tracked_files(repo_root)
    for ligne in plan_claim_lint(
        events,
        issue_number,
        _GlobMeasures(tracked),
        active_claims=active_claims,
        others_verdict=others_verdict,
        my_lane=my_lane,
    ):
        print(ligne, file=sys.stderr)
