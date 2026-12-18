#!/usr/bin/env python3
"""La COUCHE DE LINT des evenements de claim -- module pur (T7 de #26364).

Ce module porte la LECTURE des evenements de claim : le parseur
(`_parse_claim_events`), les regexps des marqueurs et la classe `ClaimEvent`.
C'est la couche pure qui SAIT ce qu'est un evenement de claim, sans jamais
toucher au monde.

Il porte aussi le CONTRAT de la DECISION du lint : quels avertissements
doivent etre emis, dans quel ORDRE, avec quel TEXTE EXACT.

La DECISION elle-meme n'est pas reecrite ici : elle vit dans
`scripts/coordination/claim_lint.py`, le module de decision du lint des
marqueurs deja livre par la tranche voisine (#31628) pour le jumeau
`scripts/coordination/claim_grammar.py`. Ce module l'EXPOSE au lieu de le
recopier : une seule source de decision pour les deux organes, donc une
parite STRUCTURELLE et non seulement testee. Le contenu de `claim_lint.py`
n'est ni duplique ni contourne.

L'organe (`scripts/check_lane_claim.py`) garde les EFFETS : il marche
l'arbre suivi (`git ls-files`, local), MESURE le monde -- un glob est-il
mort ? une correction existe-t-elle ? le glob ressemble-t-il a plusieurs
chemins ? -- puis emet sur stderr les lignes decidees ici.

La frontiere est un contrat, pas une intention : elle est verifiee sur
l'ARBRE SYNTAXTIQUE de ce fichier par
`scripts/tests/test_lane_claim_lint.py` (aucun appel d'I/O, aucun import de
l'organe, aucun effet de bord au niveau module). L'equivalence avec
l'organe d'AVANT est prouvee hors depot par le harnais
`/workspace/eq_t7_80/harnais.py` (comparaison au caractere pres de stdout,
stderr et code de sortie).

Une seule divergence par rapport a l'organe d'AVANT, documentee et piree
par test : `_unwrap_trapped_body` recalcule le chemin de `scripts/ci`, car
ce module vit un niveau plus bas que l'organe -- le meme ecart que le
jumeau `claim_grammar.py`.
"""
from __future__ import annotations

import re
import sys
from functools import lru_cache
from pathlib import Path
from typing import Any, Mapping, Protocol, Sequence

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

# Lecteur de lane partage (#9485) -- meme lecteur que l'organe.
from grain_tag import extract_lane, lane_marker_residues  # noqa: E402
# Predicat de discrimination levee B.0 / arbitrage de claim (#30136).
from lift_grammar import est_levee_b0  # noqa: E402
# La DECISION du lint des marqueurs, et le PORT qui la relie a l'organe.
# Ce module les EXPOSE : il ne les recopie pas, ne les contourne pas.
from claim_lint import (  # noqa: E402
    GlobMeasures,
    _infer_paths_from_body,
    plan_claim_lint,
)

__all__ = [
    "ClaimEvent",
    "GlobMeasures",
    "_parse_claim_events",
    "plan_claim_lint",
]



# --- la lecture des evenements de claim --------------------------------------
#
# Les blocs ci-dessous sont deplaces de l'organe TEL QUELS (octet pour
# octet) : le parseur, les regexps des marqueurs et la classe `ClaimEvent`.
# Le deplacement est mecanique, verifie par le harnais d'equivalence
# (`/workspace/eq_t7_80/harnais.py`) et par la suite de tests dediee.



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
# #32186 -- le quantificateur imbriqué `{1,6}` × `*` rendait le découpage
# AMBIGU : une suite de N caractères de décoration se découpait en un nombre
# exponentiel de façons, et le backtracking du moteur explosait sur une simple
# règle Markdown (`-----`) -- des MINUTES pour un seul commentaire. Une
# décoration par groupe rend le découpage UNIQUE : le langage reconnu est
# identique (une suite de caractères de décoration, espaces optionnels), mais
# l'exploration redevient linéaire.
# `_DECOR` is the shared, broadened decoration class for all four regexes.
_DECOR = r"(?:[#>*+\-→➡➜»•–—][ \t]*)*"


_MARKER_RE = re.compile(
    r"(?m)^[ \t]*" + _DECOR + r"(?:\*\*|__)?[ \t]*\[\s*(CLAIMED-AMEND|CLAIMED|RELEASED|CANCELLED|ABANDONED|DONE|OVERRIDE|DELIVERED)\s*\]",
    re.IGNORECASE,
)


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
        ci_dir = Path(__file__).resolve().parents[1] / "ci"  # T7 : le module vit un niveau plus bas que l'organe
        if str(ci_dir) not in sys.path:
            sys.path.insert(0, str(ci_dir))
        from check_gh_comment_traps import classify_payload_body  # noqa: PLC0415
    except Exception:  # noqa: BLE001 -- organe optionnel : repli sur le corps brut
        return body
    inner = classify_payload_body(body)
    return inner if inner is not None else body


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
