# ==============================================================================
# Copy from EPITA-IS (2025-Epita-Intelligence-Symbolique), adaptation locale declaree
# Source file : argumentation_analysis/reporting/restitution/movement_render_contract.py
# Source SHA1 : 75c80ffc643fa28a7f642a649c8d23da6a650fd2 (791L @ de9e80da2, tete EPITA b48222de1)
# Source LICENSE: MIT (Copyright (c) 2025 jsboigeEpita)
# CoursIA copy: MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/argumentation_lib/_movement_render_contract.py
# Copy LICENSE : MIT (inherited from upstream)
# Issue de pilotage #16457 (tronc EPITA, lot 3) -- See #16457 ; decision sur #29732
#
# ADAPTATION LOCALE DECLAREE -- le corps est byte-for-byte identique a l'amont
# (fins de ligne pres) SAUF les trois lignes d'import amont (lignes 107-109),
# reecrites vers trois greffons locaux du dossier :
#   .fr_accord                      -> _fr_accord.py (fichier amont tel quel)
#   .readability_gate.GateVerdict   -> _gate_verdict.py (extrait de la classe amont)
#   utils.taxonomy_loader.generic_fallacy_name -> _taxonomy_writer_names.py
#       (fonction amont telle quelle ; la resolution de taxonomie n'est pas portee)
# Les deux modules amont complet (`readability_gate.py`, `taxonomy_loader.py`) ne
# sont pas vendes ici : c'est la decision actee sur #29732 (pas de re-vendor du
# tronc). Marque par un bloc ADAPTATION dans le corps.
# Role porte : le contrat de rendu de l'acte II -- chaque mouvement remis au
# redacteur est traite dans la prose OU compte. Deterministe, ni LLM ni JVM.
# Les numeros d'issue cites dans le corps (#3560, #3505, ...) sont ceux du depot
# EPITA-IS, pas ceux de CoursIA.
# Empreintes du corps (sha1 des lignes amont, fins LF, 12 car.) : docstring 7dae2ebd0351 ; en-tete a4c81dbfc386 ;
# suite (de la ligne 110 a la fin) 7dabd67f3885.
# ==============================================================================
"""The render contract of Act II — carried or counted, never silently
dropped (#3560).

## The gap this closes

Cycle 7 of the v1 panel (#3374) measured it: every attributed finding and
every coverage-review item reaches the Act II prompt — the movements' blocks
render them all — and between that prompt and the reader stands the writer's
discretion alone. No post-weave check verifies that a movement or a review
item the prompt carried was treated, and no count says how many were not.
The tracer stage ``found_not_rendered`` counted 13 such rows at c7 (ten
findings, three review items); at c10 the class turned severe (doc_J,
review-item kind, central in both families).

## The contract

Every movement and every review item handed to the Act II writer is EITHER
treated in the prose OR counted in a stated drop count — the counted form
the first-reading note already uses (« 3 gestes nommés, 1 montré ici —
échantillonné, pas exhaustif »). The writer is taught the form
(:data:`MOVEMENT_COUNT_RULE`, one consigne of the Act II prompt); the
pipeline guarantees it on each channel it can WITNESS: when the measured
untreated set is non-empty and the writer's own count is missing or wrong,
the producer appends the honest count line to the act
(:func:`render_count_line`, same counted form) and the motif lands in the
act's ``degraded`` map under ``act2_render_contract``, archived with the
#2046 fabrication notes — the count line tells the reader, the motif tells
the auditor. A writer whose own count is exact keeps its prose
byte-identical: the pipeline line never fires on a counted drop.

## The line's other number

The counted line carries two numbers — « N mouvements non traités sur M » —
and both are read. ``N`` is compared with the measured untreated set; ``M``
with what the prompt handed over. A right ``N`` over a wrong ``M`` fails the
same way (the State of 01/12: « 2 mouvements non traités sur 9 » with three
handed over and one treated — it passed the gate). ``M`` is the half the
reader can check at a glance, and the total handed over is a deterministic
count, so the comparison needs no new measure; it holds whether or not
anything was dropped. A line without « sur M » keeps the reading of the
count alone: whether its absence fails is a separate call.

## A count the measure cannot witness

The coordinator's replay on the recorded c7–c10 states (14/11) measured the
review-item predicate as language-bound: with the quote in English and the
act in French, a 4-word run never fires, and the recorded rates split by
quote language (c7 8/41 en against 1/8 fr; c10 8/48 en against 1/4 fr). A
count line built on that predicate would state a number the measure cannot
back — worse than silence. So the review-item channel is MEASURED but not
yet PROVEN (:data:`COVERAGE_ITEM_MEASURE_PROVEN`): the reading exposes
``items_treated`` for the tracer, and no count is stated for the channel;
the motif records « mesure non éprouvée — aucun compte énoncé », counts
only. The predicate reads a bound item through a treated ATTACK movement's
beat — a non-attack movement is excluded, its beat names no single unit
(29/31/38/29 of 61/63/77/66 items were read treated only through that
binding; an eye check on one document found such items absent from the
act) — plus the item's own claim (the reviewer's French conclusion) and
its retained labels. The attack-movement binding is necessary, not
sufficient (23/20/24/24 items read through it; on the same document a
beat treated the sibling unit of an item read treated), so the channel
stays unmeasured until a per-item witness exists.

## The treatment measure

The same measure as the coordinator's tracer (``.tmp/f1/c7_fnr.py``), so
the check reddens exactly where the tracer counts an uncounted drop:

* a MOVEMENT is treated when the prose names one of its finding names (the
  writer-facing taxonomy name the « Procédé » line carries), or its theme
  (the movement's title is thematic — « Le mouvement ad hominem »), or the
  canonical vocabulary of a non-attack theme (« soutiens » / « non
  examinés » / « échantillon non enregistré » carry no finding to name), or
  shares a 4-word run with one of its units' texts, or with the quote of a
  coverage line bound to one of its units;
* a REVIEW ITEM is treated when the prose shares a 4-word run with its
  quote (same-language only), or its ``unit_id`` belongs to an ATTACK
  movement the prose treats (the #3505 binding — the movement's beat
  carries the passage, whatever the quote's language; a NON-attack
  movement's beat names no single unit, so it is excluded), or the prose
  shares a 4-word run with the item's own claim (the reviewer's French
  ``conclusion``), or it names one of the item's retained fallacy names.

Anchors are taxonomy constants, never corpus text. The appended line and
the motif carry COUNTS only (#3249 — ``restitution_acts_degraded`` is a
closed producer vocabulary; a motif that quoted the act would carry corpus
text into it).

## Known bound, named

The measure is lexical. A writer that treats a movement while paraphrasing
every anchor away — neither the family, nor a finding name, nor a 4-word
run of its units — reads as a drop and the count line says so. That is the
honest direction: the alternative (a lenient instrument) is the silent drop
this issue exists to close. The residual is symmetric and named: a writer
that names a movement's family inside ANOTHER movement's beat marks the
named movement treated. Both bounds are the tracer's own, kept rather than
invented beside it.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any, Dict, List, Optional, Sequence, Set, Tuple


# --- ADAPTATION LOCALE (CoursIA, #16457 lot 3) : les trois lignes d'import amont sont ---
# --- remplacees par les greffons locaux du dossier ; rien d'autre ne change. ---
from argumentation_lib._fr_accord import accord
from argumentation_lib._gate_verdict import GateVerdict
from argumentation_lib._taxonomy_writer_names import generic_fallacy_name

if TYPE_CHECKING:  # pragma: no cover — typing only, never a runtime cycle
    from .act2_narrative_plugin import Act2Evidence

#: The consigne that teaches the counted form. One line of the Act II
#: CONSIGNE — the writer may treat everything (then no count is needed) or
#: state the exact count of what it drops, in the fixed parseable form the
#: check below reads back. The fixed form is the contract's hinge: a count
#: the pipeline cannot parse is a count the reader cannot trust.
MOVEMENT_COUNT_RULE = (
    "- CHAQUE mouvement remis ci-dessus a droit à un battement, et chaque "
    "constat de la revue de couverture que le bloc liste a droit à être "
    "nommé dans la clôture du récit. Ce que tu ne traites pas se compte à "
    "la fin, sous la forme exacte « N mouvements non traités sur M » — et, "
    "pour les constats que la clôture ne reprend pas, « N constats de "
    "couverture non repris sur M ». Un absent sans son compte est une "
    "perte silencieuse, jamais un choix mesuré.\n"
)

#: #3560, coordinator finding 14/11 — is the REVIEW-ITEM channel's treatment
#: measure PROVEN on the recorded panel states? No, and the replay measured
#: why, twice. First, the quote's 4-word run is language-bound (an English
#: quote on a French act never fires: 8/41 en against 1/8 fr at c7, 8/48 en
#: against 1/4 fr at c10). Second, the unit-binding: through NON-ATTACK
#: movements (« soutiens », « non examinés », each carrying more units than
#: any attack movement) it read 29/31/38/29 of 61/63/77/66 items treated,
#: and an eye check on one document found such items absent from the act —
#: excluded from the binding since; through attack movements alone it still
#: reads 23/20/24/24, and on the same document an item read treated sat in
#: the sibling unit of the one the beat treats, so the binding is
#: NECESSARY, not sufficient. The replay on the recorded cycles is the coordinator's; this
#: flag stays False until a per-item witness exists. Until then the pipeline
#: states NO count for the channel — a count the measure cannot back is a
#: false statement to the reader, worse than silence — and the motif records
#: the channel as unmeasured.
COVERAGE_ITEM_MEASURE_PROVEN = False

#: The writer's stated movement count — « 2 mouvements non traités sur 3 ».
#: First match wins: the consigne teaches ONE line, and a second differing
#: count in the same act is a defect the motif names, not a datum. The stated
#: total (« sur M ») is read from the SAME match as its count.
_STATED_MOVEMENT_DROPS_RE = re.compile(
    r"(\d+)\s+mouvements?\s+non\s+trait\w+(?:\s+sur\s+(\d+))?",
    re.IGNORECASE,
)

#: The writer's stated review-item count — « 1 constat de couverture non
#: repris sur 1 » — its stated total read from the same match.
_STATED_ITEM_DROPS_RE = re.compile(
    r"(\d+)\s+constats?\s+de\s+couverture\s+non\s+repris\w*(?:\s+sur\s+(\d+))?",
    re.IGNORECASE,
)

#: A « … » span inside a rendered line — where the coverage procede and
#: binding lines carry their fallacy names. Short spans only: a name, not a
#: quoted passage.
_QUOTED_NAME_RE = re.compile(r"«([^»]{2,120})»")

#: Words for the 4-word-run measure — the tracer's own n, letters and digits,
#: accents included, apostrophes split (« l'appel » → « l », « appel »).
_WORD_RE = re.compile(r"[0-9a-zà-öø-ÿ]+")

#: How many consecutive shared words a run carries — the tracer's own window.
_RUN_WORDS = 4


def _norm(text: str) -> str:
    """Lowercase, straightened apostrophes, collapsed whitespace."""
    return " ".join(str(text).lower().replace("’", "'").split())


def _runs(text: str) -> List[str]:
    """The ``_RUN_WORDS``-word runs of ``text``, normalized."""
    words = _WORD_RE.findall(_norm(text))
    return [
        " ".join(words[i : i + _RUN_WORDS]) for i in range(len(words) - _RUN_WORDS + 1)
    ]


def _names_prose_anchor(prose_norm: str, anchors: Sequence[str]) -> bool:
    """True when the prose names one of the anchors (substring, normalized)."""
    for anchor in anchors:
        needle = _norm(anchor)
        if len(needle) >= 4 and needle in prose_norm:
            return True
    return False


def _theme_fallback_anchors(theme: str) -> Tuple[str, ...]:
    """The canonical vocabulary of a theme that carries no finding to name.

    The non-attack movements exist to STATE a fact (« les soutiens qui
    tiennent », « jamais soumises », « pas été enregistré ») — their headers
    and the coverage note say it in this vocabulary, and a beat that treats
    them says it too. Matched as stems, deliberately: the fact has several
    grammatical clothes and the contract is about the beat, not the word.
    """
    t = _norm(theme)
    if "soutien" in t:
        return ("soutien", "tiennent", "ce qui tient")
    if "enregistr" in t or "échantillon" in t:
        return ("enregistr", "échantillon")
    if "examin" in t:
        return ("examin", "soumis")
    return ()


def _theme_is_non_examine(theme: str) -> bool:
    """True when ``theme`` is the canonical « non examinés » movement.

    Same branch order as :func:`_theme_fallback_anchors` — the vocabulary
    that function recognises decides here too, so the two can never drift:
    a « soutiens » or « échantillon non enregistré » theme is a different
    non-attack population, and only the « non examinés » movement carries
    the units the evidence itself declares unexamined (#3560 item 23b).
    """
    t = _norm(theme)
    if "soutien" in t:
        return False
    if "enregistr" in t or "échantillon" in t:
        return False
    return "examin" in t


def _theme_is_unregistered_sample(theme: str) -> bool:
    """True when ``theme`` is the « échantillon non enregistré » movement.

    #3560 item 23c — the second reserved non-attack population. Its units
    are NOT the evidence's non-examined declaration (that is ``Y``): the
    sample was never recorded, so no unit can be called examined or not —
    an item anchored there is outside the examined bucket entirely (``Z``).
    Same vocabulary branch as :func:`_theme_is_non_examine` and
    :func:`_theme_fallback_anchors`, so the three can never drift.
    """
    t = _norm(theme)
    return "enregistr" in t or "échantillon" in t


def _movement_anchors(movement: Any) -> List[str]:
    """Every name a treatment of ``movement`` can carry into the prose."""
    anchors: List[str] = []
    for argument in getattr(movement, "arguments", []) or []:
        for fallacy in getattr(argument, "fallacies", []) or []:
            name = generic_fallacy_name(
                str(getattr(fallacy, "type", "") or ""),
                getattr(fallacy, "taxonomy_path", None),
            )
            if name:
                anchors.append(name)
        # The coverage walk's retained fallacies ride the procede lines as
        # « name » (famille …) spans — one home per label (#3505 part 2).
        for procede in getattr(argument, "coverage_procedes", []) or []:
            anchors.extend(
                m.group(1).strip() for m in _QUOTED_NAME_RE.finditer(procede)
            )
    theme = str(getattr(movement, "theme", "") or "")
    if theme:
        anchors.append(theme)
        anchors.extend(_theme_fallback_anchors(theme))
    return anchors


def _movement_treated(movement: Any, prose_norm: str, prose_runs: Set[str]) -> bool:
    """The tracer's measure, at movement granularity."""
    if _names_prose_anchor(prose_norm, _movement_anchors(movement)):
        return True
    for argument in getattr(movement, "arguments", []) or []:
        description = str(getattr(argument, "description", "") or "")
        if description and any(run in prose_runs for run in _runs(description)):
            return True
        # A bound coverage line carries the review's verbatim quote — the
        # passage the tracer's 4-word run reads.
        for cov_line in getattr(argument, "coverage_lines", []) or []:
            for quote in (m.group(1) for m in _QUOTED_NAME_RE.finditer(cov_line)):
                if any(run in prose_runs for run in _runs(quote)):
                    return True
    return False


def _review_items(state: Any) -> List[Dict[str, Any]]:
    """The review items the Act II prompt carries.

    The same gate ``coverage_item_line`` applies: an ``ok`` record, and an
    item with a placeable passage (a quote at an offset). An item the line
    builder skips never reaches the writer — it is not the writer's to
    carry, so it is not part of this contract.
    """
    record = getattr(state, "coverage_review", None)
    if isinstance(state, dict):
        record = state.get("coverage_review")
    if not isinstance(record, dict) or str(record.get("status") or "") != "ok":
        return []
    items: List[Dict[str, Any]] = []
    for item in record.get("items") or []:
        if not isinstance(item, dict):
            continue
        quote = str(item.get("quote") or "")
        offset = item.get("offset")
        if not quote or not isinstance(offset, int) or isinstance(offset, bool):
            continue
        items.append(item)
    return items


def _item_retained_names(item: Dict[str, Any]) -> List[str]:
    """The writer-facing names of the fallacies the walk retained (if any).

    Mirrors the review's own label builder (``_fallacy_label`` /
    ``_retained_fallacies`` in ``agents.core.reading.coverage_review``): the
    recorded name through :func:`generic_fallacy_name`, plus the family when
    the record states one — both are names the closing beat can carry.
    """
    routed = item.get("routed")
    routed = routed if isinstance(routed, dict) else {}
    finding = routed.get("finding")
    finding = finding if isinstance(finding, dict) else {}
    fallacies = finding.get("fallacies")
    names: List[str] = []
    for fallacy in fallacies if isinstance(fallacies, list) else []:
        data = fallacy if isinstance(fallacy, dict) else {}
        recorded = str(
            data.get("fallacy") or data.get("type") or data.get("fallacy_type") or ""
        ).strip()
        if not recorded:
            continue
        names.append(generic_fallacy_name(recorded, data.get("taxonomy_path")))
        family = str(data.get("family") or "").strip()
        if family:
            names.append(family)
    return names


def _item_own_claim(item: Dict[str, Any]) -> str:
    """The item's own claim, as the reviewer recorded it.

    French by construction (the review answers in French), so a 4-word run
    with the act is a language-free witness of the treatment. The quote is
    NOT read here — it is the language-bound channel — and neither is
    ``reason`` (it argues why the reader would lose something, not what the
    passage says).
    """
    return str(item.get("conclusion") or "")


def _item_treated(
    item: Dict[str, Any],
    prose_norm: str,
    prose_runs: Set[str],
    treated_unit_ids: Set[str],
) -> bool:
    """The tracer's measure at review-item granularity — and what it does
    NOT witness.

    Four witnesses, strongest first: the quote's 4-word run (same-language
    only), the item's UNIT carried by a treated ATTACK movement (the #3505
    binding — the movement's beat renders the passage, whatever the quote's
    language), a 4-word run with the item's own claim, and one of the item's
    retained fallacy names.

    The binding is NECESSARY, not sufficient, and only an attack movement's
    counts. A NON-ATTACK movement (« soutiens », « non examinés » — the
    canonical themes of :func:`_theme_fallback_anchors`) is excluded
    entirely: its beat states a fact about a whole population and names no
    single unit (the replay read 29/31/38/29 of 61/63/77/66 items treated
    only through that binding; an eye check on one document found such
    items absent from the act). Even an attack movement's binding can
    over-read (23/20/24/24 items read through attack movements alone): on
    the same document, a small movement's beat treated the sibling unit
    while the item's own passage was absent. The replay on the recorded
    cycles is the coordinator's; the channel stays unmeasured
    (:data:`COVERAGE_ITEM_MEASURE_PROVEN`) until a per-item witness exists.
    """
    quote = str(item.get("quote") or "")
    if quote and any(run in prose_runs for run in _runs(quote)):
        return True
    unit_id = str(item.get("unit_id") or "")
    if unit_id and unit_id in treated_unit_ids:
        return True
    claim = _item_own_claim(item)
    if claim and any(run in prose_runs for run in _runs(claim)):
        return True
    return _names_prose_anchor(prose_norm, _item_retained_names(item))


@dataclass(frozen=True)
class RenderContractReading:
    """What the render contract measured on one woven act.

    ``stated_*_drops`` is the count the WRITER's prose states (``None`` when
    it states none); ``stated_*_total`` the total that same line states
    (``None`` when the line carries no « sur M »); ``*_untreated`` is the
    measured count. A channel is clean when everything is treated, or when
    the writer's count is exact — the drop is then counted, which is the
    contract — and, when the line states a total, when that total is the one
    handed over.
    """

    movements_total: int = 0
    movements_treated: int = 0
    untreated_movement_themes: Tuple[str, ...] = ()
    items_total: int = 0
    items_treated: int = 0
    #: #3560, coordinator finding 14/11 — the review-item channel is MEASURED
    #: but not PROVEN (:data:`COVERAGE_ITEM_MEASURE_PROVEN`): no count is
    #: stated for it and its TREATMENT never reddens the check until its
    #: measure is confirmed on the recorded panel states. One thing is not a
    #: treatment and is read whatever this flag says: how many items were
    #: handed over (``items_total``), against the total the writer's line
    #: states. The count stays exposed here for the tracer; the reader is not
    #: told a number nothing can back.
    items_measured: bool = True
    #: #3560 item 23b — how many review items sit on units the evidence
    #: itself did NOT examine (the « non examinés » movement's population).
    #: The channel's TREATMENT is not measurable, but this split is
    #: deterministic: it reads the evidence's own structure, not the prose.
    #: It feeds the motif only — never the reader's count line, which states
    #: proven channels only, and never the check's reasons (the split says
    #: the structure, not the treatment).
    items_on_unexamined_units: int = 0
    #: #3560 item 23c — the third bucket: items no examined movement carries
    #: (no ``unit_id`` at all, a unit the « échantillon non enregistré »
    #: movement holds, or a unit no movement holds). Before the carve-out
    #: these sat silently inside the examined bucket by subtraction — the
    #: split's X said "examined" about items no examined unit anchors. X now
    #: counts them OUT; the motif states Z only when positive (an empty
    #: bucket says nothing).
    items_without_unit_anchor: int = 0
    stated_movement_drops: Optional[int] = None
    stated_item_drops: Optional[int] = None
    #: #3560 (01/12) — the total the writer's line states (« sur M »), read
    #: from the same match as its count; ``None`` when the line carries none.
    #: Compared with the total handed over, on both channels: that total is a
    #: deterministic count, and no treatment measure is needed to tell a
    #: false denominator. A line without « sur M » keeps the reading of the
    #: count alone — whether its absence fails is a separate call.
    stated_movement_total: Optional[int] = None
    stated_item_total: Optional[int] = None

    @property
    def movements_untreated(self) -> int:
        return self.movements_total - self.movements_treated

    @property
    def items_untreated(self) -> int:
        return self.items_total - self.items_treated

    @property
    def items_on_examined_units(self) -> int:
        # #3560 item 23c — X is what the examined movements POSITIVELY
        # carry: the unanchored bucket (Z) no longer rides along.
        return (
            self.items_total
            - self.items_on_unexamined_units
            - self.items_without_unit_anchor
        )

    @property
    def movements_count_missing_or_wrong(self) -> bool:
        return self.movements_untreated > 0 and (
            self.stated_movement_drops != self.movements_untreated
        )

    @property
    def items_count_missing_or_wrong(self) -> bool:
        return (
            self.items_measured
            and self.items_untreated > 0
            and self.stated_item_drops != self.items_untreated
        )

    @property
    def movements_total_stated_wrong(self) -> bool:
        # Not conditioned on a drop: « 0 mouvement non traité sur 9 » is a
        # statement about the nine all the same.
        return (
            self.stated_movement_total is not None
            and self.stated_movement_total != self.movements_total
        )

    @property
    def items_total_stated_wrong(self) -> bool:
        # Not gated on ``items_measured``: what is withheld from the reader
        # is the channel's treatment count. How many items were handed over
        # is read from the record.
        return (
            self.stated_item_total is not None
            and self.stated_item_total != self.items_total
        )


def _stated_pair(
    pattern: "re.Pattern[str]", prose: str
) -> Tuple[Optional[int], Optional[int]]:
    """The stated count, and the stated total when the line carries one.

    Both come from the FIRST match: the consigne teaches one line, and a
    count read on one stated line with the total of another would be a
    datum nothing wrote.
    """
    match = pattern.search(prose)
    if match is None:
        return None, None
    count: Optional[int] = None
    total: Optional[int] = None
    try:
        count = int(match.group(1))
        if match.group(2) is not None:
            total = int(match.group(2))
    except (TypeError, ValueError):  # pragma: no cover — the pattern digits only
        pass
    return count, total


def read_render_contract(
    narrative: str, evidence: Any, state: Any
) -> RenderContractReading:
    """Measure the woven act against what the prompt carried.

    Deterministic, no LLM, no JVM. ``evidence`` is the bundle
    ``build_act2_evidence`` produced for the SAME state the prompt was
    built from — the movements and bound coverage lines it holds are the
    writer's data; ``state`` supplies the review record (bound and block
    items alike, each measured on its own anchors).
    """
    prose_norm = _norm(narrative)
    prose_runs: Set[str] = set(_runs(narrative))
    movements = list(getattr(evidence, "movements", []) or [])
    untreated_themes: List[str] = []
    treated = 0
    #: The units a treated ATTACK movement's beat carries — the witness a
    #: translated item keeps when its quote shares no run with the act
    #: (#3505 binding). A NON-ATTACK movement (« soutiens », « non examinés »
    #: — the canonical themes of :func:`_theme_fallback_anchors`) is excluded:
    #: its beat states a fact about a whole population and names no single
    #: unit, so its binding witnesses nothing about one item (the replay read
    #: 29/31/38/29 of 61/63/77/66 items treated only through it; an eye check
    #: on one document found such items absent from the act).
    treated_unit_ids: Set[str] = set()
    unexamined_unit_ids: Set[str] = set()
    #: #3560 item 23c — the two buckets the X count now needs: what an
    #: examined movement (taxonomy or « soutiens ») positively carries, and
    #: what the « échantillon non enregistré » movement holds.
    examined_unit_ids: Set[str] = set()
    unregistered_sample_unit_ids: Set[str] = set()
    for movement in movements:
        theme = str(getattr(movement, "theme", "") or "")
        if _theme_is_non_examine(theme):
            # The channel's structure, whatever the treatment — the units
            # the evidence ITSELF declares unexamined (#3560 item 23b).
            for argument in getattr(movement, "arguments", []) or []:
                arg_id = str(getattr(argument, "arg_id", "") or "")
                if arg_id:
                    unexamined_unit_ids.add(arg_id)
        elif _theme_is_unregistered_sample(theme):
            for argument in getattr(movement, "arguments", []) or []:
                arg_id = str(getattr(argument, "arg_id", "") or "")
                if arg_id:
                    unregistered_sample_unit_ids.add(arg_id)
        else:
            # Taxonomy or « soutiens » — the examined movements whose units
            # anchor an item in X (#3560 item 23c: X counts positively).
            for argument in getattr(movement, "arguments", []) or []:
                arg_id = str(getattr(argument, "arg_id", "") or "")
                if arg_id:
                    examined_unit_ids.add(arg_id)
        if _movement_treated(movement, prose_norm, prose_runs):
            treated += 1
            if not _theme_fallback_anchors(theme):
                for argument in getattr(movement, "arguments", []) or []:
                    arg_id = str(getattr(argument, "arg_id", "") or "")
                    if arg_id:
                        treated_unit_ids.add(arg_id)
        else:
            untreated_themes.append(theme)
    items = _review_items(state)
    items_treated = sum(
        1
        for item in items
        if _item_treated(item, prose_norm, prose_runs, treated_unit_ids)
    )
    items_on_unexamined = sum(
        1 for item in items if str(item.get("unit_id") or "") in unexamined_unit_ids
    )
    items_without_anchor = sum(
        1
        for item in items
        if str(item.get("unit_id") or "") not in unexamined_unit_ids
        and str(item.get("unit_id") or "") not in examined_unit_ids
    )
    stated_movement_drops, stated_movement_total = _stated_pair(
        _STATED_MOVEMENT_DROPS_RE, narrative
    )
    stated_item_drops, stated_item_total = _stated_pair(
        _STATED_ITEM_DROPS_RE, narrative
    )
    return RenderContractReading(
        movements_total=len(movements),
        movements_treated=treated,
        untreated_movement_themes=tuple(untreated_themes),
        items_total=len(items),
        items_treated=items_treated,
        items_measured=COVERAGE_ITEM_MEASURE_PROVEN,
        items_on_unexamined_units=items_on_unexamined,
        items_without_unit_anchor=items_without_anchor,
        stated_movement_drops=stated_movement_drops,
        stated_item_drops=stated_item_drops,
        stated_movement_total=stated_movement_total,
        stated_item_total=stated_item_total,
    )


def check_render_contract(reading: RenderContractReading) -> GateVerdict:
    """Post-weave guarantee: a drop that is neither treated nor counted.

    FAIL exactly on the issue's condition — an item is missing AND the
    stated count is missing or wrong — and on a stated total that disagrees
    with the total handed over, drop or no drop. Silent PASS otherwise: a
    counted drop is a measured choice, not a defect (the ask-4 split).
    """
    if not (
        reading.movements_count_missing_or_wrong
        or reading.items_count_missing_or_wrong
        or reading.movements_total_stated_wrong
        or reading.items_total_stated_wrong
    ):
        return GateVerdict(band="PASS", reasons=[])
    reasons: List[str] = []
    if reading.movements_count_missing_or_wrong:
        stated = (
            str(reading.stated_movement_drops)
            if reading.stated_movement_drops is not None
            else "aucun"
        )
        # #3560 follow-up — ``accord`` already carries the count; a leading
        # number doubled it (« 1 1 mouvement absent », measured on the c11
        # and c12 panel archives).
        reasons.append(
            f"{accord(reading.movements_untreated, 'mouvement absent', 'mouvements absents')} "
            f"du récit sur {reading.movements_total} remis, compte du rédacteur : "
            f"{stated} (#3560)"
        )
    if reading.movements_total_stated_wrong:
        # #3560 (01/12) — the line's other number. Both totals are named:
        # the one the reader read, and the one the prompt carried.
        reasons.append(
            f"total du rédacteur : {reading.stated_movement_total}, "
            f"{accord(reading.movements_total, 'mouvement remis', 'mouvements remis')} "
            "(#3560)"
        )
    if reading.items_count_missing_or_wrong:
        stated = (
            str(reading.stated_item_drops)
            if reading.stated_item_drops is not None
            else "aucun"
        )
        reasons.append(
            f"{accord(reading.items_untreated, 'constat de couverture non repris', 'constats de couverture non repris')} "
            f"sur {reading.items_total}, compte du rédacteur : {stated} (#3560)"
        )
    if reading.items_total_stated_wrong:
        reasons.append(
            f"total du rédacteur : {reading.stated_item_total}, "
            f"{accord(reading.items_total, 'constat de couverture remis', 'constats de couverture remis')} "
            "(#3560)"
        )
    return GateVerdict(band="FAIL", reasons=reasons)


def render_count_line(reading: RenderContractReading) -> str:
    """The producer's stated count — the first-reading note's counted form.

    Empty when every PROVEN channel is clean (all treated, or counted by the
    writer's own exact line — its count, and its total when it states one).
    Only the channels the writer left uncounted, or counted over a wrong
    total, AND whose measure is proven are stated: the line adds what is
    missing, never a second opinion on what the prose already counts. An
    unmeasured channel is never counted here — a number the measure cannot
    witness is a false statement to the reader; the motif records it instead.
    """
    clauses: List[str] = []
    if reading.movements_count_missing_or_wrong or reading.movements_total_stated_wrong:
        clauses.append(
            f"{accord(reading.movements_total, 'mouvement remis au rédacteur', 'mouvements remis au rédacteur')}, "
            f"{accord(reading.movements_treated, 'traité ici', 'traités ici')}"
        )
    if reading.items_count_missing_or_wrong or (
        reading.items_measured and reading.items_total_stated_wrong
    ):
        clauses.append(
            f"{accord(reading.items_total, 'constat de couverture remis au rédacteur', 'constats de couverture remis au rédacteur')}, "
            f"{accord(reading.items_treated, 'repris ici', 'repris ici')}"
        )
    if not clauses:
        return ""
    return f"(Compte du récit : {' ; '.join(clauses)}.)"


def render_contract_motif(reading: RenderContractReading) -> str:
    """The motive recorded in the act's ``degraded`` map — empty when clean.

    Act, counts and what the pipeline did — never a quote of the prose
    (#3249): ``restitution_acts_degraded`` is a closed producer vocabulary
    and the anchors themselves stay out of it. A channel whose measure is
    not proven is recorded as measured-not-counted, so the auditor sees the
    withheld count without the reader being told a number nothing backs. A
    stated total that disagrees with the total handed over is recorded on
    both channels alike: that number is read from the record, not measured.
    """
    parts: List[str] = []
    if reading.movements_count_missing_or_wrong:
        stated = (
            f", compte lu : {reading.stated_movement_drops}"
            if reading.stated_movement_drops is not None
            else ""
        )
        parts.append(
            f"{accord(reading.movements_untreated, 'mouvement absent', 'mouvements absents')} "
            f"du récit sur {reading.movements_total} remis sans compte exact du "
            f"rédacteur{stated}"
        )
    if reading.movements_total_stated_wrong:
        parts.append(
            f"total du rédacteur : {reading.stated_movement_total} pour "
            f"{accord(reading.movements_total, 'mouvement remis', 'mouvements remis')}"
        )
    if reading.items_count_missing_or_wrong:
        stated = (
            f", compte lu : {reading.stated_item_drops}"
            if reading.stated_item_drops is not None
            else ""
        )
        parts.append(
            f"{accord(reading.items_untreated, 'constat de couverture non repris', 'constats de couverture non repris')} "
            f"sur {reading.items_total}{stated}"
        )
    if reading.items_total_stated_wrong:
        parts.append(
            f"total du rédacteur : {reading.stated_item_total} pour "
            f"{accord(reading.items_total, 'constat de couverture remis', 'constats de couverture remis')}"
        )
    if not reading.items_measured and reading.items_total:
        # #3560 item 23b — the split is deterministic (the evidence's own
        # structure) even though the channel's treatment is not measurable:
        # the motif states the répartition, still no count of the treated.
        # #3560 item 23c — the third bucket, stated only when positive: an
        # empty bucket says nothing, and the zero case keeps the exact
        # two-number form item 23b froze (snapshot test).
        without_anchor = (
            f", {reading.items_without_unit_anchor} sans unité portée par un "
            "mouvement examiné"
            if reading.items_without_unit_anchor
            else ""
        )
        parts.append(
            f"{accord(reading.items_total, 'constat de couverture remis au rédacteur', 'constats de couverture remis au rédacteur')} : "
            f"{reading.items_on_examined_units} sur unités examinées, "
            f"{reading.items_on_unexamined_units} sur unités non examinées"
            f"{without_anchor}, "
            "mesure non éprouvée sur ce canal — aucun compte énoncé"
        )
    if not parts:
        return ""
    return "Acte II : " + " ; ".join(parts) + " (#3560)"


def apply_render_contract(narrative: str, evidence: Any, state: Any) -> Tuple[str, str]:
    """Apply the contract to one woven act: the narrative, and the motif.

    The one entry point the act's builder calls, on the FINAL prose (after
    every deterministic pass and the bounded retry — the contract binds the
    text the reader receives). Returns the narrative with the producer's
    count line appended when a channel was left uncounted, and the motif
    for the ``degraded`` map (empty when the contract already held).
    """
    reading = read_render_contract(narrative, evidence, state)
    line = render_count_line(reading)
    motif = render_contract_motif(reading)
    if not line:
        return narrative, motif
    if narrative and not narrative.endswith("\n"):
        narrative = narrative + "\n"
    return narrative + line, motif
