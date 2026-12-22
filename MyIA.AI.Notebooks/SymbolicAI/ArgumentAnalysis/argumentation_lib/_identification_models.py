#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/plugins/identification_models.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5; supersedes ecfd9b9c (2026-09-29)).
# Upstream git blob: 6df9f626be49366c58320ecfa373e041b12e9e82.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# Verbatim integrity: file content below this header is identical to the
# upstream source at the cited commit (LF line ends). No CoursIA modification.
"""Pydantic models for structured fallacy identification output."""

import math
from typing import Any, Dict, List, Optional, Tuple

from pydantic import BaseModel, Field, model_serializer

from argumentation_analysis.core.fallacy_attribution import (  # #3754
    move_author_label_rule_fr,
    move_author_value_definitions_fr,
)

#: Scores of the lexical levels a model may name instead of a number. The
#: contract the leaf prompt states is a number (#2746); a level is read
#: anyway, here and nowhere else.
CONFIDENCE_LEVELS = {"high": 0.9, "medium": 0.7, "low": 0.4}


def _states_no_confidence(raw: object, omitted: object) -> bool:
    """Whether ``raw`` is what the caller's wire carries when the model stated
    no confidence at all (``omitted``, see ``read_confidence``).

    A JSON reply without the key reads ``None``. A tool call without the
    argument reads ``""``, the signature's default, blank spaces included. On
    the descent an explicit ``null`` is something the model stated, and on a
    reply so is an empty string: neither is an omission.
    """
    if omitted is None:
        return raw is None
    return isinstance(raw, str) and not raw.strip()


def read_confidence(
    raw: object, *, omitted: object = None
) -> Tuple[Optional[float], str]:
    """The one reading of a confidence the model stated (#3776).

    Returns ``(value, reason)`` and never raises: a detection must not be
    lost on the shape of its confidence.

    - ``value`` is a finite number in ``[0, 1]``, or ``None``. A finite number
      outside the range is clamped to the nearer bound, as the descent has
      read it since #3034. A numeric string (``"0.8"``, ``"0,8"``) and a
      level of ``CONFIDENCE_LEVELS`` are numbers. ``None`` for everything
      that gives no number: a word, a boolean (``True`` is not 1.0, #3015),
      ``NaN`` and the infinities.
    - ``reason`` is ``""`` for a faithful read, ``"omise"`` when ``raw`` is
      ``omitted``, and ``"illisible"`` for any other input that gives no
      number. The two names are the appendix's reason classes
      (``confidence_note_reason``); each path words its own note from them.

    The descent (``exploration_plugin._confidence_score``), the parsed
    one-shot reply and every state writer go through this function: one rule
    per value, so two paths cannot disagree again.

    ``omitted`` is the value the caller's wire carries when the model stated
    no confidence: ``None`` for a JSON reply (the default), ``""`` for the
    descent's tool call.
    """
    if _states_no_confidence(raw, omitted):
        return None, "omise"
    value: Optional[float]
    if isinstance(raw, bool):
        value = None
    elif isinstance(raw, (int, float)):
        try:
            value = float(raw)
        except OverflowError:  # an integer too large for a float
            value = None
    elif isinstance(raw, str):
        text = raw.strip()
        level = CONFIDENCE_LEVELS.get(text.lower())
        if level is not None:
            return level, ""
        try:
            value = float(text.replace(",", "."))
        except ValueError:
            value = None
    else:
        value = None
    if value is None or math.isnan(value) or math.isinf(value):
        return None, "illisible"
    return min(max(value, 0.0), 1.0), ""


def reply_type_name(raw: object) -> str:
    """The name of the type a reply value carried, for a note (#3789).

    French, like the reason classes of ``confidence_note_reason``, so the
    appendix counts one vocabulary. A boolean is named before an integer is
    tested: ``True`` is an ``int`` in Python and never a number here (#3015).
    The name describes the shape received. The value itself is model output
    and is never copied into a note (#1019).
    """
    if raw is None:
        return "null"
    if isinstance(raw, bool):
        return "booléen"
    if isinstance(raw, int):
        return "entier"
    if isinstance(raw, float):
        return "nombre"
    if isinstance(raw, dict):
        return "objet"
    if isinstance(raw, (list, tuple)):
        return "liste"
    return type(raw).__name__


def read_reply_text(raw: object, *, integer_is_text: bool = False) -> Tuple[str, str]:
    """The one reading of a reply field whose contract is text (#3789).

    Returns ``(text, received)`` and never raises: a detection must not be
    lost on the type of one field (#3776's rule, value by value).

    - a string is faithful: ``(raw, "")``;
    - an integer — never a boolean — becomes its decimal string when
      ``integer_is_text`` says the field admits one (``taxonomy_pk``: ``9``
      reads ``"9"``, which is faithful), and is refused otherwise;
    - every other value, an explicit ``null`` included, reads
      ``("", <the name of its type>)``: the field empties and ``received``
      says why, so a reader does not mistake an emptied field for an omission.

    The caller decides what a refused value means for its field — the
    explanation empties, the label files nothing. The reading is shared so
    two fields cannot word the same refusal differently, and no path calls
    ``str()`` on a value that is not text: that would invent prose (#1019).
    """
    if isinstance(raw, str):
        return raw, ""
    if integer_is_text and isinstance(raw, int) and not isinstance(raw, bool):
        return str(raw), ""
    return "", reply_type_name(raw)


def unreadable_reply_fields(raw: object) -> Dict[str, str]:
    """The ``unreadable_fields`` note a detection carries, or ``{}`` (#3789).

    Field name → type received, both text, and nothing else. Any other shape
    found under that key is an absence, never a note: a note is a name for
    what was received, and one that quoted a value would put model output on
    a reader's surface (#1019). The state writer and the appendix both read
    through this — one rule, so the two cannot count differently.
    """
    if not isinstance(raw, dict):
        return {}
    return {
        field: received
        for field, received in raw.items()
        if isinstance(field, str) and field and isinstance(received, str) and received
    }


def fallacy_measured_fields(
    fallacy: Dict[str, Any],
) -> Tuple[Optional[float], Optional[str]]:
    """Extract the measured (confidence, problematic_quote) pair from a detection.

    One rule for every lane (#3011 rework, R1083; #3029 moved it here so the
    plugin layer can apply it too — plugins cannot import orchestration).
    The pipeline writer (``_write_hierarchical_fallacy_to_state``), the
    conversational lane's parent-harness loop and the one-shot plugin parse
    all call this helper — no second copy of the extraction, so the lanes
    cannot disagree on which detections are filterable downstream.

    - the confidence is read by ``read_confidence`` (#3776): a finite number
      in ``[0, 1]``, clamped when the stated number lies outside, and a
      number stated as a string or as a level is read too. Anything else
      stores ``None`` — an unmeasured confidence is not 0.0 (#1019), a
      boolean flag is not a measurement (#3015: ``True`` is not 1.0), and a
      ``NaN`` or an infinity is not a number. This helper names no reason:
      the note is the producer's (``exploration_plugin._confidence_score``,
      ``fallacy_workflow_plugin._confidence_note``);
    - the quote returns ``None`` when absent or empty (``add_fallacy`` drops
      an empty one), so one rule covers both lanes.
    """
    confidence, _reason = read_confidence(fallacy.get("confidence"))
    return confidence, fallacy.get("problematic_quote") or None


def confidence_note_reason(note: str) -> str:
    """Classify a ``confidence_note`` into its reason class (#3054).

    ``_confidence_score`` (#3034) produces two note shapes — the omitted
    argument (``"confidence absente ..."``) and the unreadable input
    (``"unreadable confidence ..."``). The parsed one-shot path (#3771) writes
    the same two reasons in CoursIA's wording, one vocabulary for the two
    projects: ``"confidence absente de la reponse du modele"`` and
    ``"confidence illisible dans la reponse du modele : ..."``. The appendix
    counts unmeasured detections by these classes; an empty note (a producer
    that emits none, e.g. the neural one-shot) is counted as such, never
    guessed — the class is a name for the note, not an inference beyond it
    (#1019).
    """
    text = (note or "").strip().lower()
    if not text:
        return "raison non fournie"
    if text.startswith("confidence absente"):
        return "omise"
    if text.startswith("unreadable confidence"):
        return "illisible"
    if text.startswith("confidence illisible"):
        return "illisible"
    return "autre"


def confidence_outranks(new: Optional[float], incumbent: Optional[float]) -> bool:
    """None-safe confidence ordering for every dedup comparator (#3029).

    A detection's confidence is Optional once ``fallacy_measured_fields``
    extracts it: ``None`` means the model's reply carried no usable number,
    and a bare ``new > incumbent`` crashes on None. The ordering is the one
    the comparators always had, extended by one rule: a measured detection
    outranks an unmeasured one; between two unmeasured (or two equal)
    entries the incumbent stays — no invented tiebreak.

    Lives here (not in orchestration) because both layers compare: the
    plugin's gather-phase dedup and the pipeline's merges — one rule, no
    copies.
    """
    if new is None:
        return False
    if incumbent is None:
        return True
    return new > incumbent


def confidence_sort_key(confidence: Optional[float]) -> Tuple[bool, float]:
    """None-safe ordering KEY, same rule as ``confidence_outranks`` (#3453).

    Sorted with ``reverse=True``: measured confidences first, descending;
    unmeasured (``None``) after every measured one. Between unmeasured
    entries the key is equal, so a stable sort keeps their order — no
    invented tiebreak. A bare ``key=lambda f: f.confidence`` raised
    ``TypeError`` on the first None and dropped every confirmation of the
    descent that sorted it.
    """
    if confidence is None:
        return (False, 0.0)
    return (True, float(confidence))


class IdentifiedFallacy(BaseModel):
    """Structured result from hierarchical taxonomy-guided fallacy detection."""

    fallacy_type: str = Field(
        ..., description="The exact name of the identified fallacy from the taxonomy"
    )
    taxonomy_pk: str = Field(
        ..., description="The PK (primary key) of the fallacy in the taxonomy"
    )
    taxonomy_path: str = Field(
        default="", description="The full dot-separated path through the taxonomy"
    )
    explanation: str = Field(
        ..., description="Why this fallacy applies to the analyzed text"
    )
    problematic_quote: str = Field(
        default="",
        description="The exact quote from the text that exhibits the fallacy",
    )
    confidence: Optional[float] = Field(
        default=None,
        ge=0.0,
        le=1.0,
        description=(
            "Measured confidence score (0.0 to 1.0), or None when the model's "
            "reply carried no usable number — None and 0.0 stay distinct "
            "(#1019 family, #3029)"
        ),
    )
    confidence_note: str = Field(
        default="",
        description=(
            "Why the confidence is None, when it is (the rejected input, or "
            "the omitted argument) — empty for a faithful read. The note is "
            "the degradation's name: it travels with the detection so no "
            "reader mistakes an unmeasured confidence for a low one (#3029)"
        ),
    )
    navigation_trace: List[str] = Field(
        default_factory=list,
        description="List of taxonomy node PKs visited during iterative deepening",
    )
    family: str = Field(
        default="",
        description="The CSV 'Famille' column value (one of the 7 French families)",
    )
    depth: Optional[int] = Field(
        default=None,
        description=(
            "Taxonomy depth of the confirmed node. None = not measured "
            "(one-shot regime, where no descent happened)"
        ),
    )
    # #3180 — WHOSE move the fallacy is. The record had no such field, so
    # attribution was implicit through the target argument: a tu quoque the
    # detector located in REPORTED speech (the opponent's move, which the
    # speaker denounces) was attributed to the speaker on every surface. The
    # detector can tell the difference — it wrote it in its justification —
    # but free text has no readers. Empty = not stated: readers keep the
    # speaker attribution then, and never invent a reported party.
    # #3754 — the description READS the table (#3429/#3390): it had kept the
    # reading #3429 retired and the label example #3429 assigns to the
    # speaker. These descriptions are not model-read (measured: no schema
    # export and no ``model_fields`` read in this package), so their reader is
    # the developer looking at the model.
    move_author: str = Field(
        default="",
        description=(
            "Whose move the fallacy is (MOVE_AUTHOR_DEFINITIONS_FR, the one "
            "definition): "
            + move_author_value_definitions_fr()
            + " Empty = the reply did not say."
        ),
    )
    move_author_label: str = Field(
        default="",
        description=(move_author_label_rule_fr() + " Empty = the reply did not say."),
    )
    # #3391 — the proportionality test the emotion / loyalty / flag family
    # carries. 'disproportionate' = the appeal drives past what the text
    # itself states, and the flag stands; 'proportionate' = legitimate in its
    # register, which the descent records as its own outcome instead of a
    # fallacy (so the value never rides a confirmed detection there — it is
    # documented here because the one-shot path returns it the same way).
    # Empty = not in the register family, or not tested: readers print the
    # ABSENCE rather than assume a test happened.
    register_test: str = Field(
        default="",
        description=(
            "'disproportionate' when the appeal outruns what the text states "
            "(the flag stands); 'proportionate' when it stays within (the "
            "register verdict, recorded on the branch outcome, not as a "
            "fallacy); empty when not in the register family or not tested"
        ),
    )
    # #3789 — the reply fields the model stated in a type the contract does
    # not ask for, each mapped to the type received
    # (``{"explanation": "objet"}``). #3776's rule, value by value: a
    # detection is not lost on the type of one field — the field degrades
    # and the note travels, so no reader takes an emptied explanation for an
    # omission (the #3029 rule, on the other fields). The VALUE is never
    # copied: it is model output, and a ``str()`` of an object would invent
    # prose (#1019). Left out of the dump when empty (the serializer below),
    # so a reply that was all text serialises exactly as it did before.
    unreadable_fields: Dict[str, str] = Field(
        default_factory=dict,
        description=(
            "Reply fields the model stated in a type the contract does not "
            "ask for, by field name, each mapped to the type received "
            "(e.g. {'explanation': 'objet'}); left out of the dump when every "
            "field was text (#3789)"
        ),
    )

    @model_serializer(mode="wrap")
    def _omit_empty_unreadable_fields(self, handler: Any) -> Any:
        """Leave ``unreadable_fields`` out of the dump when it is empty (#3789).

        A reply that was all text has nothing to say there, and a key reading
        ``{}`` on every detection would be noise. ``Field(exclude_if=...)``
        says this in one argument, but the machine env ``projet-is`` of this
        seat carries pydantic 2.11.7, whose ``Field`` silently ignores that
        argument (measured 03/12: the import passes and an empty value is
        dumped anyway) — the lock's 2.13.5 omits it. Two envs, two dumps of
        one model. The wrap serializer is the same contract on every
        pydantic v2.
        """
        data = handler(self)
        if isinstance(data, dict) and not data.get("unreadable_fields"):
            data.pop("unreadable_fields", None)
        return data


class FallacyAnalysisResult(BaseModel):
    """Complete result of a fallacy analysis run."""

    fallacies: List[IdentifiedFallacy] = Field(default_factory=list)
    exploration_method: str = Field(
        default="one_shot",
        description="Detection method used: 'iterative_deepening' or 'one_shot'",
    )
    branches_explored: int = Field(
        default=0, description="Number of taxonomy branches explored"
    )
    total_iterations: int = Field(
        default=0, description="Total iterations across all branches"
    )
    # #3391 — one entry per branch: start PK, terminal action, the model's
    # reason. Carried on the MODEL result too, not only on the dict-shaped
    # early returns: the descent's named outcomes (including
    # 'legitimate_in_register') are the record that a branch was answered, and
    # a result that drops them makes every such answer indistinguishable from
    # silence.
    branch_outcomes: List[Dict[str, Any]] = Field(
        default_factory=list,
        description=(
            "Per-branch terminal action and reason, when the descent ran "
            "(empty on the one-shot path, which explores no branch)"
        ),
    )
