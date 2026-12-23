#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/plugins/fallacy_workflow_plugin.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5; supersedes ecfd9b9c (2026-09-29)).
# Upstream git blob: d216bda52e5c9f6f90e180f1936db714f089c303.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# NOT-VERBATIM, one declared adaptation (#20135): `_create_slave_kernel` sends
# `reasoning_effort="none"` for the gpt-5.6 family, which refuses function tools
# on /v1/chat/completions without it. Two sites, both marked « CoursIA #20135 »:
# the import and the call. Everything else is the upstream source. The three
# older adaptations are gone: unmeasured confidence (#29732), the taxonomy read
# as utf-8-sig and the trace file closed before its JSON is written are all
# upstream now.
"""FallacyWorkflowPlugin — hierarchical taxonomy-guided fallacy detection.

Rebuilt from commit d2fdd930 with improvements:
- Iterative deepening with double-selection pattern (confirm parent vs explore child)
- Parallel branch exploration via asyncio.gather
- One-shot fallback when iterative deepening fails
- Structured output via IdentifiedFallacy Pydantic model
- Full navigation trace for explainability

See docs/reports/issue_84_git_archaeology.md for architectural history.
"""

import asyncio
import csv
import json
import logging
import os
import re
import time
from pathlib import Path
from typing import Awaitable, Callable, Annotated, Any, Dict, List, Optional, Set, Tuple

from semantic_kernel.kernel import Kernel
from semantic_kernel.functions.kernel_function_decorator import kernel_function
from semantic_kernel.connectors.ai.open_ai import (
    OpenAIChatCompletion,
    OpenAIChatPromptExecutionSettings,
    OpenAIPromptExecutionSettings,
)
from semantic_kernel.connectors.ai.function_choice_behavior import (
    FunctionChoiceBehavior,
)
from semantic_kernel.connectors.ai.chat_completion_client_base import (
    ChatCompletionClientBase,
)
from semantic_kernel.contents import (
    ChatHistory,
    FunctionCallContent,
    FunctionResultContent,
)

from argumentation_analysis.agents.utils.taxonomy_navigator import TaxonomyNavigator
from argumentation_analysis.core.fallacy_attribution import (  # #3390
    MOVE_AUTHORS,
    PROPOSITION_TEST_NONE,  # #3784
    REGISTER_TEST_PROPORTIONATE,
    document_statement_matches,  # #3956
    is_document_guarded_family,  # #3416
    move_author_definitions_fr,  # #3747
    move_author_on_editorial_frame,  # #3741
    move_author_values,  # #3747
    normalize_document_statement,  # #3416
    normalize_move_author,  # #3747
    proposition_test_of,  # #3784
    register_test_of,
)
from argumentation_analysis.core.plaintext_destination import (
    PlaintextDestinationError,
    check_plaintext_destination,
)
from argumentation_analysis.core.reading_window import (
    DESCENT_WINDOW,
    STATUS_CENTRED_ON_QUOTE,
    STATUS_HEAD_FALLBACK,
    STATUS_SELECTED,
    WIDE_NET_WINDOW,
    WHOLE_TEXT_CALL_CAPACITY,
    WindowSelection,
    chunked_reading_offsets,
    descent_text_and_selection,
    gather_k_calls,
    head_selection,
    select_reading_head,
    selected_text,
)
from argumentation_analysis.plugins.exploration_plugin import ExplorationPlugin
from argumentation_analysis.orchestration.invoke_callables import (
    _with_phase_max_tokens,
    call_with_cap_refusal,
    flip_cap_spelling,
)
from argumentation_analysis.utils.taxonomy_local_overrides import purge_rows
from argumentation_lib._llm_settings import (  # CoursIA #20135
    apply_reasoning_none_for_function_tools,
)
from argumentation_analysis.utils.taxonomy_name_lookup import (
    index_taxonomy_nodes,
    lookup_taxonomy_name,
    node_is_named,
)
from argumentation_analysis.plugins.identification_models import (
    IdentifiedFallacy,
    FallacyAnalysisResult,
    confidence_outranks,
    confidence_sort_key,
    fallacy_measured_fields,
    read_confidence,  # #3776
    read_reply_text,  # #3789
)

logger = logging.getLogger(__name__)


#: #3784 — the abstention paragraph the per-argument prompt carries when the
#: abstention is offered (#3584), now stating the field as well as the label.
#: Named at module level, with the JSON key below, so the witness can prove
#: the document prompt is exactly this prompt WITHOUT these two fragments:
#: the document one-shot keeps its bytes, so no recorded document key moves
#: (#3416/#3428 rule).
PROPOSITION_ABSTENTION_PROMPT = (
    "If the passage holds no proposition at all - no claim, no "
    "reasoning, nothing anyone asserts (a stage direction, a scene "
    "line, a speaker tag, an audience reaction standing alone, a "
    "timestamp, a bare context note) - answer "
    '{"proposition_test": "none", "fallacy_name": "none", "taxonomy_pk": "", '
    '"explanation": "why the passage holds no proposition", '
    '"confidence": 0.0}. Such an answer records NO fallacy. Whenever the '
    'passage does hold a proposition, the same field reads "present".\n'
)

#: #3784 — the key the per-argument template gains; "" leaves the template
#: byte-identical for the document one-shot.
PROPOSITION_TEST_JSON_KEY = ', "proposition_test": "present|none"'


def proposition_test_fragments() -> Tuple[str, str]:
    """The two fragments the abstention flag inserts, in prompt order (#3784).

    Exposed so the byte-identity witness removes exactly these from the
    per-argument prompt and compares with the document prompt: the flag must
    add these two strings and nothing else.
    """
    return (PROPOSITION_ABSTENTION_PROMPT, PROPOSITION_TEST_JSON_KEY)


def no_proposition_outcome(reason: Any) -> Dict[str, Any]:
    """The abstention envelope (#3584), built once for its two readings.

    #3784 — the four spellings of a recorded reply and the stated
    ``proposition_test`` field return the SAME envelope: a chunk's verdict
    about the text must not change shape with the route that read it, and
    the pooling below already knows this one.

    ``reason`` is model output and is read by ``read_reply_text`` like every
    other reply field (#3789): a non-text value empties the reason instead
    of raising inside ``json.dumps`` — the verdict stands, because the field
    stated it, not the explanation.
    """
    text, _unreadable = read_reply_text(reason)
    return {
        "kind": "no_proposition",
        "fallacy": None,
        "json": json.dumps(
            {
                "fallacies": [],
                "exploration_method": "one_shot_no_proposition",
                "no_proposition_reason": text,
            },
            ensure_ascii=False,
        ),
    }


def _move_author_pair(payload: Dict[str, object]) -> Tuple[str, str]:
    """#3180 — whose move the fallacy is, read one way at every detection site.

    The closed vocabulary of ``fallacy_attribution.MOVE_AUTHORS`` (``speaker``,
    ``reported``, and #3390's ``character`` / ``audience``, #3741's
    ``editorial``) is the only measurement. Silence and any other value stay
    absent — ``("", "")``, never a party invented on the fly, and never a
    label without an author (#1019). The state writer applies the same rule
    again.
    """
    author = str(payload.get("move_author") or "").strip()
    if author not in MOVE_AUTHORS:
        return "", ""
    return author, str(payload.get("move_author_label") or "").strip()


def _move_author_pair_on_frame(
    payload: Dict[str, object], frame: Dict[str, str]
) -> Tuple[str, str]:
    """#3741 — the pair of a detection confirmed on a frame, read on that frame.

    The answer is the model's (#3180); the frame decides what its silence and
    its ``speaker`` mean. On an EDITORIAL frame the unstated author is the
    note's, never the speaker's — ``move_author_on_editorial_frame`` carries
    the rule and its measures. No editorial part ⇒ the pair is byte-identical
    to ``_move_author_pair`` (every other frame, every no-frame walk).
    """
    author, label = _move_author_pair(payload)
    if not frame.get("editorial_annotation"):
        return author, label
    return move_author_on_editorial_frame(author, label)


def _confidence_note(reply: Dict[str, Any]) -> str:
    """Name why a reply's confidence is None (#3771).

    CoursIA's rule, note for note (``_confidence_note`` in its port of this
    plugin, at ``0954560316``): the two projects keep one reason vocabulary,
    so the appendix's reason classes read the same notes on both sides.

    Empty when the reply carries a usable number; otherwise the rejected
    input is named, never replaced by a number.

    #3776 — the reading is ``read_confidence``, the one the descent goes
    through; only this path's wording lives here.
    """
    raw = reply.get("confidence")
    _, reason = read_confidence(raw)
    if not reason:
        return ""
    if reason == "omise":
        return "confidence absente de la reponse du modele"
    return f"confidence illisible dans la reponse du modele : {raw!r}"


# The wide-net window is WIDE_NET_WINDOW, imported from the shared #1737
# module — #2915 moved it there: five off-pipeline readers (#2914) meant
# the same bound, and a copy of a constant drifts (#2913's lesson,
# reopened across modules, closed again).


#: #3416 — how many of the document's own sentences a prompt carries beside
#: the unit under analysis. Three is enough for the concession and the two
#: lines around it, and it keeps the prompt bounded on a document that makes
#: many concessions.
DOCUMENT_STATEMENTS_IN_PROMPT = 3


def _document_statement_lines(statements: Any) -> List[str]:
    """The verbatim statements to carry, deduplicated and bounded (#3416).

    One normaliser for every prompt site, so the leaf, the navigation and the
    one-shot fallback carry the SAME list — a document must not get a
    different contract because the descent took another path. Accepts the
    producers' record (``{"quote": ...}``) and plain strings alike, so a
    caller can hand over ``document_statements_for_unit``'s output as is.
    """
    seen: Set[str] = set()
    kept: List[str] = []
    for entry in statements or ():
        if isinstance(entry, dict):
            text = normalize_document_statement(entry.get("quote"))
        else:
            text = normalize_document_statement(entry)
        if not text or text in seen:
            continue
        seen.add(text)
        kept.append(text)
        if len(kept) >= DOCUMENT_STATEMENTS_IN_PROMPT:
            break
    return kept


def _document_statement_block(lines: List[str]) -> str:
    """The prompt block that carries the document's own words (#3416).

    Empty string with no line — the caller then emits the pre-#3416 prompt
    byte for byte.
    """
    if not lines:
        return ""
    return (
        "\nTHE DOCUMENT ITSELF SAYS, about this claim (verbatim, from "
        "outside the unit above):\n" + "\n".join(f"- « {q} »" for q in lines) + "\n"
    )


def _document_caveat_instruction() -> str:
    """The guarded-family instruction, injected only when statements ride.

    It names no family beyond the two the predicate covers, so a node outside
    them is asked nothing new (anti-pendulum), and it states the absent case
    explicitly: a document that says nothing about the claim is no evidence
    either way, so the confirmation stands on the text as before.
    """
    return (
        "DOCUMENT CAVEAT — a node naming circular reasoning or hasty "
        "generalisation presupposes that the document says nothing "
        "more about this claim. Before confirming such a node, read "
        "what the document itself says above. When it states the very "
        "limitation the attribution would read as missing — a "
        "concession, a scope, the missing premise — the attribution "
        "is refuted: pass matches=false, cite the document's own "
        "words in document_statement, and say in justification what "
        "that statement settles. When the document says nothing "
        "about the claim, the confirmation stands on the text as "
        "before — an absent statement is no evidence either way.\n"
    )


def _document_frame_parts(frame: Any) -> Dict[str, str]:
    """#3428 — the frame's verbatim parts, normalised once for every site.

    Accepts the producer's record (``{"before": ..., "after": ...,
    "source_quote": ..., "speaker": ..., "next_speaker": ...}``) and keeps
    only the non-blank parts, so the leaf, the navigation and the one-shot
    fallback carry the SAME frame — a unit must not get a different window
    because the descent took another path. The two tag parts (#3557) ride
    under the same rule: present when the producer's tag rule fired, absent
    when it did not. Anything else (None, a blank record) is ``{}``, and
    every prompt is then byte-identical to the pre-#3428 one.

    #3747 — ``stated_author`` rides the same record and is NOT a verbatim
    part: it is the extraction pass's READING of the unit (whose move it
    is), and it travels on this record because every per-unit site
    normalises the frame through here. The closed vocabulary gates it
    (:func:`normalize_move_author`): a value outside it is nothing stated,
    and the prompts do not move.
    """
    if not isinstance(frame, dict):
        return {}
    parts: Dict[str, str] = {}
    for key in (
        "before",
        "after",
        "source_quote",
        "speaker",
        "next_speaker",
        "editorial_annotation",
    ):
        text = str(frame.get(key) or "").strip()
        if text:
            parts[key] = text
    stated = normalize_move_author(frame.get("stated_author"))
    if stated:
        parts["stated_author"] = stated
    return parts


def _document_frame_block(parts: Dict[str, str]) -> str:
    """The prompt block that carries the document's frame around the unit.

    Empty string with no part — the caller then emits the pre-#3428 prompt
    byte for byte.
    """
    lines = []
    if parts.get("editorial_annotation"):
        lines.append(f"- {parts['editorial_annotation']}")
    if parts.get("before"):
        lines.append(f"- before the unit: « {parts['before']} »")
    if parts.get("after"):
        lines.append(f"- after the unit: « {parts['after']} »")
    if parts.get("source_quote"):
        lines.append(
            "- the document's own words where this unit was extracted "
            f"(the unit restates them): « {parts['source_quote']} »"
        )
    if parts.get("speaker"):
        lines.append(
            "- the speaker tag of the turn this unit belongs to: "
            f"« {parts['speaker']} »"
        )
    if parts.get("next_speaker"):
        lines.append(
            "- the speaker tag of the turn that follows: "
            f"« {parts['next_speaker']} »"
        )
    if not lines:
        return ""
    return (
        "\nTHE DOCUMENT AROUND THIS UNIT (verbatim, the sentences that "
        "frame it in the document):\n" + "\n".join(lines) + "\n"
    )


#: #3557 — the attribution case of the as-stated instruction, appended
#: ONLY when the frame carries a speaker tag: a document no tag rule
#: fires on keeps the pre-#3557 instruction byte for byte (#3416).
_SPEAKER_ATTRIBUTION_INSTRUCTION = (
    "SPEAKER ATTRIBUTION — the frame names the speaker tag of the turn "
    "this unit belongs to, and of the turn that follows when it is "
    "carried. Before confirming a node whose claim is someone's saying, "
    "thinking or doing, settle from the frame who speaks the unit — and, "
    "when the unit itself names the party it addresses, who that party "
    "is: a reply the document gives to one character is not the other "
    "character's words. A fallacy whose confirmation needs to know who "
    "speaks, or who is addressed, cannot be confirmed without the frame "
    "saying so — an accusation read on the wrong speaker is refuted: "
    "pass matches=false and name the attribution in the justification "
    "(who the frame gives the words to), or answer that the node does "
    "not match. A real fallacy on another party's move stays a fallacy, "
    "attributed to its speaker.\n"
)


#: #3741 — the premise case of the frame, appended ONLY when the frame
#: carries a ``before`` part. Measured: the walk is not context-blind (the
#: ``before`` line rides on 279 to 286 of ~290 resolved findings per cycle),
#: and on the documented row it carried the premise itself while the finding
#: said the cited passage gave none. The defect was the SCOPE of that claim.
_PREMISE_IN_FRAME_INSTRUCTION = (
    "PREMISE IN THE FRAME — the frame carries, verbatim, the text BEFORE "
    "this unit. A unit is a passage cut out of a document, not a document. "
    "Before confirming a node that says the claim comes with no premise, no "
    "support, no reason or no evidence (a missing-premise family), read the "
    "before part: when it supplies the premise the claim needs, the finding "
    "is false of the document, because the premise is in scope. Then answer "
    "that the node does not match, or confirm a node that is true of what "
    "the passage and its frame actually say. The absence you may report is "
    "the absence in the passage you were given, never an absence in the "
    "document.\n"
)

#: #3741 — the editorial case, appended ONLY when the unit sits inside a
#: bracketed note of the document. Measured (cycle 22): the nearest speaker
#: tag is the apparatus's, so an attribution built on it is false. The
#: vocabulary's ``editorial`` value (#3741) is how the note is NAMED — the
#: closed menu could not carry « name it as one » before it existed — and the
#: second sentence keeps what the states measured right: the note's QUOTED
#: slogans were filed as the quoted party's (``character`` / ``reported``
#: with its label), and they stay that party's.
_EDITORIAL_ANNOTATION_INSTRUCTION = (
    "EDITORIAL ANNOTATION — this unit sits inside a bracketed note of the "
    "document, in the editor's or translator's voice: a description of the "
    "text, not a participant's utterance, and no speaker tag of the debate "
    "governs it. A move DESCRIBED there is not a move MADE in the argument: "
    "do not confirm a node whose claim is that a participant said, thought "
    "or did what the note describes, and do not attribute the note to any "
    "speaker of the debate. A fallacy the note commits in its OWN voice (a "
    "misleading description of the text, a false claim about it) stays "
    "judgeable — judge it as a note, and name it as one: "
    "move_author='editorial'. Words the note QUOTES from a participant are "
    "that participant's, not the note's own: keep their author.\n"
)


def _frame_instruction(parts: Optional[Dict[str, str]] = None) -> str:
    """#3428 — judge the claim as the document states it, not as a bare
    assertion. Injected only when a frame rides, and it names no family:
    the four measured misreads span the taxonomy (an amalgam, a modality,
    a dilemma's structure, a conditional), so the reading rule is the same
    for every node. The absent case is stated: a frame that settles nothing
    leaves the judgment as it was.

    #3557 — the attribution case rides the same channel, appended only
    when the frame carries a speaker tag (``parts``): with no tag, the
    instruction is the pre-#3557 string byte for byte.

    #3741 — two more cases ride the same channel, each on the part that
    motivates it: the premise case on a ``before`` part, the editorial case
    on an ``editorial_annotation`` part. A frame carrying neither keeps the
    pre-#3741 instruction byte for byte.
    """
    base = (
        "AS-STATED JUDGMENT — judge the claim AS THE DOCUMENT STATES IT, "
        "using the frame above with the unit. Before confirming, settle "
        "from the frame: the claim's modality (can, must, would — a "
        "possibility is not a mechanism), a conditional or "
        "counterfactual frame (a hypothesis is not an assertion), irony "
        "(a statement made to be refused is not an insinuation), and the "
        "antecedent a pronoun or a nickname carries (who did what). A "
        "fallacy that needs the claim to be categorical — an accusation, "
        "a closed dilemma, a suggested association, a mechanical "
        "repetition — cannot be confirmed on a modal or conditional "
        "claim without saying so: name the modality or the frame in the "
        "justification, or answer that the node does not match. A real "
        "fallacy on a modal claim stays a fallacy, stated with its "
        "modality; a frame that settles nothing changes nothing.\n"
    )
    parts = parts or {}
    text = base
    if parts.get("before"):
        text += _PREMISE_IN_FRAME_INSTRUCTION
    if parts.get("editorial_annotation"):
        text += _EDITORIAL_ANNOTATION_INSTRUCTION
    if parts.get("speaker") or parts.get("next_speaker"):
        text += _SPEAKER_ATTRIBUTION_INSTRUCTION
    return text


#: #3747 — the stated-author instruction, appended ONLY when the unit's
#: author was handed (``stated_author`` on the frame record). Measured on
#: cycle 25: the extractor was right on 20 of 21 records by eye, and on
#: those 20 the walk stored another author. The block hands the extraction's
#: reading; this keeps the walk's right to answer another author — the
#: extraction is a reading too (anti-pendule) — and says that a
#: disagreement is kept on the record as one.
_STATED_AUTHOR_INSTRUCTION = (
    "STATED AUTHOR — the extraction pass read this unit as the move of the "
    "author named above. That is one reading of the document, not a ruling: "
    "judge whose move it is, from the unit and the frame, and state the "
    "move_author you find. When it differs, say so in the justification — "
    "the words that make the move another party's — and name that party in "
    "move_author_label when a party is named. A disagreement is not an "
    "error: it is kept on the record as one.\n"
)


def _stated_author_block(parts: Dict[str, str]) -> str:
    """#3747 — the prompt block that hands the unit's stated author.

    Empty string when none was stated — the caller then emits the pre-#3747
    prompt byte for byte. A block of its own: the frame's block is headed
    « verbatim », and the stated author is the extraction's reading, not
    the document's word.
    """
    stated = parts.get("stated_author", "")
    if not stated:
        return ""
    return (
        "\nTHE UNIT'S STATED AUTHOR:\n"
        "- the extraction pass read this unit as the move of: "
        f"move_author='{stated}'\n"
    )


def _stated_author_instruction(parts: Dict[str, str]) -> str:
    """#3747 — the stated author's instruction, only when the author rides."""
    return _STATED_AUTHOR_INSTRUCTION if parts.get("stated_author") else ""


#: #3961 — the unit's own trailing ``[quote: "…"]``. The state writer stores
#: every extracted unit as ``{text} [quote: "{quote[:100]}"]``
#: (``orchestration/state_writers.py``): the tail is the pipeline's own copy
#: of the document's words at that place — the same words the frame already
#: hands over as « the document's own words where this unit was extracted ».
#: Measured on cycle 25: 21 records store ``reported`` on a unit whose
#: extraction states ``speaker``; read by eye against their documents, the
#: extractor is right on 20, and on 9 of them the stored justification reads
#: the tail as words quoted from a third party.
#:
#: #3978 told the per-unit asks what the tail was (one sentence, gated on the
#: notation). #3741 (item 197) measured the residue on cycle 26: on d4
#: ``fallacy_13`` the justification still reads the SAME tail as the support
#: the speaker offered — the sentence denied a third party's quotation and
#: said nothing about the evidential role. The suppression replaces the
#: sentence: the walk reads the unit WITHOUT the notation, and the sentence
#: loses its object, so it is removed with its gate (anti-pendulum: a
#: workaround does not outlive its repair). The document pass and the
#: anchored units carry no notation; their prompts move not at all.
#:
#: The writer's tail, at the very end of the stored unit. The first 100
#: characters of the document's quote land RAW between the marks (no escape),
#: so the match runs from the notation's opening to the LAST ``"]`` of the
#: text — and the tail must end it: a bracketed quote in the middle is not
#: this notation.
_QUOTE_TAIL_RE = re.compile(r'\[quote: ".*"\]\s*$', re.DOTALL)


def strip_quote_tail(unit_text: Any) -> str:
    """#3741 (item 197) — the stored unit without the writer's tail notation.

    The state writer appends ``[quote: "…"]`` to every extracted unit: the
    pipeline's own truncated copy of the document's words at that place.
    Handed to the walk, the copy was read as evidence (a third party's words
    before #3978, the speaker's own support after it). The frame already
    hands the document's own words where the unit was extracted, so the walk
    loses nothing: it reads the unit's text alone. Text without the notation
    is returned unchanged, byte for byte.
    """
    text = str(unit_text or "")
    if _QUOTE_TAIL_RE.search(text) is None:
        return text
    # The notation is REMOVED, not a head of the unit read: ``re.sub`` is the
    # exact operation, and a ``text[:x]`` head slice would enter the coverage
    # census as a bounded read to register (#2850) — this is not one.
    return _QUOTE_TAIL_RE.sub("", text, count=1).rstrip()


def _pool_widenet_answers(
    offsets: List[int],
    chunk_texts: List[str],
    chunk_answers: List[Optional[List[Tuple[str, str]]]],
) -> Tuple[List[str], Dict[str, str], Dict[str, int], List[Tuple[int, int]], int]:
    """#3446 item 3 — plan-order pooling over per-chunk answers, PURE.

    One definition of the pool for both exits of phase 1: distinct PKs in
    first-appearance plan order, the first-quote-wins evidence table, the
    chunk index each PK first appeared in (0-based, plan order — what
    ``dropped_by_cap`` names its drops from), the spans of the ANSWERED
    chunks, and the raw candidate count. No state is touched: the normal
    path applies the quotes, the cancelled path does not — a pass that
    never returned installs no evidence.
    """
    pks: List[str] = []
    quotes: Dict[str, str] = {}
    first_chunk: Dict[str, int] = {}
    spans: List[Tuple[int, int]] = []
    raw_count = 0
    for index, (offset, text, mapped) in enumerate(
        zip(offsets, chunk_texts, chunk_answers)
    ):
        if mapped is None:
            continue
        spans.append((offset, offset + len(text)))
        for pk, quote in mapped:
            if pk not in first_chunk:
                first_chunk[pk] = index
                pks.append(pk)
                # #3376 — first quote wins: a later candidate mapping to
                # the same PK must not overwrite where the first one was
                # actually seen.
                if quote:
                    quotes[pk] = quote
                raw_count += 1
    return pks, quotes, first_chunk, spans, raw_count


def _union_chars(spans: List[Tuple[int, int]]) -> int:
    """#2850 lot 10 — the union of the answered spans, never a sum."""
    chars = 0
    span_end = -1
    for lo, hi in sorted(spans):
        chars += max(0, hi - max(lo, span_end))
        span_end = max(span_end, hi)
    return chars


class FallacyWorkflowPlugin:
    """Plugin orchestrating hierarchical taxonomy-guided fallacy detection.

    Uses a master-slave kernel architecture:
    - Master: orchestrates the workflow phases
    - Slave: constrained LLM with only ExplorationPlugin tools available

    Detection algorithm:
    1. Present root categories + their children to the LLM
    2. LLM selects candidate branches via explore_branch calls
    3. For each candidate, iterative deepening with double-selection:
       - Show parent (confirm) + children (explore deeper)
       - LLM calls confirm_fallacy OR explores a child
    4. Parallel exploration of multiple branches
    5. Fallback to one-shot if iterative approach fails
    """

    MAX_BRANCHES = 4
    MAX_CANDIDATES = 20  # Wide-net Phase 1 cap (#578)
    MIN_CONFIRM_DEPTH = 2  # Don't accept confirmations at depth < 2 (too generic)

    # FB-30 (#1107): restored agentic taxonomy navigation by subtraction.
    # There is NO depth cap — the taxonomy leaves are the only cap (real
    # taxonomy depth ≤ 10). The previous MAX_DEPTH_PER_BRANCH=8 made the 12
    # leaf nodes at depth 9-10 structurally unreachable. Runaway protection
    # (#708) is preserved by a generous per-branch LLM-CALL budget (circuit
    # breaker), NOT a depth cap. One navigation iteration == one LLM call, so
    # this bounds total calls while letting the LLM descend freely to leaves.
    MAX_NAVIGATION_LLM_CALLS = 18
    # How many subtree levels the navigation prompt shows at each step (a
    # multi-level cluster, not just immediate children) so the LLM can jump
    # levels via explore_branch(any_pk) — the original summer-2025 design.
    NAV_CLUSTER_DEPTH = 2

    # RA-3 #1048 item 2: bounded recursive sub-branch fan-out.
    # At a fork the LLM may flag several promising children; the engine used to
    # keep one and silently drop the rest (recall loss — the fork prompt even
    # invites multi-child exploration the single-path loop ignored). When
    # enabled, the top child stays the primary path AND the next few are
    # explored as concurrent recursive sub-branches. The wall-clock bench
    # (PR #1067) shows Phase-2-style gather fan-out is ≥2x at realistic
    # wide-net widths, so the work overlaps rather than adding latency.
    # Bounded by a per-fork width + a shared global budget
    # (_BranchSupersessionTracker.try_consume_fanout) and pruned by
    # supersession — anti-pendule #1019, never "parallelize everything".
    ENABLE_SUBBRANCH_FANOUT = True
    SUBBRANCH_FANOUT_WIDTH = 2  # max extra children spawned per fork
    SUBBRANCH_FANOUT_BUDGET = 12  # max sub-branches spawned per analysis

    # FB-35 (#1121): global cost-based circuit breaker on the agentic descent.
    # MAX_NAVIGATION_LLM_CALLS bounds a SINGLE branch (≤18 calls) and the
    # fan-out budget bounds sub-branch SPAWNING (≤12) — but their PRODUCT
    # (~20 wide-net candidates × 18 calls × fan-out) is uncapped, which is
    # what explodes on a large/entity-dense corpus (the doc_A runaway). This
    # bounds the TOTAL descent LLM calls across ALL branches + sub-branches
    # of one run_guided_analysis — a cost-based breaker, NOT a depth cap
    # (anti-pendule: FB-30 subtracted the depth cap on purpose; this is
    # additive only on the call-count dimension, never on depth). Tunable via
    # env so a pathological corpus can be bounded without a code change.
    DESCENT_TOTAL_CALL_BUDGET = int(os.getenv("FALLACY_DESCENT_CALL_BUDGET", "240"))

    # #2157: wide-net Phase 1 wall-clock budget — the only one on the descent
    # chain that was not env-tunable. Default UNCHANGED at 60 s: raising it is
    # a measurement decision (issue #2157, piste 3), not a fix.
    WIDENET_PHASE1_TIMEOUT = float(os.getenv("FALLACY_WIDENET_PHASE1_TIMEOUT", "60.0"))

    class _BranchSupersessionTracker:
        """Track confirmed fallacies for branch supersession during parallel exploration.

        When a branch confirms a fallacy at depth D with confidence C, sibling
        branches exploring ancestor nodes at depth < D can abandon early — the
        confirmed match is strictly more specific.  This saves LLM calls by
        cutting exploration of branches that are superseded.

        Thread-safety: all mutation is done from the asyncio event loop, so
        no explicit locking is needed (single-threaded concurrency model).
        """

        def __init__(
            self,
            navigator: TaxonomyNavigator,
            fanout_budget: int = 0,
            descent_call_budget: int = 0,
        ):
            self._navigator = navigator
            # (pk, taxonomy_path, depth, confidence) — the confidence may be
            # None: the descent registers whatever confirm_fallacy measured,
            # and an unmeasured confirmation is still a confirmation (#3029).
            # check_superseded reads only depth/path, never this number.
            self._confirmed: List[Tuple[str, str, int, Optional[float]]] = []
            self.superseded_count = 0
            # RA-3 #1048 item 2: shared budget bounding recursive sub-branch
            # fan-out across ALL branches of one analysis. Mirrors the agentic
            # navigation's MAX_NAVIGATION_LLM_CALLS guardrail — fan-out is
            # capped, never unbounded (anti-pendule #1019). 0 ⇒ fan-out
            # disabled.
            self._fanout_budget = fanout_budget
            self.fanout_spawned = 0
            # FB-35 (#1121): shared global budget bounding the TOTAL number of
            # descent LLM calls across ALL branches + sub-branches of one
            # analysis. The per-branch MAX_NAVIGATION_LLM_CALLS bounds one
            # branch; the fan-out budget bounds spawning; THIS bounds their
            # product (the dimension that explodes on large corpora). One
            # descent iteration == one LLM call, so this counts cost, not
            # depth. 0 ⇒ disabled (no global cap, legacy behavior). When
            # exhausted the descent stops and run_guided_analysis surfaces a
            # fail-loud flag (anti-theater #1019: partial results + honest
            # marker, never a silent empty/truncated outcome).
            self._descent_call_budget = descent_call_budget
            self._descent_call_enabled = descent_call_budget > 0
            self._descent_calls_remaining = descent_call_budget
            self.descent_calls_made = 0
            self.descent_budget_exceeded = False

        def register(self, pk: str, depth: int, confidence: Optional[float]) -> None:
            """Register a confirmed fallacy."""
            node = self._navigator.get_node(pk)
            path = node.get("path", "") if node else ""
            self._confirmed.append((pk, path, depth, confidence))

        def check_superseded(
            self, current_pk: str, current_depth: int
        ) -> Optional[str]:
            """Return the superseding PK if *current_pk* is an ancestor of a
            confirmed node that is strictly deeper.  ``None`` otherwise.
            """
            current_node = self._navigator.get_node(current_pk)
            if not current_node:
                return None
            current_path = current_node.get("path", "")
            if not current_path:
                return None

            for conf_pk, conf_path, conf_depth, conf_conf in self._confirmed:
                # Only supersede when confirmed node is strictly deeper
                if conf_depth <= current_depth:
                    continue
                # Same lineage: confirmed path descends from current path
                if conf_path.startswith(current_path + "."):
                    return conf_pk
            return None

        @property
        def confirmation_count(self) -> int:
            return len(self._confirmed)

        def try_consume_fanout(self) -> bool:
            """Consume one unit of the shared sub-branch fan-out budget.

            Returns True while budget remains (a sub-branch may be spawned),
            False once exhausted. Bounds total recursive fan-out across all
            branches of one analysis so concurrent token spend stays capped
            (anti-pendule #1019: bounded fan-out, never "explore everything").
            """
            if self._fanout_budget <= 0:
                return False
            self._fanout_budget -= 1
            self.fanout_spawned += 1
            return True

        def try_consume_descent_call(self) -> bool:
            """Consume one unit of the global descent LLM-call budget (FB-35 #1121).

            Returns True while budget remains (the calling branch may make its
            LLM call and continue descending), False once exhausted. Bounds the
            TOTAL descent LLM calls across all branches + recursive sub-branches
            of one analysis — the per-branch MAX_NAVIGATION_LLM_CALLS and the
            fan-out spawn budget each bound a single dimension, but their
            product (~candidates × calls × fan-out) is what explodes on a
            large/entity-dense corpus. This is a COST-based breaker (one
            iteration == one LLM call), never a depth cap. When it returns
            False the caller stops descending and the run surfaces a fail-loud
            flag. 0 ⇒ disabled (legacy unbounded-within-branch behavior).

            Thread-safety: single-threaded asyncio event loop, no locking
            needed (same model as try_consume_fanout above).
            """
            if not self._descent_call_enabled:
                return True  # no global cap configured (legacy behavior)
            if self._descent_calls_remaining <= 0:
                self.descent_budget_exceeded = True
                return False
            self._descent_calls_remaining -= 1
            self.descent_calls_made += 1
            return True

    def __init__(
        self,
        master_kernel: Kernel,
        llm_service: ChatCompletionClientBase,
        taxonomy_file_path: Optional[str] = None,
        taxonomy_data: Optional[list] = None,
        logger: Optional[logging.Logger] = None,
        reading_state: object = None,
    ):
        self.master_kernel = master_kernel
        self.llm_service = llm_service
        self.logger = logger or logging.getLogger(__name__)
        self.language = "fr"
        # One entry per service attempt, including failed cap-spelling retries.
        self.finish_reason_events: List[Dict[str, Any]] = []

        # #2850 lot 7 — the shared state the reading windows record into
        # (#1737 table → reading_record → the acts). Only the DOCUMENT-path
        # constructions pass it: the record is document-scoped by construction
        # (every line renders "k of N chars" against the document), so a
        # per-argument instance recording its unit's 500-char read would render
        # as a false document bound. Per-arg and other stateless callers keep
        # the default None — their basis stays payload-side.
        self._reading_state = reading_state
        # #3376 — the evidence the wide net returned, per candidate PK. A
        # side table, never the return value: ``_wide_net_candidates`` still
        # returns PKs, because the descent's contract (and three tests'
        # monkeypatched seam) is a list of PKs. Cleared on every wide-net call
        # so a stale quote can never centre a later run's window.
        self._wide_net_quotes: Dict[str, str] = {}
        # #3376 — one entry per descent read of THIS run: {branch, offset,
        # status}. The #1737 table renders one line per site, so the per-branch
        # detail lives here and travels into the entry's ``extra``.
        self._descent_reads: List[Dict[str, Any]] = []
        # #3936 — the spelling of the output cap an endpoint has accepted, once
        # it refused the other. Empty on a fresh instance: the first call
        # carries the class's own field, exactly as before. The settings
        # builders read it, so a flip is paid once per instance, not once per
        # call, and the wide net's per-chunk settings start on the name the
        # endpoint took.
        self._cap_state: Dict[str, Any] = {}

        # #2324: marche déterministe de la descente. En mode parallèle
        # (défaut, production inchangée), l'entrelacement des branches dans le
        # ``asyncio.gather`` du Phase 2 — et donc la supersession croisée et
        # l'ordre de consommation du budget — dépend des latences de réponse :
        # la forme de la marche est choisie par le LLM *et par le scheduler* à
        # chaque session d'enregistrement. Une seule session ne peut alors pas
        # produire des cassettes couvrant chaque marche possible. En mode
        # séquentiel, la marche devient une fonction pure des réponses
        # enregistrées : candidats dans l'ordre du wide-net, une branche après
        # l'autre — le rejeu suit exactement la marche enregistrée. La descente
        # a toujours LIEU (nœuds visités, LLM consulté) ; seule la
        # séquentialisation change.
        self.descent_sequential = os.getenv("FALLACY_DESCENT_SEQUENTIAL", "0") == "1"

        data = taxonomy_data or []
        load_error: Optional[str] = None
        if not data and taxonomy_file_path:
            try:
                # utf-8-sig: a mirror of the taxonomy may open with a BOM. Read
                # as plain utf-8 it stays glued to the first header, no row
                # carries a ``PK``, and the walk falls back to one-shot with
                # nothing saying why. A file without a BOM reads the same.
                with open(taxonomy_file_path, mode="r", encoding="utf-8-sig") as infile:
                    reader = csv.DictReader(infile)
                    data = purge_rows(list(reader))
            except FileNotFoundError:
                load_error = f"file not found at {taxonomy_file_path}"
            except Exception as e:
                load_error = f"read error: {e}"

        self.taxonomy_navigator = TaxonomyNavigator(taxonomy_data=data)
        # #3773 (b) — the one-shot writers record the family of the node the
        # reply's label names, read here from the taxonomy THIS run loaded, by
        # the restitution reader's own rule (first row carrying the name
        # wins). A state written now carries that family, so the grouping of
        # its replay no longer depends on the CSV vendored at replay time.
        self._nodes_by_name = index_taxonomy_nodes(data)
        self.exploration_plugin = ExplorationPlugin(
            self.taxonomy_navigator, language=self.language
        )

        # #2141: three degradation states, each said in its own words. The
        # previous single message ("loading failed **or** has no root nodes")
        # merged "tried and failed" with "never tried": a navigator that was
        # never handed a source was reported as a failed load, so nothing
        # distinguished a bypassed funnel from a broken one — and every neural
        # run bypassed it silently. self.taxonomy_state is the readable form.
        roots = self.taxonomy_navigator.get_root_nodes()
        if roots:
            self.taxonomy_state = "loaded"
            self.logger.info(
                f"Taxonomy loaded: {len(data)} nodes, {len(roots)} root categories"
            )
        elif load_error is not None:
            self.taxonomy_state = "load_failed"
            self.logger.error(
                f"Taxonomy source provided but the load failed ({load_error}) — "
                "the navigator is empty and the wide-net funnel will resolve no candidate."
            )
        elif not data and taxonomy_file_path is None and not taxonomy_data:
            self.taxonomy_state = "none"
            self.logger.warning(
                "Taxonomy: no source provided (neither taxonomy_file_path nor "
                "taxonomy_data) — no load was attempted, the navigator is empty by "
                "construction, and the wide-net funnel will fall back to one-shot."
            )
        else:
            self.taxonomy_state = "empty_roots"
            self.logger.warning(
                f"Taxonomy loaded {len(data)} rows but no root node (depth==1) — "
                "the navigator has no category and the wide-net funnel will resolve no candidate."
            )

    def _record_window(
        self,
        text: str,
        window: int,
        site: str,
        selection: Optional[WindowSelection] = None,
        extra: Optional[Dict[str, Any]] = None,
    ) -> None:
        """#2850 lot 7 — mirror a bounded read into the #1737 table.

        The slices stay exactly where they are (prompts byte-identical); this
        only records WHAT they read. No-op on the stateless constructions
        (per-argument instances, agents, benchmarks) — see ``__init__``.

        #3376 — ``selection`` names a read that is not a head (the descent's
        window, computed once from the candidate's quote), and ``extra``
        carries what the base keys cannot: the offsets actually read, one per
        branch. The base keys keep their shape so a head read renders exactly
        as before.
        """
        if self._reading_state is None:
            return
        recorder = getattr(self._reading_state, "record_reading_window", None)
        if recorder is None:
            # Same fail-loud contract as reading_window.selected_text (#1019):
            # a state that cannot record is a wiring bug, not a shrug.
            raise TypeError(
                f"reading site '{site}': state "
                f"{type(self._reading_state).__name__} has no "
                "record_reading_window — pass the shared state or None"
            )
        recorder(
            site,
            selection if selection is not None else head_selection(text, window),
            extra,
        )

    def _record_descent_read(self, selection: WindowSelection, branch_pk: str) -> None:
        """#3376 — one descent branch's read, in the #1737 table.

        A branch reads its own window, so the table entry cannot be one
        (offset, window) pair: it lists the offsets actually read, one per
        branch, and names the branches that fell back to the head. The base
        keys keep the #1737 tri-state — a fallback read the head, which IS a
        selected window, so the restitution sentence that quotes the
        500-char bound changes only where the read actually moved: same
        window everywhere renders as before, a centred read gains its
        ``décalage``, several distinct windows render as their union in the
        #2850 lot 8 grammar.
        """
        if self._reading_state is None:
            return
        self._descent_reads.append(
            {
                "branch": branch_pk,
                "offset": selection.offset,
                "status": selection.status,
            }
        )
        offsets = [read["offset"] for read in self._descent_reads]
        distinct = sorted(set(offsets))
        merged: List[List[int]] = []
        for offset in distinct:
            span_end = offset + DESCENT_WINDOW
            if merged and offset <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], span_end)
            else:
                merged.append([offset, span_end])
        base_status = (
            "selected"
            if selection.status in (STATUS_CENTRED_ON_QUOTE, STATUS_HEAD_FALLBACK)
            else selection.status
        )
        self._record_window(
            "",
            DESCENT_WINDOW,
            "fallacy_descent",
            selection=WindowSelection(distinct[0], DESCENT_WINDOW, base_status),
            extra={
                "offsets": offsets,
                "branches": len(offsets),
                "head_fallback_branches": [
                    read["branch"]
                    for read in self._descent_reads
                    if read["status"] == STATUS_HEAD_FALLBACK
                ],
                "windows": len(distinct),
                "chars_read": sum(hi - lo for lo, hi in merged),
            },
        )

    def _create_slave_kernel(self) -> Tuple[Kernel, OpenAIPromptExecutionSettings]:
        """Create a constrained kernel with only ExplorationPlugin available.

        The slave LLM can ONLY call explore_branch, confirm_fallacy, or
        conclude_no_fallacy. It cannot respond with free text.
        """
        slave_kernel = Kernel()
        slave_kernel.add_service(self.llm_service)
        slave_kernel.add_plugin(self.exploration_plugin, "Exploration")

        # #3936 — the CHAT class: it declares BOTH spellings of the cap
        # (``max_tokens`` inherited, ``max_completion_tokens`` its own), so the
        # refusal path below can move the cap to the name a reasoning-family
        # model accepts. The base class declares only ``max_tokens`` and drops
        # anything else (measured on SK 1.44), which is how this workflow ended
        # mute with nothing left to try.
        slave_settings = OpenAIChatPromptExecutionSettings(
            function_choice_behavior=FunctionChoiceBehavior.Auto(auto_invoke=False)
        )
        # #3658 item 36c — the shared ceiling rides the DECLARED SK field
        # (measured on the real settings class by #3670), not extension data.
        slave_settings = self._pinned_settings(slave_settings)
        # CoursIA #20135 -- la famille 5.6 refuse les outils de fonction sans
        # reasoning_effort explicite (400 sur /v1/chat/completions).
        apply_reasoning_none_for_function_tools(
            slave_settings, getattr(self.llm_service, "ai_model_id", None)
        )
        return slave_kernel, slave_settings

    def _mark_fallback(self, result_json: str) -> str:
        """#2141: make a bypassed funnel readable to a consumer.

        A one-shot result is reached by three routes — an explicit
        ``use_one_shot`` request, a wide-net that failed to parse, and a
        wide-net that ran but could resolve no candidate. Only the last means
        the master/slave funnel was bypassed *because its navigator had
        nothing to resolve against*. The marker names that case; when the
        navigator loaded (``taxonomy_state == "loaded"``) the one-shot is a
        genuine choice and no marker is added.
        """
        if self.taxonomy_state == "loaded":
            return result_json
        try:
            parsed = json.loads(result_json)
        except (json.JSONDecodeError, TypeError):
            return result_json
        if not isinstance(parsed, dict) or "fallacies" not in parsed:
            return result_json
        parsed["fallback_reason"] = "empty_taxonomy_navigator"
        parsed["taxonomy_state"] = self.taxonomy_state
        return json.dumps(parsed, indent=2, ensure_ascii=False)

    def _mark_regime(self, result_json: str, regime: str) -> str:
        """#2141 temps 2: name the regime the result was actually produced under.

        ``one_shot`` when a single full-taxonomy call produced it — whether that
        was requested outright or reached by a funnel that resolved nothing.
        ``funnel`` when the wide-net descent ran and produced it. A consumer can
        read which regime it got without re-deriving the call path, which is what
        makes the two regimes comparable instead of merely co-existing.
        """
        try:
            parsed = json.loads(result_json)
        except (json.JSONDecodeError, TypeError):
            return result_json
        if not isinstance(parsed, dict) or "fallacies" not in parsed:
            return result_json
        parsed["analysis_regime"] = regime
        return json.dumps(parsed, indent=2, ensure_ascii=False)

    def _create_one_shot_kernel(self) -> Tuple[Kernel, OpenAIPromptExecutionSettings]:
        """Create a kernel for one-shot fallback analysis."""
        kernel = Kernel()
        kernel.add_service(self.llm_service)
        # #3936 — the chat class, for the same reason as the slave kernel: it
        # is the one that can carry either spelling of the cap.
        settings = OpenAIChatPromptExecutionSettings(
            function_choice_behavior=FunctionChoiceBehavior.NoneInvoke()
        )
        return kernel, self._pinned_settings(settings)

    def _pinned_settings(self, settings: Any) -> Any:
        """Pin the phase cap on the spelling this instance has settled on.

        A fresh settings object spells the cap ``max_tokens``. Once an endpoint
        has refused that name, ``self._cap_state`` carries the one it took, and
        every settings built afterwards starts there (#3936) — so the wide
        net's next chunk does not pay the same refusal again.
        """
        settings = _with_phase_max_tokens(settings)
        if self._cap_state.get("field"):
            flip_cap_spelling(settings)
        return settings

    async def _llm_call_with_cap_refusal(
        self, call: Callable[[Any], Awaitable[Any]], settings: Any, label: str
    ) -> Any:
        """The workflow's ONE refusal path for a rejected output cap (#3936).

        Measured on 08/12: a reasoning-family model answers ``400 Unsupported
        parameter: 'max_tokens'``, and the one-shot inherits the wide-net's
        request shape, so the phase had nothing left to try. The call is made
        once more with the other spelling, logged once, and the spelling is
        remembered for the calls that follow. Every other failure, and a
        refusal this workflow cannot answer, travels to the caller's own
        handler unchanged.
        """

        async def observed_call(pinned: Any) -> Any:
            try:
                response = await call(pinned)
            except asyncio.CancelledError:
                self.finish_reason_events.append(
                    {"phase": label, "status": "cancelled"}
                )
                raise
            except Exception:
                self.finish_reason_events.append({"phase": label, "status": "error"})
                raise
            messages = response if isinstance(response, list) else [response]
            reasons = []
            models = []
            for message in messages:
                reason = getattr(message, "finish_reason", None)
                reason = getattr(reason, "value", reason)
                reasons.append(reason if isinstance(reason, str) and reason else None)
                inner = getattr(message, "inner_content", None)
                model = getattr(inner, "model", None)
                if model is None:
                    metadata = getattr(message, "metadata", None)
                    if isinstance(metadata, dict):
                        model = metadata.get("cached_served_model")
                models.append(model if isinstance(model, str) and model else None)
            self.finish_reason_events.append(
                {
                    "phase": label,
                    "status": "response",
                    "finish_reasons": reasons,
                    "served_models": models,
                }
            )
            return response

        return await call_with_cap_refusal(
            observed_call,
            settings,
            label=label,
            logger=self.logger,
            flipped=self._cap_state,
        )

    def _build_root_presentation(self) -> str:
        """Build a formatted presentation of root categories + their children."""
        roots = self.taxonomy_navigator.get_root_nodes()
        lines = []
        for root in roots:
            pk = root.get("PK", "")
            name = root.get(f"text_{self.language}", root.get("nom_vulgarisé", pk))
            desc = root.get(f"desc_{self.language}", "")
            lines.append(f"\n## {name} (ID: {pk})")
            if desc:
                lines.append(f"   {desc}")

            children = self.taxonomy_navigator.get_children(pk)
            for child in children:
                cpk = child.get("PK", "")
                cname = child.get(
                    f"text_{self.language}", child.get("nom_vulgarisé", cpk)
                )
                cdesc = child.get(f"desc_{self.language}", "")[:120]
                lines.append(f"   - {cname} (ID: {cpk}): {cdesc}")

        return "\n".join(lines)

    def _build_roots_index(self) -> Dict[str, str]:
        """Build a lookup: lowercase root name → root PK."""
        roots = self.taxonomy_navigator.get_root_nodes()
        index = {}
        for root in roots:
            pk = root.get("PK", "")
            name = root.get(f"text_{self.language}", root.get("nom_vulgarisé", ""))
            index[name.lower().strip()] = pk
        return index

    def _build_deep_index(self, max_depth: int = 3) -> Dict[str, str]:
        """Build a lookup: lowercase name → PK for nodes up to max_depth.

        FB-19 (#1040): gives wide-net Phase 1 a head start by mapping to
        depth-2/3 nodes instead of only depth-1 roots. This shaves 2-3
        levels off the descent and makes reaching depth-5+ nodes feasible.
        """
        index: Dict[str, str] = {}
        for node in self.taxonomy_navigator.taxonomy_data:
            try:
                depth = int(node.get("depth", 0))
            except (ValueError, TypeError):
                continue
            if depth < 1 or depth > max_depth:
                continue
            pk = node.get("PK", "")
            if not pk:
                continue
            name = node.get(f"text_{self.language}", node.get("nom_vulgarisé", ""))
            if name:
                index[name.lower().strip()] = pk
            # Also index by family / subfamily keywords for broader matching
            for field in ("Famille", "Sous-Famille", "Soussousfamille"):
                val = node.get(field, "")
                if val and val.lower().strip() not in index:
                    index[val.lower().strip()] = pk
        return index

    # German → English keyword bridge for multilingual support (#600)
    _DE_TO_EN_KEYWORDS: Dict[str, str] = {
        "strohmann": "straw man",
        "strohmann-argument": "straw man",
        "dammbruch": "slippery slope",
        "rückführung": "slippery slope",
        "gefühl": "emotion",
        "emotionale appellation": "emotion",
        "entweder-oder": "false dilemma",
        "schwarz-weiß": "false dilemma",
        "vorschnelle verallgemeinerung": "hasty generalization",
        "übergeneralisierung": "hasty generalization",
        "zirkelschluss": "circular reasoning",
        "zirkulär": "circular reasoning",
        "roter hering": "red herring",
        "nebenthema": "red herring",
        "ablenkung": "red herring",
        "heuchlerisch": "tu quoque",
        "schuld durch assoziation": "guilt by association",
        "mitläufereffekt": "bandwagon",
        "mehrheitsargument": "bandwagon",
        "traditionsargument": "tradition",
        "brunnenvergiftung": "poisoning the well",
        "wahrer schotte": "no true scotsman",
        "fehlschluss der ursache": "false cause",
        "suggestivfrage": "loaded question",
        "fangfrage": "loaded question",
        "angst": "appeal to fear",
        "mitleid": "appeal to pity",
        "rosinenpickerei": "cherry picking",
        "personenangriff": "ad hominem",
        "autorität": "authority",
        "berufung auf": "authority",
        "unzureichend": "insufficiency",
        "beeinflussung": "influence",
        "betrug": "cheating",
        "täuschung": "cheating",
        "behinderung": "obstruction",
        "blockade": "obstruction",
        "obstruktion": "obstruction",
    }

    def _map_fallacy_to_root_pk(
        self, fallacy_name: str, roots_index: Dict[str, str]
    ) -> Optional[str]:
        """Map a free-text fallacy name to the closest root PK via keyword matching.

        Supports FR/EN/DE keywords via a three-pass strategy:
        1. Direct lookup in roots_index
        2. German → English keyword bridge, then roots_index
        3. Pattern-based fuzzy matching (FR/EN/DE patterns)
        """
        name_lower = fallacy_name.lower().strip()
        if name_lower in roots_index:
            return roots_index[name_lower]

        # Pass 2: German bridge — translate DE keyword to EN, then lookup
        for de_keyword, en_keyword in self._DE_TO_EN_KEYWORDS.items():
            if de_keyword in name_lower and en_keyword in roots_index:
                return roots_index[en_keyword]

        root_keywords = {
            "authority": ["autorit", "autorität", "berufung auf"],
            "ad hominem": [
                "ad hominem",
                "attaque",
                "personne",
                "personenangriff",
                "ad-personam",
            ],
            "straw man": ["paille", "distortion", "strohmann", "strohmann-argument"],
            "slippery slope": ["pente glissante", "dammbruch", "rückführung"],
            "emotion": ["émotion", "sentiment", "gefühl", "emotionale appellation"],
            "false dilemma": [
                "faux dilemme",
                "dilemme",
                "entweder-oder",
                "schwarz-weiß",
            ],
            "hasty generalization": [
                "généralisation",
                "vorschnelle verallgemeinerung",
                "übergeneralisierung",
            ],
            "circular reasoning": [
                "circulaire",
                "pétition",
                "zirkelschluss",
                "zirkulär",
            ],
            "red herring": ["hareng", "diversion", "roter hering", "nebenthema"],
            "tu quoque": ["tu quoque", "hypocrisie", "heuchlerisch"],
            "guilt by association": [
                "association",
                "culpabilité",
                "schuld durch assoziation",
            ],
            "bandwagon": [
                "ad populum",
                "majeure",
                "mitläufereffekt",
                "mehrheitsargument",
            ],
            "tradition": ["tradition", "traditionsargument"],
            "non sequitur": ["non sequitur", "inconséquence", "nicht zwingend"],
            "poisoning the well": ["empoisonnement", "brunnenvergiftung"],
            "no true scotsman": ["vrai écossais", "wahrer schotte", "kein wahrer"],
            "false cause": [
                "fausse cause",
                "causalité",
                "fehlschluss der ursache",
                "post hoc",
            ],
            "loaded question": ["question chargée", "suggestivfrage", "fangfrage"],
            "manipulation": ["manipulation", "beeinflussung"],
            "appeal to fear": ["angst", "appell an die angst"],
            "appeal to pity": ["mitleid", "mitleidsappell"],
            "begging the question": ["implikation", "voraussetzung"],
            "cherry picking": ["rosinenpickerei", "auswahl"],
            "deflection": ["ablenkung", "themenwechsel"],
            "insufficiency": ["unzureichend", "mangelhaft", "insufficient"],
            "influence": ["beeinflussung", "manipulation"],
            "cheating": ["betrug", "trick", "täuschung"],
            "obstruction": ["behinderung", "blockade", "obstruktion"],
        }

        for keyword, patterns in root_keywords.items():
            if keyword in name_lower or any(p in name_lower for p in patterns):
                for root_name, pk in roots_index.items():
                    if any(p in root_name for p in patterns):
                        return pk

        for root_name, pk in roots_index.items():
            if root_name in name_lower or name_lower in root_name:
                return pk

        return None

    def _map_fallacy_to_deep_pk(
        self, fallacy_name: str, deep_index: Dict[str, str]
    ) -> Optional[str]:
        """Map a free-text fallacy name to the deepest matching PK.

        Tries the deep index (depth ≤ 3) first, giving the agentic navigation
        a head start. Falls back to None if no match.
        """
        name_lower = fallacy_name.lower().strip()

        # Direct match in deep index
        if name_lower in deep_index:
            return deep_index[name_lower]

        # Substring match: check if any deep index key is contained in the name
        for key, pk in deep_index.items():
            if key in name_lower or name_lower in key:
                return pk

        return None

    async def _wide_net_candidates(self, argument_text: str) -> List[str]:
        """Phase 1 wide-net: LLM lists all candidate fallacies 0-shot-style.

        Returns list of PKs (depth 1-3 via deep index), up to MAX_CANDIDATES.

        Tries deep index first (depth 2-3), falls back to root PKs. This gives
        the agentic navigation a 2-3 level head start; from there the LLM
        descends freely (multi-level cluster, no depth cap — FB-30 #1107).

        #2850 lot 10 (dispatch R1144): the wide net reads the WHOLE TEXT in
        k = ceil(L / capacity) calls — contiguous chunks at the measured
        capacity — instead of the first WIDE_NET_WINDOW characters. The
        candidates pool across chunks, first-quote-wins; MAX_CANDIDATES caps
        the POOL, and the 240-call descent budget (FB-35) still bounds the
        funnel a pooled candidate list can spawn. At or under one capacity
        the call is today's, byte-identical.

        #3446 item 3: the phase-1 record exists on BOTH exits. The normal
        exit names the pool the cap was applied to (``pool_before_cap``)
        and every PK the cap dropped, with the chunk each first appeared
        in (``dropped_by_cap``); a cancellation mid-flight (the 300 s
        descent cap #1087) records over the chunks that ANSWERED, marked
        ``expired``, and the cancellation travels untouched.
        """
        # #3376 — a fresh analysis holds no evidence from a previous one.
        self._wide_net_quotes = {}
        _offsets = chunked_reading_offsets(len(argument_text), WHOLE_TEXT_CALL_CAPACITY)
        # #3446 — the k chunk calls fly CONCURRENTLY under one bound; the
        # pool below walks their answers in PLAN order, so first-quote-wins
        # keeps meaning "the first CHUNK's quote", whatever order the calls
        # completed in.
        _chunk_texts = [
            argument_text[_offset : _offset + WHOLE_TEXT_CALL_CAPACITY]
            for _offset in _offsets
        ]
        # #3446 item 3 — each chunk stores its answer the MOMENT it lands,
        # not only in gather's return: the 300 s descent cap (#1087) cancels
        # the whole coroutine while calls are still in flight, and the
        # record must still know which chunks ANSWERED. On the normal path
        # the stored list is exactly gather's return, plan order.
        _chunk_answers: List[Optional[List[Tuple[str, str]]]] = [None] * len(
            _chunk_texts
        )

        async def _answer_and_store(
            _index: int, _text: str
        ) -> Optional[List[Tuple[str, str]]]:
            answer = await self._wide_net_one_chunk(_text)
            _chunk_answers[_index] = answer
            return answer

        try:
            await gather_k_calls(
                [
                    _answer_and_store(_index, _text)
                    for _index, _text in enumerate(_chunk_texts)
                ]
            )
        except asyncio.CancelledError:
            # #3446 item 3 — the record exists ALSO when the descent
            # expires: pool the chunks that ANSWERED before the cap and
            # record, then let the cancellation travel untouched (the
            # caller's per-argument fallback is what answers next). The
            # gesture is the record alone — a pass that never returned
            # installs no quote evidence.
            (
                _expired_pks,
                _,
                _expired_first,
                _expired_spans,
                _,
            ) = _pool_widenet_answers(_offsets, _chunk_texts, _chunk_answers)
            self._record_widenet_read(
                argument_text,
                len(_offsets),
                _union_chars(_expired_spans),
                pool_before_cap=len(_expired_pks),
                dropped_by_cap={
                    pk: _expired_first[pk] for pk in _expired_pks[self.MAX_CANDIDATES :]
                },
                expired=True,
            )
            raise
        (
            candidate_pks,
            _quotes,
            _pk_first_chunk,
            _answered_spans,
            _raw_count,
        ) = _pool_widenet_answers(_offsets, _chunk_texts, _chunk_answers)
        self._wide_net_quotes = _quotes
        # #3446 item 3 — the pool BEFORE the cap: what the record compares
        # the cap against, and what its drop is named from. The ceiling
        # itself does not move; the record says what it cut.
        _pool_before_cap = len(candidate_pks)
        _dropped_by_cap = {
            pk: _pk_first_chunk[pk] for pk in candidate_pks[self.MAX_CANDIDATES :]
        }
        candidate_pks = candidate_pks[: self.MAX_CANDIDATES]
        # #2850 lot 10 — the record says what the k calls read: chunks asked,
        # and the union of the spans whose calls ANSWERED (a chunk that timed
        # out or failed to parse read nothing — counting it would state a
        # coverage stronger than its measurement, #3099/#1019).
        _chars_read = _union_chars(_answered_spans)
        self._record_widenet_read(
            argument_text,
            len(_offsets),
            _chars_read,
            pool_before_cap=_pool_before_cap,
            dropped_by_cap=_dropped_by_cap,
        )
        self.logger.info(
            f"Phase 1 wide-net (FB-19 deep, lot 10): {_raw_count} candidates "
            f"over {len(_offsets)} chunk(s), {len(candidate_pks)} unique PKs, "
            f"{_chars_read} chars read: {candidate_pks}"
        )
        return candidate_pks

    def _record_widenet_read(
        self,
        argument_text: str,
        n_chunks: int,
        chars_read: int,
        pool_before_cap: int,
        dropped_by_cap: Dict[str, int],
        expired: bool = False,
    ) -> None:
        """#3446 item 3 — the wide-net record, cap and expiry named.

        One shape for both exits of phase 1. ``pool_before_cap`` is the
        number of distinct PKs pooled across the ANSWERED chunks — what
        the cap was applied to; ``dropped_by_cap`` names every PK beyond
        ``MAX_CANDIDATES`` with the chunk index it first appeared in (plan
        order, 0-based). ``expired`` marks a phase cancelled mid-flight
        (#1087): its counts run over the answered chunks only. A
        single-chunk phase under the cap keeps today's exact record — no
        extra keys where the cap never had meaning.
        """
        _extra: Optional[Dict[str, Any]] = None
        if n_chunks > 1 or dropped_by_cap or expired:
            _extra = {"pool_before_cap": pool_before_cap}
            if n_chunks > 1 or expired:
                _extra["chunks"] = n_chunks
                _extra["chars_read"] = chars_read
            if expired:
                _extra["expired"] = True
            if dropped_by_cap:
                _extra["dropped_by_cap"] = dropped_by_cap
        self._record_window(
            argument_text,
            min(WHOLE_TEXT_CALL_CAPACITY, len(argument_text)),
            "fallacy_widenet",
            extra=_extra,
        )

    async def _wide_net_one_chunk(
        self, wide_net_text: str
    ) -> Optional[List[Tuple[str, str]]]:
        """#2850 lot 10 — ONE chunk of the wide net: call, parse, map.

        Returns ``None`` when the chunk's call failed (timeout, provider,
        parse): a failed call read nothing, and the caller's span union must
        not count it. A parsed answer with no fallacies is ``[]`` — the chunk
        was read and found nothing, which is a result.
        """
        kernel, settings = self._create_one_shot_kernel()
        roots = self.taxonomy_navigator.get_root_nodes()
        roots_text = "\n".join(
            f"- {r.get('text_fr', r.get('nom_vulgarisé', r.get('PK', '')))} (PK: {r.get('PK', '')})"
            for r in roots
        )

        prompt = (
            f"Analyze this text exhaustively for logical fallacies:\n\n"
            f"--- TEXT ---\n{wide_net_text}\n--- END ---\n\n"
            "List EVERY fallacy you can find. For each, respond with a JSON object:\n"
            '{"fallacy_name": "...", "root_category": "...", "confidence": 0.0-1.0, '
            '"quote": "..."}\n\n'
            # #3376 — the quote is what the descent reads. It must be VERBATIM
            # and short: the descent centres a same-size window on it, so an
            # invented or paraphrased quote is worse than none (it falls back).
            "The quote MUST be copied verbatim from the TEXT above, word for "
            "word, 40 to 200 characters, with no ellipsis and no paraphrase — it "
            "is where the descent will read. If you cannot quote it verbatim, "
            'give an empty quote ("").\n\n'
            "Respond with a JSON array of objects. Be thorough — aim for 10-20 fallacies.\n"
            "Even borderline or arguable cases should be included.\n\n"
            f"Available root categories:\n{roots_text}"
        )

        history = ChatHistory(
            system_message="You are a fallacy detection expert. Be exhaustive. Respond ONLY with a JSON array."
        )
        history.add_user_message(prompt)

        try:
            response = await asyncio.wait_for(
                self._llm_call_with_cap_refusal(
                    lambda pinned: self.llm_service.get_chat_message_content(
                        chat_history=history, settings=pinned, kernel=kernel
                    ),
                    settings,
                    "wide-net phase 1",
                ),
                timeout=self.WIDENET_PHASE1_TIMEOUT,
            )
            raw = str(response).strip()
        except asyncio.TimeoutError:
            # str(TimeoutError()) == "" — a catch-all here logged an empty
            # message, so a budget overrun silently degraded the funnel to
            # one-shot (#2157). Same shape as the named handler below.
            self.logger.warning(
                f"Wide-net Phase 1 timed out after {self.WIDENET_PHASE1_TIMEOUT}s "
                f"(FALLACY_WIDENET_PHASE1_TIMEOUT) on one chunk"
            )
            return None
        except Exception as e:
            self.logger.warning(f"Wide-net Phase 1 failed: {type(e).__name__}: {e}")
            return None

        candidates_raw = []
        try:
            if "```json" in raw:
                raw = raw.split("```json")[1].split("```")[0]
            elif "```" in raw:
                raw = raw.split("```")[1].split("```")[0]
            start = raw.find("[")
            end = raw.rfind("]") + 1
            if start >= 0 and end > start:
                candidates_raw = json.loads(raw[start:end])
            elif raw.strip().startswith("{"):
                candidates_raw = [json.loads(raw)]
        except (json.JSONDecodeError, ValueError):
            self.logger.warning(f"Wide-net parse failed, raw: {raw[:200]}")
            return None

        if not isinstance(candidates_raw, list):
            candidates_raw = [candidates_raw]

        # FB-19: try deep index first (depth 2-3), then fall back to root PKs
        deep_index = self._build_deep_index(max_depth=3)
        roots_index = self._build_roots_index()
        mapped: List[Tuple[str, str]] = []
        for c in candidates_raw:
            if not isinstance(c, dict):
                continue
            root_cat = c.get("root_category", "")
            fallacy_name = c.get("fallacy_name", "")

            # Try deep index first (FB-19)
            pk = self._map_fallacy_to_deep_pk(fallacy_name, deep_index)
            if not pk:
                pk = self._map_fallacy_to_deep_pk(root_cat, deep_index)
            # Fall back to root mapping
            if not pk:
                pk = self._map_fallacy_to_root_pk(root_cat, roots_index)
            if not pk:
                pk = self._map_fallacy_to_root_pk(fallacy_name, roots_index)
            if pk:
                quote = c.get("quote", "")
                mapped.append((pk, quote.strip() if isinstance(quote, str) else ""))
        return mapped

    async def _execute_tool_calls(
        self,
        response_items: list,
        slave_kernel: Kernel,
        history: ChatHistory,
    ) -> List[Dict]:
        """Execute function calls from the LLM response and feed results back."""
        results = []
        for item in response_items:
            if not isinstance(item, FunctionCallContent):
                continue

            func_name = item.name or ""
            # Handle both "Exploration-explore_branch" and "explore_branch" formats
            short_name = func_name.split("-")[-1] if "-" in func_name else func_name
            arguments = item.arguments or {}

            # Parse arguments if they're a string
            if isinstance(arguments, str):
                try:
                    arguments = json.loads(arguments)
                except (json.JSONDecodeError, TypeError):
                    arguments = {}

            try:
                plugin = slave_kernel.plugins.get("Exploration")
                if plugin and short_name in plugin:
                    func = plugin[short_name]
                    # Call the underlying Python method directly to avoid
                    # SK 1.40's KernelFunction.__call__ requiring kernel arg
                    method = getattr(self.exploration_plugin, short_name, None)
                    if method is not None:
                        result_str = str(method(**arguments))
                    else:
                        result_str = str(func(slave_kernel, **arguments))
                else:
                    result_str = json.dumps({"error": f"Unknown function: {func_name}"})
            except Exception as e:
                self.logger.warning(f"Tool call {func_name} failed: {e}")
                result_str = json.dumps({"error": str(e)})

            # Feed result back to history
            history.add_message(
                FunctionResultContent(
                    id=item.id, result=result_str
                ).to_chat_message_content()
            )

            # Parse result for caller
            try:
                parsed = json.loads(result_str)
            except (json.JSONDecodeError, TypeError):
                parsed = {"raw": result_str}
            parsed["function_name"] = short_name
            results.append(parsed)

        return results

    def _render_subtree_cluster(self, root_pk: str, max_levels: int = 2) -> str:
        """Render a truncated multi-level subtree under ``root_pk``.

        FB-30 (#1107): the navigation prompt shows the LLM a cluster spanning
        ``max_levels`` below the current node (not just immediate children),
        so the LLM can jump levels by calling ``explore_branch`` on a deeper
        PK directly. Each line carries name + PK + short description so the
        LLM has enough signal to pick any node.

        Args:
            root_pk: the PK whose subtree to render (rendered as the root line).
            max_levels: how many levels of descendants to include below the
                root (1 = children only, 2 = children + grandchildren).

        Returns:
            A newline-separated, indented cluster string. Empty string if the
            root has no descendants.
        """
        lines: List[str] = []

        def walk(pk: str, level: int) -> None:
            if level > max_levels:
                return
            node = self.taxonomy_navigator.get_node(pk)
            if not node:
                return
            indent = "  " * level
            name = node.get(f"text_{self.language}", node.get("nom_vulgarisé", pk))
            desc = node.get(f"desc_{self.language}", "")
            # Keep the description short so the whole cluster fits the prompt.
            desc_short = desc[:120] + ("…" if len(desc) > 120 else "")
            depth = node.get("depth", "?")
            lines.append(f"{indent}- {name} (ID: {pk}, depth {depth}): {desc_short}")
            for child in self.taxonomy_navigator.get_children(pk):
                walk(child.get("PK", ""), level + 1)

        walk(root_pk, 0)
        return "\n".join(lines)

    async def _explore_single_branch(
        self,
        argument_text: str,
        start_pk: str,
        slave_kernel: Kernel,
        slave_settings: OpenAIPromptExecutionSettings,
        reasoning_history: Optional[List[str]] = None,
        supersession_tracker: Optional["_BranchSupersessionTracker"] = None,
        results_sink: Optional[List[IdentifiedFallacy]] = None,
        quote: str = "",
        outcomes: Optional[List[Dict[str, Any]]] = None,
        document_statements: Optional[List[str]] = None,
        document_frame: Optional[Any] = None,
    ) -> Optional[IdentifiedFallacy]:
        """#3376 — one document-level branch: WHERE it reads, then the descent.

        The wide net found this candidate on a quote. That quote decides the
        window the descent judges it against — centred on the evidence, at the
        bound the descent always used — instead of the document's opening,
        which on a long document need not contain the candidate at all. An
        unlocated quote keeps the head (the old behaviour) and the record says
        the fallback happened.

        The branch's terminal action and the model's reason are recorded on
        ``outcomes`` (a shared list, one entry per branch): six of seven
        branches ending without a confirmed fallacy used to leave no trace of
        why, so "refused because the evidence was outside the window" was a
        hypothesis the record could not settle.
        """
        window_text, selection = descent_text_and_selection(argument_text, quote)
        self._record_descent_read(selection, start_pk)
        outcome: Dict[str, Any] = {
            "start_pk": start_pk,
            "action": "incomplete",
            "reason": "",
            "quote_located": selection.status == STATUS_CENTRED_ON_QUOTE,
            "window_offset": selection.offset,
        }
        try:
            return await self._descend_branch(
                window_text,
                start_pk,
                slave_kernel,
                slave_settings,
                reasoning_history=reasoning_history,
                supersession_tracker=supersession_tracker,
                results_sink=results_sink,
                outcome=outcome,
                source_text=argument_text,
                quote=quote,
                outcomes=outcomes,
                document_statements=document_statements,
                document_frame=document_frame,
            )
        finally:
            if outcomes is not None:
                outcomes.append(outcome)

    async def _descend_branch(
        self,
        window_text: str,
        start_pk: str,
        slave_kernel: Kernel,
        slave_settings: OpenAIPromptExecutionSettings,
        reasoning_history: Optional[List[str]] = None,
        supersession_tracker: Optional["_BranchSupersessionTracker"] = None,
        results_sink: Optional[List[IdentifiedFallacy]] = None,
        outcome: Optional[Dict[str, Any]] = None,
        source_text: str = "",
        quote: str = "",
        outcomes: Optional[List[Dict[str, Any]]] = None,
        document_statements: Optional[List[str]] = None,
        document_frame: Optional[Any] = None,
    ) -> Optional[IdentifiedFallacy]:
        """Explore a single taxonomy branch using iterative deepening.

        At each level, the LLM sees:
        - The PARENT node (marked "CONFIRM this if it matches")
        - All CHILD nodes (marked "EXPLORE deeper")

        Memory of reasons: The LLM's justification at each level is captured
        and passed to the next level's prompt for context continuity.

        Double intention: After exploring to a node, the LLM sees BOTH the
        parent (to confirm/stop) AND children (to explore deeper).

        The LLM calls confirm_fallacy to stop, explore_branch to go deeper,
        or conclude_no_fallacy to abandon the branch.

        Args:
            supersession_tracker: Optional shared tracker. When a parallel
                branch confirms a deeper, more specific fallacy, this branch
                can abandon early if it is exploring an ancestor node.
        """
        # #2850 lot 7 / #3376: every prompt this descent emits (leaf
        # confirmation and navigation alike) carries the SAME window —
        # computed once by the caller, centred on the wide net's quote when it
        # was located, the head otherwise. One slice, so the prompt cannot
        # read a window the record does not name.
        outcome = outcome if outcome is not None else {}
        current_pk = start_pk
        navigation_trace = [start_pk]
        reasoning_history = reasoning_history or []

        # #3416 — the document's own words about the claim, verbatim. The
        # leaf and navigation prompts carry them so a family whose
        # confirmation presupposes that the text says nothing more can read
        # what it does say. Built once per branch; with no statement both the
        # block and the guarded instruction are empty strings, and every
        # prompt this function emits is byte-identical to the pre-#3416 path.
        _statements = _document_statement_lines(document_statements)
        statement_block = _document_statement_block(_statements)
        guarded_instruction = _document_caveat_instruction() if _statements else ""

        # #3428 — the document's frame around the unit, verbatim: the
        # whole sentences before it (up to the frame's cap — #3741), the
        # sentence after, and the passage a paraphrase
        # restates. Same rule as the statements: with no part both the block
        # and the frame instruction are empty strings, and every prompt this
        # function emits is byte-identical to the pre-#3428 path.
        # #3747 — the unit's stated author rides the same record without
        # being a verbatim part: a block of its own, an instruction of its
        # own. With no author stated both are empty strings, and the prompts
        # do not move.
        _frame = _document_frame_parts(document_frame)
        _verbatim = _document_frame_block(_frame)
        frame_block = _verbatim + _stated_author_block(_frame)
        # #3741 (item 197) — the notation is gone before any ask is built
        # (see ``strip_quote_tail``): the unit is read without the pipeline's
        # copy of the document's words at that place.
        frame_instruction = (
            _frame_instruction(_frame) if _verbatim else ""
        ) + _stated_author_instruction(_frame)

        # FB-30 (#1107): no depth cap — the LLM descends until it reaches a
        # leaf (the only natural cap, depth ≤ 10). Bounded only by a generous
        # per-branch LLM-call budget (circuit breaker, preserves #708). One
        # iteration == one LLM call (either the leaf-confirmation call or the
        # navigation call), so this counts calls, not depth.
        llm_call_count = 0
        while llm_call_count < self.MAX_NAVIGATION_LLM_CALLS:
            # FB-35 (#1121): global cost-based circuit breaker. Consume one
            # unit of the shared descent-call budget BEFORE making this
            # iteration's LLM call. When the global budget (across all
            # concurrent branches + sub-branches) is exhausted, stop
            # descending — run_guided_analysis surfaces a fail-loud flag. This
            # is a COST cap (one iteration == one call), NOT a depth cap, so
            # the LLM still descends freely to leaves within the budget.
            if supersession_tracker is not None and not (
                supersession_tracker.try_consume_descent_call()
            ):
                self.logger.warning(
                    "  Global descent call budget exceeded at branch %s "
                    "(call #%d) — stopping descent (fail-loud, FB-35 #1121)",
                    start_pk,
                    supersession_tracker.descent_calls_made,
                )
                outcome["action"] = "budget"
                outcome["reason"] = (
                    f"global descent budget exceeded at call "
                    f"#{supersession_tracker.descent_calls_made}"
                )
                break
            llm_call_count += 1
            # --- Supersession check (RA-3 #1048) ---
            if supersession_tracker is not None:
                current_node = self.taxonomy_navigator.get_node(current_pk)
                current_depth = int(current_node.get("depth", 0)) if current_node else 0
                superseding_pk = supersession_tracker.check_superseded(
                    current_pk, current_depth
                )
                if superseding_pk:
                    supersession_tracker.superseded_count += 1
                    self.logger.info(
                        f"  Branch SUPERSeded at {current_pk} (depth {current_depth}) "
                        f"by confirmed {superseding_pk}"
                    )
                    outcome["action"] = "superseded"
                    outcome["reason"] = f"superseded by confirmed {superseding_pk}"
                    return None
            current_node = self.taxonomy_navigator.get_node(current_pk)
            if not current_node:
                outcome["action"] = "missing_node"
                outcome["reason"] = f"node {current_pk} not in the taxonomy"
                break

            children = self.taxonomy_navigator.get_children(current_pk)

            # Leaf node — ask LLM for confirmation instead of auto-confirm (#471)
            if not children:
                self.logger.info(
                    f"  Leaf node reached: {current_pk} "
                    f"({current_node.get(f'text_{self.language}', '')})"
                )
                leaf_name = current_node.get(
                    f"text_{self.language}",
                    current_node.get("nom_vulgarisé", current_pk),
                )
                leaf_desc = current_node.get(f"desc_{self.language}", "")
                leaf_example = current_node.get(f"example_{self.language}", "")

                reasoning_context = ""
                if reasoning_history:
                    reasoning_context = (
                        "\n--- PREVIOUS REASONING ---\n"
                        + "\n".join(
                            f"{i+1}. {r}" for i, r in enumerate(reasoning_history[-3:])
                        )
                        + "\n"
                    )

                # #3416 — the caveat rides the prompt that carries the
                # statement, and only at a node whose name belongs to the
                # guarded families: a leaf outside them is asked nothing new
                # (anti-pendulum), and a leaf reached with no statement is
                # byte-identical to the pre-#3416 prompt.
                _leaf_caveat = (
                    guarded_instruction
                    if _statements and is_document_guarded_family(leaf_name)
                    else ""
                )
                leaf_prompt = (
                    f'Text to analyze: "{window_text}"\n'
                    f"{statement_block}{frame_block}\n"
                    f"You reached a LEAF node in the fallacy taxonomy.\n"
                    f"Node: {leaf_name} (PK: {current_pk})\n"
                    f"Description: {leaf_desc}\n"
                    f"{'Example: ' + leaf_example[:200] if leaf_example else ''}\n"
                    f"{reasoning_context}\n"
                    "Does this leaf node correctly identify a fallacy in the text?\n"
                    "IMPORTANT: Only confirm if the reasoning in the text is genuinely fallacious.\n"
                    "Legitimate uses of authority, emotion, or tradition are NOT fallacies.\n\n"
                    f"{_leaf_caveat}{frame_instruction}"
                    "Choose ONE action:\n"
                    f"- confirm_fallacy(node_pk='{current_pk}', matches=true, "
                    "justification='...', confidence=0.0-1.0, "
                    f"move_author='{move_author_values()}', "
                    "move_author_label='...', "
                    "register_test='proportionate|disproportionate') "
                    "if this leaf GENUINELY names the fallacy the text exhibits. "
                    # #3747 — the field's definition is the table's clause
                    # (#3429), never a hand copy: the copy here still called
                    # an ascription made to attack a relay of a third party.
                    f"{move_author_definitions_fr()}\n"
                    # #3391 — the register family's own negative answer, as a
                    # call shape: no fallacy, and the test recorded.
                    f"- confirm_fallacy(node_pk='{current_pk}', matches=false, "
                    "register_test='proportionate', justification='...') when "
                    "this node is an appeal to emotion, loyalty, the flag, "
                    "pride, pity or fear AND the node's own conditions hold as "
                    "a proportionality test: the emotion and the call stay "
                    "proportionate to what the text itself states. That is "
                    "legitimate in its register — not a fallacy.\n"
                    "- conclude_no_fallacy(reason='...') if no match. If the "
                    "text is not genuinely fallacious here, this is the honest "
                    "exit — do not confirm to avoid an empty result."
                )

                leaf_history = ChatHistory(
                    system_message=(
                        "You are a fallacy classifier. You MUST call exactly one function. "
                        "Do NOT respond with text.\n"
                        "When evaluating circular reasoning: accept paraphrased/implicit forms "
                        "where the premise presupposes the conclusion.\n"
                        "When evaluating appeal to emotion: confirm only if emotion is the "
                        "primary persuasive operator, not merely illustrative.\n"
                        # #3391 — the register test, straight from the taxonomy
                        # node's own conditions (no new rule is invented), and
                        # the anti-pendulum in the same breath: the test can
                        # not be passed by lowering the flag on every side.
                        "REGISTER TEST — the emotion, loyalty and flag family "
                        "carries its own test, and the node's own conditions "
                        "state it: is the emotion, and the call it drives, "
                        "proportionate to what the text ITSELF states — its "
                        "facts and its stakes? A mobilisation address whose "
                        "call matches what the text states is LEGITIMATE IN ITS "
                        "REGISTER: confirm no fallacy there, and pass "
                        "register_test='proportionate' (the verdict is recorded "
                        "as its own outcome, not dropped). A fear or loyalty "
                        "appeal that drives PAST the stated facts is "
                        "disproportionate: confirm it with "
                        "register_test='disproportionate'. The cap is the same "
                        "for every side — a disproportionate appeal stays "
                        "flagged, whoever the speaker.\n"
                        "SELF-CORRECTION — when the text revises or restricts "
                        "its own preceding wording, that revision is not a "
                        "false implication of the wording it corrects: a false "
                        "implication needs the misleading reading to be left "
                        "standing."
                    )
                )
                leaf_history.add_user_message(leaf_prompt)

                try:
                    leaf_response = await asyncio.wait_for(
                        self._llm_call_with_cap_refusal(
                            lambda pinned: self.llm_service.get_chat_message_contents(
                                chat_history=leaf_history,
                                settings=pinned,
                                kernel=slave_kernel,
                            ),
                            slave_settings,
                            "leaf confirmation",
                        ),
                        timeout=30.0,
                    )
                except asyncio.TimeoutError:
                    self.logger.warning(
                        f"  Leaf confirmation timed out for {current_pk}"
                    )
                    outcome["action"] = "timeout"
                    outcome["reason"] = f"leaf confirmation timed out at {current_pk}"
                    break
                except Exception as e:
                    self.logger.warning(f"  Leaf confirmation LLM call failed: {e}")
                    outcome["action"] = "error"
                    outcome["reason"] = f"leaf call failed: {type(e).__name__}: {e}"
                    break

                leaf_items = []
                if leaf_response:
                    for msg in leaf_response:
                        if hasattr(msg, "items"):
                            leaf_items.extend(msg.items)

                leaf_calls = [
                    i for i in leaf_items if isinstance(i, FunctionCallContent)
                ]
                if not leaf_calls:
                    self.logger.info("  No function call at leaf — branch abandoned")
                    outcome["action"] = "no_function_call"
                    outcome["reason"] = (
                        f"leaf reply carried no function call at {current_pk}"
                    )
                    break

                leaf_results = await self._execute_tool_calls(
                    leaf_calls, slave_kernel, leaf_history
                )

                # The first confirm/conclude decides the branch. #2972 — a
                # NEGATIVE verdict is read here too: the model that says
                # "matches=false" has refused this leaf, and the refusal is
                # named rather than left to fall through the loop into a
                # silent abandonment.
                for lr in leaf_results:
                    func_name = lr.get("function_name")
                    if func_name == "confirm_fallacy":
                        if "confirmed" not in lr:
                            continue  # tool failure, not a verdict
                        # #3391 — the register verdict is a FIELD, and it wins
                        # over the boolean: a proportionate appeal is the
                        # family's own negative answer. It is recorded as its
                        # OWN outcome (never as a bare refusal, never as a
                        # confirmed fallacy) — "legitimate in its register" is
                        # an answer this descent can now give.
                        _register_test = register_test_of(lr)
                        if _register_test == REGISTER_TEST_PROPORTIONATE:
                            self.logger.info(
                                "  Legitimate in its register at "
                                f"{current_pk}: {lr.get('justification', '')}"
                            )
                            outcome["action"] = "legitimate_in_register"
                            outcome["reason"] = str(
                                lr.get("justification", lr.get("reason", ""))
                            )
                            outcome["register_test"] = _register_test
                            return None
                        if not lr.get("confirmed"):
                            self.logger.info(
                                "  Leaf refused by the model's verdict: "
                                f"{lr.get('reason', lr.get('justification', ''))}"
                            )
                            # #3416 — a refusal that cites the document's own
                            # words is its own outcome, not a bare "refused":
                            # the report can then say the attribution was
                            # refuted BY the document, and by which sentence.
                            # A refusal with no citation stays "refused" — an
                            # absent citation is not a refutation.
                            _cited = normalize_document_statement(
                                lr.get("document_statement")
                            )
                            # #3956 — a citation speaks for the document only
                            # when it IS one of the statements the prompt
                            # handed over. Anything else (a paraphrase, a span
                            # of the unit, a sentence the document does not
                            # contain) stays a bare refusal — what it was
                            # before #3416 — and the text does not travel.
                            _matched = bool(_cited) and document_statement_matches(
                                _cited, _statements
                            )
                            if _matched:
                                outcome["action"] = "refuted_by_document"
                                outcome["reason"] = str(
                                    lr.get("reason", lr.get("justification", ""))
                                )
                                outcome["document_statement"] = _cited
                            else:
                                outcome["action"] = "refused"
                                outcome["reason"] = str(
                                    lr.get("reason", lr.get("justification", ""))
                                )
                                if _cited:
                                    # #3956 — counted, never carried: the
                                    # strict rule's cost is a figure, not a
                                    # guess.
                                    outcome["citation_unmatched"] = True
                            return None
                        leaf_depth = int(current_node.get("depth", 0))
                        # Register leaf confirmation for supersession (RA-3 #1048).
                        # #3029 — no fabricated number: the confidence is
                        # whatever confirm_fallacy measured, legitimately None
                        # when the model omitted or garbled it (the reason then
                        # travels in confidence_note, #3034); the tracker gets
                        # the measurement, not an invented default.
                        if supersession_tracker is not None:
                            supersession_tracker.register(
                                current_pk,
                                leaf_depth,
                                lr.get("confidence"),
                            )
                        # #3180 — the leaf verdict says whose move it is when
                        # the model can tell; silence stays silence. #3741 —
                        # read on the frame: inside a bracketed note the
                        # silence is the note's, not the speaker's.
                        move_author, move_author_label = _move_author_pair_on_frame(
                            lr, _frame
                        )
                        outcome["action"] = "confirmed"
                        outcome["reason"] = str(lr.get("justification", ""))
                        return IdentifiedFallacy(
                            fallacy_type=lr.get("name", lr.get("name_fr", leaf_name)),
                            taxonomy_pk=current_pk,
                            taxonomy_path=current_node.get("path", ""),
                            explanation=lr.get("justification", ""),
                            confidence=lr.get("confidence"),
                            # #3029 (R1089) — the tool's note travels with the
                            # detection: the reason a confidence is None stays
                            # readable downstream instead of dying in the tool
                            # result (it had no reader before this field).
                            confidence_note=lr.get("confidence_note") or "",
                            move_author=move_author,
                            move_author_label=move_author_label,
                            # #3391 — the test that stands the flag, when the
                            # model applied one (disproportionate at this
                            # point: proportionate returned above).
                            register_test=_register_test,
                            navigation_trace=navigation_trace,
                            family=current_node.get("Famille", ""),
                            depth=leaf_depth,
                        )
                    if func_name == "conclude_no_fallacy":
                        self.logger.info(
                            f"  Leaf not confirmed: {lr.get('reason', '')}"
                        )
                        outcome["action"] = "concluded_no_fallacy"
                        outcome["reason"] = str(lr.get("reason", ""))
                        return None

                # A leaf reply whose tool calls carried no verdict: neither a
                # confirmation nor a refusal was read. #3376 — name it instead
                # of letting the branch disappear without a reason.
                outcome["action"] = "no_verdict"
                outcome["reason"] = (
                    f"leaf tool calls carried no verdict at {current_pk}"
                )
                break

            # Build double-selection prompt with memory of reasons
            parent_name = current_node.get(
                f"text_{self.language}", current_node.get("nom_vulgarisé", current_pk)
            )
            parent_desc = current_node.get(f"desc_{self.language}", "")
            parent_example = current_node.get(f"example_{self.language}", "")

            # Memory of reasons: include previous reasoning
            reasoning_context = ""
            if reasoning_history:
                reasoning_context = (
                    "\n--- PREVIOUS REASONING (for context) ---\n"
                    + "\n".join(
                        f"{i+1}. {r}" for i, r in enumerate(reasoning_history[-3:])
                    )
                    + "\n"
                )

            options_text = (
                f"\n--- OPTIONS at depth {current_node.get('depth', '?')} ---\n"
            )
            # Double intention: Parent can be re-selected to confirm
            options_text += (
                f"[CONFIRM] {parent_name} (ID: {current_pk})\n"
                f"  Description: {parent_desc}\n"
            )
            if parent_example:
                options_text += f"  Example: {parent_example[:200]}\n"
            options_text += (
                "  → Select this node AGAIN "
                f"(confirm_fallacy with node_pk='{current_pk}', matches=true) "
                "if this level GENUINELY names the fallacy the text exhibits "
                "and you want to STOP here.\n"
            )

            # FB-30 (#1107): multi-level cluster, not just immediate children.
            # The LLM sees a truncated subtree NAV_CLUSTER_DEPTH levels deep,
            # so it can jump levels by calling explore_branch on a grandchild
            # PK directly (the original summer-2025 agentic design), rather
            # than descending one level per iteration.
            options_text += (
                f"\n[EXPLORE DEEPER] — subtree under {parent_name} "
                f"(showing {self.NAV_CLUSTER_DEPTH + 1} levels; "
                "you may explore ANY listed node, not only the immediate children):\n"
            )
            options_text += self._render_subtree_cluster(
                current_pk, max_levels=self.NAV_CLUSTER_DEPTH
            )

            prompt = (
                f'Text to analyze: "{window_text}"\n'
                f"{statement_block}{frame_block}\n"
                f"You are navigating the fallacy taxonomy. Current position: {parent_name}\n"
                f"{reasoning_context}"
                f"{options_text}\n"
                f"{guarded_instruction}{frame_instruction}"
                "Choose ONE action:\n"
                "- Call confirm_fallacy(node_pk='<any_listed_pk>') to explore a node — "
                "you may jump several levels deep by picking a grandchild/great-grandchild PK directly\n"
                f"- Call confirm_fallacy(node_pk='{current_pk}', matches=true, "
                "justification='...', "
                f"move_author='{move_author_values()}', move_author_label='...', "
                "register_test='proportionate|disproportionate') when this level "
                "GENUINELY names the fallacy the text exhibits, and you want to "
                "stop here. "
                # #3747 — the same clause as the leaf shape: one definition.
                f"{move_author_definitions_fr()}\n"
                # #3391 — the register family's negative answer, as a shape.
                "- Call confirm_fallacy(matches=false, "
                "register_test='proportionate', justification='...') when the "
                "fallacy here is an appeal to emotion, loyalty, the flag, "
                "pride, pity or fear AND that node's own conditions hold as a "
                "proportionality test against what the text itself states: "
                "legitimate in its register, not a fallacy.\n"
                "- Call conclude_no_fallacy(reason='...') if no match in this branch\n"
                "You MUST call exactly one function."
            )

            history = ChatHistory(
                system_message=(
                    "You are a fallacy classifier navigating a taxonomy tree. "
                    "Your goal is to find the MOST SPECIFIC (deepest) matching fallacy. "
                    "You MUST call one of the available functions. "
                    "Do NOT respond with text — only function calls.\n\n"
                    "CRITICAL MULTI-BRANCH INSTRUCTION:\n"
                    "1. When selecting among children, PREFER exploring MULTIPLE children (call explore_branch "
                    "   multiple times) rather than stopping immediately at the current level.\n"
                    "2. Confirm at the current level when EITHER: (a) you are at a LEAF node, OR "
                    "   (c) every available child is a NARROWER SPECIALIZATION than the fallacy the "
                    "   text actually exhibits. For (c): if the "
                    "   current node correctly names the fallacy but its children each describe a "
                    "   more specific sub-case the argument does NOT instantiate (e.g. the current "
                    "   node is 'circular reasoning' but the only child is a specific named variant "
                    "   like a Cartesian circle that the text is not), confirm the current node rather "
                    "   than descending to a leaf that will not match. Descending to a non-matching "
                    "   leaf only to then conclude_no_fallacy loses a correct classification.\n"
                    "3. A node that merely does not match is NOT a confirmation. If you stop here "
                    "   because no child fits better — the node names a fallacy the text does not "
                    "   genuinely exhibit — pass matches=false on confirm_fallacy, or call "
                    "   conclude_no_fallacy: the branch is then recorded as unconfirmed, which is "
                    "   the honest outcome. Never pass matches=true to avoid returning nothing.\n"
                    "4. Do NOT call conclude_no_fallacy prematurely. The text likely contains "
                    "   fallacies in multiple branches. Abandon a branch only if you are CERTAIN "
                    "   there is no match at ANY descendant.\n\n"
                    # #3391 — the register test (the taxonomy node's own
                    # conditions, not a new rule) and the self-correction
                    # reading, with the anti-pendulum stated in the same
                    # breath: the test can not be passed by lowering every flag.
                    "REGISTER TEST — the emotion, loyalty and flag family "
                    "carries its own test, and the node's own conditions state "
                    "it: is the emotion, and the call it drives, proportionate "
                    "to what the text ITSELF states — its facts and its stakes? "
                    "A mobilisation address whose call matches what the text "
                    "states is LEGITIMATE IN ITS REGISTER: pass matches=false "
                    "with register_test='proportionate' (recorded as its own "
                    "outcome, not dropped). An appeal that drives PAST the "
                    "stated facts is disproportionate: confirm it with "
                    "register_test='disproportionate'. The cap is the same for "
                    "every side — a disproportionate appeal stays flagged, "
                    "whoever the speaker.\n"
                    "SELF-CORRECTION — when the text revises or restricts its "
                    "own preceding wording, that revision is not a false "
                    "implication of the wording it corrects: a false "
                    "implication needs the misleading reading to be left "
                    "standing.\n\n"
                    "IMPORTANT: Only confirm a fallacy if the reasoning in the text is "
                    "genuinely fallacious. Legitimate uses of authority, emotion, "
                    "tradition are NOT fallacies.\n\n"
                    "DETECTION GUIDANCE — INDIRECT FORMS:\n"
                    "Circular reasoning (petitio principii): The conclusion may be "
                    "re-injected as a premise through PARAPHRASE, not literal repetition. "
                    "Watch for: restating the claim in different words as if it were new "
                    "evidence; using a synonym or reworded assertion as justification. "
                    "This includes implicit circularity where the premise presupposes "
                    "the conclusion without stating it outright.\n"
                    "Appeal to emotion: Distinguish between (a) an argument where emotion "
                    "is the PRIMARY OPERATOR — fear, indignation, pride, pity, loyalty "
                    "DRIVE the persuasion instead of reasons — and (b) an argument that "
                    "merely ILLUSTRATES with emotional language but provides substantive "
                    "reasoning. Only (a) is fallacious. Look for: arguments that would "
                    "collapse if the emotional charge were removed; moral-duty framing "
                    "that replaces logical justification; urgency appeals that bypass evidence."
                )
            )
            history.add_user_message(prompt)

            try:
                response = await asyncio.wait_for(
                    self._llm_call_with_cap_refusal(
                        lambda pinned: self.llm_service.get_chat_message_contents(
                            chat_history=history,
                            settings=pinned,
                            kernel=slave_kernel,
                        ),
                        slave_settings,
                        "branch exploration",
                    ),
                    timeout=30.0,
                )
            except asyncio.TimeoutError:
                self.logger.warning(
                    f"  LLM call timed out during branch exploration at {current_pk}"
                )
                outcome["action"] = "timeout"
                outcome["reason"] = f"navigation call timed out at {current_pk}"
                break
            except Exception as e:
                self.logger.warning(f"  LLM call failed during branch exploration: {e}")
                outcome["action"] = "error"
                outcome["reason"] = f"navigation call failed: {type(e).__name__}: {e}"
                break

            # Extract function calls from response
            all_items = []
            if response:
                for msg in response:
                    if hasattr(msg, "items"):
                        all_items.extend(msg.items)

            tool_calls = [i for i in all_items if isinstance(i, FunctionCallContent)]
            if not tool_calls:
                self.logger.info("  No function calls in response — branch exhausted")
                outcome["action"] = "no_function_call"
                outcome["reason"] = (
                    f"navigation reply carried no function call at {current_pk}"
                )
                break

            # Execute tool calls
            tool_results = await self._execute_tool_calls(
                tool_calls, slave_kernel, history
            )

            # Classify the LLM's tool calls. Original behaviour: the first
            # confirm/conclude decides the branch; explore_branch advances the
            # path. RA-3 #1048 item 2: capture *all* explore targets so extra
            # promising children can be fanned out as bounded concurrent
            # sub-branches instead of being silently dropped.
            confirm_result = None
            conclude_result = None
            refused_result = None
            explore_targets: List[Tuple[str, dict]] = []  # (next_pk, node_info)
            for result in tool_results:
                func_name = result.get("function_name", "")
                if func_name == "confirm_fallacy":
                    # #2972 — le verdict est lu sur le CHAMP ``confirmed``,
                    # jamais sur la prose. Un appel avec ``matches=False``
                    # rend ``confirmed: False`` : le modèle a dit non, et
                    # c'est cette réponse qui décide. Sans cette branche,
                    # l'appel ne tombait dans AUCUN cas et était ignoré en
                    # silence (la boucle poursuivait, puis ``break`` sur des
                    # cibles vides) — le refus devenait un abandon muet.
                    #
                    # Un appel qui n'a PAS rendu de verdict (échec d'exécution
                    # → ``{"error": ...}``) n'est ni une confirmation ni un
                    # refus : il est ignoré, comme avant, pour ne pas faire
                    # passer un incident d'outil pour un jugement du modèle.
                    if "confirmed" not in result:
                        continue
                    if result.get("confirmed"):
                        confirm_result = result
                    else:
                        refused_result = result
                    break
                elif func_name == "conclude_no_fallacy":
                    conclude_result = result
                    break
                elif func_name == "explore_branch":
                    node_info = result.get("node", {})
                    next_pk = node_info.get("pk", "")
                    if next_pk and next_pk != current_pk:
                        explore_targets.append((next_pk, node_info))

            # --- Decision, in priority order (preserves original semantics) ---
            if confirm_result is not None:
                confirmed_pk = confirm_result.get("pk", "")
                confirmed_node = self.taxonomy_navigator.get_node(confirmed_pk)
                confirmed_depth = (
                    int(confirmed_node.get("depth", 0)) if confirmed_node else 0
                )
                justification = confirm_result.get("justification", "")

                # Capture reasoning for memory.
                # #3525 — name the node the verdict CONFIRMS. This line used to
                # print the explored parent's name beside the confirmed child's
                # depth, and when the model omits its justification it is the
                # only text the finding carries — the reader was told one node
                # and given another.
                if confirmed_node:
                    confirmed_name = (
                        confirmed_node.get(f"text_{self.language}")
                        or confirmed_node.get("nom_vulgarisé")
                        or confirmed_pk
                    )
                else:
                    confirmed_name = confirmed_pk
                reasoning_summary = (
                    f"Confirmed {confirmed_name} "
                    f"at depth {confirmed_depth}: {justification}"
                )
                reasoning_history.append(reasoning_summary)

                # Reject too-shallow confirmations — force deeper exploration
                if confirmed_depth < self.MIN_CONFIRM_DEPTH and children:
                    self.logger.info(
                        f"  Confirmation at depth {confirmed_depth} rejected "
                        f"(min={self.MIN_CONFIRM_DEPTH}), forcing deeper exploration"
                    )
                    # Pick the first child as default deeper path
                    first_child = children[0]
                    current_pk = first_child.get("PK", "")
                    navigation_trace.append(current_pk)
                    continue  # re-iterate outer loop with new current_pk

                # Build full explanation with reasoning history
                full_explanation = justification
                if reasoning_history:
                    full_explanation += (
                        f" | Reasoning path: {'; '.join(reasoning_history)}"
                    )

                # Register confirmation for branch supersession (RA-3 #1048).
                # #3029 — no fabricated 0.7 (same rule as the leaf site above).
                if supersession_tracker is not None:
                    supersession_tracker.register(
                        confirmed_pk,
                        confirmed_depth,
                        confirm_result.get("confidence"),
                    )

                # #3180 — same rule as the leaf site: the confirm verdict
                # carries the author pair when the model stated it.
                # #3741 — read on the frame, as at the leaf.
                move_author, move_author_label = _move_author_pair_on_frame(
                    confirm_result, _frame
                )
                # #3391 — same rule as the leaf site: the register verdict is
                # a field, and a proportionate one is the family's own negative
                # answer — recorded as its own outcome, never as a fallacy.
                _register_test = register_test_of(confirm_result)
                if _register_test == REGISTER_TEST_PROPORTIONATE:
                    self.logger.info(
                        f"  Legitimate in its register at {confirmed_pk}: "
                        f"{justification}"
                    )
                    outcome["action"] = "legitimate_in_register"
                    outcome["reason"] = str(justification)
                    outcome["register_test"] = _register_test
                    return None
                outcome["action"] = "confirmed"
                outcome["reason"] = str(justification)
                return IdentifiedFallacy(
                    fallacy_type=confirm_result.get(
                        "name",
                        confirm_result.get("name_fr", confirm_result.get("pk", "")),
                    ),
                    taxonomy_pk=confirmed_pk,
                    taxonomy_path=confirm_result.get("path", ""),
                    explanation=full_explanation,
                    confidence=confirm_result.get("confidence"),
                    # #3029 (R1089) — same as the leaf site: the note travels.
                    confidence_note=confirm_result.get("confidence_note") or "",
                    move_author=move_author,
                    move_author_label=move_author_label,
                    # #3391 — the test that stands the flag (the proportionate
                    # case returned above).
                    register_test=_register_test,
                    navigation_trace=navigation_trace,
                    family=current_node.get("Famille", ""),
                    depth=confirmed_depth,
                )

            if refused_result is not None:
                # #2972 — le modèle a rendu un verdict NÉGATIF sur ce nœud :
                # rien n'est stocké comme confirmé, et le motif n'est pas
                # perdu (il part dans l'historique de raisonnement qui suit
                # les branches voisines et dans le log). C'est la sortie
                # honnête que le prompt demandait de ne plus éviter.
                reason = refused_result.get("reason") or refused_result.get(
                    "justification", "no reason"
                )
                reasoning_summary = (
                    f"Refused {current_node.get(f'text_{self.language}', current_pk)}: "
                    f"{reason}"
                )
                reasoning_history.append(reasoning_summary)
                self.logger.info(f"  Branch refused by the model's verdict: {reason}")
                # #3391 — a refusal that carries the register verdict is the
                # family's own answer, named apart from a plain refusal.
                if register_test_of(refused_result) == REGISTER_TEST_PROPORTIONATE:
                    outcome["action"] = "legitimate_in_register"
                    outcome["register_test"] = REGISTER_TEST_PROPORTIONATE
                else:
                    # #3416 — same rule as the leaf site: a refusal that cites
                    # the document's own words is refuted BY the document, and
                    # the citation travels with the outcome. No citation ⇒ the
                    # historical "refused", unchanged.
                    _cited = normalize_document_statement(
                        refused_result.get("document_statement")
                    )
                    # #3956 — same rule as the leaf site: the citation must
                    # be one of the statements the walk handed over. Any
                    # other non-empty citation leaves the historical refusal
                    # and does not travel; it is counted, never carried.
                    if _cited and document_statement_matches(_cited, _statements):
                        outcome["action"] = "refuted_by_document"
                        outcome["document_statement"] = _cited
                    else:
                        outcome["action"] = "refused"
                        if _cited:
                            outcome["citation_unmatched"] = True
                outcome["reason"] = str(reason)
                return None

            if conclude_result is not None:
                reason = conclude_result.get("reason", "no reason")
                # Capture reasoning for memory
                reasoning_summary = f"Abandoned {current_node.get(f'text_{self.language}', current_pk)}: {reason}"
                reasoning_history.append(reasoning_summary)
                self.logger.info(f"  Branch abandoned: {reason}")
                outcome["action"] = "concluded_no_fallacy"
                outcome["reason"] = str(reason)
                return None

            if not explore_targets:
                self.logger.info("  explore_branch returned same/empty node")
                outcome["action"] = "no_target"
                outcome["reason"] = "explore_branch returned the same or an empty node"
                break

            # RA-3 #1048 item 2: the top child stays the primary path; extra
            # promising children are fanned out as bounded concurrent
            # sub-branches (additive — the primary path is never regressed).
            primary_pk, primary_info = explore_targets[0]
            extras = explore_targets[1:]
            if (
                extras
                and self.ENABLE_SUBBRANCH_FANOUT
                and results_sink is not None
                and supersession_tracker is not None
            ):
                await self._fanout_subbranches(
                    extras,
                    source_text,
                    slave_kernel,
                    slave_settings,
                    reasoning_history,
                    supersession_tracker,
                    results_sink,
                    quote=quote,
                    outcomes=outcomes,
                )

            # Capture reasoning for memory - why the primary branch was chosen
            primary_name = primary_info.get(
                "name", primary_info.get("name_fr", primary_pk)
            )
            reasoning_history.append(
                f"Explored {primary_name} from "
                f"{current_node.get(f'text_{self.language}', current_pk)}"
            )
            current_pk = primary_pk
            navigation_trace.append(current_pk)
            self.logger.info(
                f"  Exploring deeper: {primary_name} "
                f"(reasoning history: {len(reasoning_history)} steps)"
            )

        # The while loop ended without a terminal verdict: the per-branch call
        # budget (MAX_NAVIGATION_LLM_CALLS) ran out. #3376 — say it, so a cut
        # branch is never read as a judgment.
        if not outcome.get("action") or outcome["action"] == "incomplete":
            outcome["action"] = "budget"
            outcome["reason"] = (
                f"per-branch call budget ({self.MAX_NAVIGATION_LLM_CALLS}) exhausted"
            )
        return None

    async def _fanout_subbranches(
        self,
        extras: List[Tuple[str, dict]],
        argument_text: str,
        slave_kernel: Kernel,
        slave_settings: OpenAIPromptExecutionSettings,
        reasoning_history: List[str],
        supersession_tracker: "_BranchSupersessionTracker",
        results_sink: List[IdentifiedFallacy],
        quote: str = "",
        outcomes: Optional[List[Dict[str, Any]]] = None,
    ) -> None:
        """Explore extra promising children as bounded concurrent sub-branches.

        RA-3 #1048 item 2. When a fork yields more than one promising child the
        primary path follows the top child (handled by the caller) and the next
        few are explored concurrently here. Results are appended to
        *results_sink* — additive, so the primary single-path descent is never
        regressed. Bounded by:

          - ``SUBBRANCH_FANOUT_WIDTH`` (extra children spawned per fork), and
          - the tracker's shared global fan-out budget (per analysis),

        and pruned by the supersession tracker (dead-end / superseded
        sub-branches abandon early). Anti-pendule #1019: fan-out is capped, not
        unbounded — it mirrors the agentic navigation's
        ``MAX_NAVIGATION_LLM_CALLS`` discipline.
        """
        tasks = []
        for sub_pk, sub_info in extras[: self.SUBBRANCH_FANOUT_WIDTH]:
            if not supersession_tracker.try_consume_fanout():
                self.logger.info("  Sub-branch fan-out budget exhausted")
                break
            sub_name = sub_info.get("name", sub_info.get("name_fr", sub_pk))
            self.logger.info(f"  Fan-out sub-branch: {sub_name} (PK: {sub_pk})")
            tasks.append(
                self._explore_single_branch(
                    argument_text,
                    sub_pk,
                    slave_kernel,
                    slave_settings,
                    reasoning_history=list(reasoning_history),
                    supersession_tracker=supersession_tracker,
                    results_sink=results_sink,
                    quote=quote,
                    outcomes=outcomes,
                )
            )
        if not tasks:
            return
        if self.descent_sequential:
            # #2324 : le fan-out suit la même discipline que le Phase 2 —
            # l'ordre d'arrivée dans ``results_sink`` devient déterministe.
            sub_results = []
            for task in tasks:
                try:
                    sub_results.append(await task)
                except Exception as exc:  # noqa: BLE001 — parité gather
                    sub_results.append(exc)
        else:
            sub_results = await asyncio.gather(*tasks, return_exceptions=True)
        for r in sub_results:
            if isinstance(r, IdentifiedFallacy):
                results_sink.append(r)
            elif isinstance(r, BaseException):
                self.logger.warning(f"  Sub-branch fan-out error: {r}")

    @kernel_function(
        name="run_guided_analysis",
        description=(
            "Analyze text for fallacies using hierarchical taxonomy navigation. "
            "Uses iterative deepening with parallel branch exploration, "
            "falling back to one-shot if needed."
        ),
    )
    async def run_guided_analysis(
        self,
        argument_text: Annotated[str, "The text to analyze for fallacies"],
        trace_log_path: Optional[str] = None,
        use_one_shot: bool = False,
        document_statements: Optional[Any] = None,
        document_frame: Optional[Any] = None,
        allow_no_proposition: bool = False,
        stated_author: Optional[str] = None,
    ) -> Annotated[str, "JSON result with identified fallacies"]:
        """Execute hierarchical fallacy detection with one-shot fallback.

        Algorithm:
        1. Present root categories to slave LLM
        2. Slave selects candidate branches (via explore_branch calls)
        3. For each candidate, iterative deepening with double-selection
        4. Parallel exploration of up to MAX_BRANCHES branches
        5. If no result, fall back to one-shot full-taxonomy approach

        FB-30 (#1107): the mechanical per-level beam descent is removed.
        Agentic navigation in step 3 now has no depth cap (taxonomy leaves are
        the only cap) and shows the LLM a multi-level cluster so it can jump
        levels — restoring the original summer-2025 design by subtraction.

        #3416 — ``document_statements`` carries the document's OWN words
        about the claim the unit states (``first_reading.
        document_statements_for_unit``: a concession the first reading
        recorded, overlapping or adjacent to the unit). They are evidence,
        never a verdict: the descent reads them before confirming a
        circular-reasoning or hasty-generalisation node, and a confirmation
        whose presupposition they refute is refused WITH the citation.
        Empty or None keeps every prompt byte-identical to the pre-#3416
        path — a document that says nothing about the claim is no evidence
        either way.

        #3428 — ``document_frame`` carries the document's frame AROUND the
        unit (``first_reading.document_frame_for_unit``: the whole
        sentences before the unit, up to the frame's cap (#3741), the
        sentence after, and the verbatim passage a paraphrase
        restates). It is evidence, never a verdict: the descent reads it
        with the unit and judges the claim as stated — its modality, a
        conditional frame, irony, a pronoun's antecedent. Empty or None
        keeps every prompt byte-identical to the pre-#3428 path — a unit
        whose provenance carries no offset gets no window, not an invented
        one.

        #3584 — ``allow_no_proposition`` offers the one-shot's abstention
        (answer "none" when the passage holds no proposition at all). It is
        the PER-ARGUMENT caller that sets it: the measured defect is a unit
        filed at 0.98-0.99 whose own justification said the passage holds
        nothing. Unset keeps the document prompt byte-identical to the
        pre-#3584 one, so no recorded replay key moves (#3416/#3428 rule).

        #3747 — ``stated_author`` is whose move the unit's EXTRACTION says
        the unit is (``argument_provenance[unit]["move_author"]``, #3754). The
        walk was never told it, and the two readings diverged with nothing
        naming it. The three per-unit asks (leaf confirmation, navigation,
        one-shot) carry it as one reading, not a ruling: the walk keeps the
        right to answer another author. Unset, or outside the closed
        vocabulary, keeps every prompt byte-identical to the pre-#3747 one.

        #3741 (item 197) — the stored unit's trailing ``[quote: "…"]`` is the
        extraction pass's own copy of the document's words at that place, and
        the walk reads the unit WITHOUT it: handed to the asks, the copy was
        read as evidence — first as a third party's quotation (measured,
        c25), then, once #3978 denied that, as the support the speaker
        offered (measured, c26 d4). The frame already hands the document's
        own words where the unit was extracted; a text without the notation
        is returned unchanged, so the document pass and the anchored units
        keep their prompts byte for byte (#3416/#3428/#3557/#3747 rule).
        """
        # #3741 (item 197) — the unit is read without the pipeline's copy.
        argument_text = strip_quote_tail(argument_text)
        file_handler = self._attach_trace_handler(trace_log_path)

        try:
            self.logger.info(f"--- Fallacy Analysis for: '{argument_text[:80]}...' ---")

            # #3416 — one normalisation for every branch (and the one-shot
            # fallback): quotes deduplicated, empties dropped, bounded.
            _statements = _document_statement_lines(document_statements)
            # #3428 — same rule for the frame: normalised once, carried by
            # every branch and the one-shot fallback alike.
            _frame = _document_frame_parts(document_frame)
            # #3747 — the stated author rides that frame record to every
            # per-unit ask; the wide net is not told (it selects candidate
            # nodes over the text, it attributes nothing).
            _stated = normalize_move_author(stated_author)
            if _stated:
                _frame["stated_author"] = _stated

            # Direct one-shot mode if requested
            if use_one_shot:
                return self._mark_regime(
                    await self._run_one_shot(
                        argument_text,
                        _statements,
                        document_frame=_frame,
                        allow_no_proposition=allow_no_proposition,
                    ),
                    "one_shot",
                )

            # Phase 1: Wide-net candidate selection (#578)
            candidate_pks = await self._wide_net_candidates(argument_text)
            if not candidate_pks:
                self.logger.info(
                    "Wide-net produced no candidates — falling back to one-shot"
                )
                _fallback = self._mark_fallback(
                    await self._run_one_shot(
                        argument_text,
                        _statements,
                        document_frame=_frame,
                        allow_no_proposition=allow_no_proposition,
                    )
                )
                return self._mark_regime(_fallback, "one_shot")

            self.logger.info(
                f"Phase 1: {len(candidate_pks)} wide-net candidates: {candidate_pks}"
            )

            # Phase 2: Parallel iterative deepening on ALL candidates
            slave_kernel, slave_settings = self._create_slave_kernel()
            # Branch supersession tracker (RA-3 #1048) — shared across branches.
            # The fan-out budget bounds recursive sub-branch exploration
            # (item 2) across the whole analysis.
            tracker = self._BranchSupersessionTracker(
                self.taxonomy_navigator,
                fanout_budget=(
                    self.SUBBRANCH_FANOUT_BUDGET if self.ENABLE_SUBBRANCH_FANOUT else 0
                ),
                descent_call_budget=self.DESCENT_TOTAL_CALL_BUDGET,
            )
            # Sink collecting fan-out sub-branch results (RA-3 #1048 item 2).
            # Additive: top-level branch primaries return via the gather below;
            # any extra promising children explored as sub-branches land here.
            fanout_sink: List[IdentifiedFallacy] = []
            # #3376 — one entry per branch (document-level and fan-out alike):
            # start PK, terminal action, the model's reason, and where that
            # branch's window sat. A branch that ends without a confirmed
            # fallacy used to leave no trace of why it ended.
            branch_outcomes: List[Dict[str, Any]] = []
            # #3376 — the reading record's per-branch offsets describe THIS
            # run: a plugin instance reused across runs must not append.
            self._descent_reads = []
            exploration_tasks = [
                self._explore_single_branch(
                    argument_text,
                    pk,
                    slave_kernel,
                    slave_settings,
                    reasoning_history=None,
                    supersession_tracker=tracker,
                    results_sink=fanout_sink,
                    quote=self._wide_net_quotes.get(pk, ""),
                    outcomes=branch_outcomes,
                    document_statements=_statements,
                    document_frame=_frame,
                )
                for pk in candidate_pks
            ]
            if self.descent_sequential:
                # #2324 : une branche après l'autre, dans l'ordre des candidats
                # — même exceptions que ``gather(return_exceptions=True)`` :
                # une branche qui échoue n'interrompt pas les suivantes.
                branch_results = []
                for task in exploration_tasks:
                    try:
                        branch_results.append(await task)
                    except Exception as exc:  # noqa: BLE001 — parité gather
                        branch_results.append(exc)
            else:
                branch_results = await asyncio.gather(
                    *exploration_tasks, return_exceptions=True
                )

            # Phase 3: Collect + dedup by leaf taxonomy_pk (keep highest confidence)
            identified = []
            seen_pks = {}
            total_iterations = 0
            if tracker.confirmation_count > 0 or tracker.superseded_count > 0:
                self.logger.info(
                    f"Branch supersession: {tracker.confirmation_count} confirmed, "
                    f"{tracker.superseded_count} branches superseded"
                )
            for result in branch_results:
                if isinstance(result, Exception):
                    self.logger.warning(f"Branch exploration error: {result}")
                    continue
                if isinstance(result, IdentifiedFallacy):
                    total_iterations += len(result.navigation_trace)
                    leaf_pk = result.fallacy_type
                    # #3029 — the leaf dedup compared confidences with >=,
                    # which crashes now that a confidence can be None (a
                    # reply that measured nothing). Same rule as the
                    # pipeline merges: measured outranks unmeasured, ties
                    # keep the incumbent (confidence_outranks).
                    if leaf_pk in seen_pks and not confidence_outranks(
                        result.confidence, seen_pks[leaf_pk].confidence
                    ):
                        continue
                    seen_pks[leaf_pk] = result
                    identified = [r for r in identified if r.fallacy_type != leaf_pk]
                    identified.append(result)

            # Merge fan-out sub-branch results (RA-3 #1048 item 2) with the same
            # dedup-by-leaf rule (keep highest confidence per leaf PK).
            for result in fanout_sink:
                total_iterations += len(result.navigation_trace)
                leaf_pk = result.fallacy_type
                if leaf_pk in seen_pks and not confidence_outranks(
                    result.confidence, seen_pks[leaf_pk].confidence
                ):
                    continue
                seen_pks[leaf_pk] = result
                identified = [r for r in identified if r.fallacy_type != leaf_pk]
                identified.append(result)
            if tracker.fanout_spawned:
                self.logger.info(
                    f"Sub-branch fan-out explored {tracker.fanout_spawned} "
                    f"extra branch(es) (RA-3 #1048 item 2)"
                )

            if identified:
                # #3453 — None-safe: a measured confirmation outranks an
                # unmeasured one (the dedup's own rule, confidence_outranks).
                identified.sort(
                    key=lambda f: confidence_sort_key(f.confidence), reverse=True
                )
                # FB-30 (#1107): the mechanical beam descent (_beam_descent,
                # Phase 3b) is removed — restored agentic navigation in
                # _explore_single_branch (no depth cap + multi-level cluster)
                # now reaches deep/lateral nodes directly. Method label no
                # longer carries the "_beam" suffix.
                method = "wide_net_parallel"
                analysis_result = FallacyAnalysisResult(
                    fallacies=identified,
                    exploration_method=method,
                    branches_explored=len(candidate_pks),
                    total_iterations=total_iterations,
                    # #3391 — the branch record rides the MODEL result too: a
                    # named outcome ('legitimate_in_register', 'refused',
                    # 'concluded_no_fallacy'...) is an answer the descent gave,
                    # and dropping it here made every one of them look like
                    # silence (#3376's point, on the shape that actually
                    # reaches the phase output).
                    branch_outcomes=branch_outcomes,
                )
                self.logger.info(
                    f"--- Analysis complete: {len(identified)} fallacies identified "
                    f"via {method} ({len(candidate_pks)} branches) ---"
                )
                result_json = analysis_result.model_dump_json(indent=2)
                # FB-35 (#1121): surface the global descent-call diagnostic
                # always (calls made across all branches + sub-branches) and a
                # fail-loud marker when the budget was hit. When exceeded, the
                # fallacies above are PARTIAL (the descent was cut short) —
                # flagged honestly so the report/convergence layer marks the
                # phase degraded (anti-theater #1019).
                result_obj = json.loads(result_json)
                result_obj["descent_calls_made"] = tracker.descent_calls_made
                # #3376 — how every branch ended, with its reason: the record
                # the next paid run reads to tell "refused" from "the evidence
                # never reached the window".
                result_obj["branch_outcomes"] = branch_outcomes
                if tracker.descent_budget_exceeded:
                    result_obj["descent_budget_exceeded"] = True
                    result_obj["exploration_method"] = "wide_net_parallel_budget_capped"
                    result_json = json.dumps(result_obj, indent=2, ensure_ascii=False)
                else:
                    result_json = json.dumps(result_obj, indent=2, ensure_ascii=False)
                self._detach_trace_handler(file_handler)
                self._persist_trace(trace_log_path, analysis_result, argument_text)
                return self._mark_regime(result_json, "funnel")

            # Phase 4: Fallback to one-shot
            self.logger.info(
                "No fallacies found via iterative deepening — falling back to one-shot"
            )
            one_shot_result = await self._run_one_shot(argument_text)
            # FB-35 (#1121): surface the descent-call diagnostic on the one-shot
            # fallback too. ``descent_calls_made`` is always injected (it records
            # how many calls the iterative descent consumed before giving up),
            # and ``descent_budget_exceeded`` marks the degradation when the
            # descent was cost-capped (the one-shot itself is a single call —
            # unbounded-by-design — so the marker reflects that the ITERATIVE
            # descent was cut short).
            try:
                _os_obj = json.loads(one_shot_result)
                _os_obj["descent_calls_made"] = tracker.descent_calls_made
                # #3376 — the branches ran before the fallback; their ends are
                # part of why the run fell back, so they travel with it.
                _os_obj["branch_outcomes"] = branch_outcomes
                if tracker.descent_budget_exceeded:
                    _os_obj["descent_budget_exceeded"] = True
                one_shot_result = json.dumps(_os_obj, indent=2, ensure_ascii=False)
            except (json.JSONDecodeError, TypeError):
                pass
            self._detach_trace_handler(file_handler)
            if trace_log_path:
                try:
                    parsed = json.loads(one_shot_result)
                    if "fallacies" in parsed:
                        parsed["trace_note"] = "one_shot_fallback"
                        parsed["argument_excerpt"] = argument_text[:200]
                        check_plaintext_destination(trace_log_path)
                        trace_path = Path(trace_log_path)
                        trace_path.parent.mkdir(parents=True, exist_ok=True)
                        trace_path.write_text(
                            json.dumps(parsed, indent=2, ensure_ascii=False),
                            encoding="utf-8",
                        )
                except PlaintextDestinationError as refused:
                    self.logger.warning("One-shot trace not written: %s", refused)
                except (json.JSONDecodeError, TypeError):
                    pass
            return self._mark_regime(one_shot_result, "one_shot")

        except Exception as e:
            self.logger.error(f"Analysis error: {e}", exc_info=True)
            return json.dumps({"error": str(e), "fallacies": []})
        finally:
            self._detach_trace_handler(file_handler)

    def _detach_trace_handler(
        self, file_handler: Optional[logging.FileHandler]
    ) -> None:
        """Close the descent log, so the JSON record can take its file.

        The log and the structured record share ``trace_log_path``. The log's
        handler is opened in mode ``"w"`` and keeps its own offset: writing
        the JSON under it, then logging one more line, puts that line at the
        old offset and leaves the gap filled with NUL bytes, and the file no
        longer parses. Safe to call twice.
        """
        if file_handler is not None:
            self.logger.removeHandler(file_handler)
            file_handler.close()

    def _attach_trace_handler(
        self, trace_log_path: Optional[str]
    ) -> Optional[logging.FileHandler]:
        """Build + attach the optional descent-trace FileHandler.

        Robust to a ``trace_log_path`` whose parent directory is missing or
        non-creatable (#1722). The caller — often the LLM via SK
        auto-function-invoke on the conversational path — may pass a POSIX path
        improvised on a Windows host; a non-creatable trace path must NOT kill
        the hierarchical taxonomy descent (#1019 family: a swallowed crash
        produces an invisible degradation). Creates the parent dir; on failure
        falls back to no handler with a WARNING. Returns the handler (or None)
        so ``run_guided_analysis`` can detach it in its ``finally`` block.
        """
        if not trace_log_path or str(trace_log_path).strip() in ("", "None", "null"):
            return None
        try:
            check_plaintext_destination(str(trace_log_path))
            Path(str(trace_log_path)).parent.mkdir(parents=True, exist_ok=True)
            handler = logging.FileHandler(trace_log_path, mode="w", encoding="utf-8")
            handler.setFormatter(
                logging.Formatter(
                    "%(asctime)s - %(name)s - %(levelname)s - %(message)s"
                )
            )
            self.logger.addHandler(handler)
            return handler
        except (OSError, PermissionError, ValueError) as trace_exc:
            self.logger.warning(
                "trace_log_path '%s' unusable (%s); continuing without " "trace file",
                trace_log_path,
                trace_exc,
            )
            return None

    def _persist_trace(
        self,
        trace_log_path: Optional[str],
        result: "FallacyAnalysisResult",
        argument_text: str,
    ) -> None:
        """Persist structured taxonomy traversal trace to JSON file."""
        if not trace_log_path:
            return
        try:
            trace_entries = []
            for fallacy in result.fallacies:
                node = self.taxonomy_navigator.get_node(fallacy.taxonomy_pk)
                parent_chain = []
                if node and node.get("path"):
                    parent_chain = node["path"].split(" > ")
                trace_entries.append(
                    {
                        "taxonomy_node_id": fallacy.taxonomy_pk,
                        "fallacy_type": fallacy.fallacy_type,
                        "parent_chain": parent_chain,
                        "navigation_trace": fallacy.navigation_trace,
                        "decision_rationale": fallacy.explanation,
                        "citation_excerpt": argument_text[:200],
                        "confidence": fallacy.confidence,
                    }
                )

            trace_data = {
                "exploration_method": result.exploration_method,
                "branches_explored": result.branches_explored,
                "total_iterations": result.total_iterations,
                "traversal_paths": trace_entries,
            }

            check_plaintext_destination(trace_log_path)
            trace_path = Path(trace_log_path)
            trace_path.parent.mkdir(parents=True, exist_ok=True)
            trace_path.write_text(
                json.dumps(trace_data, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            self.logger.info(f"Trace persisted to {trace_log_path}")
        except Exception as e:
            self.logger.warning(f"Failed to persist trace: {e}")

    def _node_named_by(
        self, label: str, claimed_pk: str = ""
    ) -> Optional[Dict[str, Any]]:
        """The taxonomy node ``label`` names, or ``None`` (#3773 (b)).

        The node the reply itself named settles a name two rows carry. Every
        other reply — no PK, or a PK naming another node — gets the reader's
        answer: the first row whose name relates to the label. A label that
        names no node names none; nothing is invented for it (#1019).
        """
        claimed_pk = str(claimed_pk or "").strip()
        claimed = self.taxonomy_navigator.get_node(claimed_pk) if claimed_pk else None
        if claimed is not None and node_is_named(claimed, label):
            return claimed
        return lookup_taxonomy_name(label, self._nodes_by_name)

    def _with_taxonomy_node(self, fallacy: IdentifiedFallacy) -> IdentifiedFallacy:
        """Carry on ``fallacy`` the node its label names (#3773 (b))."""
        node = self._node_named_by(fallacy.fallacy_type, fallacy.taxonomy_pk)
        if node is None:
            return fallacy
        return fallacy.model_copy(
            update={
                "taxonomy_pk": str(node.get("PK", "")).strip(),
                "family": str(node.get("Famille", "")).strip(),
            }
        )

    def _match_taxonomy_name(self, text: str) -> str:
        """Try to find a taxonomy fallacy name within free-form LLM text (#655 Track KK).

        Returns the longest matching taxonomy name, or "" if nothing matches.
        """
        known_names: list[str] = []
        for node in self.taxonomy_navigator.taxonomy_data:
            for key in ("text_fr", "nom_vulgarisé"):
                name = node.get(key, "")
                if name and len(name) > 4:
                    known_names.append(name)
        # Also check common French fallacy names not in taxonomy
        known_names.extend(
            [
                "Ad hominem",
                "Appel à l'autorité",
                "Pente glissante",
                "Homme de paille",
                "Faux dilemme",
                "Pétition de principe",
                "Appel à la tradition",
                "Appel à la nouveauté",
                "Généralisation hâtive",
                "Fausse cause",
                "Appel aux émotions",
                "Changement de sujet",
                "Fausse équivalence",
                "Empoisonnement du puits",
                "Appel à l'ignorance",
            ]
        )
        text_lower = text.lower()
        best = ""
        for name in known_names:
            if name.lower() in text_lower and len(name) > len(best):
                best = name
        return best

    def _build_compact_taxonomy(self, max_depth: int = 4) -> str:
        """Build a compact taxonomy representation (PK + name + path) to fit in context."""
        lines = []
        for node in self.taxonomy_navigator.taxonomy_data:
            depth = int(node.get("depth", 0))
            if depth > max_depth:
                continue
            pk = node.get("PK", "")
            name = node.get("text_fr", node.get("nom_vulgarisé", ""))
            path = node.get("path", "")
            if name and pk:
                indent = "  " * depth
                lines.append(f"{indent}PK={pk} [{path}] {name}")
        return "\n".join(lines)

    async def _run_one_shot(
        self,
        argument_text: str,
        document_statements: Optional[Any] = None,
        document_frame: Optional[Any] = None,
        allow_no_proposition: bool = False,
    ) -> str:
        """Fallback one-shot analysis — sends compact taxonomy to LLM.

        #3416 — ``document_statements`` carries the document's own words about
        the claim (a concession the first reading recorded, or the passage
        around the unit). With them the prompt asks the reply to cite what
        refutes a guarded attribution; without them the prompt is byte for
        byte the pre-#3416 one, so no recorded replay key moves.

        #3428 — ``document_frame`` carries the document's frame around the
        unit; the same unit must not get a different contract because the
        descent timed out. No frame ⇒ byte-identical pre-#3428 prompt.
        """
        self.logger.info("Running one-shot fallback analysis")

        _statements = _document_statement_lines(document_statements)
        statement_block = _document_statement_block(_statements)
        caveat = _document_caveat_instruction() if _statements else ""
        _frame = _document_frame_parts(document_frame)
        _verbatim = _document_frame_block(_frame)
        # #3747 — same composition as the descent's: the stated author's
        # block and instruction ride when an author was stated, and nothing
        # moves otherwise.
        frame_block = _verbatim + _stated_author_block(_frame)
        # #3741 (item 197) — the notation is gone before any ask is built.
        frame_instruction = (
            _frame_instruction(_frame) if _verbatim else ""
        ) + _stated_author_instruction(_frame)
        document_json_key = (
            ', "document_statement": "the document\'s own words that refute '
            'this attribution, verbatim — omission if none"'
            if _statements
            else ""
        )

        kernel, settings = self._create_one_shot_kernel()
        # Compact taxonomy at depth ≤ 6 (the call below) to bound the prompt.
        compact_taxonomy = self._build_compact_taxonomy(max_depth=6)

        # #2908: this was the analysis path's only UNBOUNDED reader. Below the
        # bound the single call is byte-identical to the bounded form (the
        # guard pins it); at or under the bound the selection is offset 0 by
        # construction, so no replay key can miss.
        # #2850 lot 7: the stateless call recorded nothing ("the plugin holds
        # no shared state"). The document-path construction now passes the
        # shared state, so the selection reaches the #1737 table; per-arg
        # instances keep state=None and stay unrecorded (unit-relative read,
        # document-scoped record).
        # #2850 lot 10 (dispatch ask 1): above the bound the document is read
        # WHOLE in k contiguous chunks of one call's capacity — each chunk
        # answers the same question and the detections are pooled. The record
        # says how many chunks carried it (ask 5); the opening window is not
        # the answer any more.
        planned: List[str]
        _multi_chunk = len(argument_text) > WIDE_NET_WINDOW
        _plan_offsets: List[int] = []
        if _multi_chunk:
            head = select_reading_head(argument_text, WIDE_NET_WINDOW)
            _plan_offsets = chunked_reading_offsets(
                len(argument_text), WHOLE_TEXT_CALL_CAPACITY, start=head.offset
            )
            planned = [
                argument_text[
                    offset : min(offset + WHOLE_TEXT_CALL_CAPACITY, len(argument_text))
                ]
                for offset in _plan_offsets
            ]
        else:
            planned = [
                selected_text(
                    argument_text,
                    WIDE_NET_WINDOW,
                    "fallacy_one_shot",
                    state=self._reading_state,
                )
            ]

        # #3446 — the k chunk calls fly CONCURRENTLY under one bound; the
        # pooling below walks their answers in PLAN order, so "the first
        # chunk's verdict" keeps its meaning, whatever order the calls
        # completed in.
        outcomes: List[Dict[str, Any]] = await gather_k_calls(
            [
                self._one_shot_single_call(
                    chunk_text,
                    statement_block=statement_block,
                    caveat=caveat,
                    frame_block=frame_block,
                    frame_instruction=frame_instruction,
                    frame_parts=_frame,
                    document_json_key=document_json_key,
                    compact_taxonomy=compact_taxonomy,
                    kernel=kernel,
                    settings=settings,
                    statements=_statements,
                    allow_no_proposition=allow_no_proposition,
                )
                for chunk_text in planned
            ]
        )
        if _multi_chunk:
            # #3446 — the record counts only the chunks that ANSWERED, like
            # the wide net: a chunk whose call failed (kind "error") read
            # nothing, and counting it would state a read stronger than the
            # measurement (#3099/#1019). Planned chunks stay named in
            # "chunks"; chars_read is the answered ones.
            _answered_chars = sum(
                len(text)
                for text, out in zip(planned, outcomes)
                if out.get("kind") != "error"
            )
            self._record_window(
                argument_text,
                WHOLE_TEXT_CALL_CAPACITY,
                "fallacy_one_shot",
                selection=WindowSelection(
                    _plan_offsets[0], WHOLE_TEXT_CALL_CAPACITY, STATUS_SELECTED
                ),
                extra={
                    "chunks": len(planned),
                    "windows": len(planned),
                    "chars_read": _answered_chars,
                },
            )

        # #3789 — the replies whose label was not text, counted by the type
        # received. The count rides the run's answer (every shape below) so
        # the caller names the refusal in its phase status: a reply that
        # stated no label is neither "no fallacy found" nor a call that got
        # no answer, and it used to leave no trace at all. The type is ours;
        # the value is model output and is never copied.
        unreadable_label_refusals: Dict[str, int] = {}
        for out in outcomes:
            _received = out.get("received")
            if (
                out.get("kind") == "unreadable_label"
                and isinstance(_received, str)
                and _received
            ):
                unreadable_label_refusals[_received] = (
                    unreadable_label_refusals.get(_received, 0) + 1
                )

        def _answer(payload: Dict[str, Any], **json_options: Any) -> str:
            """The run's answer, carrying the refusal count (#3789).

            Called only when a refusal was counted: an answer without one is
            returned exactly as before, byte for byte.
            """
            return json.dumps(
                {**payload, "unreadable_label_refusals": unreadable_label_refusals},
                **json_options,
            )

        # #3773 (b) — every detection of the run, whichever chunk or
        # construction produced it, leaves with the node its label names.
        fallacies = [
            self._with_taxonomy_node(out["fallacy"])
            for out in outcomes
            if out.get("fallacy")
        ]
        if fallacies:
            if unreadable_label_refusals:
                return _answer(
                    FallacyAnalysisResult(
                        fallacies=fallacies, exploration_method="one_shot"
                    ).model_dump(),
                    indent=2,
                    ensure_ascii=False,
                )
            return FallacyAnalysisResult(
                fallacies=fallacies, exploration_method="one_shot"
            ).model_dump_json(indent=2)

        # No detection in any chunk. A verdict ABOUT the text (the document
        # refutes a guarded attribution, the appeal is proportionate, or the
        # passage holds no proposition at all) outranks silence: it is carried
        # as the answer, as before (#3584 joins the two #3391/#3416 verdicts).
        for kind in (
            "refuted_by_document",
            "legitimate_in_register",
            "no_proposition",
            # #3956 — a refusal whose citation matched no handed statement:
            # the reply's verdict about the text is kept, and no fallacy is
            # filed in its place.
            "refused",
        ):
            for out in outcomes:
                if out.get("kind") == kind and isinstance(out.get("json"), str):
                    if unreadable_label_refusals:
                        return _answer(json.loads(out["json"]), ensure_ascii=False)
                    return out["json"]
        if outcomes and all(out.get("kind") == "error" for out in outcomes):
            return json.dumps(
                {
                    "error": str(outcomes[0].get("message") or "one-shot failed"),
                    "fallacies": [],
                }
            )

        # No usable fallacy found — return empty rather than garbage
        self.logger.warning(
            "One-shot: could not extract usable fallacy name from response"
        )
        if unreadable_label_refusals:
            self.logger.warning(
                "One-shot: %d repl%s stated no text label (%s) — nothing filed",
                sum(unreadable_label_refusals.values()),
                "y" if sum(unreadable_label_refusals.values()) == 1 else "ies",
                ", ".join(
                    f"{t} : {n}" for t, n in sorted(unreadable_label_refusals.items())
                ),
            )
            return _answer({"fallacies": [], "exploration_method": "one_shot_no_match"})
        return json.dumps({"fallacies": [], "exploration_method": "one_shot_no_match"})

    async def _one_shot_single_call(
        self,
        windowed_text: str,
        *,
        statement_block: str,
        caveat: str,
        frame_block: str = "",
        frame_instruction: str = "",
        frame_parts: Optional[Dict[str, str]] = None,
        document_json_key: str,
        compact_taxonomy: str,
        kernel: Any,
        settings: Any,
        statements: List[str],
        allow_no_proposition: bool = False,
    ) -> Dict[str, Any]:
        """One one-shot call over one chunk — #2850 lot 10's per-chunk unit.

        Returns ``{"kind": ..., "fallacy": IdentifiedFallacy | None,
        "json": str | None}``; the pooling in :meth:`_run_one_shot` decides
        what the run answers. Every non-detection keeps the envelope it
        returned before (#3391 register, #3416 refutation), so a chunk's
        verdict about the text is never lost in the merge.

        #3789 — a reply whose ``fallacy_name`` is not text (an object, a
        number, an explicit null) returns ``{"kind": "unreadable_label",
        "fallacy": None, "json": None, "received": <the type received>}``:
        no label, nothing filed — not even through the name fallback.
        ``received`` names the type, never the value (model output); the
        pooling counts it and the caller's phase status names it. The
        explanation and the PK degrade field by field instead: the detection
        survives, carrying ``unreadable_fields``.

        #3584 — ``allow_no_proposition`` offers the abstention half of the
        contract ONLY where the measured defect lives: the per-argument
        one-shot, whose unit may hold no proposition (a heading that passed
        the writer's form gate, a bare context note). A whole document is
        read for its fallacies, not judged as a proposition, so the
        document one-shot keeps its pre-#3584 prompt BYTE FOR BYTE and no
        recorded replay key moves — the same rule as #3416/#3428.
        """
        # #3584 — the abstention the per-argument contract lacked. Measured:
        # the one-shot had to name a fallacy whatever the unit held, so a
        # bracketed scene line drew a 0.98-0.99 detection whose own
        # justification said the passage holds no proposition. This is NOT a
        # looser judge: an appeal that IS disproportionate still files; only
        # a passage with NO proposition at all may answer "none", and such
        # an answer records no detection.
        # #3784 — the abstention is now a STATED FIELD of the reply
        # (``proposition_test``), asked in the same paragraph and read
        # before the label below. Both fragments exist only under the flag:
        # the document one-shot keeps its pre-#3584 bytes.
        abstention = PROPOSITION_ABSTENTION_PROMPT if allow_no_proposition else ""
        proposition_json_key = PROPOSITION_TEST_JSON_KEY if allow_no_proposition else ""
        prompt = (
            f"Analyze the following text:\n--- TEXT ---\n{windowed_text}\n--- END TEXT ---\n"
            f"{statement_block}{frame_block}\n"
            "Identify the single most relevant fallacy from the taxonomy below. "
            "CRITICAL: Choose the MOST SPECIFIC (deepest) node that matches — "
            "generic labels like 'Ad hominem' or 'Appel à l'autorité' are too shallow. "
            "Prefer leaf nodes or deep sub-types (e.g., 'Empoisonnement du puits' instead of 'Culpabilité par association'). "
            "IMPORTANT: Use the exact fallacy name as it appears in the taxonomy (in French). "
            # #3180 — whose move it is. Without this field the reader attributes
            # every detection to the text's speaker, even when the fallacy sits
            # in SPEECH THE TEXT REPORTS (a tu quoque the speaker denounces in
            # the opponent's mouth). The detector already reached that verdict
            # in its explanation; this asks it as a field, because free text has
            # no readers.
            # #3747 — the definition is the table's clause (#3429). The copy
            # here still called an ascription made to attack a relay of a
            # third party, and offered that party's name as the label: the
            # recorded states hold the records it wrote.
            f"{move_author_definitions_fr()}\n"
            # #3391 — the register test and the self-correction reading,
            # stated for the fallback path too: the same document must not
            # get a different contract because the descent timed out.
            "When the fallacy you chose is an appeal to emotion, loyalty, the "
            "flag, pride, pity or fear, apply that node's own conditions as a "
            'proportionality test and say the result in "register_test": '
            '"disproportionate" when the appeal drives past what the text '
            'itself states (its facts and its stakes), "proportionate" when it '
            "stays within them — then it is legitimate in its register and "
            "NOT a fallacy. The cap is the same for every side: a "
            "disproportionate appeal stays flagged, whoever the speaker.\n"
            "When the text revises or restricts its own preceding wording, "
            "that revision is not a false implication of the wording it "
            "corrects: do not flag it.\n"
            f"{abstention}"
            f"{caveat}{frame_instruction}"
            "Respond with ONLY a JSON object: "
            '{"fallacy_name": "...", "taxonomy_pk": "...", "explanation": "...", '
            '"confidence": 0.0-1.0, '
            f'"move_author": "{move_author_values()}", '
            '"move_author_label": "...", '
            '"register_test": "proportionate|disproportionate"'
            f"{proposition_json_key}{document_json_key}}}\n\n"
            f"--- TAXONOMY ---\n{compact_taxonomy}\n--- END ---"
        )

        history = ChatHistory(
            system_message=(
                "You are an expert in logical fallacies. Identify the most specific "
                "and relevant fallacy from the taxonomy. Respond with ONLY a JSON object."
            )
        )
        history.add_user_message(prompt)

        try:
            response = await self._llm_call_with_cap_refusal(
                lambda pinned: self.llm_service.get_chat_message_content(
                    chat_history=history, settings=pinned, kernel=kernel
                ),
                settings,
                "one-shot",
            )
            raw = str(response).strip()

            # Try to parse structured JSON response
            try:
                text_to_parse = raw
                if "```json" in text_to_parse:
                    text_to_parse = text_to_parse.split("```json")[1].split("```")[0]
                elif "```" in text_to_parse:
                    text_to_parse = text_to_parse.split("```")[1].split("```")[0]
                start = text_to_parse.find("{")
                end = text_to_parse.rfind("}") + 1
                if start >= 0 and end > start:
                    parsed = json.loads(text_to_parse[start:end])
                    # #3784 — the abstention is a STATED FIELD of the reply,
                    # read before the label. Measured: five recorded records
                    # spelled it in words outside the four the reader knew,
                    # and each was filed as a detection naming the wording.
                    # A free label has no readers, so the per-argument
                    # contract asks the question as a field, the shape of
                    # #3391's register verdict: two values, and the verdict
                    # returns the #3584 envelope. Only "none" short-circuits
                    # — "present", an absent field or any other value leave
                    # today's path untouched, so the four spellings keep
                    # their meaning for recorded replies and a reply that
                    # contradicts itself cannot become a detection labelled
                    # "aucun". The read is not gated by ``allow_no_proposition``:
                    # the flag decides whether the prompt ASKS, the field is a
                    # statement about the text wherever a model volunteers it.
                    if proposition_test_of(parsed) == PROPOSITION_TEST_NONE:
                        self.logger.info(
                            "One-shot: no proposition in the passage (stated "
                            f"field) — {parsed.get('explanation', '')}"
                        )
                        return no_proposition_outcome(parsed.get("explanation", ""))
                    # #3789 — the reply's three text fields are READ before
                    # they are used, each by the one reading of
                    # ``read_reply_text``. Measured on main: a field stated
                    # in another type made the constructor refuse the whole
                    # detection, and the ``except`` below swallowed it — with
                    # the reply escaped nothing was filed, with it literal the
                    # name fallback filed a detection the model never stated.
                    # The label first, because it decides what the reply is:
                    # no text label is no label at all (an object, a number,
                    # an explicit null) — nothing is filed, not even through
                    # the name fallback, and the refusal is handed to the run
                    # to be counted and named in the phase status.
                    fallacy_name, _unreadable_label = read_reply_text(
                        parsed.get("fallacy_name", "")
                    )
                    if _unreadable_label:
                        return {
                            "kind": "unreadable_label",
                            "fallacy": None,
                            "json": None,
                            "received": _unreadable_label,
                        }
                    if fallacy_name:
                        # #3584 — the abstention half of the contract: a
                        # reply that names "none" says the passage holds no
                        # proposition. It is a VERDICT, not a parse failure:
                        # keep the envelope (same shape as the #3391 register
                        # and #3416 refutation verdicts) so the run records
                        # WHY nothing was filed. #3784 — this is the reading
                        # of RECORDED replies; a reply states the verdict in
                        # the ``proposition_test`` field, read above.
                        if str(fallacy_name).strip().lower() in (
                            "none",
                            "aucun",
                            "aucune",
                            "no fallacy",
                        ):
                            self.logger.info(
                                "One-shot: no proposition in the passage — "
                                f"{parsed.get('explanation', '')}"
                            )
                            return no_proposition_outcome(parsed.get("explanation", ""))
                        # #3789 — the two other text fields degrade one at a
                        # time: the detection survives, the field empties and
                        # the note names the type received — never the value
                        # (it is model output, and a ``str()`` of an object
                        # would invent prose, #1019). An integer PK reads its
                        # decimal string, which is faithful.
                        explanation, _unreadable_explanation = read_reply_text(
                            parsed.get("explanation", "")
                        )
                        taxonomy_pk, _unreadable_pk = read_reply_text(
                            parsed.get("taxonomy_pk", ""), integer_is_text=True
                        )
                        unreadable_fields: Dict[str, str] = {}
                        if _unreadable_explanation:
                            unreadable_fields["explanation"] = _unreadable_explanation
                        if _unreadable_pk:
                            unreadable_fields["taxonomy_pk"] = _unreadable_pk
                        # #3029 — the reply's confidence is a FIELD, not a
                        # given: absent or non-numeric (a word, a bool) means
                        # "not measured", stored as None. The old
                        # ``float(parsed.get("confidence", 0.5))`` fabricated
                        # 0.5 on absence and DROPPED the whole detection on
                        # garbage (ValueError swallowed below) — both halves
                        # were wrong: the detection is kept, the number is
                        # honest. Same rule as every other lane
                        # (``fallacy_measured_fields``).
                        confidence, _quote = fallacy_measured_fields(parsed)
                        # #3180 — the move's author, when the reply stated it.
                        # #3741 — read on the frame, as at the descent sites:
                        # ``frame_parts`` is the SAME dict those sites read,
                        # so a note's answer is the note's here too.
                        move_author, move_author_label = _move_author_pair_on_frame(
                            parsed, frame_parts or {}
                        )
                        # #3391 — the register verdict is a field here too, and
                        # a proportionate one is a VERDICT, not a truncation:
                        # the reply is recorded as legitimate in its register
                        # instead of being turned into a fallacy or dropped
                        # into a "no usable fallacy" warning.
                        _register_test = register_test_of(parsed)
                        if _register_test == REGISTER_TEST_PROPORTIONATE:
                            self.logger.info(
                                "One-shot: legitimate in its register — "
                                f"{parsed.get('explanation', '')}"
                            )
                            return {
                                "kind": "legitimate_in_register",
                                "fallacy": None,
                                "json": json.dumps(
                                    {
                                        "fallacies": [],
                                        "exploration_method": (
                                            "one_shot_legitimate_in_register"
                                        ),
                                        "register_test": REGISTER_TEST_PROPORTIONATE,
                                        "register_reason": parsed.get(
                                            "explanation", ""
                                        ),
                                        "fallacy_name_considered": fallacy_name,
                                    },
                                    ensure_ascii=False,
                                ),
                            }
                        # #3416 — a guarded attribution the reply itself
                        # refutes with the document's own words is recorded as
                        # refuted BY the document, never turned into a
                        # fallacy. Outside the guarded families the field is
                        # not asked for and an accidental citation settles
                        # nothing, so the detection stands as before.
                        # #3956 — and the citation must be one of the
                        # statements the prompt handed over: any other
                        # non-empty citation is no refutation.
                        _cited = normalize_document_statement(
                            parsed.get("document_statement")
                        )
                        if (
                            _cited
                            and statements
                            and is_document_guarded_family(fallacy_name)
                        ):
                            if not document_statement_matches(_cited, statements):
                                # The reply's verdict was « the document
                                # refutes », and the sentence it offered is not
                                # the document's words the walk carried: the
                                # refutation cannot be read, and the detection
                                # it refused is not confirmed in its place. The
                                # walk refuses, as before #3416, and the
                                # mismatch is counted, never carried.
                                self.logger.info(
                                    "One-shot: citation matches no statement "
                                    f"carried — refused, not refuted: "
                                    f"{fallacy_name}"
                                )
                                return {
                                    "kind": "refused",
                                    "fallacy": None,
                                    "json": json.dumps(
                                        {
                                            "fallacies": [],
                                            "exploration_method": ("one_shot_refused"),
                                            "fallacy_name_considered": (fallacy_name),
                                            "reason": parsed.get("explanation", ""),
                                            "citation_unmatched": True,
                                        },
                                        ensure_ascii=False,
                                    ),
                                }
                        if (
                            _cited
                            and statements
                            and is_document_guarded_family(fallacy_name)
                        ):
                            self.logger.info(
                                "One-shot: refuted by the document — "
                                f"{fallacy_name}: {_cited}"
                            )
                            return {
                                "kind": "refuted_by_document",
                                "fallacy": None,
                                "json": json.dumps(
                                    {
                                        "fallacies": [],
                                        "exploration_method": (
                                            "one_shot_refuted_by_document"
                                        ),
                                        "fallacy_name_considered": fallacy_name,
                                        "document_statement": _cited,
                                        "reason": parsed.get("explanation", ""),
                                    },
                                    ensure_ascii=False,
                                ),
                            }
                        return {
                            "kind": "fallacy",
                            "json": None,
                            "fallacy": IdentifiedFallacy(
                                fallacy_type=fallacy_name,
                                taxonomy_pk=taxonomy_pk,
                                explanation=explanation,
                                confidence=confidence,
                                # #3771 — why it is None, in CoursIA's wording.
                                confidence_note=_confidence_note(parsed),
                                navigation_trace=[],
                                move_author=move_author,
                                move_author_label=move_author_label,
                                # #3391 — disagreement stands here: the test
                                # that stands the flag rides the detection (the
                                # proportionate case returned above).
                                register_test=_register_test,
                                # #3789 — the note travels with the detection;
                                # left out of the dump when there is none.
                                unreadable_fields=unreadable_fields,
                            ),
                        }
            except (json.JSONDecodeError, ValueError, TypeError):
                pass

            # Fallback: try to match a taxonomy name in the raw text (#655 Track KK).
            matched_name = self._match_taxonomy_name(raw)
            if matched_name:
                return {
                    "kind": "fallacy",
                    "json": None,
                    "fallacy": IdentifiedFallacy(
                        fallacy_type=matched_name,
                        taxonomy_pk="",
                        explanation=(
                            "One-shot identification (taxonomy name extracted "
                            "from response)"
                        ),
                        # #3767 — unmeasured, as everywhere since #3029. No
                        # JSON object was parsed, so the model stated no
                        # number: the 0.35 written here was a constant of ours
                        # (#655) and read as a strength on the reader's side.
                        # The detection is kept; the note is CoursIA's port's.
                        confidence=None,
                        confidence_note=(
                            "confidence absente : nom de taxonomie extrait du texte "
                            "brut, aucune mesure"
                        ),
                        navigation_trace=[],
                    ),
                }

            return {"kind": "no_match", "fallacy": None, "json": None}

        except Exception as e:
            self.logger.error(f"One-shot fallback failed: {e}")
            return {"kind": "error", "fallacy": None, "json": None, "message": str(e)}
