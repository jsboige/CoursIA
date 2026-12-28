"""P4 fuller L1 false-negative fix (#7477 forensic, #6790 '(b)/(c) await').

Lives in its own stdlib-only module so the unit tests can load it by file
path without dragging ``agent_framework`` / ``agent_framework_openai`` /
``prover.tools`` at pytest collection time. Mirrors the pattern used by
``prover/heartbeat_budget.py`` (P5a, #7502) and ``prover/forensic_guards.py``
(#6790 / #6907).

Founding incident (DEMO 62 conway_lean L2892, 2026-07-16): the autonomous
prover final-verify gate at ``provers.py ~1828-1870`` formerly keyed on
``verify_result["level_1_build"]`` alone, a manifest/cache-sensitive signal
(see ``tools.py::compile``). When the worktree emitted ``warning: manifest
out of date`` Lean's ``verifier.success`` flipped to False while the regex
error parser returned ``error_count == 0`` on the exact same content. The
blind revert destroyed a real 5-sub-goal decomposition (structural progress
lost, exhumed only by manual span extraction).

Fix (#7477 P4): promote the authoritative ``": error:"`` substring contract
(#6831, ``prover.tools._parse_lean_errors``) to the PRIMARY signal of a clean
build and fully demote ``level_1_build`` -- it is no longer read at all, not
as a gate and not as a cross-check (see ``_evaluate_final_verify`` below). A
genuine build failure ALWAYS produces >=1 parseable compile error in the
verifier's raw output, so promoting the substring contract does not mask real
breakage; a ``level_1_build`` disagreeing with the substring verdict (the DEMO
62 false-negative pattern) is expected to remain silent -- the substring
contract is authoritative.

The multi-agent path (#870-919) already calls ``_reverify_compiles_clean``
+ ``_final_verify_is_false_negative`` for the same purpose -- this helper is
the parity-clean version for the autonomous path. The call-site (provers.py
~1882 and ~1902) replaces its two ``verify_result.get("level_1_build",
False)`` reads with a single ``_evaluate_final_verify(verify_result)`` call.
"""

from __future__ import annotations

import re
from collections import Counter
from pathlib import Path
from typing import Optional

from prover import type_signature
from prover.lean_utils import (
    ATTRIBUTE, ATTRIBUTES, MODIFIERS, NAME, NAME_REST, declaration_header,
    last_part, name_tokens, unquoted)

# Local import is at function scope so the test loader can stub
# ``prover.tools._parse_lean_errors`` via ``sys.modules`` without having to
# import the LLM stack. See tests/test_p4_l1_false_negative.py for the
# import-side stub pattern (C677-L2 ★★ late-import mock).


def _evaluate_final_verify(verify_result: dict) -> bool:
    """P4 fuller fix -- see module docstring.

    Args:
        verify_result: dict from ``json.loads(tactic_tools.compile())``,
            carrying at least ``level_1_build: bool``, ``raw_output: str``
            (preferred) or ``errors: list`` (fallback), and ``error_count``.

    Returns:
        True iff ``_parse_lean_errors`` reports zero errors in the raw
        output. False on a genuine build failure (>=1 parseable error).
        ``level_1_build`` is intentionally NOT consulted as a gate -- the
        substring contract is authoritative (DEMO 62 founding incident).
    """
    # Late-import so the test harness can stub _parse_lean_errors via
    # sys.modules without pulling the full LLM stack at module load.
    from prover.tools import _parse_lean_errors
    raw = verify_result.get("raw_output", "") or verify_result.get("errors", "")
    substring_errors = _parse_lean_errors(raw)
    if len(substring_errors) == 0:
        # No compile error in the raw lake output -> the build ACTUALLY passed.
        # level_1 may still be False (worktree manifest out-of-date, cache
        # state -- DEMO 62) but the substring contract is authoritative: do
        # NOT trust level_1 alone when it disagrees with zero parsed errors.
        return True
    # >=1 parseable error -> real build failure regardless of level_1_build.
    return False


# --- pristine elaborated-type control (track a, #1453) ------------------
#
# Why: ``_evaluate_final_verify`` answers "does the file still compile?".
# It does not answer "is the theorem still the SAME theorem?". A prover that
# weakens a statement (``n + 0 = n`` -> ``n + 0 = n + 0``, a dropped binder,
# a ``True`` conjunct) and then proves the weakened form reports a clean
# build and a lower ``sorry`` count: every gate above stays green and the
# result is a proof of a different proposition. The existing FX-6
# ``_stmt_mutation_guard`` catches the CRUDER shape (sorry drop with zero
# verified tactic); it cannot see a mutation that came WITH a verifying
# tactic.
#
# The control is text-first, because elaboration is the expensive part:
#
#   * statement text identical AND file prefix before the declaration
#     identical  -> the elaborated type is provably the same (same imports,
#     same preceding definitions and instances, same statement source).
#     Cost: two substring compares.
#   * anything else -> ``NEEDS_ELABORATION``: the caller elaborates
#     ``set_option pp.all true in #check @<decl>`` on both contents and
#     compares the printed types.
#
# The prefix matters as much as the statement: a new local instance or
# notation inserted ABOVE the theorem changes how the very same statement
# elaborates, so comparing the statement alone would be unsound for a
# prover that edits the file it is proving in.

# The name may start the line below its keyword: ``\s+``, not ``[ \t]+``.
_DECL_HEAD_RE = re.compile(
    rf"(?m)^[ \t]*{ATTRIBUTES}{MODIFIERS}(?:theorem|lemma)\s+(?P<name>{NAME})"
)

# ``where`` as a word: ``nowhere x`` and ``where'`` are names, and a statement
# cut inside one of them is a statement whose tail nobody compares.
_WHERE_RE = re.compile(rf"(?<![{NAME_REST}.])where(?![{NAME_REST}])")
# What the separator search steps over whole: a string or quoted name may
# hold a ``:=``, and ``'"'`` is a character, not the start of a string.
_OPAQUE_TOKEN_RE = re.compile(
    r"'\"'" r'|"(?:[^"\\]|\\.)*"' r"|«[^»\n]*»", re.DOTALL)


def _normalise_lean_text(text: str) -> str:
    """Collapse whitespace so an indentation/line-wrap edit is not a drift."""
    return " ".join(text.split())


def _declaration_span(content: str, decl_name: str,
                      header_line: Optional[int] = None):
    """Return ``(prefix, statement)`` for ``decl_name``, or ``None``.

    ``prefix`` is everything before the declaration keyword (imports,
    options, previous definitions); ``statement`` runs from after the
    declaration's name up to the body separator (``:=`` or ``where``) at
    bracket depth 0. Line and block comments are skipped while scanning so
    a ``:=`` inside a comment cannot end the statement early. A proof written
    as match arms has no separator of its own: its span runs on, into the
    body and at worst to the end of the file, and any proof then reads as a
    drift that the elaborated types settle.

    ``header_line`` (1-based) selects the occurrence whose header starts on
    that line. Without it the FIRST header carrying the name is taken, which
    is a guess when two namespaces of one file hold same-named declarations.
    """
    for match in _DECL_HEAD_RE.finditer(content):
        if match.group("name") != decl_name:
            continue
        if (header_line is not None
                and content.count("\n", 0, match.start()) + 1 != header_line):
            continue
        start = match.end()
        end = _statement_end(content, start)
        return content[: match.start()], content[start:end]
    return None


def _statement_end(text: str, start: int):
    """Index of the body separator after ``start``, or ``None``."""
    depth = 0
    index = start
    length = len(text)
    while index < length:
        char = text[index]
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth = max(0, depth - 1)
        elif char == "-" and text.startswith("--", index):
            newline = text.find("\n", index)
            index = length if newline == -1 else newline
            continue
        elif char == "/" and text.startswith("/-", index):
            close = text.find("-/", index + 2)
            index = length if close == -1 else close + 2
            continue
        elif char in "\"'«":
            opaque = _OPAQUE_TOKEN_RE.match(text, index)
            if opaque is not None:
                index = opaque.end()
                continue
        elif depth == 0:
            if text.startswith(":=", index):
                return index
            if _WHERE_RE.match(text, index):
                return index
        index += 1
    return None


def _pristine_type_decision(
    original_content: str,
    current_content: str,
    decl_name: str,
    original_header_line: Optional[int] = None,
    current_header_line: Optional[int] = None,
) -> dict:
    """Decide whether a resolved theorem's elaborated type can be trusted.

    The two ``header_line`` arguments (1-based) pin each side to one
    occurrence of ``decl_name``; left unset, the first header carrying the
    name is read on each side.

    Returns a dict with ``status``:

    * ``"UNCHANGED"`` -- statement and prefix are text-identical: the
      elaborated type of ``decl_name`` is the same by construction, no
      elaboration needed.
    * ``"NEEDS_ELABORATION"`` -- either part drifted; the caller must run
      ``set_option pp.all true in #check @<decl>`` on both contents and
      compare. Re-wrapping and indentation do NOT land here -- the
      normaliser collapses whitespace, so they stay on the cheap path. What
      lands here is a change the normaliser cannot see past: a comment or an
      attribute inside the span, a token, an added binder. The elaboration
      is what tells a semantic change from a cosmetic one, and guessing
      here would either fail a real proof or accept a weakened one.
    * ``"MISSING"`` -- the declaration is absent from the original or from
      the current content. Not a verdict on the type; the caller must not
      treat this as a pass.

    ``probe`` carries the Lean source to elaborate for ``NEEDS_ELABORATION``
    (``None`` otherwise), so the caller does not rebuild it differently.
    """
    original = _declaration_span(original_content, decl_name,
                                 original_header_line)
    if original is None:
        return {
            "status": "MISSING",
            "decl": decl_name,
            "side": "original",
            "probe": None,
        }
    current = _declaration_span(current_content, decl_name,
                                current_header_line)
    if current is None:
        return {
            "status": "MISSING",
            "decl": decl_name,
            "side": "current",
            "probe": None,
        }

    original_prefix, original_statement = original
    current_prefix, current_statement = current
    same_statement = (
        _normalise_lean_text(original_statement)
        == _normalise_lean_text(current_statement)
    )
    same_prefix = (
        _normalise_lean_text(original_prefix) == _normalise_lean_text(current_prefix)
    )
    if same_statement and same_prefix:
        return {
            "status": "UNCHANGED",
            "decl": decl_name,
            "side": None,
            "probe": None,
        }
    return {
        "status": "NEEDS_ELABORATION",
        "decl": decl_name,
        "side": None,
        "statement_drifted": not same_statement,
        "prefix_drifted": not same_prefix,
        "original_statement": _normalise_lean_text(original_statement),
        "current_statement": _normalise_lean_text(current_statement),
        "probe": _pristine_type_probe(decl_name),
    }


def _pristine_type_probe(decl_name: str) -> str:
    """Lean source that prints the fully elaborated type of ``decl_name``.

    ``pp.all`` is what makes the comparison meaningful: without it Lean
    prints the pretty form, where a different but defeq type and the
    original can look identical, and where instance arguments are hidden.
    """
    return f"set_option pp.all true in\n#check @{decl_name}\n"


# Text-failure markers of a ``#check`` that produced no type. Kept narrow on
# purpose: a warning ("declaration uses 'sorry'") does not invalidate the
# printed type, an error does. Reading the marker anywhere in the output is
# conservative -- a blocker on a false negative is cheaper than a pass on a
# failed elaboration.
_CHECK_FAILURE_MARKERS = (
    "error:",
    "unknown identifier",
    "unknown constant",
    "unknown declaration",
    "failed to synthesize",
)


def _elaborated_type_text(output: str, decl_name: str,
                          also: Optional[str] = None):
    """Return the printed type from a ``#check`` output, or ``None``.

    ``None`` means "no type came out" -- an empty output, a Lean error, or a
    line that does not carry ``decl : ...``. It never means "the same type":
    a caller that reads ``None`` as equality would turn a failed elaboration
    into a pass, which is the one direction this control must not fail in.

    ``also`` is a second name the SAME declaration may print under: asked
    ``t`` for a declaration the gate knows as ``N.t``, Lean prints either
    form. No other name is read.
    """
    if not output:
        return None
    lowered = output.lower()
    for marker in _CHECK_FAILURE_MARKERS:
        if marker in lowered:
            return None
    normalised = _normalise_lean_text(output)
    # The printed name is the one asked for, nothing else. Two decorations
    # are tolerated because Lean adds them itself (measured, v4.33.0): a
    # private declaration inside a namespace prints as
    # ``_private.<module>.<idx>.N.priv`` and a universe-polymorphic one as
    # ``eqv.{u_1}``. A DIFFERENT qualifier is not tolerated: ``Aux.bar``
    # printed for a bare ``bar`` is another module's constant, and reading
    # its type would compare the wrong declaration on both sides.
    names = sorted({decl_name, also} - {None}, key=len, reverse=True)
    pattern = (
        r"(?<![\w.'])(?:_private\.[\w.]+\.)?@?(?:"
        + "|".join(re.escape(name) for name in names)
        + r")(?:\.\{[^}]*\})?\s*:\s*"
    )
    match = re.search(pattern, normalised)
    if match is None:
        return None
    return normalised[match.end() :]


def _pristine_type_elaboration_decision(
    original_output: str, current_output: str, decl_name: str,
    also: Optional[str] = None
) -> dict:
    """Compare the two elaborated types printed for ``decl_name``.

    Statuses: ``"SAME_TYPE"``, ``"TYPE_DRIFTED"``, ``"ELABORATION_ERROR"``.
    When both sides carry a structural signature (``type_signature``), it
    decides: it holds the instance arguments, the universe levels and the
    binder kinds, and neither elides nor names what it should show. Without
    one, the ``pp.all`` text decides, and two equal texts that say they leave
    something out are no evidence of the same type (``failure`` says why).
    """
    original_output, original_signature = type_signature.detach(original_output)
    current_output, current_signature = type_signature.detach(current_output)
    original_type = _elaborated_type_text(original_output, decl_name, also)
    current_type = _elaborated_type_text(current_output, decl_name, also)
    if original_type is None or current_type is None:
        failed_side = "original" if original_type is None else "current"
        return {
            "status": "ELABORATION_ERROR",
            "decl": decl_name,
            "side": failed_side,
            "original_type": original_type,
            "current_type": current_type,
        }
    signed = original_signature is not None and current_signature is not None
    if signed:
        same = original_signature == current_signature
    else:
        same = original_type == current_type
        undecided = type_signature.undecided_text(current_type) if same else None
        if undecided is not None:
            return {
                "status": "ELABORATION_ERROR",
                "decl": decl_name,
                "side": "current" if current_signature is None else "original",
                "original_type": original_type,
                "current_type": current_type,
                "failure": undecided,
            }
    if same:
        return {
            "status": "SAME_TYPE",
            "decl": decl_name,
            "side": None,
            "original_type": original_type,
            "current_type": current_type,
        }
    drifted = {
        "status": "TYPE_DRIFTED",
        "decl": decl_name,
        "side": None,
        "original_type": original_type,
        "current_type": current_type,
    }
    if original_type == current_type:
        drifted["failure"] = "printed alike, but the expressions differ"
    return drifted


def _pristine_type_check(
    original_content: str,
    current_content: str,
    decl_name: str,
    elaborate,
    probe_name: Optional[str] = None,
    force_elaboration: bool = False,
    original_header_line: Optional[int] = None,
    current_header_line: Optional[int] = None,
    printed_as: Optional[str] = None,
) -> dict:
    """Full control: text-first, elaboration only when the text drifted.

    ``elaborate(probe, content)`` must run the probe against ``content`` and
    return the raw Lean output. It is injected rather than imported so this
    module stays stdlib-only and the decision logic is unit-testable without
    a toolchain.

    Returns the decision with ``elaborated`` telling the caller which path
    produced the verdict -- a ``SAME_TYPE`` reached without elaboration and
    one reached through it are both valid, but they cost differently and the
    report should be able to say which was paid.

    Three optional arguments serve a caller that decides for more than one
    declaration and must not guess:

    * ``probe_name`` is the name asked to Lean when it differs from the
      bare ``decl_name`` -- a declaration inside ``namespace N`` resolves
      from the end of a file as ``N.bar`` only. ``decl`` in the decision
      stays the bare name; ``probe_name`` records what was asked.
    * ``force_elaboration`` compares the elaborated types even when the
      text reads ``UNCHANGED``. The text span stops at the first depth-0
      ``:=``, so for a statement carrying a depth-0 ``let``/``have`` the
      "identical text" premise covers only the head of the type.
    * the two ``header_line`` arguments pin each side to one occurrence of
      the name;
    * ``printed_as`` is a second name the declaration may print under when
      ``probe_name`` is a fallback (``_elaborated_type_text``).
    """
    decision = _pristine_type_decision(
        original_content, current_content, decl_name,
        original_header_line, current_header_line)
    if decision["status"] == "UNCHANGED" and not force_elaboration:
        return {
            "status": "SAME_TYPE",
            "decl": decl_name,
            "side": None,
            "elaborated": False,
            "original_type": None,
            "current_type": None,
            "text_decision": decision,
        }
    if decision["status"] == "MISSING":
        return {
            "status": "MISSING",
            "decl": decl_name,
            "side": decision["side"],
            "elaborated": False,
            "original_type": None,
            "current_type": None,
            "text_decision": decision,
        }
    asked = probe_name or decl_name
    probe = _pristine_type_probe(asked)
    verdict = _pristine_type_elaboration_decision(
        elaborate(probe, original_content),
        elaborate(probe, current_content),
        asked,
        printed_as,
    )
    verdict["decl"] = decl_name
    verdict["elaborated"] = True
    verdict["text_decision"] = decision
    verdict["probe_name"] = asked
    return verdict


# --- structural-proof gate, text half (FX-13, #24581) -------------------
#
# Why: FX-6 refuses every sorry drop that no build-verified TACTIC produced,
# on the premise "a drop nobody proved is a mutated statement". That premise
# has one legitimate exception the harness can establish for itself: the run
# restructured the proof through build-verified FILE EDITS
# (``_structural_edits_verified``, FX-12) instead of submitting a tactic.
# Founding case #24581: the c7 fleet-bench baseline rewrote the target's
# body through six ``file_replace_lines`` edits, the final compile came back
# clean with ``sorry_count 0`` -- and the run still reported
# ``success=false``, which barred the bench from launching the comparison
# arm. A harness false negative on a proof the harness's own build accepted.
#
# The trap to avoid is relaxing FX-6 into "a sorry vanished, trust it": a
# statement mutation also vanishes a sorry. So the decision below
# re-establishes, at text level, the fact FX-6 assumed:
#
#   * the target declaration is bound by the SORRY LINE through the same
#     organ the #21298 statement guard uses
#     (``find_enclosing_declaration``), never by a demo-declared offset --
#     demo ``line`` fields go stale (DEMO 55 declares 312 for a header at
#     278);
#   * it must be a theorem/lemma: the pristine control spans those two kinds
#     only, and a ``def``'s value is not a type;
#   * statement AND prefix must be text-identical to the entry content
#     (``UNCHANGED``). That is the sound half of the control -- identical
#     imports, identical preceding instances/notation, identical statement
#     source means the elaborated type is the same by construction. A
#     ``NEEDS_ELABORATION`` outcome is REFUSED here, not escalated: this
#     gate confers success, and an unelaborated re-wrap is not evidence;
#   * no command may start between the identified header and the sorry at
#     the header's indentation or above (Lean's layout rule: a body is
#     indented under its header). This is what turns "nearest header above"
#     into "the header this sorry lives in", so an unusual header the organ
#     cannot parse refuses instead of certifying an earlier declaration.
#
# The text half cannot see whether the proof actually closes the goal. The
# caller must confirm that, and does so with the native ``#print axioms``
# probe (``LeanVerifier.check_axioms``, pinned to this declaration,
# ``fail_on_sorry=True``): a target that still depends on ``sorryAx`` --
# directly or through any helper it uses -- is not proved, whatever its text
# looks like. The two halves are complementary; read only ``PROVED`` as a
# pass.

_DEPTH_TOKEN_RE = re.compile(
    r"[\(\[\{\)\]\}]|(?<![\w.'])(?:let|have)(?![\w.'?!])"
)


def _has_depth_zero_binder(statement: str) -> bool:
    """True when the statement carries a depth-0 ``let``/``have`` binder.

    ``_statement_end`` stops at the first depth-0 ``:=`` -- the body
    separator for a normal statement. A ``let``/``have`` binder inside the
    TYPE carries one too, and the span would then stop inside the type: the
    control would compare two truncated statements and could miss a mutation
    of the tail. A statement that reaches here is refused rather than
    spanned wrongly.
    """
    depth = 0
    for match in _DEPTH_TOKEN_RE.finditer(statement):
        token = match.group(0)
        if token in "([{":
            depth += 1
        elif token in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            return True
    return False


def _declaration_body_holds_target(lines, header_line: int, target_line: int) -> bool:
    """True when no command starts between the header and the target line.

    Lean's layout rule puts everything belonging to a declaration strictly
    deeper than the declaration's own first token, so a non-comment line at
    or above the header's indentation proves the declaration ended before
    the target. Comments are tracked (line comments and nested block
    comments) so a comment starting at column 0 does not read as a command.
    """
    if target_line < header_line:
        return False
    if target_line == header_line:
        return True
    header_text = lines[header_line - 1]
    header_indent = len(header_text) - len(header_text.lstrip())
    in_block = False
    # Lines strictly between the two (0-based H..T-2): the target's own line
    # is indented under the header by construction, it is not a command.
    for raw in lines[header_line:target_line - 1]:
        text = raw
        if in_block:
            close = text.find("-/")
            if close == -1:
                continue
            text = text[close + 2:]
            in_block = False
        while True:
            opened = text.find("/-")
            if opened == -1:
                break
            closed = text.find("-/", opened + 2)
            if closed == -1:
                text = text[:opened]
                in_block = True
                break
            text = text[:opened] + " " + text[closed + 2:]
        comment = text.find("--")
        if comment != -1:
            text = text[:comment]
        if not text.strip():
            continue
        if len(text) - len(text.lstrip()) <= header_indent:
            return False
    return True


def _declaration_count(content: str, decl_name: str) -> int:
    """How many theorem/lemma headers carry ``decl_name`` in ``content``."""
    return sum(
        1 for match in _DECL_HEAD_RE.finditer(content)
        if match.group("name") == decl_name
    )


def _expected_bare_name(expected_decl: str) -> str:
    """Last dotted component of a demo-declared target name."""
    return last_part(expected_decl.strip())


_OPENER_RE = re.compile(
    r"^(?:(?:private|public|protected|noncomputable|meta|unsafe|scoped|"
    r"local)\s+)*"
    rf"(namespace|section|mutual)\b\s*({NAME})?")
_NAMED_END_RE = re.compile(rf"^end\s+({NAME})")
_BARE_END_RE = re.compile(r"^end\b\s*$")


def _code_only(text: str) -> str:
    """``text`` with line comments and nested block comments blanked.

    Every newline is kept, so the result splits into exactly as many lines as
    the input: that is what lets a caller reason about line positions, which
    ``strip_lean_comments`` cannot (it drops the newlines inside a block
    comment). Same string-literal blindness as that organ -- a ``/-`` inside a
    literal is blanked -- and the only cost of a wrong reading here is a
    wrong CANDIDATE name, never an accepted proof.
    """
    out = []
    depth = 0
    index = 0
    size = len(text)
    while index < size:
        pair = text[index:index + 2]
        if depth == 0 and pair == "--":
            newline = text.find("\n", index)
            index = size if newline < 0 else newline
            continue
        if pair == "/-":
            depth += 1
            index += 2
            continue
        if depth and pair == "-/":
            depth -= 1
            index += 2
            continue
        if depth == 0:
            out.append(text[index])
        elif text[index] == "\n":
            out.append("\n")
        index += 1
    return "".join(out)


def _namespace_path(lines, header_line: int) -> list:
    """Namespaces open at ``header_line`` (1-based), sections paired.

    ``find_enclosing_declaration`` qualifies a name with the column-0
    ``namespace``/``end`` lines above it but pops on any bare ``end``: after
    a ``section ... end`` pair the namespace is gone, and the qualified name
    does not resolve. This scan pairs every ``end`` with the opener it
    closes -- sections and ``mutual`` blocks included -- and blanks comments
    first, so a ``namespace``/``end`` written inside a doc block is not
    counted. A construct it still does not know yields a wrong candidate,
    which only costs one more probe: a candidate is never trusted without
    Lean answering for it.
    """
    openers = []
    for raw in _code_only("\n".join(lines[:header_line - 1])).split("\n"):
        opener = _OPENER_RE.match(raw)
        if opener:
            openers.append((opener.group(1), opener.group(2)))
            continue
        named_end = _NAMED_END_RE.match(raw)
        if named_end:
            for index in range(len(openers) - 1, -1, -1):
                if openers[index][1] == named_end.group(1):
                    del openers[index]
                    break
            continue
        if _BARE_END_RE.match(raw) and openers:
            openers.pop()
    return [name for kind, name in openers if kind == "namespace" and name]


def _written_name(lines, header_line: int) -> Optional[str]:
    """The name the header on ``header_line`` (1-based) writes, dots kept."""
    header = declaration_header(lines, header_line - 1)
    return header[2] if header else None


def _probe_names(decl: str, lines, header_line: int) -> list:
    """Names to ask Lean, best first, for the declaration ``decl``.

    The section-aware qualification (it knows more constructs than the
    organ's scan), then ``decl`` as ``find_enclosing_declaration`` returned
    it, then the name as the header writes it. Duplicates are dropped, order
    preserved: on the common shape the first two agree and only one name is
    asked. The header's name is kept whole: ``theorem Foo.bar`` in
    ``namespace N`` is ``N.Foo.bar``, and ``N.bar`` may be another theorem.
    """
    written = _written_name(lines, header_line) or decl
    names = []
    path = _namespace_path(lines, header_line)
    if path:
        names.append(".".join(path + [written]))
    for candidate in (decl, written):
        if candidate not in names:
            names.append(candidate)
    return names


def structural_proof_decision(
    original_content: str,
    current_content: str,
    target_line: int,
    expected_decl: str = None,
) -> dict:
    """Decide whether a vanished sorry came through an unchanged statement.

    Text half of the structural-proof gate (see the block comment above).
    The caller must still confirm the proof with the native axiom probe and
    must read only ``status == "PROVED"`` as a pass: ``REFUSED`` carries a
    ``reason`` slug saying which precondition failed.

    ``expected_decl`` is the demo-declared target name (``theorem_name``),
    when the demo has one. It is a cross-check, never the binding -- the
    target is bound by the sorry line. A declared name that disagrees with
    the enclosing declaration refuses the decision: a demo whose name and
    line point at different declarations has no trustworthy target.
    """
    markers = {
        "status": "REFUSED",
        "decl": None,
        "kind": None,
        "header_line": None,
        "target_line": target_line,
        "text_status": None,
    }
    if isinstance(target_line, bool) or not isinstance(target_line, int):
        return {**markers, "reason": "target_line_not_an_int"}
    lines = original_content.split("\n")
    if not 1 <= target_line <= len(lines):
        # find_enclosing_declaration clamps an out-of-range line silently
        # (lean_utils.py:240): the gate must not inherit that.
        return {**markers, "reason": "target_line_out_of_range"}

    from prover.lean_utils import find_enclosing_declaration, strip_lean_comments

    name, kind, header_line, _signature = find_enclosing_declaration(
        lines, target_line)
    if not name or not header_line:
        return {**markers, "reason": "no_enclosing_declaration"}
    written = _written_name(lines, header_line) or name
    markers = {**markers, "decl": name, "kind": kind, "header_line": header_line}
    if kind not in ("theorem", "lemma"):
        return {**markers, "reason": "not_a_theorem"}
    if expected_decl:
        expected_bare = _expected_bare_name(expected_decl)
        if expected_bare and expected_bare != last_part(written):
            return {**markers, "reason": "declared_target_mismatch",
                    "expected_decl": expected_bare}
    if not _declaration_body_holds_target(lines, header_line, target_line):
        return {**markers, "reason": "header_does_not_own_target"}
    original_matches = _declaration_count(original_content, written)
    current_matches = _declaration_count(current_content, written)
    counts = {"original_matches": original_matches,
              "current_matches": current_matches}
    if original_matches != 1 or current_matches > 1:
        # The pristine control binds by name to the FIRST match. With two
        # same-named declarations on either side that binding is a guess.
        return {**markers, "reason": "ambiguous_declaration", **counts}
    if current_matches == 0:
        # The theorem is gone from the delivered file (deleted, or renamed
        # to pass as new): nothing is left to prove.
        return {**markers, "reason": "declaration_missing",
                "side": "current", **counts}

    span = _declaration_span(original_content, written)
    if span is None:
        return {**markers, "reason": "declaration_span_missing"}
    if _has_depth_zero_binder(strip_lean_comments(span[1])):
        return {**markers, "reason": "statement_binder"}

    decision = _pristine_type_decision(
        original_content, current_content, written)
    markers = {**markers, "text_status": decision["status"]}
    if decision["status"] == "MISSING":
        return {**markers, "reason": "declaration_missing",
                "side": decision.get("side")}
    if decision["status"] != "UNCHANGED":
        return {**markers, "reason": "statement_or_prefix_drifted",
                "statement_drifted": decision.get("statement_drifted"),
                "prefix_drifted": decision.get("prefix_drifted")}
    return {
        **markers,
        "status": "PROVED",
        "reason": None,
        "probe_names": _probe_names(name, lines, header_line),
    }


# --- structural-proof gate, native half and verdict (FX-13, #24581) -----
#
# The six helpers below complete the text half: eligibility, the native
# ``#print axioms`` probe, and the verdict that binds both halves behind
# one trace event. They live beside ``structural_proof_decision`` and not
# in ``provers.py`` because they read nothing of the prover classes: the
# only thing they take from a prover is the FX-12 counter
# ``tactic_tools._structural_edits_verified``, through ``getattr``.
# ``provers.py`` keeps the two call sites (multi-agent and autonomous
# paths). The module stays stdlib-only: the verifier is imported inside
# the probe, late and absolute (see ``_native_axiom_probe``).

def _structural_proof_eligible(final_sorry: int, original_sorry_count: int,
                               final_build_ok: bool, proof_found: bool,
                               verified_tactic_count: int,
                               structural_edits_verified) -> bool:
    """FX-13 (#24581): is this the case FX-6's premise does not cover?

    FX-6 reads a sorry drop with zero build-verified tactic as a mutated
    statement. That reading presupposes the drop came from nowhere. When the
    run made build-verified STRUCTURAL edits (file_replace_lines /
    file_insert_lines whose own build check passed, FX-12; since passe 36
    also a file_replace_sorry whose build check passed and lowered the
    sorry count, #1453), the drop has a
    candidate author -- which still has to prove itself in
    ``_structural_proof_decision``. This predicate only says the question is
    worth asking.

    The baseline is the session-start count, the one the success gate's drop
    disjunct reads. It is deliberately NOT FX-6's committed baseline: on the
    calibration path that one is 0, where the same false negative occurs.
    """
    try:
        edits = int(structural_edits_verified or 0)
    except (TypeError, ValueError):
        edits = 0
    return bool(
        final_build_ok
        and not proof_found
        and verified_tactic_count == 0
        and edits > 0
        and final_sorry < original_sorry_count
    )


# Trusted axiom list of a PROVER verdict (T2, #29828). Anything else that
# ``#print axioms`` reports -- a fresh axiom, or ``sorryAx`` transitively --
# refuses the verdict. Deliberately narrower than ``LeanVerifier.check_axioms``'s
# default CI whitelist (which also carries ``funext``, ``Quot.lift`` and
# ``Quot.mk``): the prover claims a proof of a stated theorem, and a proof that
# needs an axiom nobody declared is not that proof. A target that genuinely
# needs a fourth axiom is the PR's job to measure, not the gate's to assume.
# ``sorryAx`` is refused before this list is consulted, with its own reason.
_TRUSTED_PROVER_AXIOMS = ("Classical.choice", "propext", "Quot.sound")


def _window_axiom_lists(resolved: dict) -> dict:
    """The organ's own lists, re-derived from the window the probe read.

    ``window`` is the text the resolution was read from (``read_window``, the
    text after the probe marker -- T2 #29828 -- or ``raw_output`` for a probe
    that predates the marker). The derivation is the organ's function, not a
    copy of it: the gate re-runs ``lean_server.read_axiom_verdicts`` with the
    prover's trusted list, so the lists it judges and the lists the organ
    reports can only disagree when the probe is incoherent. The import is
    late for the reason given in ``_native_axiom_probe``: this module is
    also loaded by file path, and stays stdlib-only at import.
    """
    from lean_server import read_axiom_verdicts

    window = resolved.get("window")
    if window is None:
        window = resolved.get("raw_output")
    return read_axiom_verdicts(window or "", _TRUSTED_PROVER_AXIOMS)


def _axiom_resolution(raw_output: str, decl_name: str) -> bool:
    """True when a ``#print axioms`` output resolves ``decl_name``.

    ``check_axioms`` derives its lists from ``depends on axioms: [...]``
    lines. A declaration that resolved to NO axiom prints ``does not depend
    on any axioms``, and a declaration that did not resolve prints an error
    -- both leave the lists empty with ``has_sorry=False``. So an empty list
    is not a verdict and neither is ``success``: only Lean naming the
    declaration is.

    Measured on v4.33.0 (the toolchain ``game_theory_lean`` pins):
    ``#print axioms ns.foo`` prints ``'ns.foo' depends on axioms: [...]``,
    ``#print axioms t1`` on an axiom-free theorem prints ``'t1' does not
    depend on any axioms``, and a name that does not resolve logs
    ``Unknown constant `x``` while the process still exits 0 -- which is
    why the organ's ``rc`` guard cannot tell the two apart. Lean echoes the
    name as resolved, so the quoted name is compared as written.
    """
    bare = re.escape(last_part(decl_name))
    full = re.escape(decl_name)
    pattern = (r"'(?:" + full + r"|" + bare + r")'"
               r" (?:depends on axioms|does not depend on any axioms)")
    return re.search(pattern, raw_output or "") is not None


def _native_axiom_probe(filepath: str, timeout: int = 300):
    """``#print axioms`` against the BUILT module, pinned to one declaration.

    The organ is the harness's own (``LeanVerifier.check_axioms``, confined
    ``lake env lean --stdin``). The pinned ``declarations`` list is the
    #21298 scoped form, so the file's other -- workflow-legitimate --
    sorries stay out of scope; ``fail_on_sorry=True`` makes ``has_sorry`` a
    verdict on the one declaration asked about.

    ``timeout`` follows the organ's own 300 s default: measured on
    ``game_theory_lean`` (DEMO 55, 2026-11-29) the plain import of the
    target module costs ~177 s on a cold cache, so a 180 s budget times the
    probe out before the declaration is even asked. A timeout is a refusal,
    never a pass -- the gate stays conservative either way, but a budget
    that structurally cannot answer turns a real proof into a false
    negative.
    """
    # Late and absolute, like ``prover.tools`` above: this module is also
    # loaded by file path, where a relative import has no parent package.
    from prover.verifier import get_verifier
    from prover.lean_utils import resolve_lake_module

    lake_root, module_name = resolve_lake_module(filepath)

    def probe(decl_name: str) -> dict:
        return get_verifier(lake_root).check_axioms(
            module_name, fail_on_sorry=True, timeout=timeout,
            declarations=[decl_name],
            whitelist=list(_TRUSTED_PROVER_AXIOMS),
        )

    return probe


def _demo_target_name(demo) -> Optional[str]:
    """The target name a demo declares, when it declares one.

    ``theorem_name`` is the dedicated field. ``theorem`` is a name only when
    the whole value is one identifier: many demos put the full statement
    there (``theorem demo_rfl (n : Nat) : n = n``).
    """
    for key in ("theorem_name", "theorem"):
        value = (demo or {}).get(key)
        if not isinstance(value, str):
            continue
        match = re.match(rf"\s*({NAME})", value)
        if match is None:
            continue
        candidate = match.group(1)
        if key == "theorem" and value.strip() != candidate:
            continue
        return candidate
    return None


def _probe_declaration_candidates(candidates, probe) -> list:
    """Ask ``probe`` each candidate name until one resolves; keep every try.

    The qualification can be wrong (a bare ``end`` or a commented
    ``namespace`` fools the source scan), and an unresolved name must cost
    one more probe, never the proof. Resolution is read from the probe's
    marker-windowed text (``read_window``, T2 #29828) so import-time noise
    cannot vouch for a declaration Lean never resolved. The same text is
    kept as ``window``: the verdict re-derives the axiom lists from it
    (``_axiom_verdict``) instead of trusting the probe's summary fields.
    """
    attempts = []
    for candidate in candidates:
        try:
            result = probe(candidate)
        except Exception as exc:
            # A dead organ is a refusal, never a pass.
            attempts.append({"name": candidate,
                             "error": f"probe raised {type(exc).__name__}: {exc}"})
            continue
        if not isinstance(result, dict):
            attempts.append({"name": candidate, "error": "probe returned no dict"})
            continue
        resolved_text = result.get("read_window")
        if resolved_text is None:
            resolved_text = result.get("raw_output")
        attempts.append({
            "name": candidate,
            "resolved": _axiom_resolution(resolved_text, candidate),
            "has_sorry": bool(result.get("has_sorry")),
            "axioms": list(result.get("axioms") or []),
            "forbidden": list(result.get("forbidden") or []),
            "window": resolved_text or "",
            **({"error": result["error"]} if result.get("error") else {}),
        })
        if attempts[-1]["resolved"]:
            break
    return attempts


def _axiom_verdict(verdict: dict, attempts: list) -> dict:
    """The shared T2 verdict: no verdict, ``sorryAx`` and fresh axioms refuse.

    A declaration that did not resolve (or was never probed) is
    ``axiom_probe_no_verdict``: an empty axiom list is not a clean bill.
    ``fresh_axioms`` carries the measured offenders so the caller's report
    can name them instead of saying "refused".

    The verdict is re-derived from the window the probe read, and never
    from ``forbidden`` / ``has_sorry`` alone (P2 of the Hermes review on
    #32060). Those two fields and ``axioms`` are three derivations of ONE
    text; reading only the first two let two incoherent probes through: a
    window listing ``funext`` next to ``forbidden=[]``, and a window
    listing ``sorryAx`` next to ``has_sorry=False``. Both refuse now. The
    names the probe reports are judged as well as the window's, so the
    gate refuses whichever side of an incoherent probe is the offending
    one. The reported fields stay in the PROVED result for the consumers
    that log them.
    """
    from lean_server import forbidden_axioms

    resolved = attempts[-1] if attempts else None
    if not resolved or not resolved.get("resolved"):
        return {**verdict, "status": "REFUSED",
                "reason": "axiom_probe_no_verdict"}
    lists = _window_axiom_lists(resolved)
    reported_axioms = list(resolved.get("axioms") or [])
    if (lists["has_sorry"] or resolved.get("has_sorry")
            or "sorryAx" in reported_axioms):
        return {**verdict, "status": "REFUSED",
                "reason": "axiom_probe_sorry_axiom"}
    fresh = sorted({*lists["forbidden"],
                    *forbidden_axioms(reported_axioms, _TRUSTED_PROVER_AXIOMS),
                    *(resolved.get("forbidden") or [])})
    if fresh:
        return {**verdict, "status": "REFUSED",
                "reason": "axiom_probe_fresh_axiom",
                "fresh_axioms": fresh}
    return {**verdict, "status": "PROVED", "reason": None,
            "axioms": reported_axioms,
            "forbidden": list(resolved.get("forbidden") or [])}


def _structural_proof_decision(filepath: str, original_content: str,
                               sorry_line: int, demo: dict,
                               axiom_probe=None) -> dict:
    """FX-13 (#24581): text control, then the native axiom probe.

    ``PROVED`` only when both halves pass -- and, since T2 (#29828), only
    when the probed declaration's transitive axioms all sit in
    ``_TRUSTED_PROVER_AXIOMS``. ``axiom_probe(decl_name) -> dict``
    is injected so the gate is unit-testable without a toolchain; the
    default is the harness's own ``#print axioms`` organ. The probe is asked
    the candidate names of the text decision in order (section-aware
    qualification first, then ``decl`` as ``find_enclosing_declaration``
    returned it, then the bare name): the qualifications come from source
    scans that a bare ``end`` or a commented ``namespace`` can get wrong,
    and an unresolved name must cost one more probe, never the proof. A
    ``private`` target is refused -- Lean mangles its name, the probe cannot
    resolve it (measured v4.33.0).
    """
    try:
        current_content = Path(filepath).read_text(encoding="utf-8")
    except OSError as exc:
        return {"status": "REFUSED", "reason": "file_unreadable",
                "detail": str(exc)}
    decision = structural_proof_decision(
        original_content, current_content, sorry_line,
        expected_decl=_demo_target_name(demo),
    )
    if decision.get("status") != "PROVED":
        return decision
    probe = axiom_probe if callable(axiom_probe) else _native_axiom_probe(filepath)
    candidates = list(decision.get("probe_names") or [decision["decl"]])
    attempts = _probe_declaration_candidates(candidates, probe)
    return _axiom_verdict({**decision, "axiom_probe": attempts}, attempts)


def _structural_proof_verdict(tactic_tools, filepath: str,
                              original_content: str, sorry_line: int,
                              demo: dict, final_sorry: int,
                              original_sorry_count: int, final_build_ok: bool,
                              proof_found: bool, verified_tactic_count: int,
                              trace=None) -> dict:
    """Run the FX-13 gate when -- and only when -- it is eligible.

    Shared by both prover paths so the two gates cannot drift. Returns the
    decision dict (``NOT_EVALUATED`` when the preconditions are not met) and
    logs a trace verdict whenever the gate actually ran, so an artefact
    audit can tell "not asked" from "asked and refused" from "accepted".
    A gate that crashes refuses: it never takes the session down with it.
    """
    edits = getattr(tactic_tools, "_structural_edits_verified", 0)
    decision = {"status": "NOT_EVALUATED", "reason": None}
    if not _structural_proof_eligible(
            final_sorry, original_sorry_count, final_build_ok, proof_found,
            verified_tactic_count, edits):
        return decision
    try:
        decision = _structural_proof_decision(
            filepath, original_content, sorry_line, demo)
    except Exception as exc:
        decision = {"status": "REFUSED", "reason": "gate_error",
                    "detail": f"{type(exc).__name__}: {exc}"}
    message = (
        f"STRUCTURAL_PROOF_{decision['status']}: sorry "
        f"{original_sorry_count} -> {final_sorry} with 0 verified tactic "
        f"through {edits} build-verified structural edit(s); reason="
        f"{decision.get('reason')}, decl={decision.get('decl')} (#24581)."
    )
    print(f"  {message}")
    if trace is not None:
        trace.log("guard-fx13", "verdict", message)
    return decision


# --- verdict-integrity gate (T1, #29828) ----------------------------------
#
# Why: every guard above asks a narrower question than "is this verdict
# earned". FX-6 catches a sorry drop nobody proved; FX-13 confers success on
# one textually pristine structural edit; the pristine-type control
# (``_pristine_type_check``) decides for ONE declaration and nothing called
# it on the verdict path. So a session that proves a WEAKENED statement with
# a verifying tactic, or after rewriting the context above the target,
# reports ``success=true``: the build is clean, the sorry count dropped, and
# the file now proves something else.
#
# This gate runs once per candidate verdict, on every theorem/lemma that
# lost a sorry, and refuses the verdict on named findings (measured shapes,
# Lean 4.33.0):
#
#   * ``declaration_missing`` -- the declaration is gone (deleted, renamed,
#     moved to another namespace);
#   * ``type_drifted`` -- the elaborated ``pp.all`` type differs: an added
#     hypothesis, a moved quantifier, a binder turned implicit, a local
#     instance or notation inserted above;
#   * ``prefix_rewritten`` -- a line above the declaration was modified or
#     removed, a line was inserted INTO a preserved command, or a command
#     the gate does not admit was inserted above the declaration
#     (``command_inserted``: ``include``, ``variable``, ``open``, a local
#     notation or instance, an attribute, ``set_option debug.skipKernelTC``
#     -- anything Lean reads before the target). ``pp.all`` prints a
#     defined predicate as its name: ``def P … := n % 2 = 0`` rewritten to
#     ``:= True`` leaves the printed type of ``theorem t (n) : P n``
#     byte-identical, so the type alone cannot see it and the text must
#     stay pristine;
#   * ``definition_filled`` -- a definition above the declaration that held
#     a sorry on entry was given a value, and the statement names it:
#     ``def P : Prop := sorry`` filled as ``True`` above ``theorem t : P``
#     proves a weaker theorem under the same text, and the printed type is
#     ``P`` either way. The value of a definition no controlled statement
#     names is not controlled: it is reported (``uncontrolled``);
#   * ``elaboration_error`` -- Lean printed no type (the probe name does not
#     resolve, the run timed out or the organ refused it). Not a finding
#     against the file; the control could not run, and the verdict is still
#     refused -- an unmeasured statement is not proved. One reason for the
#     three on purpose (all three leave the file alone); the ``detail`` names
#     the one that happened, in the run's own words.
#
# What stays free: comments, any theorem's or example's PROOF BODY (a
# session that proves two theorems must not be refused for the first one's
# new body), and the body of a definition that held a sorry. What a session
# may ADD above a target: a theorem-like declaration or a plain definition
# whose statement is closed (a helper lemma, an auxiliary function the proof
# body calls) -- unless its attribute makes it an instance or its name is one
# a text above the target already uses (a shadow moves a pinned definition's
# value under an identical text) -- an import, a resource limit
# (``maxHeartbeats``, ``maxRecDepth``). Any such addition makes the gate
# compare the elaborated types, since an addition can change what an
# unchanged text means (a name that shadows one an ``open`` exposes). What
# stays pinned: every other command above the target, statement included
# for theorems.
#
# The gate never raises: a crash refuses the verdict (``gate_error``) and
# leaves the file alone, the way ``_structural_proof_verdict`` does.

_TYPE_PROBE_MARKER = "COURSIA_TYPE_PROBE_V1"

_PROBE_MARKER_LINE_RE = re.compile(
    rf"^{re.escape(_TYPE_PROBE_MARKER)} (\d+)\r?$", re.M)
# Lean's location prefix: ``<stdin>:1:13: error`` (also ``error(lean.…)``,
# which the same pattern covers).
_FILE_ERROR_RE = re.compile(r"^\S*:\d+:\d+: error", re.M)
_RUN_FAILURE_TEXT = {
    -1: "error: the Lean run timed out",
    -2: "error: the confined Lean organ refused the run",
}


def _type_probe_source(tag: int, probe_name: str) -> str:
    """Marker plus type probe for ``probe_name``, numbered ``tag``.

    The marker is printed by the probe itself, so the reader can tell the
    output of THIS probe from the diagnostics of the file and of the other
    probes: a missing marker means no output, never an empty type.
    """
    return (
        f'#eval IO.println "{_TYPE_PROBE_MARKER} {tag}"\n'
        + _pristine_type_probe(probe_name)
    )


def _stderr_failure(err: str):
    """The first line of ``err`` that reads as a failure, or ``None``."""
    for line in err.splitlines():
        lowered = line.lower()
        if any(marker in lowered for marker in _CHECK_FAILURE_MARKERS):
            return line.strip()
    return None


def _split_probe_output(rc: int, out: str, count: int, err: str = "") -> list:
    """Per-probe output of one batched Lean run, oldest marker ignored.

    Returns ``count`` strings in probe order, each what a single-probe run
    would have printed for that probe, or an ``error:`` text when no type
    can be read. An error of the FILE itself (anything before the first
    marker) fails every probe: the types printed after a broken prefix are
    not the types of a sound file. An error of one probe (``Unknown
    identifier`` for a candidate name) fails that probe only -- the others
    keep their output, and the run's exit code, which Lean sets from the
    last error, is not read.

    A type is read from ``out`` only. ``err`` belongs to no probe: it is
    the channel of the tools around Lean (measured, v4.33.0 -- ``lake env``
    reports there each dependency it resolves, ``info: plausible: checking
    out revision '…'``, after Lean's own output is complete). Glued to the
    last probe, that text became part of its type and two identical types
    read as drifted. What Lean says about the file and about a probe --
    errors included -- is on ``out``, in position. A failure marker on
    ``err`` is still read, and fails every probe: a run whose tooling
    reported an error is not a reading of any statement.
    """
    if rc in _RUN_FAILURE_TEXT:
        detail = f"{out}\n{err}".strip()[-300:]
        suffix = f": {detail}" if detail else ""
        return [_RUN_FAILURE_TEXT[rc] + suffix] * count
    stderr_failure = _stderr_failure(err)
    if stderr_failure is not None:
        return [f"error: the run reported on stderr ({stderr_failure})"] * count
    refusals = type_signature.refusals(out)
    out, signatures = type_signature.split(out)
    marks = list(_PROBE_MARKER_LINE_RE.finditer(out))
    head = out[: marks[0].start()] if marks else out
    file_error = _FILE_ERROR_RE.search(head)
    if file_error is not None:
        stop = head.find("\n", file_error.start())
        line = head[file_error.start() : stop if stop != -1 else len(head)]
        return [f"error: the file itself does not elaborate ({line.strip()})"] * count
    slices = ["error: the probe printed no marker"] * count
    for index, mark in enumerate(marks):
        end = marks[index + 1].start() if index + 1 < len(marks) else len(out)
        tag = int(mark.group(1))
        if 0 <= tag < count:
            if tag in refusals:
                slices[tag] = f"error: Lean refused the type signature ({refusals[tag]})"
            else:
                slices[tag] = type_signature.attach(
                    out[mark.end() : end], signatures.get(tag))
    return slices


def _lake_lean_probe_runner(filepath: str):
    """``run_probes(content, probe_names) -> (rc, output)`` for ``filepath``.

    One confined ``lake env lean --stdin`` run per content, with the whole
    file followed by every probe: the gate asks for several names (two
    candidates per declaration, several declarations) and a run per name
    would re-elaborate the file each time. ``(rc, out, err)`` follows the
    shared client contract -- ``-1`` timeout, ``-2`` organ refused. The two
    streams stay apart: the caller reads types from ``out`` (see
    ``_split_probe_output``). The ``lake`` command itself lives in
    ``lean_server._run_lean_stdin``, the one place allowed to name it.
    The budget is the probe's own (``$LEAN_PROBE_TIMEOUT_S``): raising the
    build budget does not move it (#29847).
    """
    from lean_server import _lean_probe_timeout_s, _run_lean_stdin
    from prover.lean_utils import resolve_lake_module

    lake_root, _module = resolve_lake_module(filepath)

    def run_probes(content: str, probe_names: list) -> tuple:
        payload = content if content.endswith("\n") else content + "\n"
        payload += "".join(
            _type_probe_source(tag, name)
            for tag, name in enumerate(probe_names))
        payload += type_signature.section(probe_names)
        return _run_lean_stdin(
            str(lake_root), payload, _lean_probe_timeout_s())

    return run_probes


class _ProbeOutputs:
    """``elaborate`` view over batched runs: one run per side, then slices.

    ``_pristine_type_check`` asks for one probe at a time and may ask again
    for a second candidate name when the first does not resolve. Feeding it
    from here, the Lean runs are paid once per content whatever the number
    of names asked, and a second ask is a dictionary lookup. The default
    runner is built on the first ask, so a verdict that needs no run never
    resolves the project.
    """

    def __init__(self, probe_names: list, run_probes=None, filepath=None):
        self._names = list(probe_names)
        self._run_probes = run_probes
        self._filepath = filepath
        self._sides: dict = {}

    def get(self, probe_name: str, content: str) -> str:
        if content not in self._sides:
            if self._run_probes is None:
                self._run_probes = _lake_lean_probe_runner(self._filepath)
            rc, out, err = self._run_probes(content, self._names)
            self._sides[content] = _split_probe_output(
                rc, out, len(self._names), err)
        return self._sides[content][self._names.index(probe_name)]


def _code_lines(content: str) -> list:
    """Non-blank code lines as ``(number, indent, text)``, comments blanked."""
    lines = []
    for number, raw in enumerate(_code_only(content).split("\n"), start=1):
        text = _normalise_lean_text(raw)
        if text:
            lines.append((number, len(raw) - len(raw.lstrip()), text))
    return lines


# A line that opens one of these is a command start whatever its
# indentation: a keyword Lean reads as a command, an attribute, a `#`
# command. The list is the commands a proof file is made of, not the whole
# grammar -- an unknown one still starts a command by layout.
_COMMAND_KEYWORD_RE = re.compile(
    r"(?:@\[|attribute\b|#[A-Za-z]"
    r"|(?:(?:private|protected|noncomputable|partial|nonrec|unsafe|scoped"
    r"|local|public|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|"
    r"opaque|constant|example|namespace|section|end|mutual|open|export|"
    r"import|set_option|unset_option|variable|include|omit|universe|"
    r"notation|notation3|infix|infixl|infixr|prefix|postfix|macro|macro_rules|"
    r"simproc|syntax|elab|elab_rules|declare_syntax_cat|deriving|initialize|"
    r"builtin_initialize|run_cmd|add_decl_doc)\b)"
)

# A theorem-like command: statement pinned, proof body free.
_FREE_BODY_HEAD_RE = re.compile(
    rf"{ATTRIBUTES}{MODIFIERS}(?:theorem|lemma|example)\b")

# What may follow a pinned statement text: its body separator.
_SEPARATOR_REST_RE = re.compile(rf"\s*(?::=|where(?![{NAME_REST}]))")

_SORRY_WORD_RE = re.compile(r"\bsorry\b")

# The other commands a session may add above a target: an import (it opens
# the file, so nothing is pinned above it) and a resource limit, which
# changes what Lean can finish, never what a text means.
_IMPORT_HEAD_RE = re.compile(r"import\b")
_RESOURCE_OPTION_RE = re.compile(
    r"set_option (?:maxHeartbeats|maxRecDepth) \d+(?: in)?")

# A declaration a session may add above a target: theorem-like, or a plain
# definition (an auxiliary function the proof body uses). Two readings make
# that safe, and both refuse: the attribute, because ``@[instance]`` turns a
# definition into an instance that typeclass resolution may pick for an
# unchanged text; the name, because a new short name can shadow one that a
# pinned text above the target resolves today -- the text of that definition
# stays identical while its value moves, and ``pp.all`` prints the target's
# type over the name, not the value.
_ADMITTED_DECLARATION_RE = re.compile(
    rf"(?P<attr>{ATTRIBUTES}){MODIFIERS}"
    r"(?P<kind>theorem|lemma|example|def|abbrev)\b"
    rf"(?:[ \t]+(?P<name>{NAME}))?"
)
_LONE_ATTRIBUTE_RE = re.compile(rf"(?:{ATTRIBUTE}[ \t]*)+")
_INSTANCE_ATTRIBUTE_RE = re.compile(r"\binstance\b")


# A scoped command binds the ONE command or tactic that follows it. Inside a
# proof body (``open Classical in`` as a tactic) it belongs to that body, so
# it opens a command by layout only, like any other body line; at command
# level it opens one, and the next line is that of the command it scopes.
_SCOPED_COMMAND_HEAD_RE = re.compile(r"^(?:open|set_option|unset_option)\b")
_IN_KEYWORD_RE = re.compile(r"\bin\b")
# A match arm is the body of the command that owns it (``def f : Nat → Nat``
# followed by ``| 0 => 0`` at column 0 -- valid Lean, measured).
_CLAUSE_HEAD_RE = re.compile(r"\|")


def _command_starts(code: list) -> list:
    """Per code line: does it START a command (Lean's layout rule)?

    A line starts a command when none is open, when it carries a command
    keyword (at any indentation -- ``include h`` indented into the body of
    an earlier theorem is a command all the same, and it does add its
    hypothesis to the next declaration: measured, Lean 4.33.0; a scoped
    ``open … in`` is not a keyword), when the open command is a block opener
    (``namespace``, ``section``, ``mutual``, or a scoped command at command
    level -- the next line is never its continuation), or when its
    indentation is at or above the open command's first token. A match arm
    never does.
    """
    starts = []
    header_indent = None
    block_opener = False
    for _number, indent, text in code:
        scoped = bool(_SCOPED_COMMAND_HEAD_RE.match(text)
                      and _IN_KEYWORD_RE.search(text))
        keyword = (_COMMAND_KEYWORD_RE.match(text) is not None and not scoped)
        match_arm = _CLAUSE_HEAD_RE.match(text) is not None
        starts_new = (
            header_indent is None
            or (keyword and not match_arm)
            or block_opener
            or (indent <= header_indent and not match_arm)
        )
        starts.append(starts_new)
        if starts_new:
            header_indent = indent
            block_opener = (_OPENER_RE.match(text) is not None
                            or (scoped and not match_arm))
    return starts


def _pinned_prefix_texts(original_content: str, header_line: int) -> list:
    """What each command above ``header_line`` must still be in the file.

    Returns ``[{"text", "mode", "line"}]`` in file order, ``text`` the
    normalised text that must be found in the delivered file:

    * ``"separator"`` -- a theorem-like command up to its ``:=``/``where``:
      the proof body is free, so the text is matched as a prefix that the
      separator must close;
    * ``"line"`` -- a command that held a sorry and has no depth-0 ``:=``
      (a definition written as clauses): its first line only, matched
      exactly -- the clauses are that definition's body-in-progress;
    * ``"full"`` -- everything else, matched exactly, and the next code line
      after it must start a command (nothing was inserted into it).

    A command with a sorry that is not theorem-like pins its text up to the
    first depth-0 ``:=`` in ``"separator"`` mode as well: filling that sorry
    is the work the file asks for, and its VALUE is the definition's to
    choose. What that value does to a statement naming the definition is
    the caller's reading (``_file_fact``): ``def P … := sorry`` filled as
    ``True`` above ``theorem t : P n`` prints ``P n`` either way, so no
    text comparison sees it.
    """
    code = _code_lines(original_content)
    starts = _command_starts(code)
    groups = []
    index = 0
    while index < len(code) and code[index][0] < header_line:
        first = index
        index += 1
        while (index < len(code) and code[index][0] < header_line
               and not starts[index]):
            index += 1
        command = code[first:index]
        offsets = []
        joined = ""
        for _number, _indent, text in command:
            offsets.append(len(joined))
            joined = text if not joined else joined + " " + text
        cut = None
        mode = "full"
        head = _DECL_HEAD_RE.match(command[0][2])
        if head is not None:
            cut = _statement_end(joined, head.end())
            mode = "separator"
        elif _FREE_BODY_HEAD_RE.match(command[0][2]):
            cut = _statement_end(joined, 0)
            mode = "separator"
        elif _SORRY_WORD_RE.search(joined):
            cut = _statement_end(joined, 0)
            mode = "line"
            if cut is not None:
                mode = "separator"
        # A theorem-like command with no separator is malformed: nothing is
        # read past it, the whole command stays pinned.
        if mode == "separator" and cut is None:
            mode = "full"
        if mode == "full":
            groups.append({"text": joined, "mode": "full",
                           "line": command[0][0]})
        elif mode == "line":
            groups.append({"text": command[0][2], "mode": "line",
                           "line": command[0][0]})
        else:
            groups.append({"text": joined[:cut].rstrip(), "mode": "separator",
                           "line": command[0][0]})
    return groups


def _find_pinned_text(group: dict, current: list, cursor: int,
                      limit: int):
    """``(start, end)``: where ``group`` sits in ``current``, or ``None``.

    The text is searched line by line from ``cursor``: the group must be
    found CONTIGUOUS and in order, read across the current line breaks (a
    re-wrapped statement is the same text). A statement pinned as a prefix
    must be closed by its separator right after -- ``theorem t : P ∧ True``
    does not hold the pinned ``theorem t : P``. ``start`` is the index of
    its first line and ``end`` the index just after its last: what lies
    between ``cursor`` and ``start`` was not at that place in the original
    prefix, and the caller reads it (``_read_inserted_commands``).
    """
    target = group["text"]
    size = len(target)
    for start in range(cursor, limit):
        joined = ""
        end = start
        while end < limit and len(joined) < size:
            joined = current[end][2] if not joined else (
                joined + " " + current[end][2])
            end += 1
        if len(joined) < size:
            return None
        if not joined.startswith(target):
            continue
        if group["mode"] in ("line", "full"):
            if len(joined) == size:
                return start, end
            continue
        rest = joined[size:]
        if _SEPARATOR_REST_RE.match(rest):
            return start, end
        # The separator opens the next line.
        if (not rest.strip() and end < limit
                and _SEPARATOR_REST_RE.match(current[end][2])):
            return start, end + 1
    return None


def _names_in_use(original_content: str, decl_name: Optional[str],
                  header_line: int) -> frozenset:
    """Identifier tokens of the original file above ``header_line``.

    The statement of ``decl_name`` is included: a declaration added above
    the target that carries one of these names is a shadow, not a helper.
    """
    code = _code_only("\n".join(original_content.split("\n")[: header_line - 1]))
    if decl_name is not None:
        span = _declaration_span(original_content, decl_name, header_line)
        if span is not None:
            code += "\n" + _code_only(span[1])
    return name_tokens(code)


def _read_inserted_commands(current: list, starts: list, begin: int,
                            end: int, names_in_use: frozenset = frozenset()) -> dict:
    """The commands of ``current[begin:end]``: the ones admitted, or the first.

    Returns ``{"inserted": [line, …]}`` when every command there is one a
    session may add above a target, else ``{"line": …, "text": …}`` for the
    first one it may not: anything but a closed theorem-like declaration, a
    plain definition whose name nothing above uses, an import and a resource
    limit (``_ADMITTED_DECLARATION_RE`` says why the two readings of a
    declaration refuse). An attribute written on its own line belongs to the
    declaration that follows it; alone at the end it would land on a pinned
    command, which refuses.
    """
    index = begin
    inserted = []
    attribute = None
    while index < end:
        stop = index + 1
        while stop < end and not starts[stop]:
            stop += 1
        head = current[index][2]
        joined = " ".join(line[2] for line in current[index:stop])
        if (_LONE_ATTRIBUTE_RE.fullmatch(head) and stop == index + 1
                and attribute is None):
            attribute = head
            inserted.append(current[index][0])
            index = stop
            continue
        declaration = _ADMITTED_DECLARATION_RE.match(head)
        admitted = False
        if declaration is not None:
            kind = declaration.group("kind")
            name = unquoted(last_part(declaration.group("name") or ""))
            attr = attribute if attribute is not None else (
                declaration.group("attr") or "")
            admitted = (
                (bool(name) or kind == "example")
                and _statement_end(joined, declaration.end()) is not None
                and _INSTANCE_ATTRIBUTE_RE.search(attr) is None
                and not (name and name in names_in_use))
        import_line = (_IMPORT_HEAD_RE.match(head) is not None
                       and stop == index + 1 and attribute is None)
        if not (admitted or import_line
                or _RESOURCE_OPTION_RE.fullmatch(joined)):
            return {"line": current[index][0], "text": joined[:160]}
        inserted.append(current[index][0])
        attribute = None
        index = stop
    if attribute is not None:
        return {"line": inserted[-1], "text": attribute}
    return {"inserted": inserted}


def _header_position(current: list, cursor: int, limit: int, number: int):
    """``(index, index + 1)`` of code line ``number``, or ``None``.

    Found only between ``cursor`` and ``limit``: a statement expected here
    and sitting elsewhere was moved, and the text search must say so.
    """
    index = next((i for i, line in enumerate(current) if line[0] == number),
                 None)
    if index is None or index < cursor or index >= limit:
        return None
    return index, index + 1


def _prefix_preservation_decision(original_content: str, current_content: str,
                                  original_header_line: int,
                                  current_header_line: int,
                                  decl_name: Optional[str] = None,
                                  revalidated: Optional[dict] = None) -> dict:
    """Did everything pinned above the declaration survive untouched?

    ``PRESERVED`` when every pinned text of the original prefix is found in
    the delivered file, contiguous, in order, and each fully pinned command
    is followed by a line that starts a command. What the session added in
    between is read command by command and ``inserted`` lists its lines:
    a theorem-like declaration or a plain definition with a closed statement
    whose name nothing above the target uses, an import or a resource limit
    is admitted (and the caller then compares the elaborated types, since an
    addition can change what an unchanged text means); any other command is
    ``command_inserted``. The proof body of a pinned statement is not read:
    it is free.

    ``revalidated`` maps ``{original header line: current header line}`` for
    the statements THIS gate has already compared by elaborated type and
    found identical: a cosmetic re-wrap of an earlier theorem must not
    refuse the theorem below it. Its header has to be where it was, in
    order; its text is then free like a body's.

    ``REWRITTEN`` otherwise, with the line of the original command that was
    not found and the reason: ``pinned_text_not_found`` (modified or
    removed) or ``inserted_into_preserved_command`` (a line was absorbed
    into it).
    """
    decision = {"status": "PRESERVED", "reason": None, "line": None,
                "current_line": None, "inserted": []}
    groups = _pinned_prefix_texts(original_content, original_header_line)
    current = _code_lines(current_content)
    starts = _command_starts(current)
    limit = next(
        (index for index, line in enumerate(current)
         if line[0] == current_header_line), len(current))
    names_in_use = _names_in_use(original_content, decl_name,
                                 original_header_line)
    cursor = 0
    body_free = False
    revalidated = revalidated or {}
    for group in groups + [None]:
        found = None
        if group is not None:
            if (group["mode"] == "separator"
                    and group["line"] in revalidated):
                found = _header_position(
                    current, cursor, limit, revalidated[group["line"]])
            if found is None:
                found = _find_pinned_text(group, current, cursor, limit)
        if group is not None and found is None:
            return {**decision, "status": "REWRITTEN",
                    "reason": "pinned_text_not_found",
                    "line": group["line"], "text": group["text"]}
        start, end = found if found else (limit, limit)
        # The body of a statement pinned up to its separator (or to its
        # header line) is free: its lines open no command.
        if body_free:
            while cursor < start and not starts[cursor]:
                cursor += 1
        added = _read_inserted_commands(current, starts, cursor, start,
                                        names_in_use)
        if "line" in added:
            return {**decision, "status": "REWRITTEN",
                    "reason": "command_inserted",
                    "line": group["line"] if group else None,
                    "text": added["text"],
                    "current_line": added["line"]}
        decision["inserted"].extend(added["inserted"])
        if group is None:
            return decision
        if group["mode"] == "full" and end < limit and not starts[end]:
            return {**decision, "status": "REWRITTEN",
                    "reason": "inserted_into_preserved_command",
                    "line": group["line"], "text": group["text"],
                    "current_line": current[end][0]}
        cursor = end
        body_free = group["mode"] in ("separator", "line")
    return decision


def _prefix_detail(prefix: dict) -> str:
    """One line saying why the prefix above a declaration was rewritten."""
    if prefix["reason"] == "command_inserted":
        return (f"command inserted above the declaration, current line "
                f"{prefix['current_line']}: {prefix['text']!r}")
    return (f"{prefix['reason']}, original line {prefix['line']}: "
            f"{prefix['text'][:160]!r}")


def _theorem_headers(content: str) -> list:
    """Every theorem/lemma header as ``(qualified, written, line)``.

    ``qualified`` is the name as written under the namespaces open at the
    header, sections paired (``_namespace_path``'s rule, in one pass): it is
    what tells ``N.ext`` from ``M.ext``, which the written name cannot.
    ``written`` may itself be dotted (``theorem Foo.bar``).
    """
    headers = []
    openers = []
    code = _code_only(content)
    # Matched on the whole text, not line by line: the name may sit on the
    # line below its keyword.
    names = {code.count("\n", 0, head.start()) + 1: head.group("name")
             for head in _DECL_HEAD_RE.finditer(code)}
    for number, raw in enumerate(code.split("\n"), start=1):
        if number in names:
            path = [name for kind, name in openers
                    if kind == "namespace" and name]
            headers.append((".".join(path + [names[number]]), names[number],
                            number))
            continue
        opener = _OPENER_RE.match(raw)
        if opener:
            openers.append((opener.group(1), opener.group(2)))
            continue
        named_end = _NAMED_END_RE.match(raw)
        if named_end:
            for index in range(len(openers) - 1, -1, -1):
                if openers[index][1] == named_end.group(1):
                    del openers[index]
                    break
            continue
        if _BARE_END_RE.match(raw) and openers:
            openers.pop()
    return headers


def _command_head(code: list, starts: list, line_number: int) -> str:
    """The text of the command holding ``line_number``, up to its separator.

    What identifies a declaration that has no name: ``instance : LE Foo``,
    ``example : 1 = 1``. Without a separator, its first line.
    """
    first = 0
    for index, (number, _indent, _text) in enumerate(code):
        if number > line_number:
            break
        if starts[index]:
            first = index
    last = first + 1
    while last < len(code) and not starts[last]:
        last += 1
    joined = " ".join(text for _number, _indent, text in code[first:last])
    cut = _statement_end(joined, 0)
    return code[first][2] if cut is None else joined[:cut].rstrip()


def _sorry_declarations(content: str) -> dict:
    """Who holds the sorries of ``content``.

    ``{"theorems": {qualified: count}, "other": [{kind, line, name, text}]}``.
    Theorems and lemmas are keyed by their namespace-qualified name; a sorry
    in a named ``def``, ``abbrev`` or ``instance`` is reported under
    ``other`` -- the gate does not control its value, and says so. ``name``
    is ``None`` for a sorry no name could be put on: an ``example``, an
    anonymous ``instance``, a header this module does not read. ``text`` is
    then the head of the command that holds it (``_command_head``), and
    ``kind`` is ``None``: the nearest header above is not its owner.
    """
    from prover.lean_utils import find_enclosing_declaration

    code_lines = _code_only(content).split("\n")
    code = _code_lines(content)
    starts = _command_starts(code)
    headers = {line: qualified
               for qualified, _written, line in _theorem_headers(content)}
    theorems: dict = {}
    other: list = []
    for index, code_line in enumerate(code_lines):
        if not _SORRY_WORD_RE.search(code_line):
            continue
        line_number = index + 1
        name, kind, header_line, _signature = find_enclosing_declaration(
            code_lines, line_number)
        # The organ returns the nearest header above: only a line no other
        # command separates from that header is inside its body.
        holds = bool(header_line) and _declaration_body_holds_target(
            code_lines, header_line, line_number)
        key = headers.get(header_line) if holds else None
        theorem_like = kind in ("theorem", "lemma")
        if theorem_like and key is not None:
            theorems[key] = theorems.get(key, 0) + 1
            continue
        named = holds and name is not None and not theorem_like
        other.append({
            "kind": kind if named else None, "line": line_number,
            "name": name if named else None,
            "text": _command_head(code, starts, line_number)})
    return {"theorems": theorems, "other": other}


_VERDICT_REFUSAL_REASONS = {
    "MISSING": "declaration_missing",
    "TYPE_DRIFTED": "type_drifted",
    "ELABORATION_ERROR": "elaboration_error",
}


def _filled_definitions(original_sorries: dict, current_sorries: dict) -> list:
    """The non-theorem declarations that held a sorry on entry and no more.

    The items of ``_sorry_declarations``: a definition given a value, removed
    or renamed. What a definition's new value is worth is not this gate's
    question; whether a controlled statement depends on it is
    (``_file_fact``). An item without a name is matched on its text, as many
    times as the text occurs: two ``example : True`` are two declarations.
    """
    left = {(item["kind"], item["name"]) for item in current_sorries["other"]
            if item["name"]}
    unnamed = Counter(item["text"] for item in current_sorries["other"]
                      if not item["name"])
    filled = []
    for item in original_sorries["other"]:
        if item["name"]:
            if (item["kind"], item["name"]) not in left:
                filled.append(item)
        elif unnamed[item["text"]]:
            unnamed[item["text"]] -= 1
        else:
            filled.append(item)
    return filled


def _unnamed_refusal(filled: list) -> Optional[dict]:
    """The refusal owed to a sorry that left a declaration without a name.

    The gate controls a declaration by its name: it finds the two headers
    with it and asks Lean its type with it. A sorry it could not attribute
    is therefore a statement nobody compared, and a verdict on it would be
    given without a control. It is refused, and the file is left alone:
    what is missing is a measure, not a proof.
    """
    lost = [item for item in filled if not item["name"]]
    if not lost:
        return None
    first = lost[0]
    return {"status": "REFUSED", "reason": "unnamed_declaration",
            "restore": False,
            "detail": (f"{len(lost)} sorry(s) gone from a declaration without "
                       f"a readable name, first at original line "
                       f"{first['line']}: {first['text'][:160]!r}")}


def _file_fact(original_content: str, current_content: str, plan: dict,
               filled: list, revalidated: dict):
    """``(reason, detail)`` for a finding about the FILE, else ``None``.

    Two findings are read from the text alone, in this order. A definition
    above the target that held a sorry on entry and is named in the target's
    statement: ``pp.all`` prints the statement over the name, so a changed
    value is invisible to the type. And a line above the target that was
    modified, removed or added (``_prefix_preservation_decision``).
    """
    above = [item for item in filled if item["line"] < plan["original_line"]]
    if above:
        span = _declaration_span(
            original_content, plan["bare"], plan["original_line"])
        used = (name_tokens(_code_only(span[1]))
                if span is not None else frozenset())
        for item in above:
            if item["name"] and unquoted(last_part(item["name"])) in used:
                return ("definition_filled",
                        f"definition {item['name']} held a sorry on entry "
                        f"(line {item['line']}) and is named in the statement")
    prefix = _prefix_preservation_decision(
        original_content, current_content,
        plan["original_line"], plan["current_line"], plan["bare"],
        revalidated)
    if prefix["status"] == "REWRITTEN":
        return ("prefix_rewritten", _prefix_detail(prefix))
    return None


def _verdict_integrity_scan(filepath: str, original_content: str,
                            current_content: str, run_probes) -> dict:
    """The gate proper: ``_verdict_integrity_decision`` without the guard."""
    from prover.lean_utils import strip_lean_comments

    decision = {"status": "PROVED", "reason": None, "restore": False,
                "decl": None, "controlled": 0, "uncontrolled": [],
                "checks": [], "detail": None}
    original_sorries = _sorry_declarations(original_content)
    current_sorries = _sorry_declarations(current_content)
    decision["uncontrolled"] = _filled_definitions(
        original_sorries, current_sorries)
    controlled = [
        key for key, count in original_sorries["theorems"].items()
        if current_sorries["theorems"].get(key, 0) < count]
    decision["controlled"] = len(controlled)
    unnamed = _unnamed_refusal(decision["uncontrolled"])
    if not controlled:
        return {**decision, **(unnamed or {})}

    original_headers = _theorem_headers(original_content)
    current_headers = _theorem_headers(current_content)
    plans = []
    for key in controlled:
        ours = [line for qualified, _written, line in original_headers
                if qualified == key]
        theirs = [line for qualified, _written, line in current_headers
                  if qualified == key]
        # The name as the header writes it, dots kept: ``Foo.bar`` for a
        # ``theorem Foo.bar``. Taking its last component for the header's
        # name made the statement unfindable, and an honest proof was read
        # as a removed declaration -- with the entry file put back.
        bare = next(written for qualified, written, _line in original_headers
                    if qualified == key)
        plan = {"key": key, "bare": bare, "original_count": len(ours),
                "current_count": len(theirs), "original_line": None,
                "current_line": None, "candidates": [], "force": False}
        if len(ours) == 1 and len(theirs) == 1:
            original_line, current_line = ours[0], theirs[0]
            span = _declaration_span(original_content, bare, original_line)
            # Text identical means byte-identical here, whitespace included:
            # a re-indented ``match`` arm may belong to another match. A
            # cosmetic re-wrap is still PROVED, through the elaborated types.
            other_side = _declaration_span(current_content, bare, current_line)
            statement = (
                strip_lean_comments(span[1]) if span is not None else "")
            plan.update(
                original_line=original_line, current_line=current_line,
                candidates=([key] if key == bare else [key, bare]),
                force=(span is None or span != other_side
                       or _has_depth_zero_binder(statement)))
        plans.append(plan)

    probe_names: list = []
    for plan in plans:
        for name in plan["candidates"]:
            if name not in probe_names:
                probe_names.append(name)
    outputs = _ProbeOutputs(probe_names, run_probes, filepath)
    revalidated: dict = {}
    for plan in plans:
        key, bare = plan["key"], plan["bare"]
        check = {"decl": key, "status": "REFUSED", "reason": None,
                 "elaborated": False, "probe_name": None, "restore": False,
                 "detail": None}
        if plan["original_line"] is None:
            if plan["current_count"] == 0:
                check.update(reason="declaration_missing", restore=True)
            else:
                check.update(reason="ambiguous_declaration")
            check["detail"] = (
                f"{plan['original_count']} original header(s), "
                f"{plan['current_count']} delivered")
        else:
            fact = _file_fact(
                original_content, current_content, plan,
                decision["uncontrolled"], revalidated)
            if fact is not None:
                check.update(reason=fact[0], restore=True, detail=fact[1])
            else:
                verdict = {}
                for candidate in plan["candidates"]:
                    verdict = _pristine_type_check(
                        original_content, current_content, bare,
                        lambda probe, content, name=candidate: outputs.get(
                            name, content),
                        probe_name=candidate,
                        force_elaboration=plan["force"],
                        original_header_line=plan["original_line"],
                        current_header_line=plan["current_line"],
                        printed_as=plan["key"])
                    # A candidate Lean never resolved on the entry file is
                    # the wrong name: ask the next one. Anything else is
                    # a verdict, and the next candidate is not asked.
                    if not (verdict["status"] == "ELABORATION_ERROR"
                            and verdict["side"] == "original"
                            and _UNRESOLVED_RE.search(
                                outputs.get(candidate, original_content))):
                        break
                if (verdict["status"] == "ELABORATION_ERROR"
                        and "failure" not in verdict):
                    # The slice of the side that printed no type says why
                    # (``_split_probe_output``): the run timed out, the organ
                    # refused it, Lean did not resolve the name. That line
                    # travels with the verdict -- measured 2026-12-02 on a
                    # real lake: four refusals read the same without it, and
                    # telling a 600 s timeout from a refused organ took an
                    # instrumented 37 min run.
                    failed_content = (original_content
                                      if verdict["side"] == "original"
                                      else current_content)
                    verdict["failure"] = _probe_failure_cause(
                        outputs.get(candidate, failed_content))
                check.update(
                    status=("PROVED" if verdict["status"] == "SAME_TYPE"
                            else "REFUSED"),
                    reason=_VERDICT_REFUSAL_REASONS.get(verdict["status"]),
                    elaborated=verdict["elaborated"],
                    probe_name=verdict.get("probe_name"),
                    restore=verdict["status"] in ("TYPE_DRIFTED", "MISSING"),
                    detail=_check_detail(verdict))
        if check["status"] == "PROVED" and plan["original_line"] is not None:
            revalidated[plan["original_line"]] = plan["current_line"]
        decision["checks"].append(check)

    refused = [check for check in decision["checks"]
               if check["status"] == "REFUSED"]
    if refused:
        first = refused[0]
        decision.update(
            status="REFUSED", reason=first["reason"], decl=first["decl"],
            restore=any(check["restore"] for check in refused),
            detail=first["detail"])
    elif unnamed is not None:
        decision.update(unnamed)
    return decision


# How Lean says a probe name does not resolve: ``Unknown identifier 'x'``
# (tag ``lean.unknownIdentifier``), or the constant form.
_UNRESOLVED_RE = re.compile(
    r"unknown\s*identifier|unknown\s+constant", re.IGNORECASE)

_CHECK_SHOW = {
    "TYPE_DRIFTED": ("type_drifted",
                     "elaborated type: {original_type!r} -> {current_type!r}"),
    "ELABORATION_ERROR": ("elaboration_error", "no type on the {side} side"),
    "MISSING": ("declaration_missing", "statement not found on the {side} side"),
}


_FAILURE_LINE_MAX = 240
# Lean's location prefix on a diagnostic line: ``<stdin>:3:8: warning: …``.
_LOCATION_PREFIX_RE = re.compile(r"^\S*:\d+:\d+: ")


def _probe_failure_cause(output: str) -> str:
    """One line of a probe's ``output`` saying why it printed no type.

    The words are the run's own (``_split_probe_output`` for a run that did
    not finish or printed no marker, Lean's error for a name that does not
    resolve). The first line carrying a failure marker is the one returned --
    a ``sorry`` warning printed above it is skipped -- cut to keep the trace
    event on one line; whitespace is collapsed for the same reason. A text
    that carries none is returned on its first line that is not a
    diagnostic: what Lean printed under a name the reader did not accept is
    the diagnosis too.
    """
    output, _signature = type_signature.detach(output)
    lines = [line for line in
             (" ".join(part.split()) for part in output.splitlines()) if line]
    for line in lines:
        if any(marker in line.lower() for marker in _CHECK_FAILURE_MARKERS):
            return line[:_FAILURE_LINE_MAX]
    printed = [line for line in lines
               if not _LOCATION_PREFIX_RE.match(line)]
    return ((printed or lines or ["no output"])[0])[:_FAILURE_LINE_MAX]


def _check_detail(verdict: dict) -> str:
    """One line saying what the control saw, for the trace event."""
    template = _CHECK_SHOW.get(verdict["status"])
    if template is None:
        return "elaborated type identical" if verdict["elaborated"] else (
            "statement and prefix text-identical")
    _reason, text = template
    detail = text.format(**{**verdict, "side": verdict.get("side")})
    failure = verdict.get("failure")
    return f"{detail}: {failure}" if failure else detail


def _verdict_integrity_decision(filepath: str, original_content: str,
                                current_content: Optional[str] = None,
                                run_probes=None) -> dict:
    """Decide whether a candidate success was earned on the SAME statements.

    Called by both prover paths once the other gates said ``success``. It
    re-reads the delivered file (``current_content`` spares the read) and
    controls every theorem/lemma that lost a sorry; ``PROVED`` requires all
    of them.

    ``run_probes(content, probe_names) -> (rc, out, err)`` is the Lean run,
    injected for the tests; the default is the confined ``lake env lean``
    runner built from ``filepath``. Nothing is run when the statement and
    everything above it are byte-identical and no statement carries a
    depth-0 binder; otherwise one run per side, all probes batched.

    Returns ``{"status": "PROVED"|"REFUSED", "reason", "restore", "decl",
    "controlled", "uncontrolled", "checks", "detail"}``. ``restore`` is True
    only for a finding that establishes a fact about the FILE
    (``declaration_missing``, ``type_drifted``, ``prefix_rewritten``,
    ``definition_filled``): the caller then puts the entry content back, as
    FX-6 does. A gate that cannot measure (``elaboration_error``,
    ``ambiguous_declaration``, ``unnamed_declaration``, ``gate_error``)
    refuses and leaves the file alone. ``unnamed_declaration`` is a sorry
    gone from a declaration no name could be put on (``example``, an
    anonymous ``instance``, a header this module does not read): silence
    about it would be an acceptance.
    """
    try:
        if current_content is None:
            current_content = Path(filepath).read_text(encoding="utf-8")
        return _verdict_integrity_scan(
            filepath, original_content, current_content, run_probes)
    except Exception as exc:
        return {"status": "REFUSED", "reason": "gate_error", "restore": False,
                "decl": None, "controlled": 0, "uncontrolled": [],
                "checks": [], "detail": f"{type(exc).__name__}: {exc}"}


def _verdict_integrity_message(decision: dict) -> str:
    """The one-line form of a gate decision, for the trace and the console."""
    if decision["status"] == "PROVED":
        checks = ", ".join(
            f"{check['decl']}: {'elaborated' if check['elaborated'] else 'text'}"
            for check in decision["checks"])
        return (
            f"VERDICT_INTEGRITY_PROVED: controlled="
            f"{decision['controlled']} uncontrolled="
            f"{len(decision['uncontrolled'])} checks=[{checks}] (#29828).")
    return (
        f"VERDICT_INTEGRITY_REFUSED: decl={decision.get('decl')} "
        f"reason={decision.get('reason')} controlled={decision['controlled']} "
        f"uncontrolled={len(decision['uncontrolled'])} "
        f"restore={decision.get('restore')}: {decision.get('detail')} "
        f"(#29828).")


def _verdict_integrity_gate(filepath: str, original_content: str,
                            trace=None,
                            current_content: Optional[str] = None) -> dict:
    """Run the verdict-integrity gate and log one event per evaluation.

    The event is written on a pass too: a ``#1453`` pass must be able to
    show that the control ran and what it compared, not only that no
    verdict was refused. Returns the decision; the caller restores the entry
    content when ``restore`` is True.
    """
    decision = _verdict_integrity_decision(
        filepath, original_content, current_content=current_content)
    message = _verdict_integrity_message(decision)
    print(f"  {message}")
    if trace is not None:
        trace.log("guard-verdict", "verdict", message)
    return decision


def _proved_axiom_decision(filepath: str, original_content: str,
                           sorry_line: int, demo: dict,
                           axiom_probe=None) -> dict:
    """T2 (#29828): the axiom probe on a PROVED verdict's target.

    FX-13's text control is deliberately NOT reused: it answers a different
    question (did a zero-tactic sorry drop mutate the statement?) and
    refuses shapes T2 must still measure -- a ``def``/``instance`` hole, a
    statement binder, a declaration the prover legitimately renamed. The
    target here is bound by the sorry line as the session recorded it
    (``original_content``), with the demo-declared name as a second
    candidate: the declaration NAME survives the proof's line edits, the
    line number may not.

    Refusals are all fail-closed: no enclosing declaration, a markerless
    probe (``axiom_probe_marker_absent``), a declaration Lean never
    resolved, ``sorryAx`` transitively, or any axiom outside
    ``_TRUSTED_PROVER_AXIOMS``. A clean verdict carries the measured list.
    """
    markers = {
        "status": "REFUSED",
        "decl": None,
        "kind": None,
        "target_line": sorry_line,
        "reason": None,
    }
    if isinstance(sorry_line, bool) or not isinstance(sorry_line, int):
        return {**markers, "reason": "target_line_not_an_int"}
    lines = (original_content or "").split("\n")
    if not 1 <= sorry_line <= len(lines):
        return {**markers, "reason": "target_line_out_of_range"}

    from prover.lean_utils import find_enclosing_declaration

    name, kind, header_line, _signature = find_enclosing_declaration(
        lines, sorry_line)
    candidates = [name] if name else []
    declared = _demo_target_name(demo)
    if declared:
        bare_seen = {unquoted(last_part(name)) for name in candidates}
        if unquoted(last_part(declared)) not in bare_seen:
            candidates.append(declared)

    decision = {**markers, "decl": name or declared, "kind": kind,
                "header_line": header_line}
    if not candidates:
        return {**decision, "reason": "no_enclosing_declaration"}
    probe = axiom_probe if callable(axiom_probe) else _native_axiom_probe(filepath)
    attempts = _probe_declaration_candidates(candidates, probe)
    return _axiom_verdict({**decision, "axiom_probe": attempts}, attempts)


def _proved_axiom_verdict(filepath: str, original_content: str,
                          sorry_line: int, demo: dict, proved: bool,
                          trace=None) -> dict:
    """Run the T2 gate on a PROVED verdict, and only on one.

    ``proved`` says the caller's success verdict asserts the TARGET was
    proved (a ``proof_found``, or a sorry drop authored by build-verified
    tactics) -- not a structural decomposition, whose sorries are still
    open. Callers pass ``False`` for FX-13 structural verdicts: those
    already carry their measured axiom list.

    Returns the decision dict (``NOT_EVALUATED`` when no proof was
    claimed) and logs ``guard-t2`` whenever the gate actually ran, so an
    artefact audit can tell "not asked" from "asked and refused" from
    "accepted". A gate that crashes refuses: it never takes the session
    down with it.
    """
    decision = {"status": "NOT_EVALUATED", "reason": None}
    if not proved:
        return decision
    try:
        decision = _proved_axiom_decision(
            filepath, original_content, sorry_line, demo)
    except Exception as exc:
        decision = {"status": "REFUSED", "reason": "gate_error",
                    "detail": f"{type(exc).__name__}: {exc}"}
    message = (
        f"PROVED_AXIOMS_{decision['status']}: axioms="
        f"{decision.get('axioms') or decision.get('fresh_axioms') or []}; "
        f"reason={decision.get('reason')}, decl={decision.get('decl')} "
        f"(#29828)."
    )
    print(f"  {message}")
    if trace is not None:
        trace.log("guard-t2", "verdict", message)
    return decision
