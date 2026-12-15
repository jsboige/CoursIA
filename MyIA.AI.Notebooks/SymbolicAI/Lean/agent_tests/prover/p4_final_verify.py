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
from pathlib import Path
from typing import Optional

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

_DECL_HEAD_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)?"
    r"(?:(?:private|protected|noncomputable|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+(?P<name>[A-Za-z_][A-Za-z0-9_'!?.]*)"
)

_WHERE_RE = re.compile(r"where(?![A-Za-z0-9_'])")


def _normalise_lean_text(text: str) -> str:
    """Collapse whitespace so an indentation/line-wrap edit is not a drift."""
    return " ".join(text.split())


def _declaration_span(content: str, decl_name: str):
    """Return ``(prefix, statement)`` for ``decl_name``, or ``None``.

    ``prefix`` is everything before the declaration keyword (imports,
    options, previous definitions); ``statement`` runs from after the
    declaration's name up to the body separator (``:=`` or ``where``) at
    bracket depth 0. Line and block comments are skipped while scanning so
    a ``:=`` inside a comment cannot end the statement early.
    """
    for match in _DECL_HEAD_RE.finditer(content):
        if match.group("name") != decl_name:
            continue
        start = match.end()
        end = _statement_end(content, start)
        if end is None:
            return None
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
        elif depth == 0:
            if text.startswith(":=", index):
                return index
            if _WHERE_RE.match(text, index):
                return index
        index += 1
    return None


def _pristine_type_decision(
    original_content: str, current_content: str, decl_name: str
) -> dict:
    """Decide whether a resolved theorem's elaborated type can be trusted.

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
    original = _declaration_span(original_content, decl_name)
    if original is None:
        return {
            "status": "MISSING",
            "decl": decl_name,
            "side": "original",
            "probe": None,
        }
    current = _declaration_span(current_content, decl_name)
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


def _elaborated_type_text(output: str, decl_name: str):
    """Return the printed type from a ``#check`` output, or ``None``.

    ``None`` means "no type came out" -- an empty output, a Lean error, or a
    line that does not carry ``decl : ...``. It never means "the same type":
    a caller that reads ``None`` as equality would turn a failed elaboration
    into a pass, which is the one direction this control must not fail in.
    """
    if not output:
        return None
    lowered = output.lower()
    for marker in _CHECK_FAILURE_MARKERS:
        if marker in lowered:
            return None
    normalised = _normalise_lean_text(output)
    pattern = r"(?<![\w.'])@?" + re.escape(decl_name) + r"\s*:\s*"
    match = re.search(pattern, normalised)
    if match is None:
        return None
    return normalised[match.end() :]


def _pristine_type_elaboration_decision(
    original_output: str, current_output: str, decl_name: str
) -> dict:
    """Compare the two elaborated types printed for ``decl_name``.

    Statuses: ``"SAME_TYPE"``, ``"TYPE_DRIFTED"``, ``"ELABORATION_ERROR"``.
    The comparison is on the ``pp.all`` text: instance arguments, universe
    levels and implicit binders are all in it, so two types that differ only
    by an implicit argument or by the instance they picked are reported as
    drifted -- which is the point.
    """
    original_type = _elaborated_type_text(original_output, decl_name)
    current_type = _elaborated_type_text(current_output, decl_name)
    if original_type is None or current_type is None:
        failed_side = "original" if original_type is None else "current"
        return {
            "status": "ELABORATION_ERROR",
            "decl": decl_name,
            "side": failed_side,
            "original_type": original_type,
            "current_type": current_type,
        }
    if original_type == current_type:
        return {
            "status": "SAME_TYPE",
            "decl": decl_name,
            "side": None,
            "original_type": original_type,
            "current_type": current_type,
        }
    return {
        "status": "TYPE_DRIFTED",
        "decl": decl_name,
        "side": None,
        "original_type": original_type,
        "current_type": current_type,
    }


def _pristine_type_check(
    original_content: str,
    current_content: str,
    decl_name: str,
    elaborate,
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
    """
    decision = _pristine_type_decision(original_content, current_content, decl_name)
    if decision["status"] == "UNCHANGED":
        return {
            "status": "SAME_TYPE",
            "decl": decl_name,
            "side": None,
            "elaborated": False,
            "original_type": None,
            "current_type": None,
        }
    if decision["status"] == "MISSING":
        return {
            "status": "MISSING",
            "decl": decl_name,
            "side": decision["side"],
            "elaborated": False,
            "original_type": None,
            "current_type": None,
        }
    probe = decision["probe"]
    verdict = _pristine_type_elaboration_decision(
        elaborate(probe, original_content),
        elaborate(probe, current_content),
        decl_name,
    )
    verdict["elaborated"] = True
    verdict["text_decision"] = decision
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
    return expected_decl.strip().rsplit(".", 1)[-1]


_OPENER_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|scoped|local)\s+)*"
    r"(namespace|section|mutual)\b\s*([A-Za-z_][\w.']*)?")
_NAMED_END_RE = re.compile(r"^end\s+([A-Za-z_][\w.']*)")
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


def _probe_names(decl: str, lines, header_line: int) -> list:
    """Names to ask Lean, best first, for the declaration ``decl``.

    The section-aware qualification (it knows more constructs than the
    organ's scan), then ``decl`` as ``find_enclosing_declaration`` returned
    it, then the bare name. Duplicates are dropped, order preserved: on the
    common shape the first two agree and only one name is asked.
    """
    bare = decl.rsplit(".", 1)[-1]
    names = []
    path = _namespace_path(lines, header_line)
    if path:
        names.append(".".join(path + [bare]))
    for candidate in (decl, bare):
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
    bare = name.rsplit(".", 1)[-1]
    markers = {**markers, "decl": name, "kind": kind, "header_line": header_line}
    if kind not in ("theorem", "lemma"):
        return {**markers, "reason": "not_a_theorem"}
    if expected_decl:
        expected_bare = _expected_bare_name(expected_decl)
        if expected_bare and expected_bare != bare:
            return {**markers, "reason": "declared_target_mismatch",
                    "expected_decl": expected_bare}
    if not _declaration_body_holds_target(lines, header_line, target_line):
        return {**markers, "reason": "header_does_not_own_target"}
    original_matches = _declaration_count(original_content, bare)
    current_matches = _declaration_count(current_content, bare)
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

    span = _declaration_span(original_content, bare)
    if span is None:
        return {**markers, "reason": "declaration_span_missing"}
    if _has_depth_zero_binder(strip_lean_comments(span[1])):
        return {**markers, "reason": "statement_binder"}

    decision = _pristine_type_decision(original_content, current_content, bare)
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
    file_insert_lines whose own build check passed, FX-12), the drop has a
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
    bare = re.escape(decl_name.rsplit(".", 1)[-1])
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
        match = re.match(r"\s*([A-Za-z_][A-Za-z0-9_'.]*)", value)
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
        bare_seen = {c.rsplit(".", 1)[-1] for c in candidates}
        if declared.rsplit(".", 1)[-1] not in bare_seen:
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
