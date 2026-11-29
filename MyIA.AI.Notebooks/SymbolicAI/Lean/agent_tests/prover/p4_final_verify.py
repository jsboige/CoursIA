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
