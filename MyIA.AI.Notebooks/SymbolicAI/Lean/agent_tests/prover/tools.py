"""Per-agent tool classes for the multi-agent Lean 4 proof system.

Each agent gets ONLY the methods it needs — no single monolithic plugin.
Agent Framework auto-infers schemas from type hints + docstrings.
"""

import json
import re
import time
import tempfile
import uuid
import difflib
import hashlib
from collections import deque
from pathlib import Path
from typing import Optional, Dict, List

from .state import ProofState, TacticAttempt, SorryContext
from .trace import TraceLogger
from .knowledge import ProofKnowledgeBase
from .lean_utils import count_real_sorries, find_real_sorry_lines, resolve_lake_module

# Forensic anti-gaming guards (axiom-cheat + sorry-relocation) live in the
# stdlib-only `forensic_guards` module so their unit tests can load them by
# file path without dragging agent_framework in at pytest collection time
# (see forensic_guards.py docstring, #6790 / #6907). Re-imported here so the
# runtime harness keeps using them unchanged.
from .forensic_guards import (
    _AXIOM_DECL_RE,
    _SORRY_DEF_RE,
    _check_sorry_relocation,
    _count_axiom_declarations,
    _find_sorry_definitions,
    _is_axiom_declaration,
)
# Delta-based size guard + edit sandbox (#1453 DEMO 63 forensic). The pre-existing
# absolute 5000-line cap in ``_check_file_size_guard`` below created a perverse
# "delete-to-fit" incentive: a 622-line net deletion on a 5385-line file silently
# removed 3 guard theorems to stay under the cap. The delta-based check caps
# insertions and deletions, with an "insert-only allowance" for pre-existing
# oversized files. The sandbox takes a one-shot checkpoint before the first edit
# and restores it on verifier failure, so a runaway edit sequence cannot leave
# the file in an unsound state. Stdlib-only so unit tests can load it by file
# path (see size_guard.py docstring).
from .size_guard import (
    INSERT_ONLY_THRESHOLD,
    MAX_NET_DELETION_LINES,
    MAX_NET_DELETION_PCT,
    MAX_NET_INSERTIONS,
    EditSandbox,
    check_size_delta,
)

# Canonical Lean/Lake error marker (#8694) -- kept byte-identical to
# ``LeanVerifier._ERROR_TOKEN`` (``agent_tests/lean_server.py``). Lean 4 spells
# a diagnostic either bare (``error:``) or tagged with a diagnostic class
# (``error(lean.unknownIdentifier):``); matching the SHAPE rather than the
# literals we happened to have seen is what stops a new Lean spelling from
# silently reopening the #6790 false negative. The two modules cannot share an
# import (``lean_server.py`` lives one directory up and is spec-loaded by
# ``prover/verifier.py``), so the agreement the docstrings claim is pinned by
# ``tests/test_error_marker_contract.py`` instead of left to prose.
_ERROR_TOKEN = r"error(?:\([^)]*\))?"

# D17 (#1453, passe 30). A Lean diagnostic continues on the lines that follow
# its header, and nothing in that body is optional for the agent: `unsolved
# goals` carries the goals, `Type mismatch` the two types, a `rewrite`
# failure the pattern, the target and the whole context -- after a BLANK line
# (measured on `lean` 4.36.0, see tests/test_error_marker_contract.py). The
# body ends at the next diagnostic of ANY severity, at a Lake status line
# (progress glyph, ``Build failed.``), or at the end of the output. It is
# bounded: one failed `aesop` can print every goal of its search tree.
_ERROR_BODY_MAX_LINES = 20
_ERROR_BODY_MAX_CHARS = 1500
# ``warning:``/``info:`` diagnostics in either positional shape. Not errors
# (they are never returned as entries), but each one ENDS the body of the
# error printed before it.
_OTHER_DIAGNOSTIC_RE = re.compile(
    r"\d+:\d+:\s*(?:warning|info)(?:\([^)]*\))?:"
    r"|^(?:warning|info)(?:\([^)]*\))?:"
)
# Lake's own status lines: job progress glyphs and the build verdict.
_LAKE_STATUS_RE = re.compile(
    r"^[✔✖⚠ℹ↳➔]\s|^Build (?:completed|failed)\b|^trace: "
)


def _match_lean_error_header(line: str) -> Optional[tuple]:
    """The error diagnostic starting on ``line``, else ``None``.

    Returns ``(line_number_or_None, text_after_the_marker)`` for the four
    shapes ``_parse_lean_errors`` has always recognised, in their historical
    order. Extracted so the continuation scan can ask "does this line START
    a diagnostic?" from the same patterns instead of a second copy of them.
    """
    # Standard positional: <file>:<line>:<col>: error: <msg>
    m = re.search(r"(\d+):(\d+): " + _ERROR_TOKEN + r": (.*)", line)
    if m:
        return int(m.group(1)), m.group(3)
    # Lake-prefix positional: error: <file>:<line>:<col>: <msg>  (grain a-2)
    m = re.search(_ERROR_TOKEN + r": .*?(\d+):(\d+): (.*)", line)
    if m:
        return int(m.group(1)), m.group(3)
    # Non-positional, substring form: <file>: error: <msg> (module-level)
    m = re.search(r":\s*" + _ERROR_TOKEN + r":", line)
    if m:
        return None, line[m.end():].strip()
    # Non-positional, line-start form: error: <msg> (message-only / lake-prefix no-col)
    m = re.match(_ERROR_TOKEN + r":", line.lstrip())
    if m:
        return None, line.lstrip()[m.end():].strip()
    return None


def _count_sorries_from_build_output(raw_output) -> int:
    """Count 'uses sorry' warnings in lake build output.

    These warnings appear for both explicit sorry and implicit sorry
    generated by tactics like apply?/exact?/solve_by_elim.
    Returns count of unique declarations flagged.

    Defensive coercion: mirrors ``_parse_lean_errors`` (#6846) for API
    consistency -- the two build-output parsers share the same input shape
    (a ``raw_output`` string from the verifier result), and callers that fall
    back to ``errors`` (a list) when ``raw_output`` is empty would crash on
    ``.split("\\n")``.  No current call-site of this helper passes the
    ``or errors`` fallback (those sites feed ``_parse_lean_errors`` instead,
    already defended by #6846), so this is defense-in-depth keeping the two
    parsers' type-contract aligned and robust to future callers.
    """
    if isinstance(raw_output, (list, tuple)):
        raw_output = "\n".join(str(x) for x in raw_output)
    if not raw_output:
        return 0
    count = 0
    for line in raw_output.split("\n"):
        if "sorry" not in line.lower():
            continue
        if "warning:" not in line.lower():
            continue
        # Match "uses sorry", "uses 'sorry'", "uses `sorry`"
        if re.search(r"uses\s+['`]?\s*sorry\s*['`]?", line, re.IGNORECASE):
            count += 1
    return count



def _parse_lean_errors(raw_output) -> list:
    """Parse Lean/Lake error lines from build output.

    Root-cause fix for the metrics=0 / false-negative integrity bug (#6790):
    the inline parsers anchored on ``<digits>:<digits>: error:`` (a per-line
    ``line:col`` position) and therefore MISSED every error that carries no
    per-line position -- module-level errors (``foo.lean: error: ...``),
    message-only errors, and multi-line continuations.  An authoritative
    ``LeanVerifier._extract_errors`` (``agent_tests/lean_server.py``) detects
    the same class with the bare substring ``": error:"`` and flips
    ``success`` to ``False``; the inline parsers returned ``error_count == 0``
    for those very lines, producing the false-negative
    ``level_1_build == False AND errors == []`` that let a non-compiling
    snapshot be preserved (DEMO 62, ``HashlifeCorrectness.lean:2940``).

    This helper mirrors the authoritative detection so the inline tools agree
    with ``LeanVerifier`` on what counts as an error.  Each entry carries
    ``line`` (``int`` when a ``line:col`` is present, else ``None``) and
    ``message`` (the text following the error marker).

    Grain a-2 (#6790 forensic, BG run-2/run-3, msg-20260716T084204-myaddh): the
    real Lake output also emits errors in a **lake-prefix** format with
    ``error:`` at the START of the line -- ``error: <file>:<line>:<col>: <msg>``
    (e.g. ``error: Conway/Life/HashlifeCorrectness.lean:2940:79: Application
    type mismatch``).  That format carries NO ``": error:"`` substring, so the
    bare substring gate ``if ": error:" not in line: continue`` SKIPPED it --
    the parser returned ``[]`` even though a real compile error existed, and
    the false-negative ``level_1_build == False AND errors == []`` persisted
    (the authority ``LeanVerifier`` still set ``success=False`` via the exit
    code, hence the incoherent signature).  Fix: go **regex-first** -- try the
    two positional regexes (standard ``<f>:<l>:<c>: error:`` and lake-prefix
    ``error: <f>:<l>:<c>:``) on every line regardless of substring, then fall
    back to substring / line-start detection for non-positional errors.

    Diagnostic **classes** (#8694): current Lean 4 tags many diagnostics with a
    class between the keyword and the colon --
    ``<f>:<l>:<c>: error(lean.unknownIdentifier): Unknown identifier `x` ``.
    All four branches above anchored on the literal ``error:``, so that form
    matched none of them and the #6790 false negative returned through a new
    spelling: measured on a real broken build emitting one error of each
    spelling, this helper reported 1 of 2. Every branch now builds its pattern
    from ``_ERROR_TOKEN`` (keyword, optional ``(<class>)``, colon), so the
    marker is matched by shape and a future class name needs no code change.
    The change is purely additive -- every previously-detected line still
    matches.

    Crash fix (#6790 forensic, BG run-4, exit 1): the preserve/revert gate
    ``_reverify_compiles_clean`` falls back to the pre-parsed ``errors`` LIST
    when ``raw_output`` is empty (``rv.get("raw_output", "") or
    rv.get("errors", "")``) — a list has no ``.split`` and the resulting
    ``AttributeError`` escaped the gate's try/except (the parse happens after
    it) and killed the whole run, losing the trace and the [BG] postlude.
    Normalize list/tuple input to one line per entry so every call site parses
    identically whether it feeds raw build output or an already-split list.

    Body of a diagnostic (D17, #1453 passe 30): ``message`` is the WHOLE
    diagnostic -- the header text plus its continuation lines, up to the next
    diagnostic, a Lake status line or the end of output, bounded by
    ``_ERROR_BODY_MAX_LINES`` / ``_ERROR_BODY_MAX_CHARS``. Until then every
    message stopped at its header line: ``unsolved goals`` without the goals,
    ``Type mismatch`` without the types (longest message the agent saw in
    passe 30: 161 characters). One entry per header line, as before: the
    count contract with ``LeanVerifier._extract_errors`` is untouched.
    """
    if raw_output is None:
        raw_output = ""
    elif isinstance(raw_output, (list, tuple)):
        raw_output = "\n".join(str(item) for item in raw_output)
    errors = []
    lines = raw_output.split("\n")
    index = 0
    while index < len(lines):
        line = lines[index]
        index += 1
        # Probe scratch files emit errors BY DESIGN, never a real target error
        # (#6790 forensic, GoalExtract miscount / Pathologie 1b).  The goal-
        # extraction probe (``_GoalExtract.lean``) forces a deliberate type
        # mismatch via ``exact ()`` to make Lean print the current goal, and the
        # sorry-verify probe (``_SorryVerify.lean``) is a throwaway compile unit;
        # both live in ``lean_utils.py`` and parse their own output with a
        # separate inline regex.  Counting their intentional errors here as
        # target errors produced the illegible "FINAL VERIFY FAILED (0 compile
        # errors)" signature that misled the forensic read of DEMO 62.  Skip any
        # line naming a probe scratch file so ``_parse_lean_errors`` only ever
        # reports errors from the module actually under proof.
        if "_GoalExtract.lean" in line or "_SorryVerify.lean" in line:
            continue
        header = _match_lean_error_header(line)
        if header is None:
            continue
        # D17: the diagnostic's body follows its header (see the constants
        # above). It ends at the next diagnostic of any severity, at a Lake
        # status line, at a probe line, or at the end of the output -- never
        # at a blank line, which a goal context contains.
        body_lines = [header[1]]
        while index < len(lines):
            following = lines[index]
            if (_match_lean_error_header(following) is not None
                    or _OTHER_DIAGNOSTIC_RE.search(following)
                    or _LAKE_STATUS_RE.match(following)
                    or "_GoalExtract.lean" in following
                    or "_SorryVerify.lean" in following):
                break
            body_lines.append(following.rstrip())
            index += 1
        # A trailing empty line ends the output; it is not a body line.
        while len(body_lines) > 1 and not body_lines[-1]:
            body_lines.pop()
        extra_lines = max(0, len(body_lines) - _ERROR_BODY_MAX_LINES)
        message = "\n".join(body_lines[:_ERROR_BODY_MAX_LINES]).rstrip()
        if len(message) > _ERROR_BODY_MAX_CHARS:
            message = message[:_ERROR_BODY_MAX_CHARS] + " ...[truncated]"
            extra_lines = 0
        if extra_lines:
            message += f"\n...[{extra_lines} more continuation line(s) truncated]"
        errors.append({"line": header[0], "message": message})
    return errors


def _is_heartbeat_timeout(message: str) -> bool:
    """Detect a Lean maxHeartbeats budget exhaustion in a build error message.

    P5a (#7477 forensic): a tactic that blows the heartbeat budget is NOT a
    sorry and NOT a normal type error — Lean reports it as a deterministic
    timeout:
      ``(deterministic) timeout at `<phase>`, maximum number of heartbeats
      (<N>) has been reached``
    where ``<phase>`` is e.g. ``elaborator`` / ``isDefEq`` / a tactic name,
    and ``<N>`` is the configured budget (default 200000). Without dedicated
    detection such a run scores ``result_kind == no_progress`` — a coordinator
    cannot tell "the tactic simply failed" from "the tactic is too expensive
    for the heartbeat budget (bump maxHeartbeats or decompose)". Verified
    firsthand against ``lean.exe`` v4.32.0 (2026-07): both the elaborator and
    isDefEq phase variants emit ``maximum number of heartbeats ... has been
    reached``, which is unique to this error class.
    """
    if not message:
        return False
    return "maximum number of heartbeats" in message and "has been reached" in message


def _read_lines_from_source(source: str, start: int, end: int) -> str:
    """Read lines [start, end] (1-based inclusive) from a string source."""
    lines = source.split("\n")
    start = max(1, start)
    end = min(len(lines), end)
    selected = lines[start - 1:end]
    return "\n".join(f"{start + i}: {line}" for i, line in enumerate(selected))


# #1401: Shared LeanExplore client (used by both SearchTools and CoordinatorTools).
_leanexplore_client = None
_leanexplore_available: Optional[bool] = None


def _get_leanexplore_client(trace: TraceLogger = None,
                            agent_name: str = "") -> tuple[Optional[object], bool]:
    """Lazy-init shared LeanExplore API client. Returns (client_or_None, available)."""
    global _leanexplore_client, _leanexplore_available
    if _leanexplore_available is not None:
        return _leanexplore_client, _leanexplore_available
    try:
        import os
        from lean_explore.api.client import ApiClient
        api_key = os.environ.get("LEANEXPLORE_API_KEY", "")
        if not api_key:
            _leanexplore_available = False
            if trace:
                trace.log(
                    agent=agent_name, role="leanexplore",
                    content="LEANEXPLORE_API_KEY not set, skipping",
                    duration_s=0.01, tool_name="_get_leanexplore_client",
                    tool_args={}, tool_result="NO_KEY",
                )
            return None, False
        _leanexplore_client = ApiClient(api_key=api_key, timeout=10.0)
        _leanexplore_available = True
        if trace:
            trace.log(
                agent=agent_name, role="leanexplore",
                content="LeanExplore API client initialized",
                duration_s=0.01, tool_name="_get_leanexplore_client",
                tool_args={}, tool_result="OK",
            )
        return _leanexplore_client, True
    except ImportError:
        _leanexplore_available = False
        if trace:
            trace.log(
                agent=agent_name, role="leanexplore",
                content="lean-explore package not installed, skipping",
                duration_s=0.01, tool_name="_get_leanexplore_client",
                tool_args={}, tool_result="NOT_INSTALLED",
            )
        return None, False
    except Exception as e:
        _leanexplore_available = False
        if trace:
            trace.log(
                agent=agent_name, role="leanexplore",
                content=f"LeanExplore init failed: {e}",
                duration_s=0.01, tool_name="_get_leanexplore_client",
                tool_args={}, tool_result=f"ERROR: {e}",
            )
        return None, False


def _resolve_file_content(state: ProofState, filepath: str,
                          path: str = "") -> tuple[str, str]:
    """Resolve which file to read: path="" → target file, path="Name.lean" → loaded file.

    Returns (content, error_message). One of the two is empty.
    """
    if not path:
        if not filepath:
            return "", "No file configured"
        try:
            return Path(filepath).read_text(encoding="utf-8"), ""
        except OSError as e:
            return "", f"Cannot read file: {e}"
    # Named file from loaded_files
    content = state.loaded_files.get(path)
    if content is not None:
        return content, ""
    available = list(state.loaded_files.keys())
    return "", (
        f"File '{path}' not loaded. Available: {', '.join(available) or '(none)'}"
    )


# ══════════════════════════════════════════════════════════════════════════════
# SEARCH AGENT TOOLS — lemma discovery
# ══════════════════════════════════════════════════════════════════════════════

# ── D9 (#1453): discovered-lemma admission ───────────────────────────────────
# Measured on the pass 30/31 traces (06/12): 15 of 17 ``add_discovered_lemma``
# calls handed the TacticAgent a name Lean does not know. ``Finset.sum_range_geometric``
# and ``tendsto_pow_atTop_zero`` are absent from Mathlib's 239k declarations;
# ``Nat.div_le_div_iff``, ``Mathlib.geom_sum_range``, ``local.coopValue`` were
# fabricated by ``ProofState.add_lemma`` prefixing the caller's ``namespace``
# (a family label, a module path, or ``local``) onto a bare name; one call glued
# three names with `` / ``. The names then sat in the shared context that the
# TacticAgent copies into its goal, so every one of them cost a failed build.
#
# Admission is now fail-closed against the sources the harness can actually
# consult, in this order: the lake's own declarations, then the local Mathlib
# index (``prover/mathlib_index.py``, built offline by
# ``scripts/lean/mathlib_decl_index.py``). ``namespace`` is kept as a family
# label only -- it is never concatenated into the name. When no index exists on
# the machine the name is admitted UNVERIFIED and labelled as such, an explicit
# state rather than a silent pass.

_LEAN_IDENTIFIER_RE = re.compile(
    r"^[A-Za-z_À-ʯ][A-Za-z0-9_'À-ʯ]*"
    r"(?:\.[A-Za-z0-9_'À-ʯ]+)*$")

_LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:protected|noncomputable|partial|unsafe|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom)\s+"
    r"([^\s:(\[{]+)")

_NAMESPACE_OPEN_RE = re.compile(r"^namespace\s+(\S+)")
_SECTION_OPEN_RE = re.compile(r"^section(?:\s+(\S+))?\s*$")
_NAMESPACE_END_RE = re.compile(r"^end(?:\s+(\S+))?\s*$")

_MATHLIB_INDEX_STATE: Dict[str, object] = {
    "loaded": False, "index": None, "error": None,
}
_SHORT_NAME_MAPS: Dict[int, Dict[str, List[str]]] = {}


def _scan_local_declarations(root: Path) -> set:
    """Declaration names (dotted, plus bare short forms) under a Lake root.

    Lean's own project sources are small (the GameTheory lake holds tens of
    files); Mathlib lives under ``.lake/packages`` and is skipped -- the index
    organ answers for it. ``private`` declarations are skipped because Lean
    mangles their names, so recording the source name would be a lie.
    """
    names = set()
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts or path.name.startswith("_"):
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except OSError:
            continue
        frames: List[tuple] = []  # (kind, name) -- namespace and section frames
        for raw in text.splitlines():
            line = raw.strip()
            if not line or line.startswith("--"):
                continue
            match = _NAMESPACE_OPEN_RE.match(line)
            if match:
                frames.append(("namespace", match.group(1)))
                continue
            match = _SECTION_OPEN_RE.match(line)
            if match:
                frames.append(("section", match.group(1)))
                continue
            match = _NAMESPACE_END_RE.match(line)
            if match:
                named = match.group(1)
                if named:
                    for index in range(len(frames) - 1, -1, -1):
                        frame_name = frames[index][1]
                        if frame_name and (frame_name == named or
                                           frame_name.rsplit(".", 1)[-1] == named):
                            del frames[index:]
                            break
                elif frames:
                    frames.pop()
                continue
            if line.startswith("private "):
                continue
            match = _LEAN_DECL_RE.match(line)
            if not match:
                continue
            decl = match.group(1).strip("'")
            if not decl or not _LEAN_IDENTIFIER_RE.match(decl):
                continue
            prefix = [name for kind, name in frames
                      if kind == "namespace" and name]
            names.add(".".join(prefix + [decl]) if prefix else decl)
            names.add(decl)
    return names


def _mathlib_index_or_none():
    """The local Mathlib index, or None with the reason in shared state."""
    if not _MATHLIB_INDEX_STATE["loaded"]:
        try:
            from .mathlib_index import load_index
            _MATHLIB_INDEX_STATE["index"] = load_index()
        except Exception as exc:  # absent index is a named state, not a crash
            _MATHLIB_INDEX_STATE["error"] = f"{type(exc).__name__}: {exc}"
        _MATHLIB_INDEX_STATE["loaded"] = True
    return _MATHLIB_INDEX_STATE["index"]


def _index_short_names(index) -> Dict[str, List[str]]:
    """short name -> full names, built once per loaded index (suggestion aid)."""
    key = id(index)
    cached = _SHORT_NAME_MAPS.get(key)
    if cached is not None:
        return cached
    mapping: Dict[str, List[str]] = {}
    for record in index.records:
        full = record.get("name")
        if not isinstance(full, str) or not full:
            continue
        mapping.setdefault(full.rsplit(".", 1)[-1], []).append(full)
    for candidates in mapping.values():
        candidates.sort(key=lambda item: (len(item), item))
        del candidates[6:]
    _SHORT_NAME_MAPS[key] = mapping
    return mapping


def _name_suggestions(raw: str, local: set, index, limit: int = 5) -> List[str]:
    short = raw.rsplit(".", 1)[-1]
    found: List[str] = sorted(name for name in local
                              if name.rsplit(".", 1)[-1] == short)
    if index is not None:
        found.extend(_index_short_names(index).get(short, []))
    unique: List[str] = []
    for candidate in found:
        if candidate != raw and candidate not in unique:
            unique.append(candidate)
    return unique[:limit]


def _admit_discovered_lemma(name: str, filepath: str) -> Dict:
    """Decide whether a discovered-lemma name may enter the shared state."""
    raw = (name or "").strip()
    if not raw:
        return {"admitted": False, "reason": "empty_name", "name": raw,
                "suggestions": []}
    if not _LEAN_IDENTIFIER_RE.match(raw):
        return {"admitted": False, "reason": "invalid_identifier", "name": raw,
                "suggestions": []}

    local: set = set()
    if filepath:
        try:
            lake_root, _module = resolve_lake_module(filepath)
            local = _scan_local_declarations(Path(lake_root))
        except Exception:
            local = set()

    if raw in local:
        return {"admitted": True, "source": "lake", "name": raw}

    index = _mathlib_index_or_none()
    if index is not None and index.get(raw) is not None:
        return {"admitted": True, "source": "mathlib-index", "name": raw}

    suggestions = _name_suggestions(raw, local, index)
    if index is None:
        return {"admitted": True, "source": "unverified", "name": raw,
                "suggestions": suggestions,
                "reason": _MATHLIB_INDEX_STATE["error"]}
    return {"admitted": False, "reason": "unknown_declaration", "name": raw,
            "suggestions": suggestions}


class SearchTools:
    """Tools for SearchAgent: lemma discovery and proof state reading."""

    def __init__(self, state: ProofState, filepath: str = "", trace: TraceLogger = None,
                 kb: Optional["ProofKnowledgeBase"] = None):
        self._state = state
        self._filepath = filepath
        self._trace = trace
        # B.1 ProofKnowledgeBase: shared singleton across sessions. Each SearchTools
        # instance reads from the same proof_knowledge.json so successful tactics
        # from past runs warm-start this one.
        self._kb = kb or ProofKnowledgeBase()
        # F11 (ai-01 C41 directive): track (query, result_count) to detect
        # same-query-0-result loops. DEMO 16 BG showed 12 identical calls.
        self._search_history: list[tuple[str, int]] = []
        # #1401 LeanExplore: uses shared module-level client (see _get_leanexplore_client).
        self._known_lemmas = {
            # Arithmetic on Nat
            "Nat.add_zero": ("n + 0 = n", "Nat"),
            "Nat.zero_add": ("0 + n = n", "Nat"),
            "Nat.add_comm": ("n + m = m + n", "Nat"),
            "Nat.add_assoc": ("(n + m) + k = n + (m + k)", "Nat"),
            "Nat.mul_one": ("n * 1 = n", "Nat"),
            "Nat.one_mul": ("1 * n = n", "Nat"),
            "Nat.mul_comm": ("n * m = m * n", "Nat"),
            "Nat.add_mul": ("(a + b) * c = a * c + b * c", "Nat"),
            "Nat.mul_add": ("a * (b + c) = a * b + a * c", "Nat"),
            "Nat.left_distrib": ("n * (m + k) = n * m + n * k", "Nat"),
            "Nat.right_distrib": ("(n + m) * k = n * k + m * k", "Nat"),
            "Nat.odd_iff": ("Odd n ↔ n % 2 = 1", "Nat"),
            "Nat.div_two_lt_of_lt_mul_two_succ": (
                "n < (k + 1) * 2 → n / 2 < k + 1", "Nat"),
            # Logic
            "Eq.refl": ("a = a", "Logic"),
            "Eq.symm": ("a = b -> b = a", "Logic"),
            "lt_of_le_of_ne": ("a ≤ b → a ≠ b → a < b", "Order"),
            "le_of_not_gt": ("¬ a > b → a ≤ b", "Order"),
            "not_lt": ("¬ a < b ↔ b ≤ a", "Order"),
            # Finset basics
            "Finset.sum_erase_add": ("sum s f = sum (s.erase a) f + f a", "Finset"),
            "Finset.sum_eq_single": ("sum s f = f b if b in s and others zero", "Finset"),
            "Finset.card_union_of_disjoint": ("card (s ∪ t) = card s + card t", "Finset"),
            "Finset.sum_add_distrib": ("sum s (f + g) = sum s f + sum s g", "Finset"),
            "Finset.sum_const": ("sum s (fun _ => c) = card s * c", "Finset"),
            "Finset.card_le_card": ("s ⊆ t → s.card ≤ t.card", "Finset"),
            "Finset.mem_filter": (
                "x ∈ s.filter p ↔ x ∈ s ∧ p x", "Finset"),
            "Finset.card_univ": ("(Finset.univ : Finset α).card = Fintype.card α", "Finset"),
            "Finset.length_toList": ("s.toList.length = s.card", "Finset"),
            "Finset.toList_filter": (
                "(s.filter p).toList = s.toList.filter p (up to perm)", "Finset"),
            "Finset.card_filter_add_card_filter_not": (
                "|{x ∈ s | p x}| + |{x ∈ s | ¬p x}| = s.card  "
                "-- CALL with named args: (s := ...) (p := ...). "
                "Deprecated alias: Finset.filter_card_add_filter_neg_card_eq_card "
                "(do NOT use, removed in Mathlib current)", "Finset"),
            "Finset.filter_congr": (
                "(∀ x ∈ s, p x ↔ q x) → s.filter p = s.filter q  "
                "-- USAGE: apply Finset.filter_congr; intro i _; exact iff_proof", "Finset"),
            "not_le": ("¬a ≤ b ↔ b < a  -- USE (not_le).symm to flip order", "Order"),
            # Lists / sorting / counting (used in median voter counting lemma)
            "List.length_mergeSort": (
                "(l.mergeSort r).length = l.length", "List"),
            "List.mergeSort_perm": (
                "(l.mergeSort r) ~ l", "List"),
            "List.pairwise_mergeSort": (
                "Trans r → IsAntisymm α r → IsTotal α r → "
                "(l.mergeSort r).Pairwise r", "List"),
            "List.length_map": ("(l.map f).length = l.length", "List"),
            "List.length_take": ("(l.take n).length = min n l.length", "List"),
            "List.length_drop": ("(l.drop n).length = l.length - n", "List"),
            "List.take_append_drop": (
                "l.take n ++ l.drop n = l", "List"),
            "List.Perm.countP_eq": (
                "(p : α → Bool) → l₁ ~ l₂ → l₁.countP p = l₂.countP p", "List.Perm"),
            "List.countP_append": (
                "(l₁ ++ l₂).countP p = l₁.countP p + l₂.countP p", "List"),
            "List.countP_map": (
                "(l.map f).countP p = l.countP (p ∘ f)", "List"),
            "List.countP_eq_zero": (
                "l.countP p = 0 ↔ ∀ a ∈ l, ¬ p a", "List"),
            "List.countP_eq_length": (
                "l.countP p = l.length ↔ ∀ a ∈ l, p a", "List"),
            "List.countP_le_length": ("l.countP p ≤ l.length", "List"),
            "List.Pairwise.rel_get_of_le": (
                "l.Pairwise r → ∀ i j (h : i ≤ j) (hj : j < l.length), "
                "r l[i] l[j]  -- (Mathlib/Data/List/Pairwise.lean L142)", "List.Pairwise"),
            "List.getD": (
                "l.getD i default = if i < l.length then l[i] else default", "List"),
            "List.Perm.mem_iff": (
                "l₁ ~ l₂ → (a ∈ l₁ ↔ a ∈ l₂)", "List.Perm"),
        }

    def search_leanexplore(self, query: str, max_results: int = 10,
                           packages: Optional[list] = None) -> str:
        """Search Mathlib via LeanExplore semantic search (hybrid BM25 + embedding + PageRank).

        Requires LEANEXPLORE_API_KEY environment variable. Returns JSON list of
        results with {name, statement, namespace, relevance, source, module, docstring}.
        Falls back gracefully if unavailable.
        """
        client, available = _get_leanexplore_client(self._trace, "SearchAgent")
        if not available:
            return "[]"
        try:
            t0 = time.time()
            pkgs = packages or ["Mathlib"]
            response = client.search(
                query=query, limit=max_results, packages=pkgs,
            )
            elapsed = time.time() - t0
            results = []
            for r in response.results:
                statement = r.source_text[:300] if r.source_text else ""
                if r.docstring:
                    statement += f"\n-- {r.docstring[:200]}"
                results.append({
                    "name": r.name,
                    "statement": statement,
                    "namespace": r.module,
                    "module": r.module,
                    "docstring": r.docstring,
                    "relevance": 0.85,
                    "source": "leanexplore_semantic",
                    "source_link": r.source_link,
                })
            if self._trace:
                self._trace.log(
                    agent="SearchAgent", role="tool",
                    content=(f"LeanExplore: {len(results)} results for '{query[:60]}' "
                             f"({elapsed:.1f}s, {response.processing_time_ms}ms server)"),
                    duration_s=elapsed, tool_name="search_leanexplore",
                    tool_args={"query": query[:80], "packages": pkgs},
                    tool_result=f"{len(results)} results",
                )
            return json.dumps(results, indent=2, ensure_ascii=False)
        except Exception as e:
            if self._trace:
                self._trace.log(
                    agent="SearchAgent", role="leanexplore",
                    content=f"LeanExplore search error: {e}",
                    duration_s=0.01, tool_name="search_leanexplore",
                    tool_args={"query": query[:80]},
                    tool_result=f"ERROR: {e}",
                )
            return "[]"

    def search_mathlib_lemmas(self, goal: str, max_results: int = 10,
                              use_lsp: bool = True) -> str:
        """Search for Mathlib lemmas relevant to a proof goal.

        Sources, in priority order:
          0. ProofKnowledgeBase (past successful tactics on similar goals)
          1. Lean LSP search via exact?/apply? (B.2)
          2. Hardcoded lemma dictionary for common patterns
        """
        # F11 loop detection — escalate after 3 same-query-0-results
        same_query_zeros = sum(1 for q, n in self._search_history if q == goal and n == 0)
        if same_query_zeros >= 2:
            if self._trace:
                self._trace.log(
                    agent="SearchAgent", role="loop_detected",
                    content=f"LOOP_DETECTED: query '{goal[:60]}' returned 0 results "
                            f"{same_query_zeros + 1}x. Breaking loop.",
                    duration_s=0.01, tool_name="search_mathlib_lemmas",
                    tool_args={"goal": goal[:80]},
                    tool_result="LOOP_DETECTED",
                )
            return (
                f"LOOP_DETECTED: query '{goal}' returned 0 results {same_query_zeros + 1}x. "
                f"STOP searching this term. Either:\n"
                f"1. Reformulate with different keywords (synonyms, broader/narrower terms)\n"
                f"2. Call `request_director_guidance` via CoordinatorAgent — the lemma likely does not exist\n"
                f"3. Add the missing lemma as a sub-goal via `submit_decomposition`"
            )
        kb_results = []
        try:
            kb_hit = self._kb.lookup(goal)
            if kb_hit:
                kb_results.append({
                    "name": f"KB_HIT:{kb_hit.get('theorem', '?')}",
                    "statement": f"PROVEN tactic: {kb_hit['tactic']}",
                    "namespace": "ProofKnowledgeBase",
                    "relevance": 1.0,
                    "source": "kb_exact",
                    "uses": kb_hit.get("uses", 1),
                })
            for sim in self._kb.search_similar(goal, max_results=3):
                kb_results.append({
                    "name": f"KB_SIM:{sim.get('theorem', '?')}",
                    "statement": (f"Similar past tactic ({sim.get('relevance', 0):.2f}): "
                                  f"{sim['tactic']}"),
                    "namespace": "ProofKnowledgeBase",
                    "relevance": min(0.95, 0.5 + sim.get("relevance", 0) * 0.5),
                    "source": "kb_similar",
                    "uses": sim.get("uses", 1),
                })
        except Exception:
            pass

        # #1401: LeanExplore semantic search (between KB and LSP)
        leanexplore_results = []
        try:
            le_json = self.search_leanexplore(goal, max_results=max_results)
            if le_json and le_json != "[]":
                leanexplore_results = json.loads(le_json)
        except Exception:
            pass

        # B.2: Try real Lean LSP search next
        if use_lsp and self._filepath:
            lsp_results = self._search_via_lsp(goal)
            if lsp_results:
                merged = kb_results + leanexplore_results + lsp_results
                if self._trace:
                    self._trace.log(
                        agent="SearchAgent", role="tool",
                        content=(f"LSP {len(lsp_results)} + LE {len(leanexplore_results)} "
                                 f"+ KB {len(kb_results)} = {len(merged)} suggestions"),
                        duration_s=0.01, tool_name="search_mathlib_lemmas",
                        tool_args={"goal": goal[:80]},
                        tool_result=(f"{len(merged)} (kb={len(kb_results)} "
                                     f"le={len(leanexplore_results)} lsp={len(lsp_results)})"),
                    )
                self._search_history.append((goal, len(merged)))
                return json.dumps(merged[:max_results], indent=2, ensure_ascii=False)

        # Fallback: keyword-based search on known lemmas
        goal_lower = goal.lower()
        results = []
        keywords = goal_lower.replace("+", "add").replace("*", "mul").replace("=", "eq").split()

        for name, (statement, namespace) in self._known_lemmas.items():
            score = 0.0
            name_lower = name.lower()
            for kw in keywords:
                if kw in name_lower:
                    score += 0.3
                if kw in statement.lower():
                    score += 0.2
            if "comm" in goal_lower and "comm" in name_lower:
                score += 0.4
            if "distrib" in goal_lower and "distrib" in name_lower:
                score += 0.4
            if "erase" in goal_lower and "erase" in name_lower:
                score += 0.5
            if "sum" in goal_lower and "sum" in name_lower:
                score += 0.4
            # Counting / sorting / median patterns (DEMO 9, 14)
            if any(k in goal_lower for k in ("countp", "count_", "filter")) \
                    and any(k in name_lower for k in ("countp", "filter", "card")):
                score += 0.5
            if any(k in goal_lower for k in ("mergesort", "sort", "pairwise", "sorted")) \
                    and any(k in name_lower for k in ("mergesort", "pairwise", "sort")):
                score += 0.5
            if any(k in goal_lower for k in ("perm", "permut")) and "perm" in name_lower:
                score += 0.4
            if "card" in goal_lower and "card" in name_lower:
                score += 0.3
            if "filter" in goal_lower and "mem_filter" in name_lower:
                score += 0.4
            if score > 0:
                results.append({
                    "name": name, "statement": statement,
                    "namespace": namespace, "relevance": min(score, 1.0),
                    "source": "hardcoded",
                })

        results.sort(key=lambda x: x["relevance"], reverse=True)
        found = kb_results + leanexplore_results + results[:max(0, max_results - len(kb_results) - len(leanexplore_results))]

        if self._trace:
            self._trace.log(
                agent="SearchAgent", role="tool",
                content=(f"Found {len(found)} lemmas "
                         f"(kb={len(kb_results)} le={len(leanexplore_results)} "
                         f"hardcoded={len(results)})"),
                duration_s=0.01, tool_name="search_mathlib_lemmas",
                tool_args={"goal": goal[:80]}, tool_result=f"{len(found)} results",
            )

        self._search_history.append((goal, len(found)))
        return json.dumps(found, indent=2, ensure_ascii=False)

    def _search_via_lsp(self, goal: str) -> list:
        """Search Mathlib using Lean LSP via exact?/apply? tactics.

        Runs both tactics CONCURRENTLY. Each ``verifier.search_lean`` call
        spawns a ``lake env lean --stdin`` subprocess whose cost is dominated
        by Mathlib import elaboration (~98 s on a heavy module). Sequentially
        that is ~196 s wall-clock — both calls routinely overrun the per-call
        120 s timeout on complex P4/P5 goals, so the SearchAgent falls back to
        the LLM with zero Mathlib hints (root cause of the empty-LSP traces on
        the P4 mono-verrou). Concurrent execution collapses wall-clock to
        ~max(single call), so at least one tactic tends to land before the
        timeout. Suggestions stay attributed per tactic and returned in fixed
        order (exact? first, apply? second) — no parsing or contract change.
        """
        try:
            from concurrent.futures import ThreadPoolExecutor
            from .verifier import get_verifier
            from .lean_utils import resolve_lake_module
            # Resolve the real Lake root + dotted module by walking up to the
            # lakefile. The legacy `parent.parent` / `<subdir>.<stem>` derivation
            # silently broke for files nested deeper than the top package (e.g.
            # `Conway/Life/HashlifeCorrectness.lean` -> module `Life.Hashlife...`
            # missing the `Conway.` prefix), so `import <module>` failed and every
            # LSP search returned zero suggestions.
            lake_root, module_name = resolve_lake_module(self._filepath)
            verifier = get_verifier(lake_root)

            tactics = ["exact?", "apply?"]
            # Preserve display order (exact? first) regardless of completion
            # order: a dict keyed by tactic, flattened in fixed sequence at the
            # end.
            by_tactic: dict = {t: [] for t in tactics}
            with ThreadPoolExecutor(max_workers=len(tactics)) as pool:
                future_to_tactic = {
                    pool.submit(verifier.search_lean, module_name, goal, t): t
                    for t in tactics
                }
                for fut, t in future_to_tactic.items():
                    try:
                        search_result = fut.result()
                    except Exception as te:
                        # A single tactic failing must not poison the other:
                        # surface it and keep going so a working exact? is not
                        # lost because apply? raised.
                        if self._trace:
                            self._trace.log(
                                agent="SearchAgent", role="tool",
                                content=f"_search_via_lsp {t} failed: "
                                        f"{type(te).__name__}: {te}",
                                duration_s=0.0, tool_name="search_via_lsp",
                                tool_result="error",
                            )
                        continue
                    for suggestion in search_result.get("suggestions", []):
                        by_tactic[t].append({
                            "name": suggestion["tactic"][:50],
                            "statement": suggestion["tactic"],
                            "namespace": "Mathlib",
                            "relevance": 0.9,
                            "source": f"lsp_{t}",
                        })
            return by_tactic["exact?"] + by_tactic["apply?"]
        except Exception as e:
            # Do not swallow silently: a dead LSP channel used to look identical
            # to "no lemmas found". Surface it in the trace for diagnosis.
            if self._trace:
                self._trace.log(
                    agent="SearchAgent", role="tool",
                    content=f"_search_via_lsp failed: {type(e).__name__}: {e}",
                    duration_s=0.0, tool_name="search_via_lsp",
                    tool_result="error",
                )
            return []

    def search_local_lemmas(self) -> str:
        """Search for lemmas defined in the current .lean file (no sorry)."""
        from .lean_utils import extract_local_lemmas
        if not self._filepath:
            return json.dumps({"error": "No file configured"})

        content = Path(self._filepath).read_text(encoding="utf-8")
        sorry_lines = {i + 1 for i, l in enumerate(content.split("\n")) if "sorry" in l}
        lemmas = extract_local_lemmas(self._filepath, sorry_lines)

        # Update shared state
        self._state.local_lemmas = lemmas

        if self._trace:
            self._trace.log(
                agent="SearchAgent", role="tool",
                content=f"Found {len(lemmas)} local lemmas",
                duration_s=0.01, tool_name="search_local_lemmas",
                tool_result=", ".join(lemmas[:20]),
            )

        return json.dumps({
            "count": len(lemmas),
            "lemmas": lemmas,
        }, indent=2, ensure_ascii=False)

    def get_proof_state(self) -> str:
        """Get a rich summary of the current proof state."""
        return self._state.get_context_summary()

    def add_discovered_lemma(self, name: str, statement: str = "",
                             namespace: str = "", relevance: float = 0.5) -> str:
        """Add a discovered lemma to the shared state.

        D9 (#1453): the name is admitted only when the lake sources or the
        local Mathlib index declare it. ``namespace`` is a family label for
        the reader, never a prefix: ``ProofState.add_lemma``'s concatenation
        is what fabricated ``Mathlib.Analysis...tendsto_pow_atTop_zero`` and
        ``local.coopValue`` on the measured traces. A refused name returns a
        JSON error with near matches so the agent can correct it in one turn.
        """
        decision = _admit_discovered_lemma(name, self._filepath)
        if not decision["admitted"]:
            if decision["reason"] == "invalid_identifier":
                message = (
                    f"Lemma {name!r} was not admitted: it is not a single Lean "
                    f"declaration name. Pass one name per call -- dots are "
                    f"allowed, spaces, commas and slashes are not "
                    f"(example: 'Nat.add_zero')."
                )
            elif decision["reason"] == "empty_name":
                message = "Lemma name is empty; nothing was admitted."
            else:
                message = (
                    f"Lemma {name!r} was not admitted: no source declares it "
                    f"(searched the lake's own .lean files and the local "
                    f"Mathlib index)."
                )
                if decision["suggestions"]:
                    message += (" Did you mean: "
                                + ", ".join(decision["suggestions"]) + "?")
                message += (" Use search_mathlib or search_via_lsp and pass "
                            "the exact name it returns.")
            payload = {
                "error": message,
                "admitted": False,
                "reason": decision["reason"],
                "suggestions": decision["suggestions"],
            }
            if self._trace:
                self._trace.log(
                    agent="SearchAgent", role="tool",
                    content=f"add_discovered_lemma refused {name!r} "
                            f"({decision['reason']})",
                    duration_s=0.0, tool_name="add_discovered_lemma",
                    tool_result=",".join(decision["suggestions"]) or "refused",
                )
            return json.dumps(payload, indent=2, ensure_ascii=False)

        statement_text = statement
        suffix = ""
        if decision["source"] == "unverified":
            statement_text = (
                f"{statement} [unverified name: no local Mathlib index -- not "
                f"checked against the library]"
            )
            suffix = " (UNVERIFIED)"
        lemma_id = self._state.add_lemma(
            decision["name"], statement_text, "", relevance)
        if self._trace:
            self._trace.log(
                agent="SearchAgent", role="tool",
                content=f"add_discovered_lemma admitted {lemma_id} "
                        f"({decision['source']})",
                duration_s=0.0, tool_name="add_discovered_lemma",
                tool_result=decision["source"],
            )
        return f"Added lemma: {lemma_id}{suffix}"

    def file_read_lines(self, start: int, end: int, path: str = "") -> str:
        """Read a specific range of lines from the .lean file (1-based inclusive).
        path="": read target file. path="Lemmas.lean": read a loaded sibling file."""
        content, err = _resolve_file_content(self._state, self._filepath, path)
        if err:
            return err
        return _read_lines_from_source(content, start, end)

    def file_load(self, path: str) -> str:
        """Load a .lean file into the working set by short name or relative path.
        Only available to SearchAgent for discovery-based loading."""
        if len(self._state.loaded_files) >= 10:
            return json.dumps({
                "error": "Already loaded 10 files. Cannot load more.",
                "loaded": list(self._state.loaded_files.keys()),
            })
        target_dir = Path(self._state.target_filepath).parent if self._state.target_filepath else Path(self._filepath).parent
        resolved = target_dir / path
        if not resolved.suffix == ".lean":
            return json.dumps({"error": f"Not a .lean file: {path}"})
        try:
            content = resolved.read_text(encoding="utf-8")
        except OSError as e:
            return json.dumps({"error": f"Cannot read {resolved}: {e}"})
        if len(content.split("\n")) > 3000:
            return json.dumps({"error": f"File too large ({len(content.split(chr(10)))} lines). Max 3000."})
        short_name = resolved.name
        self._state.loaded_files[short_name] = content
        declarations = [l.strip() for l in content.split("\n")
                        if l.strip().startswith(("lemma ", "theorem ", "def ", "instance "))]
        if self._trace:
            self._trace.log(
                agent="SearchAgent", role="tool",
                content=f"Loaded {short_name} ({len(content.split(chr(10)))} lines, {len(declarations)} declarations)",
                duration_s=0.01, tool_name="file_load",
                tool_args={"path": path},
            )
        return json.dumps({
            "file": short_name, "lines": len(content.split("\n")),
            "declarations": declarations[:30],
            "loaded_files": list(self._state.loaded_files.keys()),
        }, indent=2, ensure_ascii=False)

    def lookup_proven_pattern(self, goal: str, max_results: int = 5) -> str:
        """Query the persistent ProofKnowledgeBase directly for past successes.

        Returns exact match (if any) plus similar past tactics. Use this BEFORE
        searching Mathlib when the current goal looks like one you've solved
        before (same lemma names, same shape). Cheaper and more targeted than
        rebuilding via LSP.
        """
        try:
            exact = self._kb.lookup(goal)
            similar = self._kb.search_similar(goal, max_results=max_results)
            payload = {
                "kb_size": self._kb.size,
                "exact_match": exact,
                "similar": similar,
            }
            if self._trace:
                hit_count = (1 if exact else 0) + len(similar)
                self._trace.log(
                    agent="SearchAgent", role="tool",
                    content=f"KB lookup: {hit_count} hits (kb_size={self._kb.size})",
                    duration_s=0.01, tool_name="lookup_proven_pattern",
                    tool_args={"goal": goal[:80]},
                    tool_result=f"exact={bool(exact)} similar={len(similar)}",
                )
            return json.dumps(payload, indent=2, ensure_ascii=False)
        except Exception as exc:
            return json.dumps({"error": str(exc), "kb_size": -1})


# ══════════════════════════════════════════════════════════════════════════════
# TACTIC AGENT TOOLS — tactic generation and file editing
# ══════════════════════════════════════════════════════════════════════════════

class TacticTools:
    """Tools for TacticAgent: tactic generation, decomposition, and file editing."""

    def __init__(self, state: ProofState, filepath: str = "",
                 sorry_context: SorryContext = None,
                 imports: str = "", trace: TraceLogger = None):
        self._state = state
        self._filepath = filepath
        self._sorry_ctx = sorry_context
        self._imports = imports
        self._trace = trace
        # #24469: set by VerifyExecutor when a proof is verified AND persisted,
        # read by the session supervisor if its reasoning deadline cancels the
        # workflow before it drains (provers._deadline_keeps_latched_proof).
        self.proof_latched: bool = False
        # #24545: the latch is BOUND to the sorry it proved. A session may
        # prove sorry A and then work on sorry B (SorryContext.sorry_line is
        # frozen at session start and never updated -- workflow.py:1216), so a
        # bare boolean would report "proof found" for a sorry that is still
        # `sorry` on disk. ``proof_latched_for_line`` is the 1-based line of
        # the sorry the latch was taken for; None = no latch.
        self.proof_latched_for_line: Optional[int] = None
        self._best_content: Optional[str] = None
        self._best_sorry_count: int = 999
        self._original_sorry_count: int = 999
        # FX-12 (#6790 pathology 3): count build-verified *structural* edits
        # (file_replace_lines / file_insert_lines whose build_check passed).
        # These are real proof progress (e.g. a monolithic sorry decomposed into
        # N compiling sub-sorries) but are INVISIBLE to the iterations/attempts
        # metrics in the result dict — ``iterations`` counts tactic-submission
        # turns (``max_iterations - remaining_iterations``) and ``attempts``
        # counts ``len(tactic_history)``, neither of which a structural edit
        # touches. Result: a run that aborted after 1 build-verified structural
        # edit + N compiles + 75 trace entries reports ``iterations=0 /
        # attempts=0`` (DEMO 62 forensic, #6790), hiding the progress from the
        # forensic ROI. Surfacing this counter lets forensic distinguish
        # ``no progress at all`` from ``structural progress without a tactic``.
        self._structural_edits_verified: int = 0
        # P2 (#1453): Delta0-compile stagnation tracking. Counts consecutive
        # successful compiles that failed to reach a new sorry-count low. The
        # verbatim loop detector (_check_tool_loop) only catches *identical*
        # tool calls; it misses the dominant forensic pathology where the agent
        # makes *different* edits that each build OK but never lower the sorry
        # count. See compile() for the guard rationale.
        self._min_compile_sorry_count: Optional[int] = None
        self._consecutive_delta0: int = 0
        self._stagnation_threshold: int = 3
        # P3 (#1453 forensic): oscillation detector. Tracks consecutive
        # compiles where sorry count REGRESSED (above the session minimum).
        # When the regression count hits the cap, compile emits a REGRESSION
        # directive and auto-restores best_content if available.
        self._consecutive_regressions: int = 0
        self._regression_cap: int = 2
        # P4 (#1453 forensic, c.317b): BUILD-FAIL stagnation guard. The P2/P3
        # Δ0 counters above only increment on SUCCESSFUL compiles — they cannot
        # fire when EVERY iteration is a BUILD-FAIL (typical of a stuck provider
        # that edits the file without compiling, or a provider returning edits
        # that consistently break the build). Forensic trace: autonomous_zai
        # L308 burned 21084s (5.85h) with 0 successful compiles; DELTA0_HARDCAP=6
        # (provers.py:1390) never triggered because the counter only moves on
        # success. Counter increments on every compile() where success=False
        # and resets on the first successful build (regardless of progress, since
        # "the build is back online" is itself meaningful recovery). Threshold
        # 12 ≈ 12 × ~90s/compile = ~18 min of stuck-BUILD-FAIL signal — short
        # enough to fail-fast, long enough to absorb provider-side flakiness.
        # Mirrors B2_RETROSPECTIVE.md B2c _cumulative_fails pattern (workflow.py
        # multi-agent side); extended here to the autonomous path. L386 audit
        # pattern: post-fix #6096 added a wall-clock guard but did NOT audit
        # whether the existing stagnation guards cover the new invariant surface.
        self._consecutive_compile_fail: int = 0
        self._fail_streak_threshold: int = 12
        # #1453 forensic (cycle-99, c.5496938996 findings P2/P3): error-signature
        # stagnation. The verbatim loop detector keys (tool, args-hash) — different
        # edit arguments produce different hashes, so it NEVER fires while the
        # underlying compile error is constant (Voting L338: 6 different edits,
        # same "1 errors. Reverted." result). The P4 fail-streak compensates on
        # the pure treadmill but resets on ANY successful build — alternating
        # [fail x N -> one delta0 compile success] never reaches cap 12 (zai
        # trace: 14 fails reset by a single delta0 success). Keying on the
        # normalized error SIGNATURE closes both gaps at once: >= threshold
        # consecutive fails carrying the SAME (line, message-prefix) signature
        # is a loop regardless of which edit produced it or what compiled in
        # between — the streak resets ONLY on signature change, never on build
        # success.
        self._last_error_signature: Optional[tuple] = None
        self._same_error_signature_streak: int = 0
        self._error_signature_threshold: int = 3
        self._original_file_size: int = 0
        self._original_content: Optional[str] = None
        # Decomposition budget: how many new sorries the agents may introduce
        # via `have h : sub := by sorry; ...` scaffolding. Replacing one big
        # sorry by two smaller sub-sorries that both compile is structural
        # progress, not a regression — the agent can then attack the smaller
        # Budget for decomposing 1 sorry into N sub-sorries. Each sub-sorry
        # represents a structural step the agent must discharge later. 5 allows
        # multi-case splits (e.g. injectivity via same/different woman parity).
        # Lifted from 2 (2026-05-21): Lattice.lean joinSpouse_injective needs
        # deeper decomposition; budget=2 was blocking legitimate case splits.
        self._decomposition_budget: int = 5
        # Last file content that survived a `lake build`. May have MORE sorries
        # than the original (decomposition) but compiles. Used at end-of-session
        # to commit partial structural progress instead of restoring original
        # ("all-or-nothing" was the prior bug: sorry==original triggered restore
        # even when the file structurally improved).
        self._last_build_ok_content: Optional[str] = None
        self._last_build_ok_sorry_count: Optional[int] = None
        self._lock_file = Path(filepath).with_suffix(".prover.lock") if filepath else None
        self._session_id = str(uuid.uuid4())[:8]
        self._context_boundary = 40  # max lines from sorry for edits (raised for Feature 2 liberal editing)
        # Loop detection: rolling window of recent tool call hashes.
        # If the same (tool_name, args_hash) appears 3+ times consecutively,
        # return a LOOP DETECTED error to force the agent to change approach.
        self._tool_call_history: deque = deque(maxlen=20)
        self._loop_threshold = 3  # consecutive identical calls before triggering
        # #1460: cache compile_probe_goal results keyed by (file content hash,
        # sorry_line). Probing the goal state runs the Lean server (~seconds);
        # forensics found 54 exact-repeat probes of the *same unchanged goal*
        # (~2.2h wasted). The content hash is a stronger invalidation signal
        # than the issue's suggested 60s TTL: the goal at a line can only change
        # when the file content changes, so a content-keyed cache never returns
        # a stale goal and avoids wall-clock nondeterminism. Re-probing the same
        # goal stays legitimate (probe -> edit elsewhere -> re-probe), so this is
        # a cache, not a loop-error like file_read_lines.
        self._probe_goal_cache: dict = {}
        if filepath and Path(filepath).exists():
            raw = Path(filepath).read_text(encoding="utf-8")
            self._original_file_size = len(raw)
            self._original_content = raw
        # Axiom guard: count standalone `axiom` declarations in the original file.
        # The prover can game sorry_guard by replacing `lemma foo := by sorry` with
        # `axiom foo` (sorry count drops, build passes, but proof is lost).
        # This baseline lets us block any edit that introduces new axioms.
        self._original_axiom_count: int = (
            sum(1 for line in (self._original_content or "").splitlines()
                if _is_axiom_declaration(line))
        )

        # Edit sandbox (#1453 DEMO 63 forensic): one-shot checkpoint taken on the
        # first edit, restored on verifier failure. Lazily snapshotted by
        # ``_ensure_sandbox_snapshot`` so we only pay the disk copy cost on the
        # first edit of the session — subsequent edits reuse the same checkpoint
        # so a runaway edit sequence cannot leave the file in an unsound state.
        self._sandbox: Optional[EditSandbox] = None

        self._heuristics = {
            "equality": ["rfl", "exact", "simp", "ring", "omega", "aesop"],
            "nat_arithmetic": ["omega", "simp", "decide", "aesop"],
            "ring_expression": ["ring", "ring_nf"],
            "forall": ["intro", "intros", "apply"],
            "exists": ["use", "exists", "exact"],
            "and": ["constructor", "exact And.intro"],
            "or": ["left", "right"],
            "implication": ["intro", "apply", "exact"],
            "lattice": ["aesop", "exact bot_le", "exact le_top", "simp"],
            "type_class": ["aesop", "infer_instance", "apply_instance"],
            "sieve": ["aesop", "exact", "simp", "ext"],
        }

    def latch_proof(self, sorry_line: int) -> None:
        """#24545: record a verified, persisted proof AND the sorry it proves.

        The latch alone was not enough: a session may prove sorry A and then
        work on sorry B (``SorryContext.sorry_line`` is frozen at session
        start and never updated -- workflow.py:1216). A bare boolean would
        then report "proof found" for a sorry that is still ``sorry`` on disk.
        Binding the latch to its line lets the deadline branch check the
        sorry it actually proved.
        """
        self.proof_latched = True
        self.proof_latched_for_line = int(sorry_line)

    def clear_proof_latch(self) -> None:
        """#24545: drop the latch (and its target) — the proof is no longer
        the one the session is about to report."""
        self.proof_latched = False
        self.proof_latched_for_line = None

    def note_edit_target(self, edited_line: int) -> None:
        """#24545: reset the latch when the session moves on to another sorry.

        The latch is bound to the sorry it proved. A session that proved
        sorry A and then edits sorry B must not keep reporting A's proof as
        the session's outcome: the deadline branch would then say "proof
        found" while B is still ``sorry`` on disk.

        Called from the edit tools with the line the edit touched. The latch
        is dropped when the edit lands on a DIFFERENT line than the latched
        one — an edit on the latched line is the continuation of that very
        proof and keeps the latch.
        """
        if not self.proof_latched:
            return
        latched = self.proof_latched_for_line
        if latched is None or int(edited_line) == int(latched):
            return
        if self._trace:
            self._trace.log(
                agent="TacticTools", role="proof_latch_reset",
                content=(f"latch for line {latched} dropped: the session "
                         f"moved on to line {edited_line}"),
                duration_s=0.0,
            )
        self.clear_proof_latch()

    def _check_tool_loop(self, tool_name: str, args_key: str) -> Optional[str]:
        """Detect consecutive identical tool calls (loop pattern).

        Tracks a rolling window of call hashes. If the same (tool_name, args)
        appears >= _loop_threshold times consecutively, returns a LOOP_DETECTED
        error to force the agent to change approach.
        """
        call_hash = hashlib.md5(f"{tool_name}:{args_key}".encode()).hexdigest()
        self._tool_call_history.append(call_hash)
        if len(self._tool_call_history) < self._loop_threshold:
            return None
        # Count consecutive identical calls from the end
        recent = list(self._tool_call_history)
        consecutive = 0
        for h in reversed(recent):
            if h == call_hash:
                consecutive += 1
            else:
                break
        if consecutive >= self._loop_threshold:
            if self._trace:
                self._trace.log(
                    agent="TacticAgent", role="loop_detected",
                    content=f"LOOP_DETECTED: {tool_name}({args_key[:60]}) "
                            f"called {consecutive}x consecutively",
                    duration_s=0.01, tool_name=tool_name,
                    tool_args={"args_key": args_key[:80]},
                    tool_result="LOOP_DETECTED",
                )
            return (
                f"LOOP_DETECTED: {tool_name} called {consecutive}x with same args. "
                f"STOP repeating. Either:\n"
                f"1. Change the arguments (different line range, different tactic)\n"
                f"2. Use a different tool (e.g. file_replace_lines instead of file_replace_sorry)\n"
                f"3. Call submit_tactic with a completely different approach"
            )
        return None

    def generate_tactics(self, goal: str, difficulty: str = "simple") -> str:
        """Generate tactic suggestions based on the goal pattern."""
        suggestions = []
        goal_lower = goal.lower()
        detected = []

        if "=" in goal:
            detected.append("equality")
        if any(x in goal_lower for x in ["nat", "n +", "m +", "+ 0", "0 +"]):
            detected.append("nat_arithmetic")
        if any(x in goal for x in ["*", "+"]) and "=" in goal:
            detected.append("ring_expression")
        if "forall" in goal_lower or "∀" in goal:
            detected.append("forall")
        if "exists" in goal_lower or "∃" in goal:
            detected.append("exists")
        if any(x in goal_lower for x in ["≤", "<=", "≥", ">=", "lattice",
                                           "bot", "top", "complete_lattice",
                                           "grothendieck", "topology"]):
            detected.append("lattice")
        if any(x in goal_lower for x in ["instance", "infer_instance",
                                           "category", "functor", "monad"]):
            detected.append("type_class")
        if any(x in goal_lower for x in ["sieve", "presieve", "sheaf",
                                           "covering", "pullback"]):
            detected.append("sieve")

        seen = set()
        for pattern in detected:
            for tactic in self._heuristics.get(pattern, []):
                if tactic not in seen:
                    seen.add(tactic)
                    confidence = 0.7 if difficulty == "simple" else 0.5
                    suggestions.append({
                        "tactic": tactic, "confidence": confidence,
                        "pattern": pattern,
                    })

        if not suggestions:
            suggestions = [
                {"tactic": "rfl", "confidence": 0.3, "pattern": "default"},
                {"tactic": "simp", "confidence": 0.3, "pattern": "default"},
                {"tactic": "omega", "confidence": 0.3, "pattern": "default"},
                {"tactic": "aesop", "confidence": 0.25, "pattern": "default"},
            ]

        return json.dumps(suggestions, indent=2, ensure_ascii=False)

    def submit_decomposition(self, have_name: str, have_type: str,
                             have_proof: str = "sorry",
                             main_tactic: str = "sorry") -> str:
        """Submit a decomposition: split the current goal into sub-goals using `have`.

        Builds `have <name> : <type> := by <have_proof>; <main_tactic>` and
        records it in tactic_history so the AgentExecutor bridge can lift it
        into ProofMessage.tactic for VerifyExecutor. Without this recording,
        the decomposition would be returned as JSON only and never reach the
        verifier — same dead end as the pre-bridge submit_tactic.
        """
        indent = "  "
        lines = [
            f"have {have_name} : {have_type} := by {have_proof}",
            main_tactic,
        ]
        decomposition = f"\n{indent}".join(lines)
        attempt_id = self._state.add_tactic_attempt(
            tactic=decomposition,
            confidence=0.4,
            explanation=f"decomposition via have {have_name}",
            is_decomposition=True,
        )
        return json.dumps({
            "attempt_id": attempt_id,
            "decomposition": decomposition,
            "have_name": have_name,
            "have_type": have_type,
            "have_proof": have_proof,
            "main_tactic": main_tactic,
            "status": "submitted",
        }, indent=2, ensure_ascii=False)

    def submit_tactic(self, tactic: str, confidence: float = 0.5,
                      reasoning: str = "") -> str:
        """Submit a Lean 4 tactic to prove the theorem. Provide ONLY the tactic(s) after `by`.

        This call RECORDS the tactic as an attempt: it does not edit the file
        and runs no build. In the multi-agent workflow the verifier applies
        the recorded tactic when the turn ends, so end your turn right after
        submitting -- do not call compile() and do not resubmit the same
        tactic through file_replace_sorry. To edit the file inside the turn,
        call file_replace_sorry directly.
        """
        attempt_id = self._state.add_tactic_attempt(
            tactic=tactic, confidence=confidence,
            explanation=reasoning,
        )
        # D16 (#1453, passe 30): the answer used to stop at
        # ``status: submitted``, which reads as an applied edit. Measured:
        # the agent submitted a complete proof, called compile() on the
        # unchanged file, saw one sorry and rewrote the same proof through
        # file_replace_sorry -- a build, a second generation (41 s) for
        # nothing, and the run counted an attempt never built as submitted.
        return json.dumps({
            "attempt_id": attempt_id,
            "tactic": tactic,
            "confidence": confidence,
            "status": "submitted",
            "file_modified": False,
            "note": (
                "RECORDED ONLY: this call did not edit the file and ran no "
                "build. The verifier applies this tactic when your turn ends "
                "(multi-agent workflow). End your turn now: do not call "
                "compile() and do not resubmit it via file_replace_sorry."
            ),
        }, ensure_ascii=False)

    def file_read_lines(self, start: int, end: int, path: str = "") -> str:
        """Read a specific range of lines from the .lean file (1-based inclusive).
        path="": read target file. path="Lemmas.lean": read a loaded sibling file."""
        loop_err = self._check_tool_loop("file_read_lines", f"{start}:{end}:{path}")
        if loop_err:
            return loop_err
        content, err = _resolve_file_content(self._state, self._filepath, path)
        if err:
            return err
        return _read_lines_from_source(content, start, end)

    def file_find_sorry_lines(self) -> str:
        """Find the lines holding a real `sorry` token, with their line numbers and surrounding context.

        Prose mentioning "sorry" (docstrings, comments) is never reported.
        """
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        content = Path(self._filepath).read_text(encoding="utf-8")
        lines = content.split("\n")
        # D10 (#1453, passe 30): the bare substring ``"sorry" in line`` also
        # matched docstring prose -- 3 "sorry lines" reported on
        # ``RepeatedGames/Panel.lean`` for 1 real token. Same scanner and
        # token as every sorry gate of the harness.
        real_sorry_lines = set(find_real_sorry_lines(content))
        sorry_lines = []
        for i, line in enumerate(lines):
            if (i + 1) in real_sorry_lines:
                start_ctx = max(0, i - 2)
                end_ctx = min(len(lines), i + 3)
                ctx = "\n".join(
                    f"  {start_ctx + j + 1}: {lines[start_ctx + j]}"
                    for j in range(end_ctx - start_ctx)
                )
                sorry_lines.append({
                    "line": i + 1, "content": line.strip(), "context": ctx,
                })
        return json.dumps({
            "sorry_count": len(sorry_lines), "sorry_lines": sorry_lines,
        }, ensure_ascii=False)

    def get_proof_state(self) -> str:
        """Get a rich summary of the current proof state with hypotheses and lemma history."""
        return self._state.get_context_summary()

    def get_available_hypotheses(self) -> str:
        """Get hypotheses available in the current proof context (have, intro, case)."""
        if not self._filepath or not self._sorry_ctx:
            return json.dumps({"error": "No file/context configured"})
        from .lean_utils import extract_hypotheses
        sorry_line = self._sorry_ctx.sorry_line
        hyps = extract_hypotheses(self._filepath, sorry_line)
        self._state.available_hypotheses = hyps
        return json.dumps({
            "sorry_line": sorry_line,
            "hypotheses": hyps,
            "count": len(hyps),
        }, indent=2, ensure_ascii=False)

    def _check_file_size_guard(self, new_content: str, operation: str) -> Optional[str]:
        """Block writes that double the file size or exceed 5000 lines.

        The absolute 5000-line cap is kept as a post-edit safety net for the
        case where the file grew under successive small inserts. The
        delta-based guard (insertions cap + deletions cap + insert-only
        allowance for pre-existing oversized files) lives in
        ``prover.size_guard.check_size_delta`` and is wired through this
        method so every edit entry point picks it up without changing its
        existing call sites.

        Forensic: DEMO 63 (cycle-98) deleted 622 lines on a 5385-line file
        to fit under the absolute 5000-line cap — silently erasing 3 c.91
        guard theorems. The delta check now blocks that pattern at the gate.
        """
        new_lines = new_content.count("\n") + 1
        if new_lines > 5000:
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="size_guard",
                    content=f"BLOCKED {operation}: {new_lines} lines exceeds 5000-line cap",
                    duration_s=0.01,
                )
            return (f"BLOCKED by file size guard: replacement would be {new_lines} lines "
                    f"(max 5000). Split into smaller edits.")
        if self._original_file_size == 0:
            return None
        new_size = len(new_content)
        ratio = abs(new_size - self._original_file_size) / max(1, self._original_file_size)
        if ratio > 1.0:
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="size_guard",
                    content=f"BLOCKED {operation}: new={new_size} vs original={self._original_file_size} "
                            f"(ratio={ratio:.0%}). Full-file rewrite suspected.",
                    duration_s=0.01,
                )
            return (f"BLOCKED by file size guard: your replacement would change the file by {ratio:.0%} "
                    f"(new={new_size} chars vs original={self._original_file_size} chars). "
                    f"Use TARGETED replacements: replace only the specific sorry line or a small range, "
                    f"NOT the entire file.")

        # Delta-based guard: catch the "delete-to-fit" incentive that the
        # absolute cap alone cannot detect. When the original content is
        # known (loaded-file branch above), compare against it; otherwise
        # (probe or non-target edit), the delta check is a no-op since we
        # have no baseline to compare against.
        if self._original_content:
            delta_err = check_size_delta(self._original_content, new_content, operation)
            if delta_err:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="size_delta_guard",
                        content=f"BLOCKED {operation}: delta-based guard fired "
                                f"(orig_lines={self._original_content.count(chr(10)) + 1}, "
                                f"new_lines={new_lines})",
                        duration_s=0.01,
                    )
                return delta_err
        return None

    def _ensure_sandbox_snapshot(self) -> Optional[EditSandbox]:
        """Lazily create / return the file-level sandbox for the current edit session.

        Returns ``None`` if no target file is configured (no edit can happen).
        The sandbox snapshots the file ONCE on the first call; subsequent
        calls return the same sandbox so the snapshot covers the entire
        edit sequence from session start to final commit, not just the
        last edit.
        """
        if not self._filepath:
            return None
        if self._sandbox is None:
            self._sandbox = EditSandbox(Path(self._filepath))
        if not self._sandbox.has_snapshot:
            try:
                self._sandbox.snapshot()
            except OSError:
                # If we cannot snapshot (e.g. missing file on first edit
                # attempt), leave the sandbox in a has_snapshot=False state;
                # ``_revert_to_sandbox_if_active`` becomes a no-op so we
                # degrade to the legacy write-or-fail behaviour instead of
                # crashing the edit loop.
                pass
        return self._sandbox

    def _revert_to_sandbox_if_active(self, original_content: str) -> str:
        """Restore the file from the sandbox snapshot, then drop the snapshot.

        Called on the verifier-failure / loop-error / exception paths so a
        mid-sequence edit that broke the build cannot leave the file in a
        half-edited state. The snapshot is dropped after restore (the edit
        cycle that triggered the failure is over), so the next edit cycle
        takes a fresh snapshot.

        Returns the restored content (== original_content when restore
        worked, or whatever the live file says when it did not).
        """
        if self._sandbox is None:
            return original_content
        restored = self._sandbox.restore()
        # Drop the snapshot either way: a stale snapshot from a prior cycle
        # would otherwise prevent the next edit from getting a fresh
        # baseline, and ``original_content`` is the authoritative fallback.
        self._sandbox = None
        if not restored:
            # Snapshot lost (or never taken). Best-effort: write the
            # original content directly so the file is at least byte-stable
            # at the start of the edit cycle.
            try:
                Path(self._filepath).write_text(original_content, encoding="utf-8")
            except OSError:
                pass
            return original_content
        return original_content

    def _commit_sandbox(self) -> None:
        """Drop the sandbox snapshot after a build-verified edit cycle.

        Called on the happy path (file_replace_lines / file_insert_lines /
        file_replace_sorry with build_check=True that succeeded): the
        snapshot is no longer needed because the file is in a known-good
        state, and freeing the temp file keeps the per-edit cost to a
        single ``shutil.copy2`` rather than letting temp files accumulate
        across a long run.
        """
        if self._sandbox is not None:
            self._sandbox.drop()
            self._sandbox = None

    # Lean placeholder patterns that "look like a proof" but never compile.
    # The plain `sorry` token is handled separately by the sorry-count guard;
    # these are the *non-sorry* sentinels the LLM tends to inject.
    _STUB_PATTERNS: List[str] = [
        r"\bexact\s+_\s*$",          # `exact _`
        r"\bexact\s+\?_\s*$",        # `exact ?_`
        r"\bexact\s+\?\w+\s*$",      # `exact ?h`
        r"\brefine\s+\?_\s*$",       # `refine ?_`
        r"\badmit\s*$",              # `admit`
        r"^\s*_\s*$",                # bare `_` line
    ]

    def _check_stub_guard(self, replacement: str, operation: str) -> Optional[str]:
        """Reject non-compiling placeholders ('exact _', 'admit', bare '_', ...).

        The file-level sorry counter does not see these, so without an explicit
        check the prover can "improve" sorry_count while leaving the file
        unbuildable. Returns an error message to surface to the agent, or None.
        """
        for raw_line in replacement.splitlines():
            line = raw_line.strip()
            if not line or line.startswith("--"):
                continue
            for pat in self._STUB_PATTERNS:
                if re.search(pat, line):
                    if self._trace:
                        self._trace.log(
                            agent="TacticTools", role="stub_guard",
                            content=f"BLOCKED {operation}: stub '{line[:60]}' matches {pat}",
                            duration_s=0.01,
                        )
                    return (
                        f"BLOCKED by stub guard: replacement contains non-compiling "
                        f"placeholder '{line[:60]}'. These are NOT proofs — write a "
                        f"real tactic, decompose with `have`, or keep sorry while you "
                        f"work on a sub-goal."
                    )
        return None

    def reset_stagnation(self):
        """Reset the delta0 stagnation and regression counters (VerifyExecutor on proof_found).

        Forensic #1453 P1+P3: the verify step can find progress (proof_found=True)
        without going through compile's _record_sorry_count(). Without this reset,
        the stagnation counter keeps counting pre-verify compiles and may trigger
        premature stagnation on the next tactic loop. Mirrors into shared state.
        P4 (c.317b): also reset _consecutive_compile_fail — proof_found implies a
        successful build chain, which is the strongest possible BUILD-FAIL reset.
        """
        self._consecutive_delta0 = 0
        self._consecutive_regressions = 0  # P3: proof found resets regression
        self._consecutive_compile_fail = 0  # P4 (c.317b): BUILD-FAIL also resets on proof_found
        if self._state is not None:
            self._state.consecutive_delta0_compiles = 0

    def _record_sorry_count(self, sorry_count: int):
        """Shared delta0 tracking used by both compile() and _build_check_or_revert().

        Records the sorry count after a successful build-check, updates the
        consecutive delta0 streak, and mirrors into shared state. Also tracks
        P3 oscillation: consecutive compiles where sorry regressed above the
        session minimum.
        """
        if self._min_compile_sorry_count is None:
            self._min_compile_sorry_count = sorry_count
        elif sorry_count < self._min_compile_sorry_count:
            self._min_compile_sorry_count = sorry_count
            self._consecutive_delta0 = 0
            self._consecutive_regressions = 0  # P3: new low resets regression
        else:
            self._consecutive_delta0 += 1
            # P3 oscillation detection: sorry above session minimum = regression
            if sorry_count > self._min_compile_sorry_count:
                self._consecutive_regressions += 1
            else:
                self._consecutive_regressions = 0  # same as min, not a regression
        if self._state is not None:
            self._state.consecutive_delta0_compiles = self._consecutive_delta0
            self._state.consecutive_compile_fail = self._consecutive_compile_fail  # P4 (c.317b)

    def _bump_compile_fail(self) -> None:
        """Count a build failure in _build_check_or_revert toward the fail streak.

        compile() maintains _consecutive_compile_fail (inc on fail at tools.py:2067,
        reset on success at 2021), but _build_check_or_revert() — the dominant
        structural-edit path (~75 vs ~5 compile() calls per forensic trace) — did
        NOT touch it, leaving the workflow yield-guard (workflow.py
        FAIL_STREAK_HARDCAP=12, read between iterations) and the intra-turn
        BUILD_FAIL_STORM entry-guards blind to build_check fails. Forensic #1453
        (cycle-98): a single TacticAgent turn burned 1352s / 14 invisible
        build_check fails on Voting L338 because the counter stayed at 0
        throughout. Mirrors compile()'s semantic — every failed build (crash,
        sorry-regressed veto, or hard revert) increments — so the dominant
        file_replace_* path finally feeds the same streak the autonomous loop
        already tracked.
        """
        self._consecutive_compile_fail += 1
        if self._state is not None:
            self._state.consecutive_compile_fail = self._consecutive_compile_fail

    @staticmethod
    def _error_signature(errors: list) -> Optional[tuple]:
        """Normalized identity of a build failure: (line, message-prefix) per error.

        Capped at the first 4 errors and the first 60 chars of each message so
        cosmetic noise (hint positions, timings) cannot mask a repeat. Returns
        None for an empty list — no errors, no signature.
        """
        if not errors:
            return None
        return tuple(
            (e.get("line"), str(e.get("message", ""))[:60]) for e in errors[:4]
        )

    def _bump_error_signature_streak(self, errors: list) -> int:
        """Track consecutive build fails carrying the same normalized signature.

        Resets to 1 ONLY when the signature changes — deliberately NOT on build
        success: the P2 evasion ([fail x N -> delta0 success] alternating) must
        keep the streak alive, because the same error coming back after an
        interleaved success is still the same loop (forensic c.5496938996).
        """
        sig = self._error_signature(errors)
        if sig is None:
            return self._same_error_signature_streak
        if sig == self._last_error_signature:
            self._same_error_signature_streak += 1
        else:
            self._last_error_signature = sig
            self._same_error_signature_streak = 1
        return self._same_error_signature_streak

    def _error_signature_loop_error(self, errors: list) -> Optional[Dict]:
        """LOOP_DETECTED error dict once the same signature repeats >= threshold.

        Mirrors the BUILD_FAIL_STORM wording: a hard error directing the agent
        to stop editing this target and change strategy, since distinct edits
        keep hitting the same compile error.
        """
        if not errors or self._same_error_signature_streak < self._error_signature_threshold:
            return None
        first = errors[0]
        return {
            "error": (
                f"LOOP_DETECTED: {self._same_error_signature_streak} consecutive "
                f"build failures with the SAME compile error signature "
                f"(line {first.get('line')}: {str(first.get('message', ''))[:60]}). "
                f"Different edits keep hitting this same error — editing further "
                f"is the same pathology. CHANGE STRATEGY: decompose elsewhere, "
                f"use an alternative lemma, or submit your best tactic and yield."
            ),
            "reverted": True,
            "errors": errors[:8],
            "loop_detected": True,
        }

    def _build_fail_storm_guard(self, tool_name: str) -> Optional[str]:
        """Intra-turn entry-guard: stop editing once the fail streak hits the cap.

        The workflow.py guard (FAIL_STREAK_HARDCAP) reads the counter BETWEEN agent
        turns and yields, but a single TacticAgent turn issues many file_replace_*
        calls in a row — so within one turn the counter could climb far past the
        cap with no interruption (forensic #1453 cycle-98: 14 fails in one turn,
        1352s burned). This guard returns a hard JSON error before any edit lands,
        directing the agent to submit its best tactic or yield instead of
        churning more fails. Sits right after _check_tool_loop in both
        file_replace_lines and file_replace_sorry, so it caps both entry points.
        """
        if self._consecutive_compile_fail >= self._fail_streak_threshold:
            return json.dumps({
                "error": (
                    f"BUILD_FAIL_STORM: {self._consecutive_compile_fail} "
                    f"consecutive build failures (cap={self._fail_streak_threshold}). "
                    f"The last {self._consecutive_compile_fail} edits all broke the "
                    f"build — further editing is the same pathology. STOP editing. "
                    f"Submit your best tactic via submit_tactic, or yield."
                ),
            }, ensure_ascii=False)
        return None

    def _preserve_lost_progress(self, content: str) -> Path:
        """Write a lost-progress snapshot OUTSIDE the lake (D13, #1453).

        The veto branch used to keep the non-compiling content in the target
        file ("Preserving progress, not reverting"). Two consequences, both
        measured on run traces: the run could end with a file that does not
        build (the RUNBOOK calls that "should be impossible"), and the content
        landed in ``_best_content``, which ``compile()``'s regression
        auto-restore writes BACK to the file -- a delayed corruption.

        The snapshot keeps the agent's work retrievable without holding it in
        ``_best_content`` (build-verified only) and without a stray ``.lean``
        module in the lake directory. Callers restore the compile-green
        content and report this path.
        """
        stamp = time.strftime("%Y%m%dT%H%M%S")
        directory = Path(tempfile.gettempdir()) / "prover_lost_progress"
        directory.mkdir(parents=True, exist_ok=True)
        path = directory / (f"{Path(self._filepath).stem}_{stamp}_"
                            f"{self._session_id}.lean.txt")
        path.write_text(content, encoding="utf-8")
        return path

    def _build_check_or_revert(self, original_content: str, operation: str
                               ) -> Optional[Dict]:
        """After writing, run lake build. If it fails, revert and return diagnostics.

        Returns None when the build succeeds (caller continues normally).
        Returns a dict with `error` + `errors` + `reverted=True` on failure;
        the original file content is restored before returning.
        """
        try:
            from .verifier import get_verifier
            project_dir, _module = resolve_lake_module(self._filepath)
            verifier = get_verifier(project_dir)
            subdir = Path(self._filepath).parent.name
            relative_path = f"{subdir}/{Path(self._filepath).name}"
            # Bug 2 (#6790 forensic): force an INDEPENDENT fresh lake build as the
            # sole snapshot-promotion gate. verify_project_file() caches results by
            # content hash; without force=True, re-writing content X (e.g. after a
            # prior compile() cached hash(X) => success) returns the STALE cached
            # result with NO fresh build. That cached "success" is a CLAIM, not a
            # proof — and in a worktree/copy-cache scenario where the dependency
            # manifest drifts ("manifest out of date"), the cached verdict can be
            # wrong, promoting _last_build_ok_content on an un-verified basis
            # (DEMO 62: file_replace_lines build_check="passed" was a cache hit,
            # not a fresh build). compile() already passes force=True (tools.py
            # 1763/1843); the structural-edit gate must be equally authoritative
            # — the snapshot it promotes is what the finally-block commits.
            result = verifier.verify_project_file(relative_path, force=True)
        except Exception as e:
            # Verifier itself blew up — revert defensively and surface the error.
            Path(self._filepath).write_text(original_content, encoding="utf-8")
            # #1453 forensic (cycle-98): a verifier crash is still a build fail
            # for stagnation purposes — count it so the workflow / intra-turn
            # guards see the streak (otherwise 14 invisible fails burned 1352s).
            self._bump_compile_fail()
            return {
                "error": f"Verifier crashed during {operation} build-check: {e}. Reverted.",
                "reverted": True,
                "errors": [],
            }

        if result.get("success"):
            # P1 fix + #1500: track delta0 even on clean build success from
            # file_replace. Use the build-aware count (max of the text token
            # and the 'uses sorry' build warnings): a build can SUCCEED while
            # still warning 'declaration uses sorry' (an implicit sorry from an
            # unresolved apply?/exact?/solve_by_elim), and the file text then
            # no longer contains the token 'sorry' -- a text-only count would
            # record 0, i.e. a false 'solved / new low' on the dominant
            # file_replace path (~75 vs ~5 compile() calls in the cycle-97 L308
            # trace). Mirrors compile() (tools.py:1769) and the #1500 gates in
            # provers.run_session / workflow P1 latch.
            _content = Path(self._filepath).read_text(encoding="utf-8")
            sorry_count = max(
                count_real_sorries(_content),
                _count_sorries_from_build_output(result.get("raw_output", "")),
            )
            # #1453 forensic (cycle-98): build succeeded -> reset the fail streak
            # (mirrors compile() at tools.py:2021). _record_sorry_count then
            # mirrors the reset counter into shared state.
            self._consecutive_compile_fail = 0
            self._record_sorry_count(sorry_count)
            return None

        # Check if the ONLY errors are sorry-related (not syntax errors)
        # When sorry exists in a file, lake build always fails — but the
        # replacement might still be valid if no new syntax errors were introduced.
        raw_output = result.get("raw_output", "") or result.get("errors", "")
        non_sorry_errors = []
        skip_patterns = [
            "declaration uses `sorry`",
            "uses `sorry`",
            "Some required targets logged failures",
            "Lean exited with code 1",
            "error: build failed",
            "compiled configuration is invalid",
        ]
        for err in _parse_lean_errors(raw_output):  # #6790: authoritative parser
            msg = err["message"]
            if any(skip in msg for skip in skip_patterns):
                continue
            if "unsolved goals" in msg:
                continue
            non_sorry_errors.append({"line": err["line"], "message": msg})

        # If only sorry-related errors, accept the replacement (don't revert)
        if not non_sorry_errors:
            # P1 fix + #1500: track delta0 on sorry-only build success from
            # file_replace, build-aware (see the success-path note above).
            _content = Path(self._filepath).read_text(encoding="utf-8")
            current_sorry = max(
                count_real_sorries(_content),
                _count_sorries_from_build_output(raw_output),
            )
            # #1453 forensic (cycle-98): sorry-only build is logically a SUCCESS
            # (no new syntax errors) -> reset the streak, mirroring compile().
            self._consecutive_compile_fail = 0
            self._record_sorry_count(current_sorry)
            return None

        # LOST_PROGRESS prevention (2026-05-26, Epic #1453):
        # Before reverting, check if sorry count actually decreased.
        # If the edit reduced sorry count but introduced non-sorry errors,
        # keep the progress -- but OUT OF TREE (D13, #1453): the target is
        # restored to its last build-verified content, so the run never leaves
        # a non-compiling file behind, and ``_best_content`` (which compile()'s
        # regression auto-restore writes back, tools.py:2630) stays
        # build-verified.
        current_content = Path(self._filepath).read_text(encoding="utf-8")
        current_sorry_count = count_real_sorries(current_content)
        original_sorry_count = count_real_sorries(original_content)
        if current_sorry_count < original_sorry_count and non_sorry_errors:
            preserved_path = self._preserve_lost_progress(current_content)
            if self._last_build_ok_content is not None:
                restore_content = self._last_build_ok_content
                restored_from = "last_build_ok"
            else:
                restore_content = original_content
                restored_from = "entry_state"
            Path(self._filepath).write_text(restore_content, encoding="utf-8")
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="lost_progress_veto",
                    content=(f"LOST_PROGRESS VETO: sorry {original_sorry_count}->"
                             f"{current_sorry_count} but {len(non_sorry_errors)} "
                             f"non-sorry errors. Progress preserved at "
                             f"{preserved_path}; file restored to {restored_from}."),
                    duration_s=0.01,
                    tool_result=str(non_sorry_errors[:3]),
                )
            # #1453 forensic (cycle-98): the veto preserves progress but the
            # edit's build STILL failed -- count it for streak parity with
            # compile() (which increments on every fail regardless of sorry
            # progress), so the storm guard sees repeated vetoes too.
            self._bump_compile_fail()
            return {
                "error": (
                    f"BUILD has {len(non_sorry_errors)} non-sorry errors, but sorry "
                    f"count decreased {original_sorry_count}->{current_sorry_count}. "
                    f"The file is back to its last compiling state "
                    f"({restored_from}); your progress is saved at {preserved_path}. "
                    f"Re-apply it in smaller steps that keep the build green."
                ),
                "reverted": True,
                "restored_from": restored_from,
                "sorry_progress": True,
                "preserved_path": str(preserved_path),
                "errors": non_sorry_errors[:8],
            }

        # Build failed with real errors — revert to original.
        Path(self._filepath).write_text(original_content, encoding="utf-8")
        raw_output = result.get("raw_output", "") or result.get("errors", "")
        errors = _parse_lean_errors(raw_output)  # #6790: authoritative parser
        # #1453 forensic (cycle-98): the dominant-path gap — this is the branch
        # that fired 14x invisibly on Voting L338. Bump the streak so the
        # workflow / intra-turn guards can finally see a build_check fail storm.
        self._bump_compile_fail()
        # #1453 forensic (cycle-99, c.5496938996): same normalized error signature
        # >= 3x is a loop the args-keyed detector cannot see (P3) and that the
        # P4 streak loses to the delta0-success reset (P2). Fire BEFORE the agent
        # burns another edit+build+chat cycle on the same error. The revert above
        # already restored the file, so returning here keeps the same contract as
        # the generic BUILD FAILED below.
        self._bump_error_signature_streak(errors)
        loop_sig_err = self._error_signature_loop_error(errors)
        if loop_sig_err is not None:
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="error_signature_loop",
                    content=(f"LOOP_DETECTED: same compile error signature "
                             f"{self._same_error_signature_streak}x after {operation}."),
                    duration_s=0.01,
                    tool_result=raw_output[:300],
                )
            return loop_sig_err

        if self._trace:
            self._trace.log(
                agent="TacticTools", role="build_check",
                content=f"BUILD-FAIL after {operation}: {len(errors)} errors. Reverted.",
                duration_s=0.01,
                tool_result=raw_output[:300],
            )

        return {
            "error": (
                f"BUILD FAILED after {operation}: {len(errors)} compile errors. "
                f"File reverted to previous state. Fix the tactic and try again."
            ),
            "reverted": True,
            "errors": errors[:8],
            "raw_output_preview": raw_output[:400],
        }

    def file_replace_lines(self, start: int, end: int, new_content: str,
                           build_check: bool = True,
                           allow_structural: bool = False) -> str:
        """Replace a range of lines in the .lean file. Lines are 1-based, inclusive.

        When `build_check=True` (default), runs lake build after writing and
        reverts the file if compilation fails — the prover never operates on
        a broken file.
        """
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        loop_err = self._check_tool_loop("file_replace_lines", f"{start}:{end}:{new_content[:80]}")
        if loop_err:
            return loop_err
        storm = self._build_fail_storm_guard("file_replace_lines")  # #1453 forensic (cycle-98)
        if storm:
            return storm

        # Context boundary: only allow replacing near the target sorry
        if self._sorry_ctx:
            target = self._sorry_ctx.sorry_line
            # The range must overlap with [target - boundary, target + boundary]
            boundary = self._context_boundary * 6  # Wider for range edits (Feature 2: raised from *4)
            if end < target - boundary or start > target + boundary:
                return json.dumps({
                    "error": f"BLOCKED: range {start}-{end} is too far from target sorry at line {target}. "
                             f"Only modify lines within ±{boundary} of the sorry.",
                }, ensure_ascii=False)

        # Structural boundary guard: prevent replacing across section/end/theorem boundaries
        if not allow_structural:
            try:
                content_precheck = Path(self._filepath).read_text(encoding="utf-8")
                lines_precheck = content_precheck.split("\n")
                _STRUCTURE_KEYWORDS = re.compile(
                    r'^\s*(theorem|lemma|def|instance|section|end|namespace|open|'
                    r'variable|abbreviation|structure|class|inductive)\b'
                )
                range_size = end - start + 1
                range_structs = sum(
                    1 for i in range(start - 1, min(end, len(lines_precheck)))
                    if _STRUCTURE_KEYWORDS.match(lines_precheck[i])
                )
                # Block large ranges crossing structural boundaries
                if range_structs > 0 and range_size > 3:
                    struct_lines = [
                        f"L{i+1}: {lines_precheck[i].strip()[:60]}"
                        for i in range(start - 1, min(end, len(lines_precheck)))
                        if _STRUCTURE_KEYWORDS.match(lines_precheck[i])
                    ]
                    return json.dumps({
                        "error": f"BLOCKED: range {start}-{end} contains structural keywords "
                                 f"(theorem/end/section/def). Use file_replace_sorry() instead "
                                 f"or set allow_structural=True. Structural lines found:\n"
                                 + "\n".join(struct_lines),
                    }, ensure_ascii=False)
            except Exception:
                pass  # Don't block on pre-check errors

        try:
            content = Path(self._filepath).read_text(encoding="utf-8")
            lines = content.split("\n")
            old_lines = lines[start - 1:end] if end <= len(lines) else lines[start - 1:]
            old_text = "\n".join(old_lines)

            # #24545: a range edit that lands on a different sorry than the
            # latched one means the session moved on -- drop the latch so the
            # deadline branch cannot report the previous sorry's proof.
            self.note_edit_target(start)

            new_lines = new_content.split("\n")

            # Comment preservation guard (Cycle 25 ai-01 trace fix):
            # Detect protected comment markers in old_lines that the agent would
            # silently strip. Markers indicate human-curated explanations that
            # must survive proof-block rewrites. If found AND absent from new_content,
            # prepend them to the replacement to preserve the documentation.
            _PROTECTED_MARKERS = (
                "PROOF STRATEGY", "TODO:", "FIXME:", "NOTE:",
                "KEY LEMMAS", "KEY MATHLIB", "STRATEGY:",
                "RECOMMENDED SUB-LEMMAS", "CRITICAL ERROR", "CRITICAL RULES",
            )
            protected = []
            for line in old_lines:
                stripped = line.strip()
                if not stripped.startswith("--"):
                    continue
                for marker in _PROTECTED_MARKERS:
                    if marker in stripped:
                        protected.append(line)
                        break
            if protected:
                preserved = [p for p in protected if p.strip() not in new_content]
                if preserved:
                    new_lines = preserved + new_lines
                    if self._trace:
                        self._trace.log(
                            agent="TacticTools", role="comment_preservation",
                            content=f"file_replace_lines: preserved {len(preserved)} protected comment lines "
                                    f"(markers: PROOF STRATEGY/TODO/FIXME/KEY LEMMAS/...) that the replacement would have stripped",
                            duration_s=0.0,
                        )

            lines[start - 1:end if end <= len(lines) else len(lines)] = new_lines
            new_file_content = "\n".join(lines)

            # File size guard: block full-file rewrites
            size_error = self._check_file_size_guard(new_file_content, "file_replace_lines")
            if size_error:
                return json.dumps({"error": size_error}, ensure_ascii=False)

            # Stub guard: reject non-compiling placeholders inside the replacement
            stub_error = self._check_stub_guard(new_content, "file_replace_lines")
            if stub_error:
                return json.dumps({"error": stub_error,
                                   "replaced_lines": f"{start}-{end}"},
                                  ensure_ascii=False)

            sorry_count = count_real_sorries(new_file_content)

            # Axiom guard: block edits that introduce new `axiom` declarations.
            # The prover can game sorry_guard by replacing `lemma foo := by sorry`
            # with `axiom foo` (sorry count drops, build passes, proof lost).
            new_axiom_count = _count_axiom_declarations(new_file_content)
            if new_axiom_count > self._original_axiom_count:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="axiom_guard",
                        content=f"BLOCKED file_replace_lines: axioms {self._original_axiom_count}->{new_axiom_count}. "
                                f"Replacing sorry with axiom is not a valid proof. REVERTING.",
                        duration_s=0.01,
                    )
                return json.dumps({
                    "error": f"BLOCKED by axiom guard: {new_axiom_count} axioms > original {self._original_axiom_count}. "
                             f"Replacing `lemma ... := by sorry` with `axiom ...` is not a valid proof. "
                             f"Decompose the goal with `have` sub-goals instead.",
                    "replaced_lines": f"{start}-{end}",
                    "axiom_count": new_axiom_count,
                    "original_axiom_count": self._original_axiom_count,
                }, ensure_ascii=False)

            # Sorry-relocation guard: detect when the prover creates a new
            # lemma/definition containing sorry and calls it to close existing
            # sorry. The global sorry count drops, but the mathematical problem
            # is unchanged (sorry was moved, not proved).
            # Anti-pattern #3 (2026-06-06 forensic): prover added
            # `lemma no_cross_match_core := by sorry` then called it to close
            # 3 existing sorry. 8→6 sorry but 0 real progress.
            if self._original_content and sorry_count < self._original_sorry_count:
                is_reloc, sorry_defs, called = _check_sorry_relocation(
                    new_file_content, self._original_content, new_content
                )
                if is_reloc:
                    if self._trace:
                        self._trace.log(
                            agent="TacticTools", role="relocation_guard",
                            content=f"BLOCKED file_replace_lines: sorry relocation detected. "
                                    f"Fresh sorry defs: {sorry_defs}, called in replacement: {called}. "
                                    f"global: {self._original_sorry_count}->{sorry_count}. REVERTING.",
                            duration_s=0.01,
                        )
                    return json.dumps({
                        "error": f"BLOCKED by sorry-relocation guard: replacement calls fresh sorry "
                                 f"definition(s): {called}. These are defined with sorry elsewhere in the file. "
                                 f"This is sorry relocation, not a proof. "
                                 f"Prove the sorry inline with real tactics instead of calling another sorry lemma.",
                        "replaced_lines": f"{start}-{end}",
                        "global_sorry": sorry_count,
                        "fresh_sorry_defs": list(sorry_defs),
                        "called_sorry_defs": list(called),
                    }, ensure_ascii=False)

            # Sorry guard: block only if growth EXCEEDS the decomposition
            # budget. Replacing 1 sorry by N sub-sorries that all compile is
            # structural progress (the agent breaks down a hard goal). Block
            # only the runaway case (>budget) which signals the agent is
            # spraying sorries instead of decomposing intentionally.
            ceiling = self._original_sorry_count + self._decomposition_budget
            if sorry_count > ceiling:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="sorry_guard",
                        content=f"BLOCKED file_replace_lines: {sorry_count} > ceiling {ceiling} (orig={self._original_sorry_count}+budget={self._decomposition_budget}). REVERTING.",
                        duration_s=0.01,
                    )
                return json.dumps({
                    "error": f"BLOCKED by sorry guard: {sorry_count} sorry > ceiling {ceiling}. "
                             f"You have a {self._decomposition_budget}-sorry decomposition budget on top of the {self._original_sorry_count} originals; you've exhausted it. "
                             f"Discharge some of the sub-sorries before adding more, or rewrite the replacement to be flatter.",
                    "replaced_lines": f"{start}-{end}",
                    "sorry_count": sorry_count,
                    "ceiling": ceiling,
                }, ensure_ascii=False)
            if sorry_count > self._original_sorry_count and self._trace:
                # Visible signal in the trace that decomposition is happening.
                self._trace.log(
                    agent="TacticTools", role="decomposition_progress",
                    content=f"sorries grew {self._original_sorry_count}->{sorry_count} (within budget {self._decomposition_budget}); accepting if build passes",
                    duration_s=0.0,
                )

            # Sandbox snapshot (#1453 DEMO 63): capture the pre-edit file so
            # we can restore it if the build check below fails. Lazily
            # snapshotted on first edit; the snapshot covers the entire
            # edit cycle (multiple file_replace_lines calls before a
            # build-verified success), so a partial-write + verifier
            # failure cannot leave the file half-edited.
            self._ensure_sandbox_snapshot()
            Path(self._filepath).write_text(new_file_content, encoding="utf-8")

            # Build check: if compilation fails, revert and surface diagnostics.
            # When build_check=False, we MUST NOT update _last_build_ok_* or
            # _best_* — those snapshots are the prover's source of truth for
            # the "best build-passing state" and the autonomous loop commits
            # them as RESULT_SUCCESS. Updating them on unverified raw sorry
            # count alone caused a false positive in iter 2 of demo 9 where a
            # `show ?a ≦ ?b -- PROBE` snapshot (invalid Lean U+2266 token)
            # was promoted to best_sorry_count=3 because the agent passed
            # build_check=False.
            if build_check:
                build_err = self._build_check_or_revert(content, "file_replace_lines")
                if build_err is not None:
                    build_err["replaced_lines"] = f"{start}-{end}"
                    return json.dumps(build_err, ensure_ascii=False)

                # Build verified — safe to update snapshots.
                self._last_build_ok_content = new_file_content
                self._last_build_ok_sorry_count = sorry_count
                # FX-12 (#6790 pathology 3): this file_replace_lines call passed
                # build_check — it is a build-verified structural edit (real
                # proof progress), counted separately from tactic submissions.
                self._structural_edits_verified += 1
                # Sandbox commit: build verified, drop the snapshot so the
                # next edit cycle takes a fresh baseline (the previous
                # snapshot now belongs to the just-committed build-verified
                # state, not the original).
                self._commit_sandbox()

                if sorry_count < self._best_sorry_count:
                    self._best_sorry_count = sorry_count
                    self._best_content = new_file_content

            return json.dumps({
                "replaced_lines": f"{start}-{end}",
                "old_text_preview": old_text[:200],
                "new_sorry_count": sorry_count,
                "best_sorry_count": self._best_sorry_count,
                "build_check": "passed" if build_check else "skipped",
                "snapshot_updated": build_check,
            }, ensure_ascii=False)
        except Exception as e:
            # Mid-edit exception: revert to the sandbox snapshot so the
            # file is not left in a partial-write state (e.g. sorry count
            # bumped but file syntax broken). The build-failure path above
            # already reverts via _build_check_or_revert; this is the
            # safety net for unexpected exceptions raised before or
            # after the write (TypeError from a downstream helper, etc.).
            try:
                self._revert_to_sandbox_if_active(content)
            except Exception:
                pass
            return json.dumps({"error": str(e)})

    def file_insert_lines(self, after_line: int, content: str,
                          path: str = "", build_check: bool = True) -> str:
        """Insert new lines AFTER a given line. For adding helper lemmas.

        Args:
            after_line: Insert AFTER this line (1-based). Use 0 to prepend.
            content: Lines to insert (e.g. a lemma definition).
            path: Short name of loaded file to edit. Empty = target file.
            build_check: Run lake build after insertion (default True).
        """
        loop_err = self._check_tool_loop("file_insert_lines", f"{after_line}:{path}:{content[:80]}")
        if loop_err:
            return loop_err
        # Resolve which file to edit
        if path:
            if path not in self._state.loaded_files:
                available = list(self._state.loaded_files.keys())
                return json.dumps({
                    "error": f"File '{path}' not loaded. Available: {', '.join(available) or '(none)'}",
                })
            # Insert into a loaded (non-target) file — write through loaded_files
            file_content = self._state.loaded_files[path]
            lines = file_content.split("\n")
            if after_line < 0 or after_line > len(lines):
                return json.dumps({"error": f"after_line {after_line} out of range [0, {len(lines)}]"})
            new_lines = content.split("\n")
            result_lines = lines[:after_line] + new_lines + lines[after_line:]
            new_content = "\n".join(result_lines)
            self._state.loaded_files[path] = new_content
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="tool",
                    content=f"Inserted {len(new_lines)} lines after L{after_line} in {path}",
                    duration_s=0.01, tool_name="file_insert_lines",
                    tool_args={"after_line": after_line, "path": path,
                               "lines_added": len(new_lines)},
                )
            return json.dumps({
                "file": path, "after_line": after_line,
                "lines_added": len(new_lines),
                "total_lines": len(result_lines),
                "note": "Inserted into loaded file (no build check for non-target files)",
            }, ensure_ascii=False)

        # Editing the target file
        if not self._filepath:
            return json.dumps({"error": "No file configured"})

        # Validate content looks like Lean
        stripped = content.strip()
        if not any(stripped.startswith(kw) for kw in
                   ("lemma ", "theorem ", "def ", "instance ", "have ", "private ", "protected ")):
            if ":=" not in content and "by" not in content:
                return json.dumps({
                    "error": "Content doesn't look like Lean declarations. "
                             "Expected lemma/theorem/def/have with := or by.",
                })

        # File size guard
        try:
            current = Path(self._filepath).read_text(encoding="utf-8")
        except OSError as e:
            return json.dumps({"error": f"Cannot read file: {e}"})
        combined = current + "\n" + content
        size_err = self._check_file_size_guard(combined, "file_insert_lines")
        if size_err:
            return json.dumps({"error": size_err})

        try:
            lines = current.split("\n")
            if after_line < 0 or after_line > len(lines):
                return json.dumps({"error": f"after_line {after_line} out of range [0, {len(lines)}]"})

            new_lines = content.split("\n")
            result_lines = lines[:after_line] + new_lines + lines[after_line:]
            new_file_content = "\n".join(result_lines)

            # Sandbox snapshot (#1453 DEMO 63): same rationale as
            # file_replace_lines — capture pre-edit state so a verifier
            # crash or mid-edit exception can be reverted to a known-good
            # baseline instead of leaving the file half-inserted.
            self._ensure_sandbox_snapshot()
            Path(self._filepath).write_text(new_file_content, encoding="utf-8")

            sorry_count = count_real_sorries(new_file_content)
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="tool",
                    content=f"Inserted {len(new_lines)} lines after L{after_line} "
                            f"(sorry {self._original_sorry_count}->{sorry_count})",
                    duration_s=0.01, tool_name="file_insert_lines",
                    tool_args={"after_line": after_line, "lines_added": len(new_lines)},
                )

            if build_check:
                build_err = self._build_check_or_revert(current, "file_insert_lines")
                if build_err is not None:
                    build_err["insert_after_line"] = after_line
                    return json.dumps(build_err, ensure_ascii=False)

                self._last_build_ok_content = new_file_content
                self._last_build_ok_sorry_count = sorry_count
                # FX-12 (#6790 pathology 3): this file_insert_lines call passed
                # build_check -- a build-verified structural edit (real proof
                # progress), counted separately from tactic submissions.
                self._structural_edits_verified += 1
                # Sandbox commit: see file_replace_lines for rationale.
                self._commit_sandbox()
                if sorry_count < self._best_sorry_count:
                    self._best_sorry_count = sorry_count
                    self._best_content = new_file_content

            return json.dumps({
                "file": Path(self._filepath).name,
                "insert_after_line": after_line,
                "lines_added": len(new_lines),
                "total_lines": len(result_lines),
                "new_sorry_count": sorry_count,
                "build_check": "passed" if build_check else "skipped",
            }, ensure_ascii=False)
        except Exception as e:
            # Mid-edit exception: see file_replace_lines for rationale.
            try:
                self._revert_to_sandbox_if_active(current)
            except Exception:
                pass
            return json.dumps({"error": str(e)})

    def file_replace_sorry(self, sorry_line: int, replacement: str,
                           build_check: bool = True) -> str:
        """Replace the sorry at a given line with a tactic. Auto-detects indentation.

        When `build_check=True` (default), runs lake build after writing and
        reverts the file if compilation fails. The autonomous prover loop also
        does periodic build checks, but inline validation here catches stubs
        like `exact _` immediately and gives the agent a fresh diagnostic.
        """
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        loop_err = self._check_tool_loop("file_replace_sorry", f"{sorry_line}:{replacement[:80]}")
        if loop_err:
            return loop_err
        storm = self._build_fail_storm_guard("file_replace_sorry")  # #1453 forensic (cycle-98)
        if storm:
            return storm
        try:
            # Context boundary: only allow replacing the target sorry
            if self._sorry_ctx:
                target = self._sorry_ctx.sorry_line
                if abs(sorry_line - target) > self._context_boundary:
                    return json.dumps({
                        "error": f"BLOCKED: line {sorry_line} is too far from target sorry at line {target}. "
                                 f"Only modify lines within ±{self._context_boundary} of the sorry.",
                    }, ensure_ascii=False)

            content = Path(self._filepath).read_text(encoding="utf-8")
            lines = content.split("\n")

            if sorry_line < 1 or sorry_line > len(lines):
                return json.dumps({"error": f"Line {sorry_line} out of range"})

            sorry_text = lines[sorry_line - 1]
            if "sorry" not in sorry_text:
                # P5 fix: search nearby for the actual sorry (line numbers shift)
                candidates = []
                for i, line in enumerate(lines):
                    if "sorry" in line:
                        candidates.append((abs(i + 1 - sorry_line), i + 1))
                if candidates:
                    candidates.sort()
                    actual_line = candidates[0][1]
                    sorry_line = actual_line
                    sorry_text = lines[sorry_line - 1]
                else:
                    return json.dumps({"error": f"Line {sorry_line} doesn't contain 'sorry' and no sorry found nearby: {sorry_text[:80]}"})

            indent = len(sorry_text) - len(sorry_text.lstrip())

            # #24545: the session may move on to another sorry. If the latch
            # belongs to a DIFFERENT line, drop it now -- the deadline branch
            # must not report the previous sorry's proof as this session's
            # outcome (the new sorry is still `sorry` on disk).
            self.note_edit_target(sorry_line)

            # #12658 — DEF_BODY_SORRY edit guard: refuse to author a
            # definition body. A sorry that IS the body of a
            # def/abbrev/instance/structure/inductive/class cannot be
            # "proved" — replacing it writes the definition's VALUE (a
            # design act). The provers.py entry refusal normally catches
            # this before any agent runs; this covers direct tool calls.
            from .lean_utils import sorry_is_def_body as _is_def_body
            if _is_def_body(content, sorry_line):
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="def_body_guard",
                        content=(f"BLOCKED file_replace_sorry: line "
                                 f"{sorry_line} is the body of a definition "
                                 f"(after ':='). Filling it is a design "
                                 f"decision, not a proof (#12658)."),
                        duration_s=0.01,
                    )
                return json.dumps({
                    "error": (f"BLOCKED by def-body guard: the sorry at line "
                              f"{sorry_line} IS the body of a definition "
                              f"(def/abbrev/instance/structure/inductive/"
                              f"class, after its ':='). Filling a definition "
                              f"body is a design decision, not a proof — a "
                              f"human must decide what the object IS (#12658)."),
                    "replaced": sorry_text.strip(),
                }, ensure_ascii=False)

            # Preserve relative indentation: find min indent in replacement,
            # strip it, then re-base to the sorry line's indent level.
            raw_lines = replacement.rstrip().split("\n")
            # Find minimum indentation among non-empty lines
            non_empty = [l for l in raw_lines if l.strip()]
            min_indent = min((len(l) - len(l.lstrip()) for l in non_empty), default=0)

            replacement_lines = []
            for line in raw_lines:
                if line.strip():
                    # Remove the original base indent, add the sorry's indent
                    relative_indent = len(line) - len(line.lstrip()) - min_indent
                    new_indent = " " * (indent + max(0, relative_indent))
                    replacement_lines.append(new_indent + line.strip())
                # Skip blank lines within replacement

            old_line = lines[sorry_line - 1]
            inline_decl = re.match(
                r"^(\s*(?:theorem|lemma)\s+[^\n]*?\s*:=\s*)(?:by\s+)?sorry\s*(?:--.*)?$",
                old_line,
            )
            if inline_decl:
                if not replacement_lines or re.match(
                    r"(?:theorem|lemma|def|abbrev|instance|axiom)\b",
                    replacement_lines[0].lstrip(),
                ):
                    return json.dumps({
                        "error": "BLOCKED: replace the inline sorry with proof tactics, not a declaration",
                        "replaced": old_line.strip(),
                    }, ensure_ascii=False)
                if replacement_lines[0] == "by":
                    replacement_lines = replacement_lines[1:]
                elif replacement_lines[0].startswith("by "):
                    replacement_lines[0] = replacement_lines[0][3:]
                if not replacement_lines:
                    return json.dumps({"error": "BLOCKED: inline sorry requires proof tactics"})
                body_indent = min(len(line) - len(line.lstrip()) for line in replacement_lines)
                proof_indent = " " * (indent + 2)
                replacement_lines = [
                    inline_decl.group(1).rstrip() + " by",
                    *(proof_indent + line[body_indent:] for line in replacement_lines),
                ]
            lines[sorry_line - 1:sorry_line] = replacement_lines
            new_content = "\n".join(lines)

            # File size guard: block full-file rewrites
            size_error = self._check_file_size_guard(new_content, "file_replace_sorry")
            if size_error:
                return json.dumps({"error": size_error}, ensure_ascii=False)

            # Stub guard: reject `exact _`, `admit`, bare `_`, ... before writing.
            stub_error = self._check_stub_guard(replacement, "file_replace_sorry")
            if stub_error:
                return json.dumps({"error": stub_error,
                                   "replaced": old_line.strip()},
                                  ensure_ascii=False)

            sorry_count = count_real_sorries(new_content)

            # Axiom guard: block edits that introduce new `axiom` declarations.
            new_axiom_count = _count_axiom_declarations(new_content)
            if new_axiom_count > self._original_axiom_count:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="axiom_guard",
                        content=f"BLOCKED file_replace_sorry: axioms {self._original_axiom_count}->{new_axiom_count}. "
                                f"Replacing sorry with axiom is not a valid proof. REVERTING.",
                        duration_s=0.01,
                    )
                return json.dumps({
                    "error": f"BLOCKED by axiom guard: {new_axiom_count} axioms > original {self._original_axiom_count}. "
                             f"Replacing `lemma ... := by sorry` with `axiom ...` is not a valid proof. "
                             f"Decompose the goal with `have` sub-goals instead.",
                    "replaced": old_line.strip(),
                    "axiom_count": new_axiom_count,
                    "original_axiom_count": self._original_axiom_count,
                }, ensure_ascii=False)

            # Sorry-relocation guard (same as file_replace_lines).
            if self._original_content and sorry_count < self._original_sorry_count:
                is_reloc, sorry_defs, called = _check_sorry_relocation(
                    new_content, self._original_content, replacement
                )
                if is_reloc:
                    if self._trace:
                        self._trace.log(
                            agent="TacticTools", role="relocation_guard",
                            content=f"BLOCKED file_replace_sorry: sorry relocation detected. "
                                    f"Fresh sorry defs: {sorry_defs}, called in replacement: {called}. "
                                    f"global: {self._original_sorry_count}->{sorry_count}. REVERTING.",
                            duration_s=0.01,
                        )
                    return json.dumps({
                        "error": f"BLOCKED by sorry-relocation guard: replacement calls fresh sorry "
                                 f"definition(s): {called}. Sorry relocation is not a proof. "
                                 f"Prove the sorry inline with real tactics.",
                        "replaced": old_line.strip(),
                        "global_sorry": sorry_count,
                        "fresh_sorry_defs": list(sorry_defs),
                        "called_sorry_defs": list(called),
                    }, ensure_ascii=False)

            # Sorry guard: same semantics as file_replace_lines. Allow up to
            # `_decomposition_budget` extra sorries on top of the original
            # count (decomposition into sub-goals is structural progress).
            ceiling = self._original_sorry_count + self._decomposition_budget
            if sorry_count > ceiling:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="sorry_guard",
                        content=f"BLOCKED file_replace_sorry: {sorry_count} > ceiling {ceiling} (orig={self._original_sorry_count}+budget={self._decomposition_budget}). REVERTING.",
                        duration_s=0.01,
                    )
                return json.dumps({
                    "error": f"BLOCKED by sorry guard: {sorry_count} sorry > ceiling {ceiling}. "
                             f"You have a {self._decomposition_budget}-sorry decomposition budget on top of the {self._original_sorry_count} originals; you've exhausted it. "
                             f"Discharge some sub-sorries before adding more.",
                    "replaced": old_line.strip(),
                    "sorry_count": sorry_count,
                    "ceiling": ceiling,
                }, ensure_ascii=False)
            if sorry_count > self._original_sorry_count and self._trace:
                self._trace.log(
                    agent="TacticTools", role="decomposition_progress",
                    content=f"sorries grew {self._original_sorry_count}->{sorry_count} (within budget {self._decomposition_budget}); accepting if build passes",
                    duration_s=0.0,
                )

            # Save pre-edit content for rollback
            pre_edit_content = content
            # Sandbox snapshot (#1453 DEMO 63): lazy checkpoint, same
            # rationale as file_replace_lines / file_insert_lines. The
            # build-failure path (below) reverts via
            # _build_check_or_revert; this guards against mid-edit
            # exceptions raised by downstream helpers (count_real_sorries,
            # _count_axiom_declarations, _check_sorry_relocation, etc).
            self._ensure_sandbox_snapshot()
            Path(self._filepath).write_text(new_content, encoding="utf-8")

            # Build check: if compilation fails, revert and surface diagnostics.
            # Same invariant as file_replace_lines: snapshots only update when
            # the build was actually verified. See that method for the full
            # iter 2 false positive context.
            if build_check:
                build_err = self._build_check_or_revert(content, "file_replace_sorry")
                if build_err is not None:
                    build_err["replaced"] = old_line.strip()
                    return json.dumps(build_err, ensure_ascii=False)

                self._last_build_ok_content = new_content
                self._last_build_ok_sorry_count = sorry_count
                # Sandbox commit: see file_replace_lines for rationale.
                self._commit_sandbox()

                if sorry_count < self._best_sorry_count:
                    self._best_sorry_count = sorry_count
                    self._best_content = new_content

            return json.dumps({
                "replaced": old_line.strip(),
                "new_lines": len(replacement_lines),
                "new_sorry_count": sorry_count,
                "best_sorry_count": self._best_sorry_count,
                "build_check": "passed" if build_check else "skipped",
                "snapshot_updated": build_check,
            }, ensure_ascii=False)
        except Exception as e:
            # Mid-edit exception: see file_replace_lines for rationale.
            # ``content`` is the pre-edit file read at the top of the
            # method, so the sandbox restore is the last-chance fallback
            # that gets the file back to byte-identity with the original
            # if any downstream helper raised (count_real_sorries,
            # _check_sorry_relocation, _count_axiom_declarations, etc).
            try:
                self._revert_to_sandbox_if_active(content)
            except Exception:
                pass
            return json.dumps({"error": str(e)})

    def _quick_build_check(self) -> bool:
        """Quick build check using the shared verifier.

        Invalidates cache first (file was just modified), then runs build.
        Returns True if build succeeds, False on errors.
        """
        if not self._filepath:
            return True
        try:
            from .verifier import get_verifier, _load_lean_verifier_class
            _LeanVerifier = _load_lean_verifier_class()

            project_dir, _module = resolve_lake_module(self._filepath)
            subdir = Path(self._filepath).parent.name
            filename = Path(self._filepath).name
            relative_path = f"{subdir}/{filename}"

            # Invalidate cache since file was just modified
            _LeanVerifier.invalidate(self._filepath)

            verifier = get_verifier(project_dir)
            result = verifier.verify_project_file(relative_path, force=True)
            success = result.get("success", False)

            if not success and self._trace:
                errors = result.get("errors", "")[:200]
                self._trace.log(
                    agent="TacticTools", role="build_check",
                    content=f"BUILD FAILED after edit: {errors}",
                    duration_s=0.01,
                )
            return success
        except Exception as e:
            if self._trace:
                self._trace.log(
                    agent="TacticTools", role="build_check_error",
                    content=f"Build check exception (assuming OK): {e}",
                    duration_s=0.01,
                )
            return True

    def compile_probe_goal(self, sorry_line: int, probe_ctx_lines: int = 10) -> str:
        """Extract the Lean goal state at a specific sorry line by probing. Returns the goal text.

        Result is cached by (surrounding context hash, sorry_line) (#1460, P2 fix).
        The goal at a line only changes when the surrounding context changes, so a
        repeat probe is served from cache. P2 fix: hash only lines around sorry
        (probe_ctx_lines ± sorry_line) instead of full file — edits far from the
        sorry no longer invalidate the cache.
        """
        from .lean_utils import get_goal_state
        cache_key = None
        if self._filepath and Path(self._filepath).exists():
            content = Path(self._filepath).read_text(encoding="utf-8")
            lines = content.split("\n")
            # P2: hash surrounding context only (±probe_ctx_lines around sorry)
            ctx_start = max(0, sorry_line - 1 - probe_ctx_lines)
            ctx_end = min(len(lines), sorry_line + probe_ctx_lines)
            ctx_hash = hashlib.md5(
                "\n".join(lines[ctx_start:ctx_end]).encode()
            ).hexdigest()
            cache_key = (ctx_hash, sorry_line)
            cached = self._probe_goal_cache.get(cache_key)
            if cached is not None:
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="probe_goal_cache_hit",
                        content=f"probe_goal line {sorry_line} served from cache",
                        duration_s=0.0,
                    )
                return cached
        goal = get_goal_state(self._filepath, sorry_line)
        if goal:
            result = json.dumps({"goal": goal, "line": sorry_line})
        else:
            result = json.dumps({"goal": None, "line": sorry_line, "hint": "Could not extract goal"})
        if cache_key is not None:
            self._probe_goal_cache[cache_key] = result
        return result

    def compile(self, check_axioms: bool = False, *, force: bool = False) -> str:
        """3-level verification: build SUCCESS + sorry count delta + axiom whitelist.

        Level 1: lake build succeeds (no errors)
        Level 2: sorry count decreased or stable (no regression)
        Level 3 (optional): #print axioms reveals no unexpected axioms

        Args:
            check_axioms: If True, run Level 3 axiom check after successful build
            force: Recompile même à contenu identique pour une vérification indépendante.
        """
        from .verifier import get_verifier
        if not self._filepath:
            return json.dumps({"error": "No file configured"})

        project_dir, _module = resolve_lake_module(self._filepath)
        start = time.time()

        verifier = get_verifier(project_dir)
        subdir = Path(self._filepath).parent.name
        filename = Path(self._filepath).name
        relative_path = f"{subdir}/{filename}"
        # Cycle-29 (#1453, founder case DEMO 45 local 2026-11-04 13:44Z):
        # compile() always passed force=True, defeating the verifier's
        # content-hash cache — a frozen TacticAgent called compile() 4x
        # between guard escalations with the target file unchanged between
        # calls, paying a full Mathlib rebuild (~600 s) each time for a
        # verdict that was never consumed. The cache key IS the content
        # hash, so re-compiling identical content is provably the same
        # verdict. Keep the FIRST compile of new content forced (external
        # changes before the run; a forced build also refreshes the
        # #18432 wall-clock-timeout marker), then serve repeats from the
        # cache. A timed-out previous verdict is never re-served: a timeout
        # is load-dependent, not content-deterministic.
        _target_sha: Optional[str] = None
        try:
            _target_sha = hashlib.sha256(
                Path(self._filepath).read_bytes()
            ).hexdigest()
        except OSError:
            _target_sha = None
        _content_unchanged = (
            _target_sha is not None
            and getattr(self, "_last_compile_sha", None) == _target_sha
            and not getattr(self, "_last_compile_timed_out", False)
        )
        result = verifier.verify_project_file(
            relative_path, force=(force or not _content_unchanged)
        )
        if _target_sha is not None:
            self._last_compile_sha = _target_sha
            self._last_compile_timed_out = bool(
                result.get("wall_clock_timeout", False)
            )

        duration = time.time() - start
        raw_output = result.get("raw_output", "")
        success = result.get("success", False)
        cached = result.get("cached", False)

        # #18432: propagate the wall-clock timeout marker set by
        # ``LeanVerifier._run_lake_build``. Without this the marker died here:
        # compile() re-parses ``raw_output`` (empty on timeout) and rebuilds
        # ``errors`` from it (also empty), so the downstream JSON looked
        # EXACTLY like a zero-error outcome and every consumer lost the
        # "no verdict exists" signal.
        wall_clock_timeout = bool(result.get("wall_clock_timeout", False))
        timeout_s = result.get("timeout_s")

        errors = _parse_lean_errors(raw_output)  # #6790: authoritative parser

        # P5a (#7477 forensic): latch a maxHeartbeats exhaustion so the run is
        # classified heartbeat_budget_exceeded (run_prover_bg._derive_result_kind),
        # not no_progress. This is the single capture site: every proof path
        # (autonomous iteration loop, final verify, multi-agent workflow) compiles
        # through TacticTools.compile(), so the flag is set once here regardless
        # of caller. Check both the parsed error entries and the raw build output
        # (belt-and-suspenders: a future parser gap on the heartbeat line format
        # must not hide the signal).
        if self._state is not None and not self._state.heartbeat_budget_exceeded:
            if _is_heartbeat_timeout(raw_output) or any(
                _is_heartbeat_timeout(_e.get("message", "")) for _e in errors
            ):
                self._state.heartbeat_budget_exceeded = True

        content = Path(self._filepath).read_text(encoding="utf-8")
        text_sorry_count = count_real_sorries(content)
        build_sorry_count = _count_sorries_from_build_output(raw_output)
        sorry_count = max(text_sorry_count, build_sorry_count)
        # Grain (b1) #6790 (ai-01 msg-20260716T110247): implicit_sorry counts
        # the sorries Lake's warnings surface that the text scan missed
        # (implicit sorry from apply?/exact?/solve_by_elim). On a FAILED build
        # Lake never reaches the warning pass -> build_sorry_count == 0 while
        # text_sorry_count == N -> implicit = -N (absurd negative, observed as
        # implicit_sorry_count: -8 in BG run-3). Gate on the build outcome: 0
        # when the build did not pass, else max(0, build - text). The reported
        # sorry_count = max(text, build) above is already conservative-correct
        # and is unaffected, so this only fixes the cosmetic negative.
        implicit_sorry = 0 if not success else max(0, build_sorry_count - text_sorry_count)

        sorry_delta = self._original_sorry_count - sorry_count
        level_1 = success
        level_2 = sorry_delta >= 0
        level_3 = None

        # P2 (#1453): Delta0-compile stagnation guard. A successful build that
        # does not reach a new sorry-count low is "no proof progress". 3+ such
        # in a row (21 were observed on Lattice_L147 with zero noprogress events)
        # means the agent is churning equivalent edits. Surface a hard directive
        # so it changes strategy instead of burning the iteration budget. A real
        # new low (including after a within-budget decomposition that is then
        # discharged) resets the streak. Build failures are a different pathology
        # (handled by F1 consecutive_build_fails) and leave the streak unchanged.
        stagnation = False
        regression = False
        directive = None
        buildfail_stagnation = False
        if success:
            # P4 (c.317b): A successful compile (regardless of progress) is the
            # strongest possible "the build chain is healthy again" signal — reset
            # the BUILD-FAIL streak here, not just in _record_sorry_count's new-low
            # branch. Without this, even ONE successful compile after a long
            # BUILD-FAIL storm would leave the streak high enough to trigger
            # premature stop on the next fail (which is normal provider flakiness).
            self._consecutive_compile_fail = 0
            self._record_sorry_count(sorry_count)
            stagnation = self._consecutive_delta0 >= self._stagnation_threshold
            # P3 (#1453 forensic): oscillation detection. When sorry count
            # regresses above the session minimum for N consecutive compiles,
            # emit a directive and auto-restore best_content. Forensic: 10
            # traces show oscillation (e.g. 5->3->6->5), burning ~300s each.
            regression = self._consecutive_regressions >= self._regression_cap
            if regression and self._best_content and sorry_count > self._best_sorry_count:
                # Auto-restore the best known state to break the oscillation
                Path(self._filepath).write_text(self._best_content, encoding="utf-8")
                restored_sorry = self._best_sorry_count
                directive = (
                    f"REGRESSION: sorry oscillated to {sorry_count} (session min "
                    f"{self._min_compile_sorry_count}). Auto-restored best snapshot "
                    f"({restored_sorry} sorry). Do NOT re-introduce the regressed "
                    f"edit — try a different decomposition or tactic."
                )
                if self._trace:
                    self._trace.log(
                        agent="TacticTools", role="regression_restore",
                        content=(f"P3 REGRESSION auto-restore: {sorry_count} -> "
                                 f"{restored_sorry} sorry (cap={self._regression_cap})"),
                        duration_s=0.01,
                    )
            elif stagnation:
                directive = (
                    f"STAGNATION: {self._consecutive_delta0} consecutive successful "
                    f"compiles without lowering sorry_count (still {sorry_count}). "
                    f"Repeating the same class of edit will not progress. CHANGE "
                    f"STRATEGY NOW: probe the goal state at the sorry "
                    f"(compile_probe_goal), decompose the goal differently, search "
                    f"reference_docs for a lemma, or request Director guidance. Do "
                    f"NOT submit another minor variant."
                )
        else:
            # P4 (#1453 forensic, c.317b): BUILD-FAIL stagnation. The P2 guard
            # above only fires on *successful* compiles that don't make progress.
            # When EVERY iteration is a BUILD-FAIL (stuck provider, edit-then-
            # crash loop, lake manifest drift after a deep-3 file edit), the
            # success branch never runs, _record_sorry_count is never called,
            # and _consecutive_delta0 stays 0 — DELTA0_HARDCAP=6 (provers.py:1390)
            # never fires. Forensic: autonomous_custom_Basic_L308_zai burned
            # 21084s (5.85h, 10 iterations, sorry_delta=0) entirely on BUILD-FAIL.
            # Mirror B2_RETROSPECTIVE.md B2c _cumulative_fails pattern (multi-agent
            # path) for the autonomous path. Threshold 12 ≈ 18 min of stuck signal.
            self._consecutive_compile_fail += 1
            buildfail_stagnation = (
                self._consecutive_compile_fail >= self._fail_streak_threshold
            )
            if buildfail_stagnation:
                directive = (
                    f"BUILD-FAIL STAGNATION: {self._consecutive_compile_fail} "
                    f"consecutive compile() failures without a single successful "
                    f"build (hardcap={self._fail_streak_threshold}). The provider "
                    f"is stuck on edits that break the build — likely a syntax "
                    f"or tactic misuse, not a proof gap. STOP editing the file, "
                    f"revert to the last build-OK content if available, and "
                    f"either request Director guidance or yield to free the "
                    f"iteration budget."
                )

        if check_axioms and success:
            module_name = relative_path.replace("/", ".").replace("\\", ".")
            if module_name.endswith(".lean"):
                module_name = module_name[:-5]
            axiom_result = verifier.check_axioms(module_name)
            level_3 = axiom_result.get("success", False)
            if self._trace and axiom_result.get("forbidden"):
                self._trace.log(
                    agent="TacticAgent", role="axiom_check",
                    content=f"FORBIDDEN axioms: {axiom_result['forbidden']}",
                    duration_s=0, tool_name="compile",
                )

        overall = level_1 and level_2 and (level_3 if level_3 is not None else True)

        if self._trace:
            _tags = []
            if stagnation:
                _tags.append("STAGNATION")
            if regression:
                _tags.append(f"REGRESSION({self._consecutive_regressions})")
            if buildfail_stagnation:
                _tags.append(f"BUILD-FAIL-STAGNATION({self._consecutive_compile_fail})")
            elif self._consecutive_compile_fail > 0:
                # Annotate non-zero BUILD-FAIL streak even when not yet at threshold
                _tags.append(f"failstreak={self._consecutive_compile_fail}")
            _tag_str = " ".join(_tags)
            self._trace.log(
                agent="TacticAgent", role="compile",
                content=f"compile: L1={level_1} L2={level_2}(Δ{sorry_delta}) L3={level_3} "
                        f"| {sorry_count} sorry (text={text_sorry_count},implicit={implicit_sorry}) "
                        f"| Δ0streak={self._consecutive_delta0}"
                        f"{' ' + _tag_str if _tag_str else ''} "
                        f"| {'CACHED' if cached else 'fresh'}",
                duration_s=duration, tool_name="compile",
                tool_result=raw_output[:500],
            )

        return json.dumps({
            "success": overall,
            "level_1_build": level_1,
            "level_2_sorry": level_2,
            "level_3_axioms": level_3,
            "sorry_count": sorry_count,
            "text_sorry_count": text_sorry_count,
            "implicit_sorry_count": implicit_sorry,
            "sorry_delta": sorry_delta,
            "original_sorry_count": self._original_sorry_count,
            "consecutive_delta0": self._consecutive_delta0,
            "stagnation": stagnation,
            "regression": regression,
            "consecutive_regressions": self._consecutive_regressions,
            "consecutive_compile_fail": self._consecutive_compile_fail,  # P4 (c.317b)
            "buildfail_stagnation": buildfail_stagnation,  # P4 (c.317b)
            "directive": directive,
            "error_count": len(errors), "errors": errors[:10],
            "compile_time_s": round(duration, 1),
            "cached": cached,
            "raw_output_preview": raw_output[:500],
            # #18432: wall-clock exhaustion is the ABSENCE of a compile
            # verdict. ``success``/``level_1_build`` stay False, but the
            # parsed ``error_count`` is 0 — consumers MUST distinguish
            # "timed out, unknown" from "0 errors, clean" via this marker,
            # never via error_count alone.
            "wall_clock_timeout": wall_clock_timeout,
            "timeout_s": timeout_s,
            "organ_refused": bool(result.get("organ_refused", False)),
            "organ_refused_reason": result.get("organ_refused_reason"),
        }, ensure_ascii=False)

    def verify_sorry_replacement(self, tactic: str) -> str:
        """Verify a tactic as sorry replacement in the actual .lean file."""
        from .lean_utils import verify_sorry_replacement as _verify

        if not self._sorry_ctx:
            return json.dumps({"success": False, "errors": "No sorry context"})
        start = time.time()
        result = _verify(
            filepath=self._sorry_ctx.filepath,
            sorry_line=self._sorry_ctx.sorry_line,
            replacement=tactic,
        )
        duration = time.time() - start
        sorry_count = self._count_sorry_after_replacement(tactic)

        # Forensic #1453 (2026-07-02, traces L180/L185/Basic_L224): the probe
        # `success` alone means "the replacement COMPILES in isolation" — a
        # tactic that IS `sorry` or leaves sorry placeholders compiles fine, so
        # the agent read success=True as PROOF FOUND while the sorry count
        # stayed flat. Gate `success` on actual sorry elimination (same
        # semantics the VerifyExecutor adopted via persist_on_success on
        # 2026-06-23) and expose the raw probe verdict as `probe_compiles` so
        # decomposition-style tactics still see that their edit builds.
        probe_compiles = bool(result["success"])
        original_count = (count_real_sorries(self._sorry_ctx.full_file)
                          if self._sorry_ctx.full_file else -1)
        sorry_eliminated = (probe_compiles and sorry_count >= 0
                            and original_count >= 0
                            and sorry_count < original_count)
        note = None
        if probe_compiles and not sorry_eliminated:
            note = (f"Compiles but sorry count did not decrease "
                    f"({original_count} -> {sorry_count}): NOT a completed "
                    f"proof — the tactic is or leaves a sorry placeholder.")
        # #24581: absence de verdict -- la sonde n'a rien evalue (organe
        # refuse, budget horloge, echec sans sortie). Le payload le dit en
        # clair : lu comme « tactique refutee », l'agent reecrit une tactique
        # qui n'a jamais ete testee.
        verdict_absent = result.get("verdict_absent")
        organ_refused = bool(result.get("organ_refused"))
        if verdict_absent and note is None:
            note = (f"NO COMPILE VERDICT ({verdict_absent}): the probe build "
                    f"did not run to a verdict. The tactic is neither "
                    f"confirmed nor refuted -- do not rewrite it, retry once "
                    f"the build is admitted again.")

        if self._trace:
            self._trace.log(
                agent="TacticAgent", role="sorry_verify",
                content=(f"tactic={tactic[:80]} -> compiles={probe_compiles} "
                         f"eliminated={sorry_eliminated}"
                         + (f" NO_VERDICT({verdict_absent})" if verdict_absent else "")),
                duration_s=duration, tool_name="verify_sorry_replacement",
                tool_result=(f"success={sorry_eliminated}, "
                             f"probe_compiles={probe_compiles}, "
                             f"sorry_count={sorry_count}, "
                             f"organ_refused={organ_refused}"),
            )

        return json.dumps({
            "success": sorry_eliminated,
            "probe_compiles": probe_compiles,
            "note": note,
            "errors": result.get("errors", "")[:500],
            "error_type": result.get("error_type"),
            "residual_goals": result.get("residual_goals", []),
            "sorry_count": sorry_count,
            "time_s": round(duration, 2),
            "verdict_absent": verdict_absent,
            "organ_refused": organ_refused,
            "organ_refused_reason": result.get("organ_refused_reason"),
        }, indent=2, ensure_ascii=False)

    def _count_sorry_after_replacement(self, tactic: str) -> int:
        if not self._sorry_ctx:
            return -1
        content = self._sorry_ctx.full_file
        lines = content.split("\n")
        sorry_idx = self._sorry_ctx.sorry_line - 1
        indent = self._sorry_ctx.indentation
        indent_str = " " * indent
        replacement_lines = [indent_str + l.strip() for l in tactic.strip().split("\n") if l.strip()]
        new_lines = lines[:sorry_idx] + replacement_lines + lines[sorry_idx + 1:]
        return count_real_sorries("\n".join(new_lines))

    @property
    def best_sorry_count(self) -> int:
        return self._best_sorry_count

    @property
    def best_content(self) -> Optional[str]:
        return self._best_content


# ══════════════════════════════════════════════════════════════════════════════
# CRITIC AGENT TOOLS — error analysis and routing
# ══════════════════════════════════════════════════════════════════════════════

class CriticTools:
    """Tools for CriticAgent: failure analysis and routing decisions."""

    def __init__(self, state: ProofState, trace: TraceLogger = None):
        self._state = state
        self._trace = trace

    def analyze_failure(self, tactic: str, error: str, goal: str = "") -> str:
        """Analyze a tactic failure with structured error classification (B.6).

        Classifies errors into typed categories and returns actionable hints
        with retry strategy guidance.
        """
        category = "unknown"
        severity = "medium"
        hints = []
        retry_strategy = "try_different"

        if "No goals to be solved" in error:
            category = "over_proof"
            severity = "low"
            hints.append("First tactic already closed the goal. Remove trailing tactics like `rfl`.")
            retry_strategy = "trim_tactic"

        elif "made no progress" in error:
            category = "no_progress"
            severity = "low"
            hints.append("Tactic didn't change the goal. Try a different approach.")
            retry_strategy = "different_tactic"

        elif "unknown tactic" in error:
            category = "syntax"
            severity = "high"
            hints.append("Tactic requires Mathlib import. Try omega, simp, or rw instead.")
            retry_strategy = "use_standard_tactic"

        elif "could not prove the goal" in error:
            category = "incomplete"
            severity = "medium"
            hints.append("Tactic applicable but couldn't close the goal. Try a more powerful tactic.")
            retry_strategy = "strengthen_tactic"

        elif "unknown identifier" in error:
            category = "identifier"
            severity = "high"
            hints.append("Lemma name not found. Check exact spelling or search for alternatives.")
            retry_strategy = "search_lemma"

        elif "type mismatch" in error or "type error" in error.lower():
            category = "type_mismatch"
            severity = "medium"
            hints.append("Type mismatch. Try norm_cast, push_cast, or cast lemmas.")
            retry_strategy = "fix_types"

        elif "unsolved goals" in error:
            category = "incomplete"
            severity = "medium"
            hints.append("Tactic left open goals. Add more tactics or decompose.")
            retry_strategy = "decompose_or_continue"

        elif "sorry" in error.lower():
            category = "partial"
            severity = "low"
            hints.append("Decomposition with sorry detected — partial progress.")
            retry_strategy = "prove_subgoal"

        elif "invalid" in error.lower() and "notation" in error.lower():
            category = "notation"
            severity = "high"
            hints.append("Invalid notation (e.g. ⟨⟩ on non-inductive type). Use `show` or `constructor` instead.")
            retry_strategy = "use_show_or_constructor"

        elif "application type mismatch" in error:
            category = "type_mismatch"
            severity = "high"
            hints.append("Function applied to wrong argument type. Check argument order and types.")
            retry_strategy = "fix_arguments"

        elif "recursive" in error.lower() or "timeout" in error.lower():
            category = "resource"
            severity = "high"
            hints.append("Proof search timed out or recursed. Simplify or decompose the goal.")
            retry_strategy = "decompose"

        # Track in state
        self._state.last_error = error[:500]
        self._state.consecutive_failures += 1

        return json.dumps({
            "tactic": tactic,
            "category": category,
            "severity": severity,
            "error_type": category,
            "hints": hints,
            "suggestion": hints[0] if hints else "Try a different tactic.",
            "retry_strategy": retry_strategy,
            "consecutive_failures": self._state.consecutive_failures,
        }, indent=2, ensure_ascii=False)

    def get_proof_state(self) -> str:
        """Get a summary of the current proof state."""
        return json.dumps(
            self._state.get_state_snapshot(summarize=True), indent=2, ensure_ascii=False
        )

    def designate_next_agent(self, agent_name: str, reason: str = "") -> str:
        """Designate which agent should act next. Use 'search', 'tactic', or 'coordinator'."""
        self._state.designate_next_agent(agent_name)
        return f"Next agent: {agent_name}. Reason: {reason}"

    def reset_consecutive_failures(self) -> str:
        """Reset the consecutive failure counter after a successful step."""
        self._state.consecutive_failures = 0
        return "Consecutive failures reset to 0"


# ══════════════════════════════════════════════════════════════════════════════
# COORDINATOR AGENT TOOLS — strategic overview and escalation
# ══════════════════════════════════════════════════════════════════════════════

class CoordinatorTools:
    """Tools for CoordinatorAgent: strategic overview and file inspection."""

    def __init__(self, state: ProofState, filepath: str = "", trace: TraceLogger = None):
        self._state = state
        self._filepath = filepath
        self._trace = trace
        self._known_lemmas = {
            "Nat.add_zero": ("n + 0 = n", "Nat"),
            "Nat.zero_add": ("0 + n = n", "Nat"),
            "Nat.add_comm": ("n + m = m + n", "Nat"),
            "Nat.mul_comm": ("n * m = m * n", "Nat"),
            "Eq.refl": ("a = a", "Logic"),
            "Eq.symm": ("a = b -> b = a", "Logic"),
            "Finset.sum_erase_add": ("sum s f = sum (s.erase a) f + f a", "Finset"),
        }

    def get_proof_state(self) -> str:
        """Get a summary of the current proof state."""
        return json.dumps(
            self._state.get_state_snapshot(summarize=True), indent=2, ensure_ascii=False
        )

    def set_attack_plan(self, steps: list, reason: str = "") -> str:
        """Set an explicit attack plan for the proof session (B.3).

        The CoordinatorAgent analyzes the goal and creates a step-by-step plan
        that guides other agents through the proof strategy.

        Args:
            steps: Ordered list of proof strategy steps (e.g. ['decompose conjunction',
                   'prove left with omega', 'prove right with exact h'])
            reason: Why this plan was chosen
        """
        self._state.plan = steps
        self._state.plan_phase = 0
        plan_str = "\n".join(f"  {i+1}. {step}" for i, step in enumerate(steps))

        if self._trace:
            self._trace.log(
                agent="CoordinatorAgent", role="plan",
                content=f"Set attack plan ({len(steps)} steps): {reason}",
                duration_s=0.01, tool_name="set_attack_plan",
                tool_args={"steps_count": len(steps), "reason": reason[:60]},
                tool_result=plan_str[:200],
            )

        return f"Attack plan set ({len(steps)} steps):\n{plan_str}\nReason: {reason}"

    def advance_plan(self) -> str:
        """Advance to the next step in the attack plan."""
        if not self._state.plan:
            return "No plan set. Use set_attack_plan first."
        self._state.plan_phase = min(
            self._state.plan_phase + 1, len(self._state.plan) - 1
        )
        current = self._state.plan[self._state.plan_phase]
        return f"Advanced to step {self._state.plan_phase + 1}/{len(self._state.plan)}: {current}"

    def try_constructive_existential(self) -> str:
        """B3 (issue #1225): attempt constructive witnesses for existential goals.

        When the current goal matches ∃ <var> : <type>, <property>, this tool
        searches the .lean file for constructors of <type> and validation lemmas
        for <property>, then generates concrete exact ⟨constructor, validator⟩
        tactic candidates.

        Called by the Coordinator BEFORE request_director_guidance or
        mark_sorry_intractable — constructive witnesses are cheap to attempt
        and occasionally succeed on existential goals that stumped the
        TacticAgent (which tends to try rfl/omega/simp first).

        Returns a summary of attempts made (or reason why no attempts were
        possible). Does NOT modify the file — only generates candidates for
        the Coordinator to relay to TacticAgent.
        """
        goal = self._state.current_goal
        if not goal:
            return "No current goal set. Use get_proof_state first."

        # Pattern 1: ∃ <var> : <type>, <property> (unicode exists)
        # Pattern 2: Exists <type> <property> (Lean ASCII)
        # Pattern 3: ∃ <var>, <property> (type inferred)
        existential_patterns = [
            r"∃\s*(\w+)\s*:\s*(.+?)\s*,\s*(.+)",
            r"Exists\s+(\S+)\s+(.+)",
            r"∃\s*(\w+)\s*,\s*(.+)",
        ]
        match = None
        var_name = ""
        type_name = ""
        property_expr = ""
        for pat in existential_patterns:
            m = re.search(pat, goal)
            if m:
                match = m
                if pat == r"Exists\s+(\S+)\s+(.+)":
                    var_name = "_"
                    type_name = m.group(1)
                    property_expr = m.group(2)
                else:
                    var_name = m.group(1)
                    type_name = m.group(2)
                    property_expr = m.group(3)
                break

        if not match:
            if self._trace:
                self._trace.log(
                    agent="CoordinatorAgent", role="b3_skip",
                    content=f"Goal does not match existential pattern: {goal[:120]}",
                    tool_name="try_constructive_existential",
                )
            return f"Goal does not match existential pattern: {goal[:200]}"

        if self._trace:
            self._trace.log(
                agent="CoordinatorAgent", role="b3_match",
                content=f"Existential matched: var={var_name}, type={type_name}, "
                        f"property={property_expr[:100]}",
                tool_name="try_constructive_existential",
                tool_args={"var": var_name, "type": type_name,
                           "property": property_expr[:200]},
            )

        # Search the .lean file for constructors of the type.
        constructors = []
        validators = []
        if self._filepath and Path(self._filepath).exists():
            content = Path(self._filepath).read_text(encoding="utf-8")
            # Look for defs returning the type (constructor candidates)
            # Match: def <name> ... : <type> or noncomputable def <name> ... : <type>
            for cm in re.finditer(
                r"(?:noncomputable\s+)?def\s+(\w+).*?:\s*([^\n]+)",
                content, re.DOTALL,
            ):
                name, ret = cm.group(1), cm.group(2).strip()
                # Check if the return type mentions our target type
                type_token = type_name.strip().split()[0]  # first word (e.g. "Matching")
                if type_token in ret:
                    constructors.append(name)

            # Look for lemmas/theorems mentioning the property or type
            for lm in re.finditer(
                r"(?:lemma|theorem)\s+(\w+)", content,
            ):
                lemma_name = lm.group(1)
                prop_tokens = re.findall(r"\w+", property_expr)
                type_tokens = re.findall(r"\w+", type_name)
                # Score: lemma mentions property tokens or type tokens
                name_tokens = set(re.findall(r"\w+", lemma_name.lower()))
                overlap = len(name_tokens & {t.lower() for t in prop_tokens + type_tokens})
                if overlap > 0:
                    validators.append((lemma_name, overlap))

            validators.sort(key=lambda x: x[1], reverse=True)

        if not constructors:
            # Fallback: look for constructors in known types
            # Common patterns: ⟨...⟩ works if the type is a structure
            constructors.append("⟨_, _⟩")

        candidates = []
        for ctor in constructors[:3]:
            # Basic candidate: exact ⟨ctor, ...⟩
            # For structure types, ⟨⟩ works directly
            if ctor.startswith("⟨"):
                candidates.append(f"exact ⟨_, rfl⟩")
                candidates.append(f"exact ⟨_, trivial⟩")
            else:
                for val_name, _ in validators[:2]:
                    candidates.append(f"exact ⟨{ctor} _, {val_name} _⟩")
                # Also try bare constructor without validator
                candidates.append(f"exact ⟨{ctor} _, rfl⟩")
                candidates.append(f"exact ⟨{ctor} _, trivial⟩")

        # Deduplicate while preserving order
        seen = set()
        unique_candidates = []
        for c in candidates:
            if c not in seen:
                seen.add(c)
                unique_candidates.append(c)

        # Limit to 6 candidates max
        unique_candidates = unique_candidates[:6]

        if self._trace:
            self._trace.log(
                agent="CoordinatorAgent", role="b3_candidates",
                content=f"Generated {len(unique_candidates)} tactic candidates",
                tool_name="try_constructive_existential",
                tool_args={"candidates": unique_candidates},
            )

        # Store candidates in state so TacticAgent can pick them up
        if not hasattr(self._state, "b3_candidates"):
            self._state.b3_candidates = []
        self._state.b3_candidates = unique_candidates

        result_lines = [
            f"B3 constructive existential heuristic for: {goal[:150]}",
            f"Type: {type_name}, Variable: {var_name}",
            f"Constructors found: {constructors[:5]}",
            f"Validators found: {[v[0] for v in validators[:5]]}",
            f"Tactic candidates ({len(unique_candidates)}):",
        ]
        for i, c in enumerate(unique_candidates, 1):
            result_lines.append(f"  {i}. {c}")
        result_lines.append(
            "\nRelay these to TacticAgent (submit_tactic). Each candidate "
            "is cheap — try them in order before escalating to Director."
        )
        return "\n".join(result_lines)

    def request_director_guidance(self, reason: str) -> str:
        """Request guidance from the external Director (F9, 2026-05-17).

        Call this BEFORE mark_sorry_intractable on any hard target. The
        Director (Opus 4.7 via OpenRouter) has access to shared reference
        docs (mmaaz-git proofs, ported defs, Mathlib gaps) and may provide
        an APPROACH + TACTICS combination you haven't tried.

        Workflow after this call:
          - The graph routes the next message to DirectorAgent
          - DirectorAgent emits APPROACH + TACTICS
          - The result flows back to TacticAgent (or Search) to execute

        C37 forensic (DEMO 15/16/17) showed the Coordinator NEVER reached
        Director because mark_sorry_intractable had no precondition. F9
        gates intractable behind at least one Director consultation.

        Args:
            reason: Concise context for the Director (max ~300 chars).
                    Include: current goal, what's been tried, suspected gap.
        """
        self._state.designate_next_agent("DirectorAgent")
        if self._trace:
            self._trace.log(
                agent="CoordinatorAgent", role="request_director",
                content=f"Requesting Director: {reason[:300]}",
                tool_name="request_director_guidance",
                tool_args={"reason": reason[:300]},
            )
        return (
            "Director will be consulted on the next turn. Provide the "
            "current proof state context — the Director responds with "
            "APPROACH + TACTICS in text form, which the workflow then "
            "routes to TacticAgent for execution. After at least one "
            "Director consultation, mark_sorry_intractable becomes "
            "available if you still need to abandon."
        )

    def mark_sorry_intractable(self, reason: str) -> str:
        """Explicitly abandon the current sorry (F5, gated by F9 + B2).

        Call this when the Coordinator has exhausted realistic attack plans
        on a goal — e.g., the lemma requires an obscure Mathlib API the
        SearchAgent can't locate, or the goal is mathematically false as
        stated. Setting intractable ends the session cleanly so the next
        prover run can target a different sorry instead of burning the
        remaining iteration budget on a dead end.

        Gates (in order):
          - F9: Must call request_director_guidance() at least once first
            AND wait for Director to run (state.director_consulted).
          - B2 (issue #1224): SearchAgent must have explored reference_docs/
            before intractable is allowed. C37 forensic showed Coordinator
            decided intractable in 139.7s with 0 SearchAgent payload — the
            upstream proof was available but never found.

        Args:
            reason: Concise explanation (logged in trace + final report).
        """
        if not getattr(self._state, "director_consulted", False):
            if self._trace:
                self._trace.log(
                    agent="CoordinatorAgent", role="intractable_blocked",
                    content=(f"F9 gate: intractable refused — Director not "
                             f"yet consulted. reason={reason[:120]}"),
                    tool_name="mark_sorry_intractable",
                )
            return (
                "REFUSED (F9 gate). You must call request_director_guidance() "
                "at least once before marking a sorry intractable, AND wait for "
                "the Director to actually respond. The Director is a frontier "
                "model (Opus 4.7) with access to reference proofs — it may "
                "see an attack vector that the local agents missed. Call "
                "request_director_guidance(reason=...) now, then try the "
                "Director's APPROACH+TACTICS. Only if that ALSO fails should "
                "you call mark_sorry_intractable again."
            )

        # B2 gate (issue #1224): SearchAgent must have explored reference_docs.
        if not getattr(self._state, "search_agent_consulted", False):
            if self._trace:
                self._trace.log(
                    agent="CoordinatorAgent", role="intractable_blocked",
                    content=(f"B2 gate: intractable refused — SearchAgent not "
                             f"yet consulted. reason={reason[:120]}"),
                    tool_name="mark_sorry_intractable",
                )
            return (
                "REFUSED (B2 gate). SearchAgent has not yet explored "
                "reference_docs/ for upstream proofs or Mathlib lemmas "
                "relevant to this goal. Route to SearchAgent first so it can "
                "scan for matching theorems — the C37 forensic showed "
                "Coordinator abandoned in 139.7s while the upstream proof "
                "was available in reference_docs. Call route_to_search_agent "
                "or designate next_agent=SearchAgent, wait for it to run, "
                "then try mark_sorry_intractable again."
            )

        self._state.intractable = True
        self._state.intractable_reason = reason
        if self._trace:
            self._trace.log(
                agent="CoordinatorAgent", role="intractable",
                content=f"Marked intractable: {reason[:200]}",
                tool_name="mark_sorry_intractable",
                tool_args={"reason": reason[:200]},
            )
        return (
            f"Sorry marked intractable. Reason: {reason}. "
            f"Session will yield_output after this turn — pick a different "
            f"goal on the next run."
        )

    def file_read_lines(self, start: int, end: int, path: str = "") -> str:
        """Read a specific range of lines from the .lean file (1-based inclusive).
        path="": read target file. path="Lemmas.lean": read a loaded sibling file."""
        content, err = _resolve_file_content(self._state, self._filepath, path)
        if err:
            return err
        return _read_lines_from_source(content, start, end)

    def search_mathlib_lemmas(self, goal: str, max_results: int = 10) -> str:
        """Search for Mathlib lemmas relevant to a proof goal."""
        # #1401: Try LeanExplore semantic search first (shared client)
        leanexplore_results = []
        try:
            le_client, le_ok = _get_leanexplore_client(self._trace, "CoordinatorAgent")
            if le_ok:
                resp = le_client.search(query=goal, limit=max_results,
                                        packages=["Mathlib"])
                for r in resp.results:
                    leanexplore_results.append({
                        "name": r.name,
                        "statement": (r.source_text or "")[:300],
                        "namespace": r.module,
                        "relevance": 0.85,
                        "source": "leanexplore_semantic",
                    })
        except Exception:
            pass

        goal_lower = goal.lower()
        results = []
        keywords = goal_lower.replace("+", "add").replace("*", "mul").replace("=", "eq").split()
        for name, (statement, namespace) in self._known_lemmas.items():
            score = 0.0
            name_lower = name.lower()
            for kw in keywords:
                if kw in name_lower:
                    score += 0.3
                if kw in statement.lower():
                    score += 0.2
            if score > 0:
                results.append({
                    "name": name, "statement": statement,
                    "namespace": namespace, "relevance": min(score, 1.0),
                })
        results.sort(key=lambda x: x["relevance"], reverse=True)
        combined = leanexplore_results + results[:max(0, max_results - len(leanexplore_results))]
        return json.dumps(combined[:max_results], indent=2, ensure_ascii=False)


# ══════════════════════════════════════════════════════════════════════════════
# DIAGNOSIS AGENT TOOLS — structured verification + qualitative assessment
# ══════════════════════════════════════════════════════════════════════════════

class DiagnosisTools:
    """Tools for DiagnosisAgent: structured verification + qualitative assessment.

    The DiagnosisAgent replaces the mechanical VerifyExecutor with LLM-powered
    qualitative judgment. It checks build status, sorry counts, diffs, and
    decides whether structural progress was made (e.g. splitting one hard sorry
    into three easier ones).
    """

    def __init__(self, state: ProofState, filepath: str = "",
                 original_content: str = "", trace: TraceLogger = None):
        self._state = state
        self._filepath = filepath
        self._original_content = original_content
        self._trace = trace

    def get_resource_status(self) -> str:
        """Return elapsed time, remaining iterations, and decomposition budget."""
        import time as _time
        elapsed = self._state.elapsed_seconds
        remaining_s = max(0, self._state.max_session_seconds - elapsed)
        return json.dumps({
            "elapsed_seconds": round(elapsed, 1),
            "remaining_seconds": round(remaining_s, 1),
            "remaining_iterations": self._state.remaining_iterations,
            "decomposition_budget_used": self._state.decomposition_budget_used,
            "decomposition_budget_total": self._state.decomposition_budget,
            "low_time_warning": remaining_s < 300,
        }, indent=2)

    def read_build_result(self) -> str:
        """Run lake build and return success/failure + error count."""
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        try:
            from .verifier import get_verifier
            project_dir, _module = resolve_lake_module(self._filepath)
            verifier = get_verifier(project_dir)
            subdir = Path(self._filepath).parent.name
            relative_path = f"{subdir}/{Path(self._filepath).name}"
            result = verifier.verify_project_file(relative_path)
        except Exception as e:
            return json.dumps({"error": f"Verifier crashed: {e}", "success": False})

        errors = result.get("errors", [])
        return json.dumps({
            "success": result.get("success", False),
            "error_count": len(errors),
            "errors_preview": [str(e)[:120] for e in errors[:5]],
        }, indent=2, ensure_ascii=False)

    def count_sorries(self) -> str:
        """Count sorries in the current file vs original.

        NOTE: this is text-based counting only. It does NOT detect implicit
        sorry from apply?/exact? tactics. Use compile() for the authoritative
        count that includes build-warning-detected implicit sorries.
        """
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        try:
            current = Path(self._filepath).read_text(encoding="utf-8")
        except OSError as e:
            return json.dumps({"error": f"Cannot read file: {e}"})
        current_count = count_real_sorries(current)
        original_count = count_real_sorries(self._original_content) if self._original_content else current_count
        delta = current_count - original_count
        return json.dumps({
            "current_sorry_count": current_count,
            "original_sorry_count": original_count,
            "delta": delta,
            "text_only": True,
            "note": "Use compile() for authoritative count including implicit sorry (apply? etc.)",
            "decomposition_budget_used": self._state.decomposition_budget_used,
            "decomposition_budget_total": self._state.decomposition_budget,
            "within_budget": self._state.decomposition_budget_used <= self._state.decomposition_budget,
        }, indent=2)

    def diff_current_vs_original(self, start: int = 0,
                                  max_lines: int = 500) -> str:
        """Unified diff of current file vs original. Pagination via start offset.

        Chain calls with increasing start to read large diffs.
        """
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        try:
            current = Path(self._filepath).read_text(encoding="utf-8")
        except OSError as e:
            return json.dumps({"error": f"Cannot read file: {e}"})
        if not self._original_content:
            return json.dumps({"error": "No original content recorded"})

        original_lines = self._original_content.splitlines(keepends=True)
        current_lines = current.splitlines(keepends=True)
        diff = list(difflib.unified_diff(
            original_lines, current_lines,
            fromfile="original", tofile="current", lineterm="",
        ))
        total = len(diff)
        end = min(start + max_lines, total)
        selected = diff[start:end]
        return json.dumps({
            "total_diff_lines": total,
            "returned_lines": len(selected),
            "has_more": end < total,
            "next_start": end if end < total else None,
            "diff_content": "\n".join(selected),
        }, indent=2, ensure_ascii=False)

    def read_build_errors(self, start: int = 0, max_lines: int = 200) -> str:
        """Parse build errors from lake build output. Pagination via start offset."""
        if not self._filepath:
            return json.dumps({"error": "No file configured"})
        try:
            from .verifier import get_verifier
            project_dir, _module = resolve_lake_module(self._filepath)
            verifier = get_verifier(project_dir)
            subdir = Path(self._filepath).parent.name
            relative_path = f"{subdir}/{Path(self._filepath).name}"
            result = verifier.verify_project_file(relative_path)
        except Exception as e:
            return json.dumps({"error": f"Verifier crashed: {e}"})

        raw_errors = result.get("errors", [])
        parsed = []
        for err in raw_errors:
            err_str = str(err)
            is_sorry = "sorry" in err_str.lower()
            parsed.append({
                "message": err_str[:200],
                "is_sorry_related": is_sorry,
            })
        total = len(parsed)
        end = min(start + max_lines, total)
        selected = parsed[start:end]
        return json.dumps({
            "total_errors": total,
            "returned": len(selected),
            "has_more": end < total,
            "next_start": end if end < total else None,
            "errors": selected,
        }, indent=2, ensure_ascii=False)

    def assess_structural_progress(self, assessment: str, is_progress: bool,
                                    reason: str, next_agent: str = "",
                                    agent_opinion: str = "") -> str:
        """Record qualitative judgment + routing + opinion.

        This is the OUTPUT tool — MUST be the last call in the diagnosis chain.

        Args:
            assessment: One-word summary (PROGRESS, STABLE, REGRESSION, INCONCLUSIVE).
            is_progress: True if structural progress was made (e.g. sorry split into
                         simpler sub-goals, build passes with decomposition).
            reason: 1-2 sentence explanation of the judgment.
            next_agent: Route to this agent next ("tactic", "critic", "coordinator",
                        "search", ""). Empty = let workflow decide.
            agent_opinion: Stored in state.agent_opinions["diagnosis"] for
                           subsequent agents to read.
        """
        # Store opinion in shared state
        if agent_opinion:
            self._state.agent_opinions["diagnosis"] = agent_opinion

        if self._trace:
            self._trace.log(
                agent="DiagnosisAgent", role="assessment",
                content=f"{assessment}: {reason} (next={next_agent or 'auto'})",
                duration_s=0.01, tool_name="assess_structural_progress",
                tool_args={"assessment": assessment, "is_progress": is_progress,
                           "next_agent": next_agent},
            )
        return json.dumps({
            "assessment": assessment,
            "is_progress": is_progress,
            "reason": reason,
            "next_agent": next_agent,
            "agent_opinion": agent_opinion,
        }, indent=2, ensure_ascii=False)

    def adjust_decomposition_budget(self, new_budget: int, reason: str) -> str:
        """Adjust decomposition budget (1-15 range). DiagnosisAgent controls this."""
        new_budget = max(1, min(15, new_budget))
        old = self._state.decomposition_budget
        self._state.decomposition_budget = new_budget
        if self._trace:
            self._trace.log(
                agent="DiagnosisAgent", role="budget_adjust",
                content=f"Budget {old}->{new_budget}: {reason}",
                duration_s=0.01, tool_name="adjust_decomposition_budget",
            )
        return json.dumps({
            "old_budget": old, "new_budget": new_budget, "reason": reason,
        })
