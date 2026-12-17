"""D9 (#1453): discovered-lemma admission -- on what evidence a name enters
the shared state.

Measured on the pass 30/31 traces (06/12): 17 ``add_discovered_lemma`` calls
handed the TacticAgent 12 distinct names, and 10 of them are absent from
Lean's environment. ``Mathlib.geom_sum_range`` and ``local.coopValue`` were
fabricated by ``ProofState.add_lemma`` prefixing the caller's ``namespace``
(a family label, a module path, or ``local``) onto a bare name; one call glued
three names with `` / ``. The names then sat in the shared context that the
TacticAgent copies into its goal, so every one of them cost a failed build.

What the admission does, and what it deliberately does not:

* ``namespace`` is never concatenated into a name (``""`` goes to
  ``add_lemma``): the fabrication is closed on this path.
* A name declared by a source the harness can read without running Lean
  (the project's own ``.lean`` files, then the local Mathlib index built by
  ``scripts/lean/mathlib_decl_index.py``) is CONFIRMED and enters as is.
* When the exact oracle is present -- the ``env.constants`` dump written by
  ``scripts/lean/lean_environment_index.py`` for this lake's
  ``(toolchain, Mathlib revision)`` key -- it decides: a name it holds is
  CONFIRMED (``lean-environment``), a name it does not hold is REFUSED
  (``not_in_environment``). Lean's environment is the only complete source;
  it is what authorises a refusal (#31082).
* A name none of them declares is NOT refused when there is no oracle. It
  enters LABELLED ``[unconfirmed name ...]``. The readable sources are an
  under-approximation of what Lean knows: the index stores short names only
  -- no namespace, no Lean core, no constructors, no structure projections
  -- so it confirmed 4 of 22 real names sampled on 07/12 and a refusal on its
  silence refused ``Nat.add_zero`` and ``Eq.refl``. A static source can
  confirm a name, it cannot refute one. An oracle that is absent, empty or
  of another key (stale) is the same named state: no refusal.
* Only a name that is not a single Lean identifier is refused otherwise.

A refusal is not the end of it (#31855, pass 34 trace): it carries the real
names nearest to the refused one (``oracle_neighbors``), and the same oracle
screens what travels to the TacticAgent -- a SearchAgent summary
(``existence_check``), a search goal (``absent_names_in_text``) -- and says
which names nobody holds. The oracle's own cache is written once, complete:
a concurrent batch of admissions used to read it half-loaded.
"""

import os
import re
import threading
from pathlib import Path
from typing import Dict, List

from .lean_utils import resolve_lake_module

# The identifier shape is the environment's, not a guessed alphabet (#31977):
# measured on the 795,211 names of Lean's own environment, 57,885 of them
# were refused by the former `[À-ʯ]` range, which covers neither Greek letters
# nor subscripts. A bare component is a letter or '_' followed by letters,
# digits, '_', "'", '?' or '!'; a purely numeric component and the auxiliary
# ``_@`` component occur after a dot in private names; a ``«...»`` component
# quotes a name verbatim (macro rules). Malformed inputs -- spaces, commas,
# slashes, several names glued, a leading digit -- stay refused.
_LEAN_IDENT_COMPONENT = r"«[^»]+»|[^\W\d][\w'?!]*"
LEAN_IDENTIFIER_RE = re.compile(
    r"^" + _LEAN_IDENT_COMPONENT
    + r"(?:\.(?:" + _LEAN_IDENT_COMPONENT + r"|_@|\d+))*\Z")

LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:protected|noncomputable|partial|unsafe|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|opaque|axiom)\s+"
    r"([^\s:(\[{]+)")

NAMESPACE_OPEN_RE = re.compile(r"^namespace\s+(\S+)")
SECTION_OPEN_RE = re.compile(r"^section(?:\s+(\S+))?\s*$")
NAMESPACE_END_RE = re.compile(r"^end(?:\s+(\S+))?\s*$")

MATHLIB_INDEX_STATE: Dict[str, object] = {
    "loaded": False, "index": None, "error": None,
}
ENVIRONMENT_INDEX_STATE: Dict[str, object] = {
    "loaded": False, "index": None, "error": None, "lake_root": None,
}
COMMENT_TOKEN_RE = re.compile(r"(?=-/|/-|--)")

# #31855: one loader at a time. See ``environment_index_or_none``.
_INDEX_LOAD_LOCK = threading.Lock()


def blank_comments(text: str) -> str:
    """``text`` with its Lean comments blanked, line breaks preserved.

    Line comments (``--`` to the end of the line), block comments
    (``/- ... -/``, which nest) and doc comments (``/--`` is one of them) are
    removed: a declaration quoted in a docstring or commented out is not a
    declaration the kernel knows, and a ``namespace`` line written in a
    comment does not open one. The scan is textual: a comment marker inside
    a string literal is still read as a marker, which can only hide a
    declaration -- never invent one.
    """
    pieces: List[str] = []
    cursor = 0        # start of the text not yet handed to ``pieces``
    block_start = 0
    depth = 0
    for match in COMMENT_TOKEN_RE.finditer(text):
        start = match.start()
        if depth == 0 and start < cursor:
            continue  # inside a line comment already blanked
        token = text[start:start + 2]
        if token == "--":
            if depth:
                continue
            end = text.find("\n", start + 2)
            end = len(text) if end < 0 else end
            pieces.append(text[cursor:start])
            pieces.append("\n" * text.count("\n", start, end))
            cursor = end
        elif token == "/-":
            if depth == 0:
                block_start = start
            depth += 1
        elif depth:  # the token is "-/"
            depth -= 1
            if depth == 0:
                pieces.append(text[cursor:block_start])
                pieces.append("\n" * text.count("\n", block_start, start + 2))
                cursor = start + 2
    if depth:  # unterminated block comment: the rest is comment
        pieces.append(text[cursor:block_start])
        pieces.append("\n" * text.count("\n", block_start))
    else:
        pieces.append(text[cursor:])
    return "".join(pieces)


def own_lean_files(root: Path) -> List[Path]:
    """The ``.lean`` files a project declares, dependencies left out.

    ``.lake`` (packages, build) and underscored directories (archive,
    scratch, private) are not walked, and underscored files are not returned.
    The exclusions are relative to ``root``: a project checked out under
    ``_work/`` or below a ``.lake`` directory is read in full. Walking is
    pruned on purpose -- in ``game_theory_lean`` 9514 of the 9570 ``.lean``
    files sit under ``.lake``, and walking them cost 0.84 s of a 0.95 s scan
    (measured 07/12).
    """
    files: List[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames
                             if name != ".lake" and not name.startswith("_"))
        files.extend(Path(dirpath) / name for name in filenames
                     if name.endswith(".lean") and not name.startswith("_"))
    return sorted(files)


def scan_local_declarations(root: Path) -> set:
    """Declaration names (dotted, plus bare short forms) under a Lake root.

    Lean's own project sources are small (the GameTheory lake holds tens of
    files); Mathlib lives under ``.lake/packages`` and is skipped -- the index
    organ answers for it. ``private`` declarations are skipped because Lean
    mangles their names, so recording the source name would be a lie.
    A leading underscore marks non-certified material in this tree (its
    single tracked instance, ``_SmokeTest.lean``, is kept out of the
    certification by its lakefile): a declaration found only there is left
    to the index (``own_lean_files``).

    This is a confirming source, not a complete one: constructors,
    projections, instances and ``alias``-created names are not looked for.
    """
    names = set()
    for path in own_lean_files(root):
        try:
            text = path.read_text(encoding="utf-8")
        except OSError:
            continue
        frames: List[tuple] = []  # (kind, name): namespace / section frames
        for raw in blank_comments(text).splitlines():
            line = raw.strip()
            if not line:
                continue
            match = NAMESPACE_OPEN_RE.match(line)
            if match:
                frames.append(("namespace", match.group(1)))
                continue
            match = SECTION_OPEN_RE.match(line)
            if match:
                frames.append(("section", match.group(1)))
                continue
            match = NAMESPACE_END_RE.match(line)
            if match:
                named = match.group(1)
                if named:
                    for index in range(len(frames) - 1, -1, -1):
                        frame_name = frames[index][1]
                        if frame_name and (frame_name == named or
                                       frame_name.rsplit(".", 1)[-1]
                                       == named):
                            del frames[index:]
                            break
                elif frames:
                    frames.pop()
                continue
            if line.startswith("private "):
                continue
            match = LEAN_DECL_RE.match(line)
            if not match:
                continue
            decl = match.group(1).strip("'")
            if not decl or not LEAN_IDENTIFIER_RE.match(decl):
                continue
            prefix = [name for kind, name in frames
                      if kind == "namespace" and name]
            names.add(".".join(prefix + [decl]) if prefix else decl)
            names.add(decl)
    return names


def mathlib_index_or_none():
    """The local Mathlib index, or None with the reason in shared state."""
    if not MATHLIB_INDEX_STATE["loaded"]:
        try:
            from .mathlib_index import load_index
            MATHLIB_INDEX_STATE["index"] = load_index()
        except Exception as exc:  # absent index is a named state, not a crash
            MATHLIB_INDEX_STATE["error"] = f"{type(exc).__name__}: {exc}"
        MATHLIB_INDEX_STATE["loaded"] = True
    return MATHLIB_INDEX_STATE["index"]


def environment_index_or_none(lake_root=None):
    """The exact ``env.constants`` oracle for a lake, or None with the reason.

    The oracle is consulted only for the lake that wrote it: the consumer
    refuses an index whose ``(toolchain, Mathlib revision)`` key differs from
    the lake's, so a stale dump is never a refusal (``lean_environment_index``
    raises and the reason lands in ``ENVIRONMENT_INDEX_STATE["error"]``).
    Absent, empty, unreadable and stale all land in the same state: no oracle,
    therefore no refusal (absence of verdict, #24581).

    The state is written once, complete, under ``_INDEX_LOAD_LOCK`` (#31855).
    It used to be marked ``loaded`` with ``index`` None BEFORE the dump was
    read; an admission arriving during the read -- a batch of tool calls runs
    concurrently -- found the lake "loaded, no oracle" and stored the name as
    ``unconfirmed``. Measured on the pass 34 trace (12/12): of the same batch,
    ``tsum_mul_left`` was confirmed by the oracle and ``tendsto_summable``
    admitted two calls later without it; replayed with 5 threads, 6 divergences
    in 6 attempts.
    """
    with _INDEX_LOAD_LOCK:
        root = str(lake_root or "")
        if ENVIRONMENT_INDEX_STATE["loaded"] and \
                ENVIRONMENT_INDEX_STATE["lake_root"] == root:
            return ENVIRONMENT_INDEX_STATE["index"]
        index = None
        error = None
        try:
            from .lean_environment_index import load_index
            index = load_index(lake_root)
        except Exception as exc:  # absent / empty / stale: a named state, no crash
            error = f"{type(exc).__name__}: {exc}"
        ENVIRONMENT_INDEX_STATE.update(
            {"loaded": True, "index": index, "error": error,
             "lake_root": root})
        return index


def lake_name_suggestions(raw: str, local: set, limit: int = 5) -> List[str]:
    """Exact lake names sharing the short name of ``raw``, shortest first."""
    short = raw.rsplit(".", 1)[-1]
    found = sorted((name for name in local
                    if name != raw and name.rsplit(".", 1)[-1] == short),
                   key=lambda item: (len(item), item))
    return found[:limit]


#: How many real names a refusal cites.
NEIGHBOR_LIMIT = 5
#: A token shorter than this selects no neighbour on its own (``of``, ``lt``).
_NEIGHBOR_MIN_TOKEN = 4
#: Names of a group the edit distance is computed on, nearest in length
#: first: the distance between two names is at least their difference of
#: length.
_NEIGHBOR_CANDIDATES = 300


def edit_distance(left: str, right: str) -> int:
    """Levenshtein distance between two short names."""
    if left == right:
        return 0
    if len(left) < len(right):
        left, right = right, left
    previous = list(range(len(right) + 1))
    for i, char_left in enumerate(left, 1):
        current = [i]
        for j, char_right in enumerate(right, 1):
            current.append(min(previous[j] + 1, current[j - 1] + 1,
                               previous[j - 1] + (char_left != char_right)))
        previous = current
    return previous[-1]


def name_tokens(name: str) -> set:
    """The parts of a name that can make two names neighbours: split on
    ``_`` and ``.``, 4 letters or more, case-folded -- ``Summable.mul_left``
    and ``summable_mul_left`` share ``summable`` and ``left``."""
    return {part for part in name.replace(".", "_").lower().split("_")
            if len(part) >= _NEIGHBOR_MIN_TOKEN}


def writable_name(name: str) -> bool:
    """False for a private or auxiliary declaration (``_private.0.Foo``,
    ``Foo.bar._proof_1``): an agent does not write such a name."""
    return not any(part.startswith("_") for part in name.split("."))


def oracle_neighbors(raw: str, oracle,
                     limit: int = NEIGHBOR_LIMIT) -> List[str]:
    """Real names of ``oracle`` nearest to a refused name, nearest first.

    A refusal that says only "absent" leaves the agent to guess again: on
    the pass 34 trace ``tendsto_coe_tsum`` was refused twice and the summary
    still put it forward as "the correct lemma name" (#31855). What Lean's
    environment holds is the useful half of a refusal, so the refusal
    carries the nearest names.

    "Nearest" is read on tokens (``name_tokens``), most shared first: for
    ``summable_mul_left`` the oracle holds ``Summable.mul_left``,
    ``summable_mul_left_iff`` and ``Summable.tsum_mul_left`` under two
    shared tokens, and the edit distance alone ranked ``summable_mul_left_iff``
    then ``antitone_mul_left``, ``isometry_mul_left`` (measured 13/12 on
    the 795,211 names of this seat's dump). Inside a count: the refused
    short name itself under another namespace, or a name extending it; then
    the edit distance of the short name, its length, its name. Tokens are
    counted, not weighed by how rare they are. The order depends on the
    oracle alone, not on the set's iteration order (which changes with
    every process): two refusals of one name cite the same names. Private
    and auxiliary declarations are skipped. One pass over the dump, then
    tokens and distance on the survivors only: 0.5 to 1.1 s per refused
    name on that seat.
    """
    wanted = name_tokens(raw)
    if not wanted or not writable_name(raw):
        return []
    leaf = raw.rsplit(".", 1)[-1]
    probes = list(wanted)
    groups = {}  # (- tokens shared, rank) -> [(length difference, short, name)]
    for name in oracle.names:
        if name == raw:
            continue
        folded = name.lower()
        if not any(probe in folded for probe in probes):
            continue
        if not writable_name(name):
            continue
        shared = len(wanted & name_tokens(name))
        if not shared:
            continue
        short = name.rsplit(".", 1)[-1]
        rank = 0 if (short == leaf or short.startswith(leaf)) else 1
        groups.setdefault((-shared, rank), []).append(
            (abs(len(short) - len(leaf)), short, name))
    found: List[str] = []
    for key in sorted(groups):
        members = groups[key]
        if key[1] == 0:
            # The refused short name itself, or a longer name that starts
            # with it: the distance is 0, or exactly the difference of
            # length, so none is computed.
            members.sort(key=lambda item: (item[0], item[2]))
            found += [name for _delta, _short, name in members]
        else:
            members.sort()
            near = sorted(
                (edit_distance(short, leaf), len(short), name)
                for _delta, short, name in members[:_NEIGHBOR_CANDIDATES])
            found += [name for _distance, _length, name in near]
        if len(found) >= limit:
            break
    return found[:max(0, limit)]


def neighbors_phrase(neighbors) -> str:
    """The sentence that hands the nearest real names to the agent."""
    names = list(neighbors or [])
    if not names:
        return (" No near name was found in Lean's environment: search "
                "again, with other words.")
    return (" Lean's environment holds nearest to it: "
            + ", ".join(f"`{item}`" for item in names) + ".")


def admit_discovered_lemma(name: str, filepath: str) -> Dict:
    """Decide on what evidence a discovered-lemma name enters the state.

    ``admitted`` is False for a name that is not a single Lean identifier,
    and -- when the exact oracle is present for this lake -- for a name Lean's
    own environment does not hold. Otherwise ``source`` says what declares the
    name: ``"lake"``, ``"lean-environment"`` or ``"mathlib-index"``
    (confirmed), or ``"unconfirmed"`` -- declared by none of the consulted
    sources, which ``consulted`` names. Without the oracle, a refusal would
    need those sources to be complete, and they are not: the index records
    declaration names without their namespace and holds no Lean core, no
    constructor and no projection.
    """
    raw = (name or "").strip()
    if not raw:
        return {"admitted": False, "reason": "empty_name", "name": raw}
    if not LEAN_IDENTIFIER_RE.match(raw):
        return {"admitted": False, "reason": "invalid_identifier", "name": raw}

    consulted: List[str] = []
    local: set = set()
    lake_root = None
    if filepath:
        try:
            lake_root, _module = resolve_lake_module(filepath)
            local = scan_local_declarations(Path(lake_root))
            consulted.append("the project's own .lean files")
        except Exception:
            local = set()
    if raw in local:
        return {"admitted": True, "source": "lake", "name": raw}

    oracle = environment_index_or_none(lake_root)
    if oracle is not None:
        consulted.append("Lean's own environment (env.constants)")
        if oracle.contains(raw):
            return {"admitted": True, "source": "lean-environment", "name": raw,
                    "oracle": oracle.key}
        # Only a complete source authorises a refusal; the environment is one.
        return {"admitted": False, "reason": "not_in_environment", "name": raw,
                "oracle": oracle.key,
                "suggestions": lake_name_suggestions(raw, local),
                "neighbors": oracle_neighbors(raw, oracle)}

    index = mathlib_index_or_none()
    short = raw.rsplit(".", 1)[-1]
    index_error = ""
    short_declared = ""
    if index is None:
        index_error = str(MATHLIB_INDEX_STATE["error"] or "index not loaded")
    else:
        consulted.append("the local Mathlib index")
        if index.get(raw) is not None:
            return {"admitted": True, "source": "mathlib-index", "name": raw}
        # A hint, never a correction: the index keeps no namespace, so it
        # cannot say which full name is the real one.
        if "." in raw and index.get(short) is not None:
            short_declared = short
    return {"admitted": True, "source": "unconfirmed", "name": raw,
            "consulted": consulted,
            "suggestions": lake_name_suggestions(raw, local),
            "short_name_declared": short_declared,
            "index_error": index_error}


def refusal_payload(decision: Dict) -> Dict:
    """The JSON an agent receives when a discovered-lemma name is refused.

    Pure: the caller logs and returns. Kept here, next to the evidence that
    authorises each refusal, rather than in the tool that relays it.
    """
    reason = decision.get("reason")
    name = decision.get("name")
    if reason == "invalid_identifier":
        message = (
            f"Lemma {name!r} was not admitted: it is not a single Lean "
            f"declaration name. Pass one name per call -- dots are "
            f"allowed, spaces, commas and slashes are not "
            f"(example: 'Nat.add_zero')."
        )
    elif reason == "not_in_environment":
        message = (
            f"Lemma {name!r} was not admitted: Lean's own environment "
            f"does not hold this name (exact oracle "
            f"{decision.get('oracle')!r})."
            + neighbors_phrase(decision.get("neighbors"))
            + " Get the exact name from search_mathlib or search_via_lsp "
            + "before adding it."
        )
    else:
        message = "Lemma name is empty; nothing was admitted."
    return {"error": message, "admitted": False, "reason": reason,
            "suggestions": decision.get("suggestions") or [],
            "neighbors": decision.get("neighbors") or []}


def unconfirmed_notes(decision: Dict) -> List[str]:
    """What the agent is told about a name no consulted source declares."""
    consulted = decision.get("consulted") or []
    index_error = decision.get("index_error") or ""
    if consulted:
        notes = ["No consulted source declares this exact name ("
                 + "; ".join(consulted) + ")."]
        if index_error:
            notes.append(
                f"The local Mathlib index was not read ({index_error}).")
    else:
        notes = ["No source could be consulted"
                 + (f" ({index_error})" if index_error else "") + "."]
    short = decision.get("short_name_declared")
    if short:
        notes.append(
            f"The local Mathlib index lists the short name `{short}` and "
            f"records no namespace: the real declaration may be `{short}` "
            f"or `<Namespace>.{short}`.")
    suggestions = decision.get("suggestions") or []
    if suggestions:
        notes.append("The project declares: "
                     + ", ".join(f"`{item}`" for item in suggestions) + ".")
    notes.append("It is stored with an [unconfirmed name] label: get the "
                 "exact name from search_mathlib or search_via_lsp before "
                 "relying on it.")
    return notes


# ── #31855: what a text puts forward that nobody holds ──────────────────────

#: The block ``existence_check`` writes ahead of a text goes under this
#: marker, as the verifier's verdict goes under ``HARNESS FEEDBACK``.
EXISTENCE_CHECK_MARKER = "HARNESS EXISTENCE CHECK"

#: The shape of a bare declaration name, as lemmas take: a lowercase letter,
#: then an underscore. Prose writes no underscore. It is read on a whole
#: token (``fullmatch``), never on a part of one.
TEXT_NAME_RE = re.compile(r"[a-z][\w']*_[\w']+")


def _is_name_char(text: str, index: int) -> bool:
    """Whether ``text[index]`` is written inside a Lean declaration name.

    Letters and digits of any script (``str.isalnum``: the subscript of
    ``mul_left_cancel₀`` and a Greek letter are part of the name), the
    underscore and the prime, and the dot of a namespace. Every other
    character ends a token. A prime closes a name (``f'``); an apostrophe
    between two letters is the elision of prose (``l'existence``) and
    separates two words.
    """
    char = text[index]
    if char.isalnum() or char in "._":
        return True
    if char != "'":
        return False
    before = text[index - 1] if index else ""
    after = text[index + 1] if index + 1 < len(text) else ""
    return not (before.isalpha() and after.isalpha())


def _text_name_tokens(text: str) -> List[str]:
    """The name tokens of ``text``, in order of appearance.

    A token is the longest run of characters a declaration name is written
    with. A dot is part of the run, so a dotted name comes out whole
    (``my_namespace.valid_lemma``, never ``my_namespace``), and the dot
    that closes a sentence is cut from the name it closes. A regex read on
    the text itself took ``mul_left_cancel`` out of ``mul_left_cancel₀``:
    the screen then asked the exact oracle about a prefix of a real name.
    """
    tokens: List[str] = []
    start = None
    for index in range(len(text)):
        if _is_name_char(text, index):
            if start is None:
                start = index
        elif start is not None:
            tokens.append(text[start:index].strip("."))
            start = None
    if start is not None:
        tokens.append(text[start:].strip("."))
    return [token for token in tokens if token]

#: A notice the harness writes itself (the fallback injected for an empty
#: response, a failure notice) opens with this. It carries no candidate: it
#: is not the agent's text.
HARNESS_NOTICE_PREFIX = "[harness]"

#: Words of the harness that are shaped like a lemma name and are not one:
#: the search results and the state snapshot the SearchAgent reads.
_HARNESS_LABELS = (
    "search_mathlib", "search_via_lsp", "kb_exact", "kb_similar",
    "unsolved_goals", "last_error", "tactic_history", "discovered_lemmas",
    "error_type", "proof_found", "sorry_count", "next_agent",
)
_HARNESS_WORDS: List[frozenset] = []


def harness_identifiers() -> frozenset:
    """Identifiers of the harness that are shaped like a lemma name.

    The tools the agents call are what a summary quotes besides lemmas;
    their names carry underscores and none is a declaration. Without this
    list a summary quoting ``add_discovered_lemma`` would report an absent
    name. The tools are read from ``prover.tools`` once, at call time: that
    module imports this one.
    """
    if not _HARNESS_WORDS:
        words = set(_HARNESS_LABELS)
        try:
            from . import tools
            for value in vars(tools).values():
                if isinstance(value, type):
                    words.update(name for name in vars(value)
                                 if "_" in name[1:])
        except Exception:  # the labels remain when the stack is not loaded
            pass
        _HARNESS_WORDS.append(frozenset(words))
    return _HARNESS_WORDS[0]


def absent_names_in_text(text: str, filepath: str) -> Dict[str, List[str]]:
    """``{name: nearest real names}`` for the names of a text that Lean's
    environment does not hold, in order of first appearance.

    Measured on the pass 34 trace (#31855): three SearchAgent summaries in
    a row led their candidate list with a name the exact oracle had just
    refused, and each reached the TacticAgent as written. The screen reads
    the bare names of lemma shape the text carries (``TEXT_NAME_RE``), each
    as a whole token (``_text_name_tokens``), leaves the harness's own
    identifiers alone, and asks the exact oracle about the rest. A dotted
    token is left alone on purpose -- ``Panel.lean`` and
    ``RepeatedGames.Panel`` are paths as often as names -- whole, never cut
    to its first segment; it is checked when it is added
    (``admit_discovered_lemma``). Only the oracle authorises an absence:
    with no oracle for this lake the result is empty, and the text travels
    as written. A name the project declares is not absent
    (``admit_discovered_lemma`` agrees); the project's sources are read
    once, and only when the oracle refused a name. A notice the harness
    wrote is not read: its words (``reasoning_content``) are not
    candidates -- the first run of this screen reported one.
    """
    found: Dict[str, List[str]] = {}
    if not text or text.startswith(HARNESS_NOTICE_PREFIX):
        return found
    names: List[str] = []
    for token in _text_name_tokens(text):
        is_bare_name = ("." not in token
                        and TEXT_NAME_RE.fullmatch(token) is not None)
        if is_bare_name and token not in names:
            names.append(token)
    if not names:
        return found
    lake_root = None
    if filepath:
        try:
            lake_root, _module = resolve_lake_module(filepath)
        except Exception:
            lake_root = None
    oracle = environment_index_or_none(lake_root)
    if oracle is None:
        return found
    harness = harness_identifiers()
    local = None  # the project's declarations, read once if they are needed
    for name in names:
        if name in harness or oracle.contains(name):
            continue
        if lake_root is not None and local is None:
            try:
                local = scan_local_declarations(Path(lake_root))
            except Exception:
                local = set()
        if local and name in local:
            continue
        found[name] = oracle_neighbors(name, oracle)
    return found


# ── #32526: a name the exact oracle refused is not paid for twice ────────────

#: What a refusal without build writes as ``error_type``. No build ran, so
#: it is none of the ``error_type`` values ``verify_sorry_replacement``
#: classifies from a compiler message.
ABSENT_IDENTIFIER_TYPE = "absent_identifier"

#: Words that open a local binder in Lean 4. A name written right after one
#: of them, brackets aside, is introduced by the tactic itself and is not
#: taken from the environment (``have tendsto_summable : ... := ...``,
#: ``rintro (tendsto_summable : T)``). ``cases``/``rcases``/``with`` are
#: read as openers too: what follows them is a hypothesis or a constructor,
#: never a lemma the tactic applies. Over-generous on purpose -- a name
#: left out costs the build the policy exists to save, a name taken for a
#: lemma would cost a proof that was right.
BINDER_WORDS = (
    "have", "haveI", "let", "set", "pose", "generalize", "suffices",
    "obtain", "intro", "intros", "rintro", "rcases", "cases", "induction",
    "rename_i", "next", "case", "fun", "forall", "with",
)

#: One match is one binder opener: a word of ``BINDER_WORDS``, or a
#: quantifier/abstraction symbol. What follows it is read by
#: ``_binder_block_names``, not by a group of this pattern: ``intro h h_sum``
#: and ``obtain ⟨h, h_sum⟩`` bind a whole list, and a group captured only
#: the first name (ai-01, #32528: the second one was refused as a lemma).
_BINDER_RE = re.compile(
    r"(?<![\w'])(?:" + "|".join(BINDER_WORDS) + r")(?![\w'])|[∀∃λΠ]")

_STRING_RE = re.compile(r'"(?:[^"\\\n]|\\.)*"')
_NAME_TOKEN_RE = re.compile(r"[^\W\d][\w']*")
_BINDER_OPEN = "([{⟨⦃«"
_BINDER_CLOSE = ")]}⟩⦄»"


def _binder_block_names(code: str, start: int) -> List[str]:
    """The names the binder block opening at ``start`` writes, all of them.

    The block runs from the opener to the first token that closes the
    binder position: ``:=``, a depth-zero ``:``, ``;``, a depth-zero ``,``
    or newline, ``=>``, ``↦``, or any character a binder cannot contain.
    Inside brackets, a ``:`` opens a type annotation whose words are not
    names bound (``rintro (h : T)`` binds ``h``, not ``T``); the brackets
    themselves (``⟨h, h_sum⟩``, ``(h : T)``) are walked through. Over-
    generous on purpose: a name the scan is unsure about is left to the
    build -- a name left out costs the build the policy exists to save.
    """
    names: List[str] = []
    depth = 0
    skip_type_depth = None  # depth of a type annotation being skipped
    i = start
    n = len(code)
    while i < n:
        ch = code[i]
        if skip_type_depth is not None:
            if ch in _BINDER_OPEN:
                depth += 1
            elif ch in _BINDER_CLOSE:
                depth -= 1
                if depth < skip_type_depth:
                    skip_type_depth = None
            i += 1
            continue
        if ch == "\n":
            break
        if ch in _BINDER_OPEN:
            depth += 1
            i += 1
            continue
        if ch in _BINDER_CLOSE:
            if depth == 0:
                break
            depth -= 1
            i += 1
            continue
        if ch == ":":
            if code[i:i + 2] == ":=" or depth == 0:
                break
            skip_type_depth = depth
            i += 1
            continue
        if depth == 0 and (ch in ",;↦" or code[i:i + 2] == "=>"):
            break
        if ch in ",;":  # a separator inside brackets: ⟨h, h_sum⟩
            i += 1
            continue
        match = _NAME_TOKEN_RE.match(code, i)
        if match:
            names.append(match.group(0))
            i = match.end()
            continue
        if ch.isspace():
            i += 1
            continue
        break  # anything else ends the binder block
    return names


def _locally_bound_names(code: str) -> set:
    """The names ``code`` writes in a binder position (every name of a
    binder list: ``intro h h_sum``, ``obtain ⟨h, h_sum⟩``)."""
    found = set()
    for match in _BINDER_RE.finditer(code):
        found.update(_binder_block_names(code, match.end()))
    return found


def refused_names_in_tactic(tactic: str, absent: Dict[str, List[str]],
                            bound: set = None) -> Dict[str, List[str]]:
    """``{refused name: nearest real names}`` for the names a tactic uses.

    Measured on the pass 34 trace (#32526): the exact oracle refused
    ``tendsto_coe_tsum`` twice, 690.3 s before a submission named it, and
    ``tendsto_summable`` 313.9 s before another named it. Each paid a build
    (117.97 s, then 25.16 s) to learn what the oracle knew. ``absent`` is the
    session's record of those refusals (``ProofState.absent_lemma_names``).
    A refused name the project's own sources write is the caller's to
    except (``names_in_project_sources``).

    A name is *used* when it is written as a whole token. A longer token is
    another name (``tendsto_summable'``), and a dotted token is compared
    whole (``Summable.tendsto``), never cut to a segment. Three exemptions,
    each leaving the tactic to the build as before: the name is bound in
    the tactic itself (``have tendsto_summable : T := ...``, anywhere in
    it -- scope is not parsed, and a binder list binds all its names,
    ``intro h h_sum`` as much as ``obtain ⟨h, h_sum⟩``); it is among
    ``bound``, the hypotheses of the proof context (a local hypothesis is
    no lemma, whatever the oracle says of its name); it is only quoted in a
    comment or a string. Comments are blanked by ``blank_comments``, which
    nests ``/- ... -/`` as Lean does: a name inside a nested comment is
    quoted, not used.
    """
    found: Dict[str, List[str]] = {}
    if not tactic or not absent:
        return found
    code = _STRING_RE.sub(" ", blank_comments(tactic))
    local = _locally_bound_names(code)
    if bound:
        local.update(bound)
    for token in _text_name_tokens(code):
        if token in absent and token not in local and token not in found:
            found[token] = list(absent[token])
    return found


#: ``VerifyExecutor.handle`` cuts ``msg.error`` at 500 characters
#: (``workflow.py``): the refusal message is built to fit, so the cut
#: never lands in the middle of a neighbour or of the closing advice.
REFUSAL_MESSAGE_LIMIT = 500

_REFUSAL_HEAD = (
    "ABSENT IDENTIFIER (no build was run): this tactic uses a name "
    "Lean's own environment does not hold. The exact oracle already "
    "refused it in this session: ")
_REFUSAL_TAIL = (
    "Take a real name from search_mathlib or search_via_lsp, "
    "or prove that step without it.")


def refused_names_message(refused: Dict[str, List[str]],
                          limit: int = REFUSAL_MESSAGE_LIMIT) -> str:
    """The refusal a tactic gets when it names what the oracle refused.

    Pure. It hands back the nearest real names the oracle gave at the
    refusal, so the correction does not need a new search. The message is
    bounded to ``limit`` characters by construction -- the caller cuts
    ``msg.error`` at 500 -- and a neighbour is never cut in half: a line
    that does not fit gets fewer neighbours (3, then 2, then 1), or is
    replaced by a one-line notice, and the closing advice line always
    reaches the next agent whole.
    """
    names = list(refused)
    shown = names
    # A line for every name is the norm; with many names the list itself is
    # shortened first, and the rest is counted.
    while True:
        listed = ", ".join(f"`{name}`" for name in shown)
        if len(shown) < len(names):
            listed += f" and {len(names) - len(shown)} more"
        header = f"{_REFUSAL_HEAD}{listed}."
        if len(header) <= limit - len(_REFUSAL_TAIL) - 1 or len(shown) <= 1:
            break
        shown = shown[:-1]
    budget = limit - len(_REFUSAL_TAIL) - 1
    if len(header) > budget:  # one name longer than the whole budget
        header = header[:max(0, budget - 3)] + "..."
    parts = [header]
    used = len(header)
    for name in shown:
        near = [item for item in refused[name] if item]
        line = None
        for count in (3, 2, 1):
            if len(near) < count:
                continue
            candidate = (f"  - `{name}` -> real names nearest to it: "
                         + ", ".join(f"`{item}`" for item in near[:count]))
            if used + 1 + len(candidate) <= budget:
                line = candidate
                break
        if line is None and not near:
            candidate = (f"  - `{name}` -> no near name was found in Lean's "
                         "environment: search again, with other words.")
            if used + 1 + len(candidate) <= budget:
                line = candidate
        if line is None:  # the neighbours do not fit whole: say so, short
            candidate = (f"  - `{name}` -> nearest names omitted for length; "
                         "search again with other words.")
            if used + 1 + len(candidate) <= budget:
                line = candidate
        if line is not None:
            parts.append(line)
            used += 1 + len(line)
    parts.append(_REFUSAL_TAIL)
    return "\n".join(parts)


def hypothesis_names(hypotheses) -> set:
    """The names in ``ProofState.available_hypotheses`` entries.

    ``extract_hypotheses`` writes ``name : type``, ``[name : type]``,
    ``name``, or a labelled line (``split_ifs: name``, ``case: name``):
    the name is what stands before the first `` :``, brackets aside.
    """
    names = set()
    for entry in hypotheses or []:
        text = (entry or "").strip()
        labelled = re.match(r"(?:split_ifs|case):\s*(.+)", text)
        if labelled:
            text = labelled.group(1)
        text = text.lstrip("[(").strip()
        name = text.split(" :", 1)[0].split(":", 1)[0].strip()
        if name:
            names.add(name)
    return names


def _source_token_re(name: str):
    """``name`` looked for in a source as a whole token."""
    return re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'?!])")


def names_in_project_sources(names, filepath: str) -> set:
    """The names of ``names`` that the project's own Lean sources write.

    The exact oracle is complete for Lean's environment and only confirming
    for the project's declarations: ``scan_local_declarations`` reads no
    constructor, projection, instance, ``alias``-created or ``private``
    name. A refused name the project's sources write may be one of those
    (#32526): the build decides, as before. One they do not write cannot be
    a declaration of the project, so the refusal is final. The target file
    is always read, lake or no lake, underscored name or not. An absence
    that could not be measured refuses nothing: an unreadable source
    answers "written" for every name. A name written in a comment does not
    count.
    """
    wanted = [name for name in names if name]
    if not wanted:
        return set()
    files: List[Path] = []
    if filepath:
        files.append(Path(filepath).resolve())  # read first: a private
        # name is usable in the file that declares it, nowhere else.
        try:
            lake_root, _module = resolve_lake_module(filepath)
        except Exception:
            lake_root = None
        if lake_root:
            files.extend(path for path in own_lean_files(Path(lake_root))
                         if path not in files)
    patterns = [(name, _source_token_re(name)) for name in wanted]
    written: set = set()
    for path in files:
        try:
            text = blank_comments(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError):
            return set(wanted)
        for name, pattern in patterns:
            if name not in written and pattern.search(text):
                written.add(name)
        if len(written) == len(wanted):
            break
    return written


def absent_search_entries(text: str, filepath: str) -> List[Dict]:
    """Search-result entries for the names of ``text`` that Lean's
    environment does not hold, an absent name ahead of the results
    (#31855).

    Measured on the pass 34 trace: 18 searches, 6 of them beginning with a
    name nobody holds, each answered "Found N lemmas" without a word on the
    name asked about -- so it was asked about again. The entries are not
    counted in ``max_results``: the caller concatenates. Empty without the
    exact oracle for this lake: a static source cannot refute.
    """
    return [
        {"name": f"ABSENT:{name}",
         "statement": (
             "Not a declaration of Lean's environment: do not use it. "
             "Real names nearest to it: "
             + (", ".join(near) if near else "none found")),
         "namespace": "", "relevance": 1.0,
         "source": "lean-environment", "neighbors": list(near)}
        for name, near in absent_names_in_text(text, filepath).items()]


def absent_names_sentence(entries: List[Dict]) -> str:
    """What a search answer in plain text says of its absent entries."""
    return "".join(
        "\nLean's own environment does not hold `"
        + entry["name"][len("ABSENT:"):]
        + "`: it is not a declaration, do not use it. Nearest real names: "
        + (", ".join(entry["neighbors"]) or "none found") + "."
        for entry in entries)


def existence_check_header(absent: Dict[str, List[str]],
                           oracle_key: str) -> str:
    """The block written ahead of a text whose names nobody holds.

    Pure: the caller logs and prepends. It says which names are absent and
    which real names stand next to them -- the half a bare "absent" leaves
    the agent to guess.
    """
    lines = [
        f"{EXISTENCE_CHECK_MARKER} (exact oracle {oracle_key}): the text "
        "below puts forward names Lean's own environment does NOT hold. "
        "They are not declarations -- do not use them in any tactic. The "
        "real names nearest to each:",
    ]
    for name, near in absent.items():
        if near:
            lines.append(f"  - {name} -> "
                         + ", ".join(f"`{item}`" for item in near))
        else:
            lines.append(f"  - {name} -> (no near name in Lean's "
                         "environment: search again, with other words)")
    lines.append("---")
    return "\n".join(lines) + "\n"


def existence_check(text: str, filepath: str):
    """``(header, {absent name: nearest real names})`` for a text that puts
    forward at least one name Lean's environment does not hold, else None.

    ``None`` is the common case and the whole contract of "unchanged": no
    oracle for this lake, no name of lemma shape, or every one held.
    """
    absent = absent_names_in_text(text, filepath)
    if not absent:
        return None
    oracle = None
    if filepath:
        try:
            lake_root, _module = resolve_lake_module(filepath)
            oracle = environment_index_or_none(lake_root)
        except Exception:
            oracle = None
    key = getattr(oracle, "key", "") or ""
    return existence_check_header(absent, key), absent
