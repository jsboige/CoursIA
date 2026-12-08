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
"""

import os
import re
from pathlib import Path
from typing import Dict, List

from .lean_utils import resolve_lake_module

LEAN_IDENTIFIER_RE = re.compile(
    r"^[A-Za-z_À-ʯ][A-Za-z0-9_'À-ʯ]*"
    r"(?:\.[A-Za-z0-9_'À-ʯ]+)*$")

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
    """
    if ENVIRONMENT_INDEX_STATE["loaded"] and \
            ENVIRONMENT_INDEX_STATE["lake_root"] == str(lake_root or ""):
        return ENVIRONMENT_INDEX_STATE["index"]
    ENVIRONMENT_INDEX_STATE.update(
        {"loaded": True, "index": None, "error": None,
         "lake_root": str(lake_root or "")})
    try:
        from .lean_environment_index import load_index
        ENVIRONMENT_INDEX_STATE["index"] = load_index(lake_root)
    except Exception as exc:  # absent / empty / stale: a named state, no crash
        ENVIRONMENT_INDEX_STATE["error"] = f"{type(exc).__name__}: {exc}"
    return ENVIRONMENT_INDEX_STATE["index"]


def lake_name_suggestions(raw: str, local: set, limit: int = 5) -> List[str]:
    """Exact lake names sharing the short name of ``raw``, shortest first."""
    short = raw.rsplit(".", 1)[-1]
    found = sorted((name for name in local
                    if name != raw and name.rsplit(".", 1)[-1] == short),
                   key=lambda item: (len(item), item))
    return found[:limit]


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
                "suggestions": lake_name_suggestions(raw, local)}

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
            f"{decision.get('oracle')!r}). Get the exact name from "
            f"search_mathlib or search_via_lsp before adding it."
        )
    else:
        message = "Lemma name is empty; nothing was admitted."
    return {"error": message, "admitted": False, "reason": reason,
            "suggestions": decision.get("suggestions") or []}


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
