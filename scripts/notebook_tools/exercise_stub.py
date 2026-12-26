"""Exercise-stub detection -- the markers of a student cell to complete.

This module answers one question: does a code cell announce itself as an
exercise to complete? The answer decides whether the Lean excerpt in front
of it is a leaked solution or a quotation.

The subtlety is the word `sorry`. It names a Lean PLACEHOLDER in a
statement or term position, but it also names a VARIABLE wherever a cell
counts or quotes the `sorry`s of a Lean file (`total_sorry += sorry`,
`let sorry = count_real_sorry(text)`, `CountOccurrences(src, "sorry")`),
and a template string may carry a whole theorem to prove
(`theorem = "theorem add_comm_example ... := by sorry"`). Such a cell is
not an exercise stub, and the Lean excerpt in front of it is the quotation
of the formalisation, not a leaked solution (#34727).

So the placeholder is searched in the source stripped of its string
literals and its comments, and only in the positions a Lean placeholder
can occupy -- measured on the tree: 80 standalone `sorry` statements and
18 `:= sorry` / `by sorry` / `exact sorry` terms, against 16 occurrences
of a variable named `sorry`. The other markers stay on the RAW source,
because a student exercise announces itself in a comment
(`// TODO etudiant : ...`).
"""
from __future__ import annotations

import re

# The markers a student cell announces itself with, read on the RAW source.
TODO_MARKER_RE = re.compile(
    r"(TODO[_ ]étudiant|TODO[_ ]etudiant|TODO[_ ]student|à compléter|a completer)", re.I
)

# A string literal: double-quoted (C#, Python), single-quoted (Python),
# backtick (C# raw), a Rust raw string `r"..."` / `r#"..."#`, or a
# triple-quoted Python string.
_STRING_LITERAL_RE = re.compile(
    r"""r\#*"(?:[^"]|\#(?!\#))*"\#*"""
    r"""|@?"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*'|`[^`]*`"""
    r"""|\"\"\"(?:.|\n)*?\"\"\"|'''(?:.|\n)*?'''""",
    re.I,
)
# A comment: `//` (C#), `#` (Python), `--` (Lean). The literals are already
# gone, so any such marker left is a comment.
_COMMENT_RE = re.compile(r"(//|#|--).*$", re.M)
# A block comment: `/- ... -/` (Lean, may span lines) and `/* ... */` (C#).
_LEAN_BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.S)
_CSHARP_BLOCK_COMMENT_RE = re.compile(r"/\*.*?\*/", re.S)

# The placeholder positions, once the literals and the comments are gone:
#   - a statement on its own line: `sorry` / `admit`
#   - a definition body: `:= sorry`
#   - a term: `by sorry`, `exact sorry`, `refine sorry`
SORRY_PLACEHOLDER_RE = re.compile(
    r"(?m)^[ \t]*(?:sorry|admit)[ \t]*$"
    r"|:=\s*(?:sorry|admit)\b"
    r"|\b(?:by|exact|refine)\s+(?:sorry|admit)\b",
    re.I,
)


def code_only(src: str) -> str:
    """The source without its string literals and its comments -- the part
    where a `sorry` can only be a placeholder.

    The literals go first, so a comment marker inside a literal is not read
    as a comment; the block comments go before the line comments, so a
    `/- ... -/` (Lean) or a `/* ... */` (C#) is removed as a whole.
    """
    text = _STRING_LITERAL_RE.sub(" ", src)
    text = _LEAN_BLOCK_COMMENT_RE.sub(" ", text)
    text = _CSHARP_BLOCK_COMMENT_RE.sub(" ", text)
    return _COMMENT_RE.sub(" ", text)


def is_exercise_stub(src: str) -> bool:
    """Whether a code cell is a student exercise stub to complete."""
    if TODO_MARKER_RE.search(src):
        return True
    return bool(SORRY_PLACEHOLDER_RE.search(code_only(src)))
