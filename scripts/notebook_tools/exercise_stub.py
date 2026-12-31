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

HOW the source is stripped (#34815). The first version removed the string
LITERALS first and the comments afterwards, on the assumption that a
comment marker inside a literal must not be read as a comment. That
assumption holds in one direction only: the same inversion happens in the
other one. A quote character that does not open a real literal -- an
elision in a French comment (`l'algorithme`), a quote inside a comment
(`-- voir "Nat.add_comm`), the prime of a Lean identifier (`n'`) -- opens
a PHANTOM literal; it closes on the next quote character and erases
everything in between, a real `sorry` included. The scan then missed the
leak it exists to catch.

The strip is therefore ONE pass, left to right: at each position, a
comment marker opens a comment, a quote opens a literal, anything else is
code. A quote inside a comment is never a quote, and a comment marker
inside a literal is never a comment -- the two are decided by POSITION,
not by a fixed order of removals.

A bare `r"..."` is ambiguous between a Python raw string and a Rust raw
string. It follows Python's escape-aware quote handling so an escaped quote
cannot hide later code; Rust raw strings with hashes (`r#"..."#`) are
recognized explicitly. A Lean block comment is read at DEPTH (`/-` opens,
`-/` closes): the inner closing of `/- a /- b -/ sorry -/` closes the inner
block, not the outer one, so a `sorry` that is genuinely inside a nested
comment stays hidden and is not mistaken for a placeholder. An unclosed
string or block comment leaves the remainder visible to the placeholder
scan: malformed source must not hide a real `sorry`.
"""
from __future__ import annotations

import keyword
import re

# The markers a student cell announces itself with, read on the RAW source.
TODO_MARKER_RE = re.compile(
    r"(TODO[_ ]étudiant|TODO[_ ]etudiant|TODO[_ ]student|à compléter|a completer)", re.I
)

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

# The Python string prefixes: `f'...'`, `r"..."`, `b'...'`, `u"..."` and their
# two-letter combinations. An apostrophe right after one of them opens a
# literal; an apostrophe right after any other identifier is the Lean prime
# of a name (`n'`), not a quote.
_PY_STRING_PREFIXES = frozenset(
    {"f", "r", "b", "u", "rb", "fr", "br", "rf"}
)

# Rust raw strings with one or more hashes (`r#"..."#`, `r##"..."##`).
# Bare `r"..."` is ambiguous with Python raw strings, so it falls through to
# the escape-aware ordinary-string scanner instead.
_RUST_RAW_RE = re.compile(r'r(#+)"')


def _is_word_char(ch: str) -> bool:
    return ch.isalnum() or ch == "_"


def _apostrophe_is_prime(src: str, i: int) -> bool:
    """Whether the apostrophe at `i` is the prime of an identifier (`n'`).

    Lean names carry a prime (`n'`, `k₁'`); it is not a quote. Two
    exceptions, both Python: the string prefix, where the apostrophe DOES
    open a literal (`f'{x}'`), and the keyword, where the apostrophe opens
    a literal too (`return'x'`).
    """
    j = i - 1
    while j >= 0 and _is_word_char(src[j]):
        j -= 1
    ident = src[j + 1:i].lower()
    if not ident:
        return False
    if ident in _PY_STRING_PREFIXES or keyword.iskeyword(ident):
        return False
    return True


def _strip_literals_and_comments(src: str) -> str:
    """The source without its comments and its string literals.

    One left-to-right pass: a comment marker opens a comment, a quote opens
    a literal, anything else is code. The two kinds are recognised by
    POSITION -- a quote inside a comment is a quote of the comment, and a
    comment marker inside a literal belongs to the literal.

    A Lean block comment nests: `/-` opens one, `-/` closes the innermost
    one, and the block only ends when the depth returns to zero. The C# block
    comment (`/* ... */`) does not nest, so it keeps closing on the first
    `*/`.
    """
    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        # --- comments, read before the quotes -----------------------------
        if ch == "/" and nxt == "*":  # C# block comment
            j = src.find("*/", i + 2)
            if j < 0:
                out.append(src[i:])
                break
            i = j + 2
            out.append(" ")
            continue
        if ch == "/" and nxt == "-":  # Lean block comment, nested ones read
            j, depth = i + 2, 1
            while j < n and depth:
                if src[j] == "/" and src[j + 1:j + 2] == "-":
                    depth += 1
                    j += 2
                    continue
                if src[j] == "-" and src[j + 1:j + 2] == "/":
                    depth -= 1
                    j += 2
                    continue
                j += 1
            if depth:
                out.append(src[i:])
                break
            i = j
            out.append(" ")
            continue
        if ch == "-" and nxt == "-":  # Lean line comment
            j = src.find("\n", i)
            i = n if j < 0 else j
            out.append(" ")
            continue
        if ch == "/" and nxt == "/":  # C# line comment
            j = src.find("\n", i)
            i = n if j < 0 else j
            out.append(" ")
            continue
        if ch == "#":  # Python line comment
            j = src.find("\n", i)
            i = n if j < 0 else j
            out.append(" ")
            continue

        # --- literals ------------------------------------------------------
        if ch == '"' and src[i:i + 3] == '"""':  # triple-quoted
            j = src.find('"""', i + 3)
            if j < 0:
                out.append(src[i:])
                break
            i = j + 3
            out.append(" ")
            continue
        if ch == "'" and src[i:i + 3] == "'''":  # triple-quoted
            j = src.find("'''", i + 3)
            if j < 0:
                out.append(src[i:])
                break
            i = j + 3
            out.append(" ")
            continue
        if ch == "@" and nxt == '"':  # C# verbatim string, "" escapes a quote
            j = i + 2
            while j < n:
                if src[j] == '"':
                    if src[j + 1:j + 2] == '"':
                        j += 2
                        continue
                    break
                j += 1
            if j >= n:
                out.append(src[i:])
                break
            i = j + 1
            out.append(" ")
            continue
        if ch == "r":  # Rust raw string with one or more hashes
            m = _RUST_RAW_RE.match(src, i)
            if m:
                hashes = m.group(1)
                j = src.find('"' + hashes, m.end())
                if j < 0:
                    out.append(src[i:])
                    break
                i = j + len(hashes) + 1
                out.append(" ")
                continue
        if ch == '"':  # simple string, backslash escapes a quote
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    break
                j += 1
            if j >= n:
                out.append(src[i:])
                break
            i = j + 1
            out.append(" ")
            continue
        if ch == "'" and not _apostrophe_is_prime(src, i):  # simple string
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == "'":
                    break
                j += 1
            if j >= n:
                out.append(src[i:])
                break
            i = j + 1
            out.append(" ")
            continue
        if ch == "`":  # C# raw string
            j = src.find("`", i + 1)
            if j < 0:
                out.append(src[i:])
                break
            i = j + 1
            out.append(" ")
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def code_only(src: str) -> str:
    """The source without its string literals and its comments -- the part
    where a `sorry` can only be a placeholder.

    The strip is a single pass that reads the comments and the literals in
    the order the source presents them (#34815): a quote inside a comment
    never opens a literal, and a comment marker inside a literal never
    opens a comment.
    """
    return _strip_literals_and_comments(src)


def is_exercise_stub(src: str) -> bool:
    """Whether a code cell is a student exercise stub to complete."""
    if TODO_MARKER_RE.search(src):
        return True
    return bool(SORRY_PLACEHOLDER_RE.search(code_only(src)))
