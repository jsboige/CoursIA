"""Comparison of two stylesheet versions with their comments set aside.

Split out of quarto_render_scope.py (#34510), which had crossed the 800-line
ceiling: that script asks one question here -- does this stylesheet differ
between base and head ONLY inside ``/* ... */`` comments? -- and the scanner
that answers it stands on its own.

A comment cannot change a rendered byte, so such a delta does not justify the
full render of the site (measured on #34103: a one-line comment in
``styles.css`` killed the Quarto control at 137). Any doubt -- an unreadable
side, an unbalanced comment or string -- answers "no" and keeps the full
render.
"""
from __future__ import annotations

import subprocess


def _read_text_at_ref(ref: str, path: str) -> str | None:
    """The content of `path` at `ref`, or None if it cannot be read.

    None means "unknown", and every caller treats it as a difference it must
    not interpret: an unreadable file falls back to the conservative answer.
    """
    try:
        r = subprocess.run(["git", "-c", "core.quotePath=false", "show",
                            ref + ":" + path],
                           capture_output=True, encoding="utf-8", check=True)
    except (subprocess.CalledProcessError, OSError):
        return None
    return r.stdout


def _scan_css(text: str, comment_replacement: str) -> str | None:
    """One left-to-right pass over `text`: quoted strings are copied verbatim
    (backslash escapes included), each `/* ... */` comment is replaced by
    `comment_replacement`, everything else is copied as-is.

    Returns None on any unbalanced construct -- unterminated comment, stray
    `*/`, or unterminated string -- so the caller keeps the conservative full
    render instead of guessing. Recognising strings first matters: a `/*`
    inside a string is content, not a comment opener, and an escaped quote
    must not end the string early.
    """
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch in "\"'":
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == ch:
                    break
                j += 1
            if j >= n:
                return None
            out.append(text[i:j + 1])
            i = j + 1
        elif text.startswith("/*", i):
            end = text.find("*/", i + 2)
            if end < 0:
                return None
            out.append(comment_replacement)
            i = end + 2
        elif text.startswith("*/", i):
            return None
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_css_comments(text: str) -> str | None:
    """`text` with every `/* ... */` comment removed, or None if the comment
    structure is unbalanced.

    Only comments are removed, and only real ones: comment markers inside
    quoted strings are content. An unterminated `/*`, a stray `*/`, or an
    unterminated string returns None rather than a guess.
    """
    return _scan_css(text, "")


def _css_canonical(text: str) -> str:
    """Whitespace-collapsed form of `text` for the comment-only comparison.

    Whitespace runs outside quoted strings collapse to a single space, so a
    comment added on its own line (leaving a blank line behind) still reads
    as inert; quoted strings are kept byte-for-byte, so a change inside one
    still reads as a difference. Strings are recognised with escape handling,
    so an escaped quote does not end a string early.
    """
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch in "\"'":
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == ch:
                    break
                j += 1
            out.append(text[i:j + 1] if j < n else text[i:])
            i = j + 1 if j < n else n
        elif ch.isspace():
            while i < n and text[i].isspace():
                i += 1
            out.append(" ")
        else:
            out.append(ch)
            i += 1
    return "".join(out).strip()


def css_texts_differ_only_in_comments(base_text: str, head_text: str) -> bool:
    """True when two stylesheet texts are identical once their comments are
    removed. Unbalanced comments or strings on either side return False.

    Each comment is replaced by a single space (not by nothing), so a
    comment wedged between two tokens -- `.a/* n */b` versus `.ab` -- still
    reads as a difference: removing it would join the tokens into a new
    selector. A comment edited in place leaves the same space on both sides
    and still reads as inert.
    """
    base = _scan_css(base_text, " ")
    head = _scan_css(head_text, " ")
    if base is None or head is None:
        return False
    return _css_canonical(base) == _css_canonical(head)


def css_change_is_comment_only(base: str, head: str, path: str) -> bool:
    """True when `path` differs between base and head ONLY inside CSS
    comments. Any failure to read either side returns False, so the caller
    keeps the conservative full render."""
    texts = []
    for ref in (base, head):
        text = _read_text_at_ref(ref, path)
        if text is None:
            return False
        texts.append(text)
    return css_texts_differ_only_in_comments(texts[0], texts[1])
