"""Jetons d'un code Python, f-strings découpées quelle que soit la version de Python (#35372)."""
from __future__ import annotations

import io
import re
import tokenize
from collections.abc import Iterator

Token = tuple[int, str, int, int]  # type, texte, début et fin dans le code
_FSTRING = re.compile(r"(?:f|rf|fr)('''|\"\"\"|'|\")", re.I)


def code_tokens(src: str) -> Iterator[Token]:
    """Jetons de ``src``, dans l'ordre.

    Depuis Python 3.12, `tokenize` sépare les textes et les expressions d'une
    f-string. Avant, elle n'est qu'un seul jeton : une variable y passerait pour
    un mot à traduire. Elle est alors découpée ici.
    """
    starts = [0]
    for line in src.split("\n"):
        starts.append(starts[-1] + len(line) + 1)
    for t in tokenize.generate_tokens(io.StringIO(src).readline):
        begin, end = (starts[row - 1] + col for row, col in (t.start, t.end))
        opening = _FSTRING.match(t.string) if t.type == tokenize.STRING else None
        if opening:
            yield from _texts(src, begin + opening.end(), end - len(opening[1]))
        else:
            yield t.type, t.string, begin, end


def _texts(src: str, at: int, end: int, spec: bool = False) -> Iterator[Token]:
    """Textes d'une f-string et jetons de ses expressions ; un format, « :>10 », s'arrête à son accolade."""
    begin = at
    while at < end and not (spec and src[at] == "}"):
        if not spec and src[at:at + 2] in ("{{", "}}"):
            at += 2
        elif src.startswith("\\N{", at):  # un caractère nommé, « \N{DEGREE SIGN} »
            at = src.index("}", at) + 1
        elif src[at] == "{":
            if at > begin:
                yield tokenize.STRING, src[begin:at], begin, at
            at = begin = yield from _expression(src, at + 1, end)
        else:
            at += 1
    if at > begin:
        yield tokenize.STRING, src[begin:at], begin, at
    return at


def _expression(src: str, at: int, end: int) -> Iterator[Token]:
    """Jetons d'une expression entre accolades ; rend la place qui suit l'accolade fermante."""
    begin, depth = at, 0
    while at < end:
        char = src[at]
        if char in "'\"":  # avant Python 3.12, un texte cité ici n'a pas de barre oblique inverse
            quote = char * 3 if src.startswith(char * 3, at) else char
            at = src.index(quote, at + len(quote)) + len(quote)
            continue
        if not depth and (char in "}:" or char == "!" and src[at + 1] != "="):
            break
        depth += (char in "([{") - (char in ")]}")
        at += 1
    for kind, text, a, b in code_tokens(f"({src[begin:at]})"):  # les parenthèses admettent un saut de ligne
        if kind in (tokenize.NAME, tokenize.STRING):
            yield kind, text, begin + a - 1, begin + b - 1
    while src[at] not in ":}":  # une conversion, « !r »
        at += 1
    if src[at] == ":":
        at = yield from _texts(src, at + 1, end, spec=True)
    return at + 1
