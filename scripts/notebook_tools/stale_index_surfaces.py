#!/usr/bin/env python3
"""Surfaces Markdown de l'organe de reecriture des index affiches (#35635).

Module **pur** : ni reseau, ni disque, ni horloge, ni journal. Il porte ce
qui ressemble a du markdown -- motifs, zones protegees, titres, cellules de
tableau, blocs de code -- afin que l'organe de reecriture
(`reparation/fix_stale_index_labels.py`) garde la decision et reste sous le plafond de
taille des scripts neufs.

Le contrat des surfaces :

- une **surface** est l'endroit ou un index affiche se lit (titre, libelle
  de lien, cellule de tableau, etiquette en gras) ;
- une **zone protegee** est l'endroit ou un index (ou une ancre) est une
  donnee : code en ligne, bloc de code, cible de lien, commentaire HTML,
  URL, fragment garde ;
- une **fence** ne se ferme que sur le meme caractere, avec une longueur au
  moins egale a celle de l'ouverture (regle CommonMark).
"""
from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import PurePosixPath
from typing import Sequence

#: Lien markdown vers un carnet (meme forme que l'organe de mesure).
LINK_RE = re.compile(
    r"\[(?P<label>[^\[\]\n]*)\]\(<?(?P<target>[^()<>\s]+\.ipynb)(?=[#?)>\s])",
    re.IGNORECASE,
)

#: Zone de code delimitee par des accents graves ou des tildes.
FENCE_RE = re.compile(r"^\s{0,3}(?P<fence>```+|~~~+)")

#: URL : son fragment est une ancre DISTANTE, jamais une ancre locale.
URL_RE = re.compile(r"(?P<url>[A-Za-z][A-Za-z0-9+.-]*://\S+)")

#: Code en ligne : la zone est protegee (un index y est une donnee).
INLINE_CODE_RE = re.compile(r"(?P<ticks>`+)(?P<code>.+?)(?P=ticks)")

#: Cible d'un lien markdown : zone protegee pour l'INDEX (un nom de fichier
#: n'est pas un index), mais ouverte a la reecriture d'ANCRE.
LINK_TARGET_RE = re.compile(r"\]\((?P<target>[^)\n]*)\)")

#: Commentaire HTML : ouverture, et ses deux fermetures. La forme ``--!>``
#: est la fermeture TOLEREE par les navigateurs (etat « comment end bang » de
#: la specification HTML) : une expression reguliere qui ne connait que
#: ``-->`` laisse passer ce commentaire et protege mal son contenu.
HTML_COMMENT_OPEN = "<!--"
HTML_COMMENT_CLOSES = ("-->", "--!>")

#: Definition de reference markdown : son URL est protegee.
REF_DEF_RE = re.compile(r"^\s{0,3}\[[^\]]+\]:\s*(?P<url>\S+)")

#: Ligne de tableau markdown.
TABLE_RE = re.compile(r"^\s*\|.*$")

#: Etiquette en gras en tete de ligne : ``**4.2** — [4.2 — ...](...)``.
BOLD_LABEL_RE = re.compile(
    r"^(?P<pre>\s*(?:[-*+]\s+|\d+[.)]\s+)?)\*\*(?P<token>[^*\n]+)\*\*(?P<rest>.*)$"
)

#: Ancre markdown : ``#autour-de-41``.
ANCHOR_RE = re.compile(r"#(?P<slug>[A-Za-z0-9_.-]+)")


@dataclass
class Context:
    """Tout ce dont la reecriture a besoin, une fois le registre lu."""

    mapping: dict[str, str]
    pattern: re.Pattern[str]
    surfaces: frozenset[str]
    keep: tuple[str, ...]
    renamed_targets: frozenset[str]


# ---------------------------------------------------------------------------
# Blocs de code
# ---------------------------------------------------------------------------


class FenceTracker:
    """Etat du bloc de code Markdown en cours.

    Une fence s'ouvre sur ``` ou sur ~~~ ; elle ne se ferme que sur la MEME
    caractere, avec une longueur au moins egale a celle de l'ouverture
    (regle CommonMark). Une ligne ``` ne ferme donc pas une fence ~~~
    ouverte, et une fence de quatre accents n'en ferme pas une de trois.
    """

    def __init__(self) -> None:
        self.char: str | None = None
        self.length: int = 0

    def consume(self, body: str) -> bool:
        """Traite une ligne ; rend True si elle appartient a un bloc de code."""
        if self.char is None:
            match = FENCE_RE.match(body)
            if match:
                fence = match.group("fence")
                self.char = fence[0]
                self.length = len(fence)
                return True
            return False
        closing = re.match(
            r"^\s{0,3}%s{%d,}\s*$" % (re.escape(self.char), self.length), body
        )
        if closing:
            self.char = None
            self.length = 0
        return True


# ---------------------------------------------------------------------------
# Analyse d'une ligne
# ---------------------------------------------------------------------------


def overlaps(span: tuple[int, int], ranges: Sequence[tuple[int, int]]) -> bool:
    start, end = span
    for low, high in ranges:
        if start < high and low < end:
            return True
    return False


def html_comment_spans(body: str) -> list[tuple[int, int]]:
    """Portees des commentaires HTML d'une ligne.

    Un commentaire ouvert sans fermeture protege jusqu'a la fin de la ligne :
    le reste de la ligne est encore du commentaire. Les deux fermetures sont
    reconnues (``-->`` et ``--!>``).
    """
    spans: list[tuple[int, int]] = []
    start = body.find(HTML_COMMENT_OPEN)
    while start != -1:
        ends = [
            body.find(close, start + len(HTML_COMMENT_OPEN))
            for close in HTML_COMMENT_CLOSES
        ]
        found = [
            end + len(close)
            for end, close in zip(ends, HTML_COMMENT_CLOSES)
            if end != -1
        ]
        end = min(found) if found else len(body)
        spans.append((start, end))
        start = body.find(HTML_COMMENT_OPEN, end)
    return spans


def hard_protected(body: str, ctx: Context) -> list[tuple[int, int]]:
    """Zones ou rien ne se reecrit : code, commentaire, reference, fragment garde."""
    ranges: list[tuple[int, int]] = []
    for match in INLINE_CODE_RE.finditer(body):
        ranges.append((match.start(), match.end()))
    ranges.extend(html_comment_spans(body))
    match = REF_DEF_RE.match(body)
    if match:
        ranges.append((match.start("url"), match.end("url")))
    for fragment in ctx.keep:
        start = body.find(fragment)
        while start != -1:
            ranges.append((start, start + len(fragment)))
            start = body.find(fragment, start + 1)
    return ranges


def anchor_protected(body: str, ctx: Context) -> list[tuple[int, int]]:
    """Zones ou une ANCRE ne se reecrit pas.

    Le code en ligne, le commentaire HTML et les fragments gardes sont des
    donnees, pas des liens. La cible d'un lien markdown reste ouverte : c'est
    elle que l'ancre renommee doit atteindre. Les URL sontprotegees aussi :
    leur fragment est une ancre distante.
    """
    ranges: list[tuple[int, int]] = []
    for match in INLINE_CODE_RE.finditer(body):
        ranges.append((match.start(), match.end()))
    ranges.extend(html_comment_spans(body))
    for match in URL_RE.finditer(body):
        ranges.append((match.start("url"), match.end("url")))
    for fragment in ctx.keep:
        start = body.find(fragment)
        while start != -1:
            ranges.append((start, start + len(fragment)))
            start = body.find(fragment, start + 1)
    return ranges


def soft_protected(body: str, ctx: Context) -> list[tuple[int, int]]:
    """Zones protegees pour l'INDEX seulement.

    La cible d'un lien y est toujours (un nom de fichier n'est pas un index).
    Le LIBELLE d'un lien vers un carnet NON renomme y est aussi : son index
    est celui de sa cible, il est a jour.
    """
    ranges: list[tuple[int, int]] = []
    for match in LINK_TARGET_RE.finditer(body):
        ranges.append((match.start("target"), match.end("target")))
    for match in LINK_RE.finditer(body):
        if PurePosixPath(match.group("target")).name not in ctx.renamed_targets:
            ranges.append((match.start("label"), match.end("label")))
    return ranges


def heading_span(body: str) -> tuple[int, int, str] | None:
    """Portee du texte d'un titre ATX, et son texte."""
    match = re.match(r"^(?P<indent>\s{0,3})(?P<hashes>#{1,6})(?P<rest>\s.*)$", body)
    if not match:
        return None
    rest = match.group("rest")
    text = rest.strip()
    closing = re.search(r"\s+#+$", text)
    if closing:
        text = text[: closing.start()].rstrip()
    start = match.start("rest") + (len(rest) - len(rest.lstrip()))
    return start, start + len(text), text


def table_cell_spans(body: str) -> list[tuple[int, int]]:
    """Portees des contenus de cellules d'une ligne de tableau."""
    pipes = [match.start() for match in re.finditer(r"(?<!\\)\|", body)]
    if len(pipes) < 2:
        return []
    spans: list[tuple[int, int]] = []
    for left, right in zip(pipes, pipes[1:]):
        start, end = left + 1, right
        while start < end and body[start] == " ":
            start += 1
        while end > start and body[end - 1] == " ":
            end -= 1
        spans.append((start, end))
    return spans


def is_index_cell(text: str, mapping: dict[str, str]) -> bool:
    """La cellule ne porte-t-elle qu'un index ancien ?"""
    stripped = text.strip().strip("*").strip("`").strip()
    return stripped in mapping


def surface_spans(body: str, ctx: Context) -> list[tuple[int, int, str]]:
    """Portees par surface : titre, libelle de lien, cellule de table, gras."""
    spans: list[tuple[int, int, str]] = []
    heading = heading_span(body)
    if heading:
        spans.append((heading[0], heading[1], "heading"))
    for match in LINK_RE.finditer(body):
        if PurePosixPath(match.group("target")).name in ctx.renamed_targets:
            spans.append((match.start("label"), match.end("label"), "link"))
    if TABLE_RE.match(body):
        for start, end in table_cell_spans(body):
            if is_index_cell(body[start:end], ctx.mapping):
                spans.append((start, end, "cell"))
    bold = BOLD_LABEL_RE.match(body)
    if bold:
        spans.append((bold.start("token"), bold.end("token"), "bold"))
    return spans


def surface_of(span: tuple[int, int], spans: Sequence[tuple[int, int, str]]) -> str | None:
    """Surface la plus etroite qui contient la portee."""
    best: str | None = None
    best_width = None
    for start, end, surface in spans:
        if start <= span[0] and span[1] <= end:
            width = end - start
            if best_width is None or width < best_width:
                best, best_width = surface, width
    return best


