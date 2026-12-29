#!/usr/bin/env python3
"""Index affiche perime : reecrit l'ancien index vers l'index canonique (#35635).

Un renommage de serie change le NOM du carnet, pas ce que le lecteur voit :
titres, libelles de liens, cellules de table et ancres continuent de porter
l'ancien index (``4.1`` pour un carnet devenu ``CV-01-...``). L'organe de
mesure (`check_stale_index_labels.py`) compte les liens concernes ; celui-ci
les reecrit, et couvre aussi les titres, les cellules de table et la prose.

La source de verite est le REGISTRE des renommages
(`docs/reference/rename-ledger.d/`) : aucune table d'index n'est ecrite a la
main ici, une table ecrite a la main derive au prochain renommage.

Portee :

- le MARKDOWN seulement : prose des README et cellules markdown des carnets ;
- les cellules de CODE et leurs sorties ne sont jamais touchees. L'ecriture
  est chirurgicale : seuls les litteraux JSON modifies sont reecrits, le reste
  du carnet reste byte-identique (une reecriture globale changerait la mise
  en forme du JSON et ecraserait des sorties) ;
- une chaine de CODE qui porte un index exige une RE-EXECUTION (regle C.2) :
  elle n'est pas du ressort de cet organe.

Echec ferme : un ancien index qui designe deux index canoniques differents
(dans la famille ou dans le registre entier) n'est jamais reecrit.

Usage :

    python scripts/notebook_tools/fix_stale_index_labels.py \\
        --family MyIA.AI.Notebooks/ML/Vision \\
        --family MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision \\
        --target MyIA.AI.Notebooks/ML/Vision --prose

    python scripts/notebook_tools/fix_stale_index_labels.py ... --apply
"""
from __future__ import annotations

import argparse
import json
import json.decoder
import re
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_stale_index_labels import (  # noqa: E402
    LEDGER_DIR,
    new_index_of,
    old_index_of,
)

ROOT = Path(__file__).resolve().parents[2]

#: Surfaces reecrites par defaut. ``prose`` est optionnelle : le texte libre
#: est le seul endroit ou un nombre a deux points peut designer autre chose
#: qu'un carnet.
SURFACES_DEFAULT = ("heading", "link", "cell", "bold", "anchor")

#: Dossiers ou la reecriture n'a pas de sens (dependances, artefacts).
SKIP_DIRS = {".git", ".tmp", ".lake", "node_modules", "dist", "build", "site", "__pycache__"}

#: Lien markdown vers un carnet (meme forme que l'organe de mesure).
LINK_RE = re.compile(
    r"\[(?P<label>[^\[\]\n]*)\]\(<?(?P<target>[^()<>\s]+\.ipynb)(?=[#?)>\s])",
    re.IGNORECASE,
)

#: Zone de code delimitee par des accents graves ou des tildes.
FENCE_RE = re.compile(r"^\s{0,3}(?P<fence>```+|~~~+)")

#: Code en ligne : la zone est protegee (un index y est une donnee).
INLINE_CODE_RE = re.compile(r"(?P<ticks>`+)(?P<code>.+?)(?P=ticks)")

#: Cible d'un lien markdown : zone protegee pour l'INDEX (un nom de fichier
#: n'est pas un index), mais ouverte a la reecriture d'ANCRE.
LINK_TARGET_RE = re.compile(r"\]\((?P<target>[^)\n]*)\)")

#: Commentaire HTML.
HTML_COMMENT_RE = re.compile(r"<!--.*?-->")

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


@dataclass(frozen=True)
class Pair:
    """Une ligne du registre des renommages."""

    old: str
    new: str
    source: str


@dataclass(frozen=True)
class Change:
    """Une reecriture proposee ou appliquee."""

    path: str
    location: str
    surface: str
    old: str
    new: str
    excerpt: str


@dataclass
class Context:
    """Tout ce dont la reecriture a besoin, une fois le registre lu."""

    mapping: dict[str, str]
    pattern: re.Pattern[str]
    surfaces: frozenset[str]
    keep: tuple[str, ...]
    renamed_targets: frozenset[str]


# ---------------------------------------------------------------------------
# Registre et famille
# ---------------------------------------------------------------------------


def ledger_pairs(ledger_dir: Path = LEDGER_DIR) -> list[Pair]:
    """Lit le registre des renommages (TSV ``ancien``/``nouveau``)."""
    pairs: list[Pair] = []
    if not ledger_dir.is_dir():
        return pairs
    for tsv in sorted(ledger_dir.glob("*.tsv")):
        try:
            lines = tsv.read_text(encoding="utf-8").splitlines()
        except (OSError, UnicodeDecodeError):
            continue
        if not lines:
            continue
        if lines[0].split("\t")[:2] != ["ancien", "nouveau"]:
            continue
        for line in lines[1:]:
            parts = line.split("\t")
            if len(parts) < 2 or not parts[0] or not parts[1]:
                continue
            pairs.append(Pair(parts[0], parts[1], tsv.name))
    return pairs


def family_mapping(
    pairs: Sequence[Pair], prefixes: Sequence[str] = ()
) -> tuple[dict[str, str], list[str]]:
    """Rend ``ancien index -> index canonique`` pour la famille demandee.

    La famille est l'ensemble des paires du registre dont l'ancien OU le
    nouveau chemin est sous l'un des prefixes de dossier donnes. Sans prefixe,
    tout le registre est candidat.

    Un ancien index qui designe deux index canoniques differents est
    AMBIGU : il est retire du dictionnaire (echec ferme) et signale.
    """
    mapping: dict[str, str] = {}
    ambiguous: set[str] = set()
    for pair in pairs:
        old_dir = PurePosixPath(pair.old).parent.as_posix()
        new_dir = PurePosixPath(pair.new).parent.as_posix()
        if prefixes and not any(
            old_dir.startswith(prefix) or new_dir.startswith(prefix) for prefix in prefixes
        ):
            continue
        old_index = old_index_of(PurePosixPath(pair.old).name)
        new_index = new_index_of(PurePosixPath(pair.new).name)
        if not old_index or not new_index or old_index == new_index:
            continue
        if old_index in mapping and mapping[old_index] != new_index:
            ambiguous.add(old_index)
        mapping.setdefault(old_index, new_index)
    for key in ambiguous:
        mapping.pop(key, None)
    return mapping, sorted(ambiguous)


def renamed_basenames(pairs: Sequence[Pair]) -> frozenset[str]:
    """Noms de carnets renommes connus du registre (cible de lien)."""
    return frozenset(PurePosixPath(pair.new).name for pair in pairs)


def build_pattern(mapping: dict[str, str]) -> re.Pattern[str]:
    """Motif des anciens index, frontiere stricte.

    ``4.5`` ne designe pas ``4.5b`` ni ``4.5.1`` ni ``4.5-Suivi`` : le motif
    rejette une lettre, un chiffre derriere un point, et un nom de fichier.
    """
    if not mapping:
        return re.compile(r"(?!x)x")
    tokens = sorted(mapping, key=len, reverse=True)
    alternation = "|".join(re.escape(token) for token in tokens)
    return re.compile(
        r"(?<![\w.\-])(?:%s)(?![\w])(?!\.?\d)(?!-[\w])" % alternation
    )


# ---------------------------------------------------------------------------
# Ancres
# ---------------------------------------------------------------------------


def github_slug(title: str) -> str:
    """Ancre GitHub approximative d'un titre de titre Markdown.

    Minuscules, ponctuation retiree, chaque espace devient un tiret. Les
    ancres non ASCII sont ecartees par l'appelant (URL encodees).
    """
    text = title.strip().lower()
    text = re.sub(r"[^\w\s-]", "", text, flags=re.UNICODE)
    return re.sub(r"\s", "-", text)


def build_slug_map(slug_pairs: Sequence[tuple[str, str]]) -> dict[str, str]:
    """Rend ``ancienne ancre -> nouvelle ancre`` pour les titres reecrits."""
    mapping: dict[str, str] = {}
    ambiguous: set[str] = set()
    for old_title, new_title in slug_pairs:
        old_slug = github_slug(old_title)
        new_slug = github_slug(new_title)
        if not old_slug or old_slug == new_slug:
            continue
        if not old_slug.isascii() or not new_slug.isascii():
            continue
        if old_slug in mapping and mapping[old_slug] != new_slug:
            ambiguous.add(old_slug)
        mapping.setdefault(old_slug, new_slug)
    for key in ambiguous:
        mapping.pop(key, None)
    return mapping


# ---------------------------------------------------------------------------
# Analyse d'une ligne
# ---------------------------------------------------------------------------


def _overlaps(span: tuple[int, int], ranges: Sequence[tuple[int, int]]) -> bool:
    start, end = span
    for low, high in ranges:
        if start < high and low < end:
            return True
    return False


def _hard_protected(body: str, ctx: Context) -> list[tuple[int, int]]:
    """Zones ou rien ne se reecrit : code, commentaire, reference, fragment garde."""
    ranges: list[tuple[int, int]] = []
    for match in INLINE_CODE_RE.finditer(body):
        ranges.append((match.start(), match.end()))
    for match in HTML_COMMENT_RE.finditer(body):
        ranges.append((match.start(), match.end()))
    match = REF_DEF_RE.match(body)
    if match:
        ranges.append((match.start("url"), match.end("url")))
    for fragment in ctx.keep:
        start = body.find(fragment)
        while start != -1:
            ranges.append((start, start + len(fragment)))
            start = body.find(fragment, start + 1)
    return ranges


def _soft_protected(body: str, ctx: Context) -> list[tuple[int, int]]:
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


def _heading_span(body: str) -> tuple[int, int, str] | None:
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


def _table_cell_spans(body: str) -> list[tuple[int, int]]:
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


def _is_index_cell(text: str, mapping: dict[str, str]) -> bool:
    """La cellule ne porte-t-elle qu'un index ancien ?"""
    stripped = text.strip().strip("*").strip("`").strip()
    return stripped in mapping


def _surface_spans(body: str, ctx: Context) -> list[tuple[int, int, str]]:
    """Portees par surface : titre, libelle de lien, cellule de table, gras."""
    spans: list[tuple[int, int, str]] = []
    heading = _heading_span(body)
    if heading:
        spans.append((heading[0], heading[1], "heading"))
    for match in LINK_RE.finditer(body):
        if PurePosixPath(match.group("target")).name in ctx.renamed_targets:
            spans.append((match.start("label"), match.end("label"), "link"))
    if TABLE_RE.match(body):
        for start, end in _table_cell_spans(body):
            if _is_index_cell(body[start:end], ctx.mapping):
                spans.append((start, end, "cell"))
    bold = BOLD_LABEL_RE.match(body)
    if bold:
        spans.append((bold.start("token"), bold.end("token"), "bold"))
    return spans


def _surface_of(span: tuple[int, int], spans: Sequence[tuple[int, int, str]]) -> str | None:
    """Surface la plus etroite qui contient la portee."""
    best: str | None = None
    best_width = None
    for start, end, surface in spans:
        if start <= span[0] and span[1] <= end:
            width = end - start
            if best_width is None or width < best_width:
                best, best_width = surface, width
    return best


def _rewrite_line(body: str, ctx: Context) -> tuple[str, list[tuple[str, str, str]]]:
    """Reecrit les index d'une ligne ; rend (ligne, [(surface, ancien, nouveau)])."""
    protected = _hard_protected(body, ctx) + _soft_protected(body, ctx)
    spans = _surface_spans(body, ctx)
    pieces: list[str] = []
    changes: list[tuple[str, str, str]] = []
    last = 0
    for match in ctx.pattern.finditer(body):
        if _overlaps(match.span(), protected):
            continue
        surface = _surface_of(match.span(), spans)
        if surface is None:
            if "prose" not in ctx.surfaces:
                continue
            surface = "prose"
        elif surface not in ctx.surfaces:
            continue
        old = match.group(0)
        new = ctx.mapping[old]
        pieces.append(body[last : match.start()])
        pieces.append(new)
        last = match.end()
        changes.append((surface, old, new))
    pieces.append(body[last:])
    return "".join(pieces), changes


def _rewrite_anchors(body: str, slug_map: dict[str, str]) -> tuple[str, list[tuple[str, str, str]]]:
    """Reecrit les ancres selon la table des ancres."""
    if not slug_map:
        return body, []
    pieces: list[str] = []
    changes: list[tuple[str, str, str]] = []
    last = 0
    for match in ANCHOR_RE.finditer(body):
        new_slug = slug_map.get(match.group("slug"))
        if not new_slug:
            continue
        pieces.append(body[last : match.start()])
        pieces.append("#" + new_slug)
        last = match.end()
        changes.append(("anchor", "#" + match.group("slug"), "#" + new_slug))
    pieces.append(body[last:])
    return "".join(pieces), changes


def _rewrite_anchor_labels(body: str, ctx: Context) -> tuple[str, list[tuple[str, str, str]]]:
    """Reecrit l'index porte par le libelle d'un lien d'ancre interne."""
    pieces: list[str] = []
    changes: list[tuple[str, str, str]] = []
    last = 0
    for match in re.finditer(r"\[(?P<label>[^\[\]\n]*)\]\((?P<target>[^)\n]*#[^)\n]*)\)", body):
        label = match.group("label")
        start, end = match.start("label"), match.end("label")
        if _overlaps((start, end), _hard_protected(body, ctx)):
            continue
        for token in ctx.pattern.finditer(label):
            old = token.group(0)
            new = ctx.mapping[old]
            pieces.append(body[last : start + token.start()])
            pieces.append(new)
            last = start + token.end()
            changes.append(("anchor", old, new))
            start = last
    pieces.append(body[last:])
    return "".join(pieces), changes


def rewrite_text(
    text: str,
    ctx: Context,
    path: str = "",
    location_prefix: str = "",
) -> tuple[str, list[Change], list[tuple[str, str]]]:
    """Reecrit les index d'un document Markdown ; rend (texte, changements, ancres)."""
    lines = text.splitlines(keepends=True)
    new_lines: list[str] = []
    changes: list[Change] = []
    slug_pairs: list[tuple[str, str]] = []
    fence: str | None = None
    for number, line in enumerate(lines, start=1):
        body = line.rstrip("\r\n")
        ending = line[len(body) :]
        fence_match = FENCE_RE.match(body)
        if fence_match:
            fence = None if fence is not None else fence_match.group("fence")
            new_lines.append(line)
            continue
        if fence is not None:
            new_lines.append(line)
            continue
        new_body, line_changes = _rewrite_line(body, ctx)
        for surface, old, new in line_changes:
            changes.append(
                Change(
                    path=path,
                    location="%sligne %d" % (location_prefix, number),
                    surface=surface,
                    old=old,
                    new=new,
                    excerpt=body.strip()[:120],
                )
            )
        old_heading = _heading_span(body)
        new_heading = _heading_span(new_body)
        if old_heading and new_heading and old_heading[2] != new_heading[2]:
            slug_pairs.append((old_heading[2], new_heading[2]))
        new_lines.append(new_body + ending)
    return "".join(new_lines), changes, slug_pairs


# ---------------------------------------------------------------------------
# Carnets : reecriture chirurgicale du JSON
# ---------------------------------------------------------------------------


def _skip_ws(text: str, index: int) -> int:
    while index < len(text) and text[index] in " \t\r\n":
        index += 1
    return index


def _skip_value(text: str, index: int) -> int:
    char = text[index]
    if char == '"':
        _, end = json.decoder.scanstring(text, index + 1)
        return end
    if char == "{":
        return _skip_object(text, index)
    if char == "[":
        return _skip_array(text, index)
    end = index
    while end < len(text) and text[end] not in ",}] \t\r\n":
        end += 1
    return end


def _skip_object(text: str, start: int) -> int:
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "}":
            return index + 1
        if text[index] == ",":
            index += 1
            continue
        _, index = json.decoder.scanstring(text, index + 1)
        index = _skip_ws(text, index)
        index = _skip_ws(text, index + 1)
        index = _skip_value(text, index)


def _skip_array(text: str, start: int) -> int:
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "]":
            return index + 1
        if text[index] == ",":
            index += 1
            continue
        index = _skip_value(text, index)


def _object_members(text: str, start: int) -> list[tuple[str, int, int]]:
    """Membres d'un objet JSON : (cle, debut de valeur, fin de valeur)."""
    members: list[tuple[str, int, int]] = []
    index = start + 1
    while True:
        index = _skip_ws(text, index)
        if text[index] == "}":
            return members
        if text[index] == ",":
            index += 1
            continue
        key, index = json.decoder.scanstring(text, index + 1)
        index = _skip_ws(text, index)
        index = _skip_ws(text, index + 1)
        value_start = index
        value_end = _skip_value(text, index)
        members.append((key, value_start, value_end))
        index = value_end


def notebook_source_spans(text: str) -> list[tuple[int, str, tuple[int, int] | None]]:
    """Rend ``(index de cellule, type, portee du tableau source)`` des cellules."""
    cells_span: tuple[int, int] | None = None
    for key, value_start, value_end in _object_members(text, 0):
        if key == "cells":
            cells_span = (value_start, value_end)
            break
    if cells_span is None:
        return []
    spans: list[tuple[int, str, tuple[int, int] | None]] = []
    index = cells_span[0] + 1
    number = 0
    while True:
        index = _skip_ws(text, index)
        if index >= len(text) or text[index] == "]":
            return spans
        if text[index] == ",":
            index += 1
            continue
        object_end = _skip_object(text, index)
        cell_type = ""
        source: tuple[int, int] | None = None
        for key, value_start, value_end in _object_members(text, index):
            if key == "cell_type":
                cell_type, _ = json.decoder.scanstring(text, value_start + 1)
            elif key == "source":
                source = (value_start, value_end)
        spans.append((number, cell_type, source))
        index = object_end
        number += 1


def _array_literals(array_text: str) -> list[tuple[int, int, str]]:
    """Litteraux d'un tableau JSON : (debut, fin, valeur)."""
    spans: list[tuple[int, int, str]] = []
    index = array_text.index("[") + 1
    while True:
        while index < len(array_text) and array_text[index] in " \t\r\n,":
            index += 1
        if index >= len(array_text) or array_text[index] == "]":
            return spans
        value, end = json.decoder.scanstring(array_text, index + 1)
        spans.append((index, end, value))
        index = end


def _encode_literal(value: str, template: str) -> str:
    """Reencode un litteral JSON en gardant l'echappement du fichier."""
    ensure_ascii = "\\u" in template
    return json.dumps(value, ensure_ascii=ensure_ascii)


def _split_like(text: str, original: Sequence[str]) -> list[str]:
    """Redecoupe un texte en lignes qui gardent les fins de ligne d'origine."""
    parts = text.split("\n")
    lines: list[str] = []
    for number, source in enumerate(original):
        piece = parts[number] if number < len(parts) else ""
        if source.endswith("\n"):
            piece += "\n"
        lines.append(piece)
    return lines


def _patch_array(array_text: str, original: Sequence[str], new_lines: Sequence[str]) -> str:
    """Reecrit uniquement les litteraux modifies d'un tableau ``source``."""
    literals = _array_literals(array_text)
    if len(literals) != len(original):
        raise ValueError("tableau source : %d litteraux pour %d lignes" % (len(literals), len(original)))
    pieces: list[str] = []
    last = 0
    for (start, end, value), new in zip(literals, new_lines):
        if value == new:
            continue
        pieces.append(array_text[last:start])
        pieces.append(_encode_literal(new, array_text[start:end]))
        last = end
    pieces.append(array_text[last:])
    return "".join(pieces)


def rewrite_notebook(
    text: str, ctx: Context, path: str = ""
) -> tuple[str, list[Change], list[tuple[str, str]]]:
    """Reecrit les cellules markdown d'un carnet, sans toucher au reste."""
    changes: list[Change] = []
    slug_pairs: list[tuple[str, str]] = []
    patches: list[tuple[int, int, str]] = []
    for number, cell_type, source in notebook_source_spans(text):
        if cell_type != "markdown" or source is None:
            continue
        array_start, array_end = source
        array_text = text[array_start:array_end]
        try:
            lines = json.loads(array_text)
        except json.JSONDecodeError:
            continue
        if not isinstance(lines, list) or not all(isinstance(item, str) for item in lines):
            continue
        prefix = "cellule %d, " % number
        new_source, cell_changes, cell_slugs = rewrite_text(
            "".join(lines), ctx, path, prefix
        )
        slug_pairs.extend(cell_slugs)
        if not cell_changes:
            continue
        changes.extend(cell_changes)
        new_lines = _split_like(new_source, lines)
        patches.append((array_start, array_end, _patch_array(array_text, lines, new_lines)))
    out = text
    for start, end, replacement in sorted(patches, key=lambda item: item[0], reverse=True):
        out = out[:start] + replacement + out[end:]
    return out, changes, slug_pairs


# ---------------------------------------------------------------------------
# Fichiers
# ---------------------------------------------------------------------------


def _decode(raw: bytes) -> tuple[str, str, bool]:
    """Rend (texte, marque de fin de ligne, presence d'un BOM)."""
    has_bom = raw.startswith(b"\xef\xbb\xbf")
    text = raw.decode("utf-8-sig" if has_bom else "utf-8")
    eol = "\r\n" if "\r\n" in text else "\n"
    return text, eol, has_bom


def _encode(text: str, eol: str, has_bom: bool) -> bytes:
    if eol != "\n":
        text = text.replace("\n", eol)
    prefix = b"\xef\xbb\xbf" if has_bom else b""
    return prefix + text.encode("utf-8")


def collect_targets(targets: Sequence[str], root: Path) -> list[Path]:
    """Fichiers markdown et carnets sous les cibles demandees."""
    found: list[Path] = []
    for target in targets or ["."]:
        path = Path(target)
        if not path.is_absolute():
            path = root / path
        if path.is_dir():
            for candidate in sorted(path.rglob("*")):
                if SKIP_DIRS & set(candidate.parts):
                    continue
                if candidate.suffix in (".md", ".ipynb"):
                    found.append(candidate)
        elif path.is_file():
            found.append(path)
    return found


def process(
    paths: Sequence[Path], ctx: Context, root: Path, apply: bool
) -> tuple[list[Change], dict[str, list[Change]]]:
    """Reecrit les fichiers (ou les prepare) ; rend (changements, par fichier)."""
    per_file: dict[str, list[Change]] = {}
    slug_pairs: list[tuple[str, str]] = []
    staged: list[tuple[Path, str, str, bool]] = []
    for path in paths:
        relative = path.relative_to(root).as_posix() if path.is_relative_to(root) else path.as_posix()
        try:
            raw = path.read_bytes()
        except OSError:
            continue
        text, eol, has_bom = _decode(raw)
        if path.suffix == ".ipynb":
            new_text, changes, file_slugs = rewrite_notebook(text, ctx, relative)
        else:
            new_text, changes, file_slugs = rewrite_text(text, ctx, relative)
        slug_pairs.extend(file_slugs)
        if not changes:
            continue
        per_file[relative] = changes
        staged.append((path, new_text, eol, has_bom))

    slug_map = build_slug_map(slug_pairs)
    if slug_map:
        restaged: list[tuple[Path, str, str, bool]] = []
        for path, text, eol, has_bom in staged:
            relative = path.relative_to(root).as_posix() if path.is_relative_to(root) else path.as_posix()
            new_text, anchor_changes = _apply_anchor_pass(text, slug_map, ctx, relative)
            if anchor_changes:
                per_file.setdefault(relative, []).extend(anchor_changes)
            restaged.append((path, new_text, eol, has_bom))
        staged = restaged

    if apply:
        for path, text, eol, has_bom in staged:
            path.write_bytes(_encode(text, eol, has_bom))
    changes = [change for file_changes in per_file.values() for change in file_changes]
    return changes, per_file


def _apply_anchor_pass(
    text: str, slug_map: dict[str, str], ctx: Context, path: str = ""
) -> tuple[str, list[Change]]:
    """Seconde passe : ancres et libelles de liens d'ancre."""
    lines = text.splitlines(keepends=True)
    out: list[str] = []
    changes: list[Change] = []
    for number, line in enumerate(lines, start=1):
        body = line.rstrip("\r\n")
        ending = line[len(body) :]
        new_body, anchor_changes = _rewrite_anchors(body, slug_map)
        new_body, label_changes = _rewrite_anchor_labels(new_body, ctx)
        for surface, old, new in anchor_changes + label_changes:
            changes.append(
                Change(
                    path=path,
                    location="ligne %d" % number,
                    surface=surface,
                    old=old,
                    new=new,
                    excerpt=body.strip()[:120],
                )
            )
        out.append(new_body + ending)
    return "".join(out), changes


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _self_test() -> int:
    """Controles positifs et negatifs (l'organe se prouve)."""
    mapping = {"4.1": "CV-01", "4.5b": "CV-05b"}
    ctx = Context(
        mapping=mapping,
        pattern=build_pattern(mapping),
        surfaces=frozenset(SURFACES_DEFAULT),
        keep=(),
        renamed_targets=frozenset({"CV-01-Conv-Python.ipynb"}),
    )
    positive = [
        ("# 4.1 — titre\n", "heading"),
        ("| 4.1 | [x](CV-01-Conv-Python.ipynb) |\n", "cell"),
        ("**4.1** — [4.1 — carnet](CV-01-Conv-Python.ipynb)\n", "bold"),
        ("le carnet 4.5b tourne\n", "prose"),
    ]
    for text, surface in positive:
        surfaces = ctx.surfaces | {"prose"}
        local = Context(
            mapping=mapping,
            pattern=ctx.pattern,
            surfaces=frozenset(surfaces),
            keep=ctx.keep,
            renamed_targets=ctx.renamed_targets,
        )
        new_text, changes, _ = rewrite_text(text, local)
        if not changes:
            print("ECHEC : aucune reecriture sur %r" % text, file=sys.stderr)
            return 1
        if changes[0].surface != surface:
            print("ECHEC : surface %s attendue, %s obtenue" % (surface, changes[0].surface), file=sys.stderr)
            return 1
    negative = [
        "le code `4.1` reste\n",
        "```\n4.1\n```\n",
        "[CV-01](CV-01-Conv-Python.ipynb)\n",
        "la version 4.5.1 du carnet\n",
        "le nom 4.1-Conv-Convolution.ipynb\n",
        "le carnet 4.5c n'est pas de la famille\n",
    ]
    for text in negative:
        new_text, changes, _ = rewrite_text(text, ctx)
        if changes:
            print("ECHEC : faux positif sur %r -> %r" % (text, changes), file=sys.stderr)
            return 1
    print("SELF-TEST OK : 4 positifs, 5 negatifs")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0] if __doc__ else None)
    parser.add_argument("--family", action="append", default=[], help="prefixe de dossier de la famille (repete)")
    parser.add_argument("--target", action="append", default=[], help="fichier ou dossier a reecrire (repete ; defaut : tout le depot)")
    parser.add_argument("--surfaces", default=",".join(SURFACES_DEFAULT), help="surfaces reecrites")
    parser.add_argument("--prose", action="store_true", help="reecrit aussi la prose libre")
    parser.add_argument("--keep-file", type=Path, default=None, help="fragments a proteger, un par ligne")
    parser.add_argument("--apply", action="store_true", help="ecrit les fichiers (defaut : rapport seul)")
    parser.add_argument("--json", action="store_true", help="sortie JSON machine")
    parser.add_argument("--self-test", action="store_true", help="controles positifs et negatifs")
    args = parser.parse_args(argv)

    if args.self_test:
        return _self_test()

    surfaces = {item.strip() for item in args.surfaces.split(",") if item.strip()}
    if args.prose:
        surfaces.add("prose")
    unknown = surfaces - {"heading", "link", "cell", "bold", "anchor", "prose"}
    if unknown:
        print("Surfaces inconnues : %s" % ", ".join(sorted(unknown)), file=sys.stderr)
        return 2

    keep: tuple[str, ...] = ()
    if args.keep_file:
        keep = tuple(
            line.strip()
            for line in args.keep_file.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        )

    pairs = ledger_pairs()
    mapping, ambiguous = family_mapping(pairs, args.family)
    if not mapping:
        print("Aucun ancien index mesure pour cette famille.", file=sys.stderr)
        return 2
    ctx = Context(
        mapping=mapping,
        pattern=build_pattern(mapping),
        surfaces=frozenset(surfaces),
        keep=keep,
        renamed_targets=renamed_basenames(pairs),
    )

    paths = collect_targets(args.target, ROOT)
    changes, per_file = process(paths, ctx, ROOT, args.apply)

    if args.json:
        payload = {
            "mapping": mapping,
            "ambiguous": ambiguous,
            "surfaces": sorted(surfaces),
            "files": {name: len(items) for name, items in sorted(per_file.items())},
            "changes": [
                {
                    "path": change.path,
                    "location": change.location,
                    "surface": change.surface,
                    "old": change.old,
                    "new": change.new,
                    "excerpt": change.excerpt,
                }
                for change in changes
            ],
        }
        sys.stdout.write(json.dumps(payload, ensure_ascii=False, indent=1) + "\n")
        return 0

    print("Anciens index mesures : %d (%s)" % (len(mapping), ", ".join(sorted(mapping))))
    if ambiguous:
        print("Index ambigus (laisses en l'etat) : %s" % ", ".join(ambiguous))
    print("Fichiers touches : %d — reecritures : %d%s" % (
        len(per_file), len(changes), "" if args.apply else " (rapport seul, --apply pour ecrire)"))
    for name in sorted(per_file):
        print("\n%s (%d)" % (name, len(per_file[name])))
        for change in per_file[name]:
            print("  %-22s %-8s %s -> %s | %s" % (
                change.location, change.surface, change.old, change.new, change.excerpt))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
