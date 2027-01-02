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
  en forme du JSON et ecraserait des sorties) ; ce patch est un module pur a
  part, ``notebook_source_patch.py``, reutilisable par d'autres organes ;
- une chaine de CODE qui porte un index exige une RE-EXECUTION (regle C.2) :
  elle n'est pas du ressort de cet organe.

Echec ferme : un ancien index qui designe deux index canoniques differents
(dans la famille ou dans le registre entier) n'est jamais reecrit.

Usage :

    python scripts/notebook_tools/reparation/fix_stale_index_labels.py \\
        --family MyIA.AI.Notebooks/ML/Vision \\
        --family MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision \\
        --target MyIA.AI.Notebooks/ML/Vision --prose

    python scripts/notebook_tools/reparation/fix_stale_index_labels.py ... --apply
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import notebook_source_patch  # noqa: E402
from stale_index_surfaces import (  # noqa: E402
    ANCHOR_RE,
    Context,
    FenceTracker,
    anchor_protected,
    hard_protected,
    heading_span,
    overlaps,
    soft_protected,
    surface_of,
    surface_spans,
)
from check_stale_index_labels import (  # noqa: E402
    LEDGER_DIR,
    new_index_of,
    old_index_of,
)

ROOT = Path(__file__).resolve().parents[3]

#: Surfaces reecrites par defaut. ``prose`` est optionnelle : le texte libre
#: est le seul endroit ou un nombre a deux points peut designer autre chose
#: qu'un carnet.
SURFACES_DEFAULT = ("heading", "link", "cell", "bold", "anchor")

#: Dossiers ou la reecriture n'a pas de sens (dependances, artefacts).
SKIP_DIRS = {".git", ".tmp", ".lake", "node_modules", "dist", "build", "site", "__pycache__"}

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


def _under_dir(path: str, prefix: str) -> bool:
    """Le chemin est-il dans le dossier prefixe ?

    La frontiere est celle d'un DOSSIER : ``A/Vision`` ne contient pas
    ``A/VisionX``. Un prefixe se terminant par ``/`` est tolere.
    """
    prefix = prefix.rstrip("/")
    if not prefix:
        return True
    return path == prefix or path.startswith(prefix + "/")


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
            _under_dir(old_dir, prefix) or _under_dir(new_dir, prefix) for prefix in prefixes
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
    La forme ``2.9-Grokking`` dans un libelle de lien est traitee par une
    seconde passe dediee a la surface ``link`` (``build_link_pattern``),
    dont la cible est deja un carnet renomme : la protection des noms de
    fichiers reste donc en vigueur partout ailleurs (#35398).
    """
    if not mapping:
        return re.compile(r"(?!x)x")
    tokens = sorted(mapping, key=len, reverse=True)
    alternation = "|".join(re.escape(token) for token in tokens)
    return re.compile(
        r"(?<![\w.\-])(?:%s)(?![\w])(?!\.?\d)(?!-[\w])" % alternation
    )


def build_link_pattern(mapping: dict[str, str]) -> re.Pattern[str]:
    """Motif des index dans un libelle de lien vers un carnet renomme.

    Meme frontiere que ``build_pattern`` sauf le tiret : ``2.9-Grokking``
    y est un libelle, pas un nom de fichier. Ne s'applique qu'aux
    libelles de liens dont la cible est dans ``renamed_targets``.
    """
    if not mapping:
        return re.compile(r"(?!x)x")
    tokens = sorted(mapping, key=len, reverse=True)
    alternation = "|".join(re.escape(token) for token in tokens)
    return re.compile(
        r"(?<![\w.\-])(?:%s)(?![\w])(?!\.?\d)" % alternation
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


def _rewrite_line(body: str, ctx: Context) -> tuple[str, list[tuple[str, str, str]]]:
    """Reecrit les index d'une ligne ; rend (ligne, [(surface, ancien, nouveau)])."""
    protected = hard_protected(body, ctx) + soft_protected(body, ctx)
    spans = surface_spans(body, ctx)
    pieces: list[str] = []
    changes: list[tuple[str, str, str]] = []
    last = 0
    for match in ctx.pattern.finditer(body):
        if overlaps(match.span(), protected):
            continue
        surface = surface_of(match.span(), spans)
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
    rewritten = "".join(pieces)
    if "link" not in ctx.surfaces:
        return rewritten, changes
    # Seconde passe : libelles de liens en forme ``2.9-Grokking``, que la
    # garde anti-nom-de-fichier du motif strict laisse de cote. Les
    # portees sont recalculees sur la ligne reecrite ; la cible de chaque
    # lien a deja ete validee par surface_spans.
    link_spans = [
        (start, end)
        for start, end, surface in surface_spans(rewritten, ctx)
        if surface == "link"
    ]
    if not link_spans:
        return rewritten, changes
    relaxed = build_link_pattern(ctx.mapping)
    protected = hard_protected(rewritten, ctx) + soft_protected(rewritten, ctx)
    out: list[str] = []
    extra: list[tuple[str, str, str]] = []
    last = 0
    for start, end in link_spans:
        out.append(rewritten[last:start])
        segment = rewritten[start:end]
        seg_pieces: list[str] = []
        seg_last = 0
        for match in relaxed.finditer(segment):
            if overlaps((start + match.start(), start + match.end()), protected):
                continue
            old = match.group(0)
            if old not in ctx.mapping:
                continue
            seg_pieces.append(segment[seg_last : match.start()])
            seg_pieces.append(ctx.mapping[old])
            seg_last = match.end()
            extra.append(("link", old, ctx.mapping[old]))
        seg_pieces.append(segment[seg_last:])
        out.append("".join(seg_pieces))
        last = end
    out.append(rewritten[last:])
    return "".join(out), changes + extra


def _rewrite_anchors(
    body: str, slug_map: dict[str, str], ctx: Context
) -> tuple[str, list[tuple[str, str, str]]]:
    """Reecrit les ancres selon la table des ancres.

    Les zones protegees (code en ligne, commentaire HTML, URL, fragment
    garde) ne bougent pas : une ancre y est une donnee, pas un lien.
    """
    if not slug_map:
        return body, []
    protected = anchor_protected(body, ctx)
    pieces: list[str] = []
    changes: list[tuple[str, str, str]] = []
    last = 0
    for match in ANCHOR_RE.finditer(body):
        new_slug = slug_map.get(match.group("slug"))
        if not new_slug:
            continue
        if overlaps(match.span(), protected):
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
    protected = anchor_protected(body, ctx)
    for match in re.finditer(r"\[(?P<label>[^\[\]\n]*)\]\((?P<target>[^)\n]*#[^)\n]*)\)", body):
        label = match.group("label")
        start, end = match.start("label"), match.end("label")
        if overlaps((start, end), protected):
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
    slug_map: dict[str, str] | None = None,
) -> tuple[str, list[Change], list[tuple[str, str]]]:
    """Reecrit les index d'un document Markdown ; rend (texte, changements, ancres).

    ``slug_map`` est la table des ancres issue de la passe de titres ; elle
    n'est connue qu'apres le passage sur TOUS les fichiers (une ancre peut
    vivre dans un autre document que le titre qu'elle vise). Quand elle est
    fournie, les ancres et les libelles de liens d'ancre sont reecrits sur
    les memes lignes, dans le meme pipeline de protection : le code en ligne,
    les blocs de code et les URL ne bougent jamais.
    """
    lines = text.splitlines(keepends=True)
    new_lines: list[str] = []
    changes: list[Change] = []
    slug_pairs: list[tuple[str, str]] = []
    fences = FenceTracker()
    want_anchors = bool(slug_map) and "anchor" in ctx.surfaces
    for number, line in enumerate(lines, start=1):
        body = line.rstrip("\r\n")
        ending = line[len(body) :]
        if fences.consume(body):
            new_lines.append(line)
            continue
        new_body, line_changes = _rewrite_line(body, ctx)
        anchor_changes: list[tuple[str, str, str]] = []
        if want_anchors:
            new_body, anchor_changes = _rewrite_anchors(new_body, slug_map or {}, ctx)
            new_body, label_changes = _rewrite_anchor_labels(new_body, ctx)
            anchor_changes = anchor_changes + label_changes
        for surface, old, new in line_changes + anchor_changes:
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
        old_heading = heading_span(body)
        new_heading = heading_span(new_body)
        if old_heading and new_heading and old_heading[2] != new_heading[2]:
            slug_pairs.append((old_heading[2], new_heading[2]))
        new_lines.append(new_body + ending)
    return "".join(new_lines), changes, slug_pairs


# ---------------------------------------------------------------------------
# Carnets : reecriture chirurgicale du JSON
# ---------------------------------------------------------------------------


def rewrite_notebook(
    text: str, ctx: Context, path: str = "", slug_map: dict[str, str] | None = None
) -> tuple[str, list[Change], list[tuple[str, str]]]:
    """Reecrit les cellules markdown d'un carnet, sans toucher au reste.

    Le patch chirurgical lui-meme est un module pur
    (`notebook_source_patch`) : seules les chaines JSON modifiees sont
    reecrites, le reste du carnet reste byte-identique. Les cellules de CODE
    ne sont jamais donnees au patch : une re-execution n'est donc jamais due,
    meme pour la passe des ancres.
    """

    def transform(
        source: str, number: int
    ) -> tuple[str, tuple[list[Change], list[tuple[str, str]]]]:
        new_text, cell_changes, cell_slugs = rewrite_text(
            source, ctx, path, "cellule %d, " % number, slug_map
        )
        return new_text, (cell_changes, cell_slugs)

    out, results = notebook_source_patch.rewrite_sources(text, transform)
    changes = [change for cell_changes, _ in results for change in cell_changes]
    slug_pairs = [pair for _, cell_slugs in results for pair in cell_slugs]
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
                if SKIP_DIRS & set(candidate.relative_to(path).parts):
                    continue
                if candidate.suffix in (".md", ".ipynb"):
                    found.append(candidate)
        elif path.is_file():
            found.append(path)
    return found


def process(
    paths: Sequence[Path], ctx: Context, root: Path, apply: bool
) -> tuple[list[Change], dict[str, list[Change]]]:
    """Reecrit les fichiers (ou les prepare) ; rend (changements, par fichier).

    Deux passes : la premiere mesure les TITRES reecrits de tous les
    fichiers et en tire la table des ancres ; la seconde reecrit index et
    ancres dans le meme pipeline (meme protection, meme unite de reecriture :
    cellule markdown d'un carnet, ligne d'un document). Les cellules de code
    d'un carnet ne sont jamais donnees au patch.
    """
    per_file: dict[str, list[Change]] = {}
    slug_pairs: list[tuple[str, str]] = []
    loaded: list[tuple[Path, str, str, bool, str]] = []
    for path in paths:
        relative = path.relative_to(root).as_posix() if path.is_relative_to(root) else path.as_posix()
        try:
            raw = path.read_bytes()
        except OSError:
            continue
        text, eol, has_bom = _decode(raw)
        loaded.append((path, text, eol, has_bom, relative))
        if path.suffix == ".ipynb":
            _new_text, _changes, file_slugs = rewrite_notebook(text, ctx, relative)
        else:
            _new_text, _changes, file_slugs = rewrite_text(text, ctx, relative)
        slug_pairs.extend(file_slugs)

    slug_map = build_slug_map(slug_pairs)
    staged: list[tuple[Path, str, str, bool]] = []
    for path, text, eol, has_bom, relative in loaded:
        if path.suffix == ".ipynb":
            new_text, changes, _slugs = rewrite_notebook(text, ctx, relative, slug_map)
        else:
            new_text, changes, _slugs = rewrite_text(text, ctx, relative, "", slug_map)
        if not changes:
            continue
        per_file[relative] = changes
        staged.append((path, new_text, eol, has_bom))

    if apply:
        for path, text, eol, has_bom in staged:
            path.write_bytes(_encode(text, eol, has_bom))
    changes = [change for file_changes in per_file.values() for change in file_changes]
    return changes, per_file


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
        renamed_targets=frozenset({"CV-01-Conv-Python.ipynb", "CV-05b-Suivi-Python.ipynb"}),
    )
    positive = [
        ("# 4.1 — titre\n", "heading"),
        ("| 4.1 | [x](CV-01-Conv-Python.ipynb) |\n", "cell"),
        ("**4.1** — [4.1 — carnet](CV-01-Conv-Python.ipynb)\n", "bold"),
        ("le carnet 4.5b tourne\n", "prose"),
        ("[4.5b-Suivi](CV-05b-Suivi-Python.ipynb)\n", "link"),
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
    # Ancres : le titre reecrit donne son ancre ; un bloc de code, le code en
    # ligne et une URL ne sont jamais reecrits.
    anchor_text = (
        "### Autour de 4.1\n\n"
        "```\n#autour-de-41\n```\n\n"
        "`#autour-de-41`\n\n"
        "https://exemple.org/x#autour-de-41\n\n"
        "[voir](#autour-de-41)\n"
    )
    _text, _changes, slugs = rewrite_text(anchor_text, ctx)
    slug_map = build_slug_map(slugs)
    if not slug_map:
        print("ECHEC : aucune table d'ancres produite", file=sys.stderr)
        return 1
    final, _anchor_changes, _slugs = rewrite_text(anchor_text, ctx, slug_map=slug_map)
    if final.count("#autour-de-41") != 3:
        print("ECHEC : une ancre protegee a ete reecrite : %r" % final, file=sys.stderr)
        return 1
    if "#autour-de-cv-01" not in final:
        print("ECHEC : l'ancre du lien n'a pas ete reecrite : %r" % final, file=sys.stderr)
        return 1
    # Fence : une fence ``` ne se ferme pas sur une ligne ~~~.
    fence_text = "```\n4.1\n~~~\n4.1\n```\n"
    loose_ctx = Context(
        mapping=ctx.mapping,
        pattern=ctx.pattern,
        surfaces=ctx.surfaces | {"prose"},
        keep=ctx.keep,
        renamed_targets=ctx.renamed_targets,
    )
    fenced, fence_changes, _ = rewrite_text(fence_text, loose_ctx)
    if fenced != "```\n4.1\n~~~\n4.1\n```\n" or fence_changes:
        print("ECHEC : une fence mal close a ete reecrite : %r" % fenced, file=sys.stderr)
        return 1
    print("SELF-TEST OK : 5 positifs, 5 negatifs, 3 ancres protegees, 1 fence")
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
