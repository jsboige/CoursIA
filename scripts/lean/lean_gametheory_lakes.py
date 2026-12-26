#!/usr/bin/env python3
"""Carte des lakes GameTheory : contrôle et régénère la table du README (#24183).

La table « Formalisations Lean » de `MyIA.AI.Notebooks/GameTheory/README.md`
porte deux sortes de colonnes. « Ce qu'il prouve » et « Pourquoi il est séparé »
sont écrites à la main : l'organe les conserve telles quelles. Les lignes et la
colonne « Carnets » se vérifient contre l'arbre suivi :

- chaque lake GameTheory a au moins une ligne ; un lake découpé par
  `(module X)` a une ligne par `lean_lib` déclarée dans son lakefile ;
- aucune ligne ne nomme un lake ou un module disparu ;
- la colonne « Carnets » ajoute d'office un carnet qui consomme le lake : un
  import du module dans une cellule de code, ou une mention du lake (et du
  module) dans le code ; pour un carnet à kernel Lean, la mention en prose
  compte aussi, car ces carnets rejouent souvent la formalisation sans
  l'importer ;
- un carnet qui ne fait que renvoyer au lake en prose reste listé s'il l'est
  déjà et cite toujours le lake, mais l'organe n'en ajoute pas : beaucoup de
  carnets citent un lake voisin sans en être les compagnons ;
- une entrée dont le carnet n'existe plus ou ne cite plus le lake est retirée,
  et la sortie la nomme.

Une ligne manquante est ajoutée avec des colonnes `*(à rédiger)*`. Une ligne
périmée est marquée dans la colonne « Carnets » et jamais supprimée : son texte
est écrit à la main. Après `--write`, `--check` rend 0 : les deux marques restent
lisibles dans la page et dans la sortie, sans bloquer la régénération des autres
pages dérivées.

Usage :
    python scripts/lean/lean_gametheory_lakes.py --check   # 0 à jour, 1 écart
    python scripts/lean/lean_gametheory_lakes.py --write
    python scripts/lean/lean_gametheory_lakes.py --json
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_lean_inventory import libs_of_lakefile  # noqa: E402
from lean_material_map import (  # noqa: E402
    NOTEBOOK_IMPORT_RE,
    REPO_ROOT,
    MesureIndisponible,
    _git_paths,
)
from notebook_lake_map_tree import (  # noqa: E402
    cell_sources,
    is_lean_kernel,
    kernelspec,
    load_notebook,
)

SERIES_PREFIX = "MyIA.AI.Notebooks/GameTheory/"
PAGE = REPO_ROOT / SERIES_PREFIX / "README.md"
UNMEASURABLE_RC = 2

SECTION_HEADING = "### Formalisations Lean"
TABLE_HEADER = "| Lake | Ce qu'il prouve | Carnets | Pourquoi il est séparé |"
TABLE_SEPARATOR = "|------|-----------------|---------|------------------------|"
TO_WRITE = "*(à rédiger)*"
STALE = "*(périmée : %s)*"
NO_NOTEBOOK = "—"

LAKE_TOKEN_RE = re.compile(r"`([^`]+)`")
MODULE_RE = re.compile(r"\(module ([A-Za-z0-9_.]+)\)")
CELL_SPLIT_RE = re.compile(r"(?<!\\)\|")
NOTEBOOK_NUMBER_RE = re.compile(r"^([A-Za-z]+)-(\d+)([a-z]?)-")
LABEL_RE = re.compile(r"^(?:([A-Za-z]+) )?(\d+)([a-z]?)$")


@dataclass(frozen=True)
class Lake:
    """Un lake de la série : dossier relatif à la série, et ses `lean_lib`."""

    path: str
    libs: tuple[str, ...]

    @property
    def name(self) -> str:
        return self.path.rsplit("/", 1)[-1]


@dataclass(frozen=True)
class Notebook:
    """Ce que l'organe lit d'un carnet : chemin relatif à la série et sources."""

    path: str
    lean_kernel: bool
    code: str
    markdown: str


@dataclass(frozen=True)
class Row:
    """Une ligne de la table, découpée en ses quatre cellules."""

    lake_cell: str
    proves: str
    notebooks: str
    why: str

    @property
    def lakes(self) -> tuple[str, ...]:
        return tuple(token.rsplit("/", 1)[-1]
                     for token in LAKE_TOKEN_RE.findall(self.lake_cell))

    @property
    def module(self) -> str | None:
        match = MODULE_RE.search(self.lake_cell)
        return match.group(1) if match else None

    def render(self) -> str:
        return "| %s | %s | %s | %s |" % (
            self.lake_cell, self.proves, self.notebooks, self.why)


def parse_row(line: str) -> Row:
    stripped = line.strip()
    cells = [cell.strip() for cell in CELL_SPLIT_RE.split(stripped[1:-1])]
    if not stripped.endswith("|") or len(cells) != 4:
        raise ValueError("ligne de table illisible : %s" % stripped[:80])
    return Row(*cells)


def collect_lakes() -> list[Lake]:
    """Les lakes suivis de la série, avec les bibliothèques qu'ils déclarent."""
    lakes: dict[str, set[str]] = {}
    for rel in _git_paths(SERIES_PREFIX + "*lakefile.lean",
                          SERIES_PREFIX + "*lakefile.toml"):
        if "/.lake/" in rel:
            continue
        folder = rel[len(SERIES_PREFIX):].rsplit("/", 1)[0]
        lakes.setdefault(folder, set()).update(libs_of_lakefile(REPO_ROOT / rel))
    if not lakes:
        raise MesureIndisponible("aucun lakefile suivi sous " + SERIES_PREFIX)
    return [Lake(path, tuple(sorted(libs))) for path, libs in sorted(lakes.items())]


def collect_notebooks() -> list[Notebook]:
    """Les carnets suivis de la série, hors jumeaux `_en` et sorties de run."""
    notebooks = []
    for rel in _git_paths(SERIES_PREFIX + "*.ipynb"):
        if rel.endswith("_en.ipynb") or "_output" in rel or "/.lake/" in rel:
            continue
        nb = load_notebook(rel)
        name, language = kernelspec(nb)
        notebooks.append(Notebook(
            rel[len(SERIES_PREFIX):], is_lean_kernel(name, language),
            cell_sources(nb, "code"), cell_sources(nb, "markdown")))
    if not notebooks:
        raise MesureIndisponible("aucun carnet suivi sous " + SERIES_PREFIX)
    return notebooks


def _has_word(word: str, text: str) -> bool:
    pattern = r"(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])" % re.escape(word)
    return re.search(pattern, text) is not None


def consumes(notebook: Notebook, lake_names: tuple[str, ...],
             module: str | None, libs: set[str]) -> bool:
    """Le carnet consomme-t-il la ligne (lakes, et module s'il y en a un) ?"""
    wanted = {module} if module else libs
    for imported in NOTEBOOK_IMPORT_RE.findall(notebook.code):
        if any(imported == lib or imported.startswith(lib + ".") for lib in wanted):
            return True
    texts = [notebook.code]
    if notebook.lean_kernel:
        texts.append(notebook.markdown)
    return _names_row(texts, lake_names, module)


def mentions(notebook: Notebook, lake_names: tuple[str, ...],
             module: str | None) -> bool:
    """Le carnet cite-t-il la ligne, en code ou en prose ?"""
    return _names_row((notebook.code, notebook.markdown), lake_names, module)


def _names_row(texts, lake_names: tuple[str, ...], module: str | None) -> bool:
    return any(
        _has_word(lake, text) and (module is None or _has_word(module, text))
        for text in texts for lake in lake_names)


def _label_key(rel: str) -> tuple[str, int, str]:
    """(famille, numéro, lettre) ; famille vide pour les carnets GameTheory-NN."""
    parts = rel.split("/")
    match = NOTEBOOK_NUMBER_RE.match(parts[-1])
    if not match:
        return (parts[-1].removesuffix(".ipynb"), -1, "")
    prefix, number, letter = match.groups()
    if prefix == "GameTheory":
        family = ""
    else:
        family = parts[0] if len(parts) > 1 else prefix
    return (family, int(number), letter)


def _label_text(key: tuple[str, int, str]) -> str:
    """Une entrée isolée, famille comprise : « Coalitions 04 », « 17b »."""
    family, number, letter = key
    if number < 0:
        return family
    return ("%s %02d%s" % (family, number, letter)).strip()


def format_notebooks(paths: list[str]) -> str:
    """« 02b, 17d, Coalitions 04, 05 » : la famille est écrite une fois."""
    keys = sorted({_label_key(path) for path in paths})
    labels = []
    previous = ""
    for family, number, letter in keys:
        if number < 0:
            labels.append(family)
        else:
            label = "%02d%s" % (number, letter)
            if family and family != previous:
                label = "%s %s" % (family, label)
            labels.append(label)
        previous = family
    return ", ".join(labels) or NO_NOTEBOOK


def listed_keys(cell: str) -> list[tuple[str, int, str]]:
    """Les entrées déjà écrites dans une cellule « Carnets » (inverse du format)."""
    keys = []
    family = ""
    for token in (part.strip() for part in cell.split(",")):
        if token in ("", NO_NOTEBOOK):
            continue
        match = LABEL_RE.match(token)
        if not match:
            keys.append((token, -1, ""))
            continue
        family = match.group(1) or family
        keys.append((family, int(match.group(2)), match.group(3)))
    return keys


def stale_reason(row: Row, lakes: dict[str, Lake]) -> str | None:
    """Pourquoi une ligne ne correspond plus à l'arbre, ou None."""
    if not row.lakes:
        return "aucun lake nommé"
    unknown = [name for name in row.lakes if name not in lakes]
    if unknown:
        return "lake absent : " + ", ".join(unknown)
    if row.module and not any(row.module in lakes[name].libs for name in row.lakes):
        return "module absent du lakefile : " + row.module
    return None


def missing_rows(rows: list[Row], lakes: dict[str, Lake]) -> list[str]:
    """Les cellules « Lake » des lignes à ajouter pour couvrir l'arbre."""
    missing = []
    for name, lake in sorted(lakes.items(), key=lambda item: item[1].path):
        own = [row for row in rows if name in row.lakes]
        if not own:
            missing.append("`%s`" % lake.path)
        elif all(row.module for row in own):
            covered = {row.module for row in own}
            missing.extend("`%s` (module %s)" % (lake.path, lib)
                           for lib in lake.libs if lib not in covered)
    return missing


def build_rows(rows: list[Row], lakes: list[Lake],
               notebooks: list[Notebook]) -> tuple[list[Row], dict]:
    """La table attendue, et le rapport des lignes à traiter à la main."""
    by_name = {lake.name: lake for lake in lakes}
    if len(by_name) != len(lakes):
        raise ValueError("deux lakes de la série portent le même nom de dossier")
    added = missing_rows(rows, by_name)
    rows = rows + [Row(cell, TO_WRITE, "", TO_WRITE) for cell in added]
    expected, stale, dropped = [], [], []
    for row in rows:
        reason = stale_reason(row, by_name)
        if reason:
            stale.append("%s -- %s" % (row.lake_cell, reason))
            expected.append(Row(row.lake_cell, row.proves, STALE % reason,
                                row.why))
            continue
        libs = {lib for name in row.lakes for lib in by_name[name].libs}
        listed = listed_keys(row.notebooks)
        hits = [nb.path for nb in notebooks
                if consumes(nb, row.lakes, row.module, libs)
                or (_label_key(nb.path) in listed
                    and mentions(nb, row.lakes, row.module))]
        kept = {_label_key(path) for path in hits}
        gone = [key for key in listed if key not in kept]
        if gone:
            dropped.append("%s -- %s" % (row.lake_cell, ", ".join(
                _label_text(key) for key in gone)))
        expected.append(Row(row.lake_cell, row.proves,
                            format_notebooks(hits), row.why))
    report = {
        "ajouts": added,
        "retraits": stale,
        "carnets_retires": dropped,
        "a_rediger": [row.lake_cell for row in expected
                      if TO_WRITE in (row.proves, row.why)],
    }
    return expected, report


def table_bounds(lines: list[str]) -> tuple[int, int]:
    """Indices [début, fin[ des lignes de données de la table de la section."""
    start = next((i for i, line in enumerate(lines)
                  if line.strip() == SECTION_HEADING), None)
    if start is None:
        raise ValueError("section introuvable : " + SECTION_HEADING)
    header = next((i for i in range(start + 1, len(lines))
                   if lines[i].startswith(("|", "#"))), None)
    if (header is None or header + 1 >= len(lines)
            or lines[header] != TABLE_HEADER
            or lines[header + 1] != TABLE_SEPARATOR):
        raise ValueError("table des lakes introuvable sous " + SECTION_HEADING)
    end = header + 2
    while end < len(lines) and lines[end].startswith("|"):
        end += 1
    return header + 2, end


def regenerate(text: str, lakes: list[Lake],
               notebooks: list[Notebook]) -> tuple[str, dict]:
    """La page attendue (fins de ligne conservées) et le rapport."""
    newline = "\r\n" if "\r\n" in text else "\n"
    lines = text.split(newline)
    begin, end = table_bounds(lines)
    current = lines[begin:end]
    rows, report = build_rows([parse_row(line) for line in current],
                              lakes, notebooks)
    expected = [row.render() for row in rows]
    report["modifiees"] = [
        {"avant": old, "apres": new}
        for old, new in zip(current, expected) if old != new
    ]
    lines[begin:end] = expected
    return newline.join(lines), report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")

    try:
        current = PAGE.read_bytes().decode("utf-8")
        expected, report = regenerate(current, collect_lakes(),
                                      collect_notebooks())
    except (OSError, ValueError, MesureIndisponible) as exc:
        print("UNMEASURABLE: %s" % exc)
        return UNMEASURABLE_RC

    matches = expected == current
    if args.json:
        print(json.dumps({"report": report, "current_matches": matches},
                         indent=1, ensure_ascii=False))
        return 0

    for key, title in (("ajouts", "lignes manquantes"),
                       ("retraits", "lignes périmées"),
                       ("carnets_retires", "entrées retirées de « Carnets »"),
                       ("a_rediger", "colonnes à rédiger")):
        for item in report[key]:
            print("%s : %s" % (title, item))

    if args.write:
        if matches:
            print("OK : table déjà conforme.")
        else:
            PAGE.write_bytes(expected.encode("utf-8"))
            print("écrit : %s" % PAGE.relative_to(REPO_ROOT).as_posix())
        return 0

    if matches:
        print("OK : table des lakes conforme à l'arbre.")
        return 0
    print("DIVERGENTE : %s" % PAGE.relative_to(REPO_ROOT).as_posix())
    for change in report["modifiees"]:
        print("- " + change["avant"])
        print("+ " + change["apres"])
    return 1


if __name__ == "__main__":
    sys.exit(main())
