#!/usr/bin/env python3
"""Ajoute la cle ``metadata`` manquante aux sorties ``display_data`` (issue #30289).

Depuis le minor 5 de nbformat, une sortie ``display_data`` exige la cle
``metadata``. Trois carnets du depot declarent ``nbformat_minor`` 5 et portent
pourtant une sortie ``display_data`` sans elle -- toutes de la meme forme, un
``text/html`` produit par un helper .NET. Le MCP ``jupyter-papermill`` valide le
carnet ENTIER avant d'ecrire et refuse alors toute edition de ces carnets, y
compris d'une cellule saine :

    {"error":"'metadata' is a required property ...
     On instance['cells'][2]['outputs'][0]", "success":false}

Perimetre strict : seule la cle ``metadata`` est AJOUTEE, vide, sur une sortie
``display_data`` qui ne la porte pas. Aucune ``data``, aucune ``source``, aucun
``execution_count`` n'est touche : le contenu affiche d'une cellule reste
identique, aucune re-execution n'est due (C.2).

Serialisation a l'octet pres : le format du fichier est DETECTE par identite.
Un format n'est retenu que s'il reproduit EXACTEMENT les octets lus
(indentation, ``ensure_ascii``, ordre des cles, saut de ligne final). Le carnet
est alors reecrit dans ce format, et la seule difference est la cle ajoutee. Un
fichier qu'aucun format candidat ne reproduit (espaces de mise en forme
parasites, escapes mixtes) est une EXCEPTION : il n'est jamais reecrit, il est
rapporte.

Modes :
    (defaut)        dry-run : liste carnet, cellules et sorties, sans ecrire
    --apply         reecrit les carnets fautifs dont le format est reproductible
    --check         exit 1 si une sortie fautive existe dans les fichiers donnes
    --all           balaye MyIA.AI.Notebooks/ (exclusions habituelles)
    --roundtrip     mesure l'aller-retour octet a octet (compte, exceptions)
    --paths-only    n'imprime que les chemins fautifs (construction de lot)
    --list FICHIER  prend les chemins depuis un fichier (un par ligne, relatifs
                    a la racine du depot)

Codes de sortie :
    --check      0 propre, 1 au moins une sortie fautive, 2 fichier illisible
    --apply      0 tout corrige, 1 exception(s) non reecrite(s), 2 illisible(s)
    dry-run, --roundtrip : 0 (mesure)

Exemples :
    python scripts/notebook_tools/reparation/fix_display_data_metadata.py --all
    python scripts/notebook_tools/reparation/fix_display_data_metadata.py --all --paths-only > lot.txt
    python scripts/notebook_tools/reparation/fix_display_data_metadata.py --apply --list lot.txt
    python scripts/notebook_tools/reparation/fix_display_data_metadata.py --check <carnet> [...]
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from collections import Counter
from pathlib import Path
from typing import NamedTuple, Optional

REPO_ROOT = Path(__file__).resolve().parents[3]
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"

#: Le type de sortie qui exige ``metadata`` depuis nbformat minor 5.
DISPLAY_DATA = "display_data"

#: Fragments de chemin exclus du balayage ``--all`` (exclusions habituelles).
EXCLUDED_FRAGMENTS = (
    ".lake/", "_output", "checkpoints", "node_modules", "_archive/", "_site/",
)

#: Formats candidats : (indent, ensure_ascii, sort_keys, fin_de_fichier).
#: Le premier format qui reproduit les octets est retenu. Deux formats qui les
#: reproduisent donnent le meme rendu une fois la cle ajoutee.
_FORMATS = tuple(
    (indent, ensure_ascii, sort_keys, suffix)
    for indent in (1, 2, 4, None)
    for ensure_ascii in (False, True)
    for sort_keys in (True, False)
    for suffix in ("\n", "")
)


class Defect(NamedTuple):
    """Une sortie fautive : index de la cellule et index de la sortie."""

    cell: int
    output: int


def load_notebook(path: Path) -> tuple[str, dict]:
    """Lit les octets, decode en UTF-8 strict, parse. Leve OSError ou ValueError."""
    text = path.read_bytes().decode("utf-8")
    nb = json.loads(text)
    if not isinstance(nb, dict):
        raise ValueError("racine JSON non objet")
    return text, nb


def find_defects(nb: dict) -> list[Defect]:
    """Sorties ``display_data`` qui ne portent pas la cle ``metadata``."""
    defects: list[Defect] = []
    cells = nb.get("cells")
    if not isinstance(cells, list):
        return defects
    for index, cell in enumerate(cells):
        if not isinstance(cell, dict) or cell.get("cell_type") != "code":
            continue
        outputs = cell.get("outputs")
        if not isinstance(outputs, list):
            continue
        for position, output in enumerate(outputs):
            if not isinstance(output, dict):
                continue
            if output.get("output_type") == DISPLAY_DATA and "metadata" not in output:
                defects.append(Defect(index, position))
    return defects


def add_missing_metadata(nb: dict) -> dict:
    """Copie du carnet ou chaque sortie ``display_data`` porte ``metadata`` vide."""
    fixed = copy.deepcopy(nb)
    for cell in fixed.get("cells", []):
        if not isinstance(cell, dict) or cell.get("cell_type") != "code":
            continue
        for output in cell.get("outputs", []) or []:
            if (isinstance(output, dict)
                    and output.get("output_type") == DISPLAY_DATA
                    and "metadata" not in output):
                output["metadata"] = {}
    return fixed


def render(nb: dict, fmt: tuple) -> str:
    """Serialise ``nb`` dans le format ``fmt``."""
    indent, ensure_ascii, sort_keys, suffix = fmt
    return json.dumps(nb, indent=indent, ensure_ascii=ensure_ascii, sort_keys=sort_keys) + suffix


def detect_format(text: str, nb: dict) -> Optional[tuple]:
    """Premier format candidat qui reproduit EXACTEMENT ``text``, ou None (exception)."""
    for fmt in _FORMATS:
        if render(nb, fmt) == text:
            return fmt
    return None


def plan_fix(text: str, nb: dict) -> tuple[Optional[str], str]:
    """Calcule le texte corrige. Retourne (texte, "") ou (None, motif d'exception)."""
    fmt = detect_format(text, nb)
    if fmt is None:
        return None, "format non reproductible (espaces de mise en forme ou escapes mixtes)"
    fixed = add_missing_metadata(nb)
    new_text = render(fixed, fmt)
    # Garde : le texte produit se relit comme le carnet corrige, sans defaut.
    if json.loads(new_text) != fixed or find_defects(fixed):
        return None, "verification post-ecriture echouee"
    return new_text, ""


def iter_notebooks(notebooks_root: Path, repo_root: Path = REPO_ROOT):
    """Carnets sous ``notebooks_root``, hors exclusions habituelles, tries."""
    for path in sorted(notebooks_root.rglob("*.ipynb")):
        rel = path.relative_to(repo_root).as_posix()
        if any(fragment in rel for fragment in EXCLUDED_FRAGMENTS):
            continue
        yield path


def _display(path: Path) -> str:
    try:
        return path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return str(path)


def _analyse(path: Path):
    """Charge et classe un carnet. Retourne (statut, text, nb, defects, erreur)."""
    try:
        text, nb = load_notebook(path)
    except (OSError, ValueError) as exc:
        return "illisible", None, None, (), f"{type(exc).__name__}: {exc}"
    defects = tuple(find_defects(nb))
    return ("fautif" if defects else "propre"), text, nb, defects, ""


def _cells_label(defects) -> str:
    cells: list[int] = []
    for defect in defects:
        if defect.cell not in cells:
            cells.append(defect.cell)
    return ", ".join(str(c) for c in cells)


def _outputs_label(defects) -> str:
    return ", ".join(f"{d.cell}/{d.output}" for d in defects)


def _collect_targets(args, parser) -> list[Path]:
    targets: list[Path] = []
    if args.all:
        targets.extend(iter_notebooks(NOTEBOOKS_ROOT))
    if args.list:
        for line in Path(args.list).read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                targets.append(REPO_ROOT / line)
    targets.extend(Path(p) for p in args.paths)
    if not targets:
        parser.error("aucun carnet : passer des chemins, --list FICHIER ou --all")
    # Dedoublonnage en conservant l'ordre.
    return list(dict.fromkeys(targets))


def cmd_check(targets) -> int:
    fautifs = illisibles = 0
    for path in targets:
        status, _, _, defects, error = _analyse(path)
        if status == "illisible":
            illisibles += 1
            print(f"[ILLISIBLE] {_display(path)} : {error}")
        elif status == "fautif":
            fautifs += 1
            print(f"[FAUTIF] {_display(path)} : cellules {_cells_label(defects)} "
                  f"; sorties {_outputs_label(defects)}")
    print(f"Bilan --check : {fautifs} carnet(s) fautif(s), {illisibles} illisible(s), "
          f"sur {len(targets)} examine(s).")
    if fautifs:
        return 1
    return 2 if illisibles else 0


def cmd_dry_run(targets, paths_only: bool) -> int:
    counts: Counter = Counter()
    for path in targets:
        status, text, nb, defects, error = _analyse(path)
        if status == "illisible":
            counts["illisible"] += 1
            if not paths_only:
                print(f"[ILLISIBLE] {_display(path)} : {error}")
            continue
        if status == "propre":
            counts["propre"] += 1
            continue
        counts["fautif"] += 1
        counts["sorties"] += len(defects)
        if paths_only:
            print(_display(path))
            continue
        if detect_format(text, nb) is None:
            counts["exception"] += 1
            reecriture = "EXCEPTION (format non reproductible, non reecrit)"
        else:
            counts["reecrivable"] += 1
            reecriture = "reecriture possible"
        print(f"[FAUTIF] {_display(path)} : cellules {_cells_label(defects)} "
              f"; sorties {_outputs_label(defects)} ; {reecriture}")
    if not paths_only:
        print(f"Bilan dry-run : {counts['fautif']} carnet(s) fautif(s), "
              f"{counts['sorties']} sortie(s) display_data fautive(s), "
              f"{counts['reecrivable']} reecrivable(s), {counts['exception']} exception(s), "
              f"{counts['propre']} propre(s), {counts['illisible']} illisible(s).")
    return 0


def cmd_apply(targets) -> int:
    reecrits = exceptions = illisibles = sorties = 0
    for path in targets:
        status, text, nb, defects, error = _analyse(path)
        if status == "illisible":
            illisibles += 1
            print(f"[ILLISIBLE] {_display(path)} : {error}")
            continue
        if status == "propre":
            continue
        new_text, motif = plan_fix(text, nb)
        if new_text is None:
            exceptions += 1
            print(f"[EXCEPTION] {_display(path)} : {motif} -- non reecrit")
            continue
        path.write_bytes(new_text.encode("utf-8"))
        if path.read_bytes().decode("utf-8") != new_text:
            raise RuntimeError(f"relecture divergente apres ecriture : {_display(path)}")
        reecrits += 1
        sorties += len(defects)
        print(f"[REECRIT] {_display(path)} : {len(defects)} sortie(s) "
              f"(cellules {_cells_label(defects)} ; sorties {_outputs_label(defects)})")
    print(f"Bilan --apply : {reecrits} carnet(s) reecrit(s), {sorties} sortie(s) "
          f"completee(s), {exceptions} exception(s), {illisibles} illisible(s).")
    if exceptions:
        return 1
    return 2 if illisibles else 0


def cmd_roundtrip(targets) -> int:
    """Aller-retour octet a octet : le format detecte reproduit-il le fichier ?"""
    by_class: dict[str, Counter] = {"propre": Counter(), "fautif": Counter()}
    exceptions: list[tuple[str, str]] = []
    illisibles: list[str] = []
    formats: Counter = Counter()
    for path in targets:
        status, text, nb, _, error = _analyse(path)
        if status == "illisible":
            illisibles.append(f"{_display(path)} : {error}")
            continue
        bucket = by_class[status]
        bucket["total"] += 1
        fmt = detect_format(text, nb)
        if fmt is None:
            bucket["exception"] += 1
            exceptions.append((_display(path), status))
        else:
            bucket["identique"] += 1
            formats[fmt] += 1
    for status, label in (("propre", "carnets sans defaut"), ("fautif", "carnets fautifs")):
        b = by_class[status]
        print(f"Aller-retour octet a octet, {label} : {b['identique']}/{b['total']} identiques, "
              f"{b['exception']} exception(s).")
    print("Formats detectes (indent, ensure_ascii, sort_keys, fin de fichier) :")
    for fmt, count in formats.most_common():
        print(f"  {fmt} : {count}")
    for name, status in exceptions:
        print(f"[EXCEPTION:{status}] {name}")
    for line in illisibles:
        print(f"[ILLISIBLE] {line}")
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Ajoute metadata aux sorties display_data (#30289).",
    )
    parser.add_argument("paths", nargs="*", help="carnets a examiner (chemin depuis le cwd)")
    parser.add_argument("--all", action="store_true", help="balaye MyIA.AI.Notebooks/")
    parser.add_argument("--list", metavar="FICHIER",
                        help="chemins de carnets, un par ligne, relatifs a la racine du depot")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--apply", action="store_true", help="reecrit les carnets fautifs")
    mode.add_argument("--check", action="store_true",
                      help="exit 1 si une sortie display_data sans metadata existe")
    mode.add_argument("--roundtrip", action="store_true",
                      help="mesure l'aller-retour octet a octet sur les cibles")
    parser.add_argument("--paths-only", action="store_true",
                        help="dry-run : n'imprime que les chemins fautifs")
    args = parser.parse_args(argv)

    targets = _collect_targets(args, parser)
    if args.check:
        return cmd_check(targets)
    if args.apply:
        return cmd_apply(targets)
    if args.roundtrip:
        return cmd_roundtrip(targets)
    return cmd_dry_run(targets, args.paths_only)


if __name__ == "__main__":
    sys.exit(main())
