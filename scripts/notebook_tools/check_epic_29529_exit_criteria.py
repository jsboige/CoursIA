#!/usr/bin/env python3
"""Mesure les criteres de sortie de l'EPIC #29529 (reequilibrage des contenus).

Pourquoi cet organe existe
--------------------------
L'EPIC #29529 fixe quatre criteres de sortie, lus aujourd'hui sur des etats
ecrits a la main qui derivent. La fille #33466 demande une commande unique,
dans le depot, qui rend l'etat de chaque critere, avec la source de chaque
chiffre. Cet organe est cette commande : il ne deplace rien, il mesure.

Criteres mesures (verbatim du body de #29529)
----------------------------------------------
1. ``SymbolicAI/`` ne contient plus que des series d'outils, chacune avec son
   parcours d'apprentissage.
   Mesure : recensement des series immediates de ``SymbolicAI/`` (hors
   ``_archive/``) ; presence d'un ``README.md`` par serie (proxy du parcours
   d'apprentissage). La classification « serie d'outils » est semantique :
   elle n'est pas decidable par recensement, donc le critere reste
   ``NON_MESURABLE`` tant qu'un passage semantique (fille #29008) ne l'a pas
   tranche, meme si tous les README sont presents.
2. ``SciencesCalcul/`` porte les quatre sous-series (Mathematiques, Physique,
   Biologie, InformationCalcul), et les liens entrants sont reecrits.
   Mesure : presence des quatre repertoires et au moins un carnet chacun.
   La reecriture des liens entrants n'est pas mesuree ici : si les repertoires
   sont presents, le critere complet reste ``NON_MESURABLE``.
3. Aucune famille de un ou deux carnets n'est sans plan ni date de reprise.
   Mesure : repertoires feuilles portant 1 ou 2 carnets (hors ``_archive/``,
   projets QuantConnect, ``CaseStudies`` et utilitaires, comme dans la
   premiere mesure du body) ; un plan est constate si le repertoire porte un
   ``PLAN*.md`` ou un ``README.md`` portant un titre « Plan » / « Date de reprise »
   ou un champ « Plan : » / « Date de reprise : ».
   Les repertoires sans marqueur sont nommes : le critere est
   ``NON_SATISFAIT``.
4. Ces trois points sont mesures par une commande publiee dans le body.
   La presence de cet organe ne prouve pas sa publication dans le body : ce
   geste n'est pas mesurable par l'organe lui-meme.

Sortie
------
- 0 : les quatre criteres sont ``SATISFAIT`` ;
- 1 : au moins un critere est ``NON_SATISFAIT`` ou ``NON_MESURABLE`` ;
- 2 : erreur d'instrument (racine illisible).

Usage
-----
    python scripts/notebook_tools/check_epic_29529_exit_criteria.py
    python scripts/notebook_tools/check_epic_29529_exit_criteria.py --json
    python scripts/notebook_tools/check_epic_29529_exit_criteria.py --root <depot>
"""
from __future__ import annotations

import argparse
from collections.abc import Iterator
import json
import re
import subprocess
import sys
from pathlib import Path

NOTEBOOK_SUFFIXES = (".ipynb",)
FOUR_SUBSERIES = {
    "Mathematiques": "Mathematiques",
    "Physique": "Physique",
    "Biologie": "Biologie",
    "InformationCalcul": "Informatique",
}
EXCLUDED_DIR_NAMES = {"_archive", "CaseStudies", "ext_tools", "libs", "scripts"}
EXCLUDED_PREFIXES = ("QuantConnect",)
PLAN_HEADING_PATTERN = re.compile(
    r"^#{1,6}\s+(?:plan|date\s+de\s+reprise)\s*[:\-–—]?\s*$", re.IGNORECASE
)
PLAN_FIELD_PATTERN = re.compile(
    r"^(?:[-*+]\s*)?(?:plan|date\s+de\s+reprise)\s*:\s*\S", re.IGNORECASE
)


def _tracked_notebook_paths(root: Path) -> set[Path] | None:
    """Retourne les carnets suivis, ou None hors d'un worktree Git utilisable."""
    try:
        result = subprocess.run(
            ["git", "-C", str(root), "ls-files", "-z", "--", "MyIA.AI.Notebooks"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if result.returncode != 0:
        return None
    return {
        (root / path).resolve()
        for path in result.stdout.split("\0")
        if path.endswith(NOTEBOOK_SUFFIXES)
    }


def _is_notebook(path: Path) -> bool:
    return path.is_file() and path.suffix in NOTEBOOK_SUFFIXES


def _notebooks_in(
    directory: Path, tracked_notebooks: set[Path] | None = None
) -> list[Path]:
    if not directory.is_dir():
        return []
    return sorted(
        path
        for path in directory.iterdir()
        if _is_notebook(path)
        and (tracked_notebooks is None or path.resolve() in tracked_notebooks)
    )


def _all_notebooks_in(
    directory: Path, tracked_notebooks: set[Path] | None = None
) -> list[Path]:
    if not directory.is_dir():
        return []
    return sorted(
        path
        for path in directory.rglob("*.ipynb")
        if _is_notebook(path)
        and (tracked_notebooks is None or path.resolve() in tracked_notebooks)
    )


def _current_commit(root: Path) -> str:
    try:
        result = subprocess.run(
            ["git", "-C", str(root), "rev-parse", "--short", "HEAD"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=30,
        )
        return result.stdout.strip() or "inconnu"
    except (OSError, subprocess.SubprocessError):
        return "inconnu"


def _measure_criterion_1(
    root: Path, tracked_notebooks: set[Path] | None = None
) -> dict:
    symbolic = root / "MyIA.AI.Notebooks" / "SymbolicAI"
    if not symbolic.is_dir():
        return {
            "numero": 1,
            "critere": "SymbolicAI/ ne contient plus que des series d'outils, chacune avec son parcours d'apprentissage.",
            "statut": "NON_SATISFAIT",
            "mesure": f"{symbolic} absent",
            "series": [],
        }
    series = []
    for entry in sorted(symbolic.iterdir(), key=lambda p: p.name.lower()):
        if (
            not entry.is_dir()
            or entry.name.startswith((".", "_"))
            or entry.name in EXCLUDED_DIR_NAMES
            or entry.name.startswith(EXCLUDED_PREFIXES)
        ):
            continue
        notebooks = _all_notebooks_in(entry, tracked_notebooks)
        if not notebooks:
            continue
        series.append(
            {
                "serie": entry.name,
                "carnets": len(notebooks),
                "readme": (entry / "README.md").is_file(),
            }
        )
    sans_readme = [s["serie"] for s in series if not s["readme"]]
    return {
        "numero": 1,
        "critere": "SymbolicAI/ ne contient plus que des series d'outils, chacune avec son parcours d'apprentissage.",
        "statut": "NON_MESURABLE",
        "mesure": (
            f"{len(series)} serie(s) immediates ; {len(sans_readme)} sans README.md"
            + (f" : {', '.join(sans_readme)}" if sans_readme else "")
            + " ; la classification outil/sujet exige un passage semantique (fille #29008)"
        ),
        "series": series,
    }


def _measure_criterion_2(
    root: Path, tracked_notebooks: set[Path] | None = None
) -> dict:
    hub = root / "MyIA.AI.Notebooks" / "SciencesCalcul"
    if not hub.is_dir():
        return {
            "numero": 2,
            "critere": "SciencesCalcul/ porte les quatre sous-series, et les liens entrants sont reecrits.",
            "statut": "NON_SATISFAIT",
            "mesure": f"{hub} absent",
            "sous_series": {},
        }
    found: dict[str, int] = {}
    directories = {entry.name: entry for entry in hub.iterdir() if entry.is_dir()}
    for wanted, actual in FOUR_SUBSERIES.items():
        directory = directories.get(actual)
        if directory is not None:
            found[wanted] = sum(
                1
                for notebook in _all_notebooks_in(directory, tracked_notebooks)
                if not {"_archive", ".ipynb_checkpoints"}.intersection(
                    notebook.relative_to(directory).parts[:-1]
                )
            )
    manquantes = [name for name in FOUR_SUBSERIES if name not in found]
    vides = [name for name, count in found.items() if count == 0]
    repertoire_statut = "SATISFAIT" if not manquantes and not vides else "NON_SATISFAIT"
    return {
        "numero": 2,
        "critere": "SciencesCalcul/ porte les quatre sous-series, et les liens entrants sont reecrits.",
        "statut": "NON_MESURABLE" if repertoire_statut == "SATISFAIT" else "NON_SATISFAIT",
        "mesure": (
            f"sous-series presentes : {found} ; manquantes : {manquantes or 'aucune'} ; "
            f"vides : {vides or 'aucune'} ; liens entrants non mesures : "
            "le critere complet reste NON_MESURABLE"
        ),
        "sous_series": found,
    }


def _has_plan_marker(directory: Path) -> bool:
    if any(p.is_file() for p in directory.glob("PLAN*.md")):
        return True
    readme = directory / "README.md"
    if readme.is_file():
        try:
            texte = readme.read_text(encoding="utf-8", errors="replace").lower()
        except OSError:
            return False
        for line in texte.splitlines():
            normalized = line.replace("**", "").replace("__", "").strip()
            if PLAN_HEADING_PATTERN.fullmatch(normalized):
                return True
            if PLAN_FIELD_PATTERN.match(normalized):
                return True
        return False
    return False


def _iter_dirs_with_direct_notebooks(
    base: Path, tracked_notebooks: set[Path] | None = None
) -> Iterator[Path]:
    """Parcours les repertoires portant des carnets, proxy et non classification de famille."""
    if not base.is_dir():
        return
    for entry in sorted(base.iterdir(), key=lambda p: p.name.lower()):
        if not entry.is_dir() or entry.name.startswith((".", "_")):
            continue
        if entry.name in EXCLUDED_DIR_NAMES or entry.name.startswith(EXCLUDED_PREFIXES):
            continue
        if _notebooks_in(entry, tracked_notebooks):
            yield entry
        yield from _iter_dirs_with_direct_notebooks(entry, tracked_notebooks)


def _measure_criterion_3(
    root: Path, tracked_notebooks: set[Path] | None = None
) -> dict:
    base = root / "MyIA.AI.Notebooks"
    petites = []
    for directory in _iter_dirs_with_direct_notebooks(base, tracked_notebooks):
        count = len(_notebooks_in(directory, tracked_notebooks))
        if 1 <= count <= 2 and not _has_plan_marker(directory):
            petites.append(
                {"repertoire": str(directory.relative_to(root)), "carnets": count}
            )
    return {
        "numero": 3,
        "critere": "Aucune famille de un ou deux carnets n'est sans plan ni date de reprise.",
        "statut": "NON_SATISFAIT" if petites else "SATISFAIT",
        "mesure": (
            f"{len(petites)} repertoire(s) de 1-2 carnets directs sans marqueur de plan "
            "(proxy par repertoire, carnets suivis uniquement si Git est disponible ; "
            "pas classification de famille ; PLAN*.md ou titre/champ Plan/Date de reprise dans README)"
        ),
        "sans_plan": petites[:25],
        "sans_plan_total": len(petites),
    }


def _measure_criterion_4() -> dict:
    return {
        "numero": 4,
        "critere": "Ces trois points sont mesures par une commande publiee dans le body.",
        "statut": "NON_MESURABLE",
        "mesure": (
            f"organe present : {Path(__file__).name} ; publication de la commande "
            "dans le body non mesurable par cet organe"
        ),
    }


def measure(root: Path) -> dict:
    root = root.resolve()
    tracked_notebooks = _tracked_notebook_paths(root)
    return {
        "epic": 29529,
        "commit": _current_commit(root),
        "criteres": [
            _measure_criterion_1(root, tracked_notebooks),
            _measure_criterion_2(root, tracked_notebooks),
            _measure_criterion_3(root, tracked_notebooks),
            _measure_criterion_4(),
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Mesure les criteres de sortie de l'EPIC #29529."
    )
    parser.add_argument(
        "--root",
        default=Path(__file__).resolve().parents[2],
        type=Path,
        help="Racine du depot (defaut : racine deduite du script).",
    )
    parser.add_argument("--json", action="store_true", help="Sortie JSON.")
    args = parser.parse_args(argv)

    if not (args.root / "MyIA.AI.Notebooks").is_dir():
        print(f"erreur d'instrument : {args.root} ne ressemble pas a la racine du depot", file=sys.stderr)
        return 2

    rapport = measure(args.root)
    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        print(f"EPIC #29529 — mesure sur le commit {rapport['commit']}")
        for critere in rapport["criteres"]:
            print(f"[{critere['statut']}] critere {critere['numero']} : {critere['critere']}")
            print(f"    mesure : {critere['mesure']}")
            repertoires = critere.get("sans_plan", [])
            for repertoire in repertoires:
                print(
                    f"    - {repertoire['repertoire']} "
                    f"({repertoire['carnets']} carnet(s))"
                )
            restants = critere.get("sans_plan_total", 0) - len(repertoires)
            if restants > 0:
                print(f"    ... et {restants} autre(s) ; total : {critere['sans_plan_total']}")
    return 0 if all(c["statut"] == "SATISFAIT" for c in rapport["criteres"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
