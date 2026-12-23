"""Detecteur v3 -- coherence prose <-> outputs intra-revision (D5), full-corpus.

Suite logique de l'EPIC #9768 (Phase 1 outillage #9791 + Phase 0 audit #9787).
Le detecteur D5 de :mod:`scan_d1_d3_d4_d5` compare les outputs **entre revisions
consecutives** -- d'ou la dependance a l'historique git et l'impossibilite de
signaler les drifts dont les outputs n'ont jamais bouge (cf. le cas fondateur
ICT-1-PhiTrajectories commit ``7de14792c`` / issue #9416, prose « un pic a
2,31, le reste a 0,19 » qui omettait le 3ᵉ niveau 0.6875 deja present dans
les outputs ``cell[7]`` depuis toujours).

Ce module leve cette limitation en travaillant **intra-revision** :
il extrait les nombres de la prose (cellules markdown) et des outputs
(cellules code) du **meme** notebook tel qu'il est sur disque (HEAD par
defaut, ou n'importe quelle revision), puis signale deux classes de
desalignement :

1. **MISSING_FROM_OUTPUTS** : un nombre est affirme dans la prose mais n'a
   aucun correspondant dans les outputs de la revision, a tolerance
   relative 5% / absolue 1e-6 pres. Ex. : « Phi = 0.69 » alors que les
   outputs ne contiennent que 0.1875 et 2.3125.
2. **MISSING_FROM_PROSE_ENUMERATION** : la prose enumere une liste de
   niveaux (ou valeurs distinctes) en indiquant un compte N, mais les
   outputs exhibent strictement plus de niveaux distincts a tolerance
   raisonnable. C'est la classe #9416 -- **la plus dangereuse**, parce que
   la prose parait complete et l'omission est invisible a un lecteur qui
   ne recompte pas les outputs.

Pas de dependance externe. NumPy n'est PAS requis. CLI ``--check`` avec
exit codes argparse 0/1/2 distincts (succes / finding / usage -- lecon
po-2024 #9783 : un chemin inexistant ne PEUT PAS retourner 1).

Cf. issue #9790 pour le scope exact et le cas fondateur.


#26364 (tranche T7) : la COUCHE D'ANALYSE (extraction des nombres de la
prose, filtres de faux positifs, detection d'enumeration, emission des
findings) sort dans scripts/notebook_tools/analyse/d5_prose_alignment_analyse.py :
l'organe garde ce qui parle au monde -- la lecture du carnet sur disque, le
balayage du corpus, le rendu du rapport, le code de sortie du CLI -- et passe
le carnet deja lu et deja parse au module pur, qui DECIDE. Le contrat
observable est inchange : memes findings, meme rapport, meme code de sortie.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Iterable

# #26364 (tranche T7) : la COUCHE D'ANALYSE de l'alignement prose <->
# outputs sort dans le module pur `analyse/d5_prose_alignment_analyse.py`
# (paquet analyse/) : l'organe garde ce qui parle au monde (la lecture du carnet,
# le balayage du corpus, le rendu, le code de sortie) et lui passe le
# carnet deja lu et deja parse. Le module ne parle a PERSONNE.
try:
    import analyse.d5_prose_alignment_analyse as analyse
except ImportError:  # meme shim que les autres organes a module voisin
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import analyse.d5_prose_alignment_analyse as analyse

# Les symboles deplaces sont RELUS ici (une seule definition, dans le
# module) -- ils sont reexportes parce que d'autres scripts et les tests
# les importent depuis cet organe.
from analyse.d5_prose_alignment_analyse import (  # noqa: F401
    ABSOLUTE_TOLERANCE,
    EXCLUDE_PATTERNS,
    FR_DECIMAL_RE,
    MAX_NUMBER_VALUE,
    MIN_NUMBER_VALUE,
    MISSING_FROM_OUTPUTS_CELL_MIN,
    MISSING_FROM_OUTPUTS_CELL_RATIO,
    RELATIVE_TOLERANCE,
    SEMANTIC_FALSE_POSITIVE_HINTS,
    AlignmentFinding,
    NotebookAlignment,
    _ARXIV_HINT_RE,
    _ARXIV_ID_RE,
    _ATX_HEADING_LINE_RE,
    _BIBLIO_CONTEXT_RE,
    _BIBLIO_CONTEXT_WINDOW,
    _BIBLIO_EXTENDED_CONTEXT_RE,
    _BIBLIO_RANGE_RE,
    _BIBLIO_VOL_ISSUE_RE,
    _BIBLIO_YEAR_ON_LINE_RE,
    _DOI_PREFIX_RE,
    _DOI_SUFFIX_RE,
    _ENUMERATION_KEYWORDS_RE,
    _HEX_COLOR_RE,
    _HTML_COMMENT_RE,
    _HTML_TAG_RE,
    _LATEX_MATH_SPAN_RE,
    _MARKDOWN_IPYNB_LINK_RE,
    _MARKDOWN_TABLE_ROW_RE,
    _ORDERED_LIST_MARKER_LINE_RE,
    _PLAINTEXT_EXPONENT_RE,
    _STUB_OUTPUT_RE,
    _STUB_SOURCE_RE,
    _closest_output,
    _detect_prose_enumeration,
    _distinct_level_values,
    _distinct_levels,
    _extract_output_numbers,
    _extract_prose_numbers,
    _is_bibliographic_reference,
    _is_close,
    _is_code_defined_value,
    _is_notebook_cross_reference,
    _is_reference_identifier,
    _is_stub_code_cell,
    _latex_math_to_text,
    _parse_fr_number,
    _strip_html_tags,
)


# --------------------------------------------------------------------------- #
#  Alignement prose <-> outputs
# --------------------------------------------------------------------------- #


def analyze_notebook(path: str | os.PathLike) -> NotebookAlignment:
    """Analyse l'alignement prose <-> outputs pour un notebook.

    L'organe MESURE : il lit le carnet sur disque et le passe au module
    d'analyse, qui DECIDE (cf. analyse/d5_prose_alignment_analyse.py).
    """
    p = Path(path)
    try:
        nb = json.loads(p.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as exc:
        return NotebookAlignment(
            path=str(path), total_findings=0, findings=[],
            error=f"{type(exc).__name__}: {exc}",
        )
    return analyse.analyze_notebook_dict(nb, str(path))

# --------------------------------------------------------------------------- #
#  Walk full-corpus
# --------------------------------------------------------------------------- #


DEFAULT_INCLUDE_GLOBS = ("*.ipynb",)
DEFAULT_EXCLUDE_DIRS = (
    "_archive", "_archives", "archive", "archives",
    "node_modules", ".git", "__pycache__",
)


def iter_notebooks(
    root: Path,
    include_globs: tuple[str, ...] = DEFAULT_INCLUDE_GLOBS,
    exclude_dirs: tuple[str, ...] = DEFAULT_EXCLUDE_DIRS,
) -> Iterable[Path]:
    """Yield notebook paths under root, honoring exclusion dirs."""
    if not root.exists():
        return
    for dirpath, dirnames, filenames in os.walk(root):
        # Prune excluded dirs in-place so os.walk skips them.
        dirnames[:] = [d for d in dirnames if d not in exclude_dirs]
        for fn in filenames:
            if any(fn.endswith(g.lstrip("*")) for g in include_globs):
                yield Path(dirpath) / fn


def scan_corpus(
    root: str | os.PathLike,
    include_globs: tuple[str, ...] = DEFAULT_INCLUDE_GLOBS,
    exclude_dirs: tuple[str, ...] = DEFAULT_EXCLUDE_DIRS,
    limit: int | None = None,
) -> list[NotebookAlignment]:
    """Scan a corpus root, return list of NotebookAlignment.

    `limit` borne le travail du scan, pas seulement son resultat (#30736) :
    l'iteration s'arrete des que `limit` carnets ont ete ANALYSES, au lieu
    d'analyser le corpus entier puis de tronquer la liste. `None` (defaut)
    conserve le scan complet ; `limit <= 0` rend une liste vide sans lire.
    """
    root_path = Path(root)
    results: list[NotebookAlignment] = []
    if limit is not None and limit <= 0:
        return results
    for nb_path in iter_notebooks(root_path, include_globs, exclude_dirs):
        results.append(analyze_notebook(nb_path))
        if limit is not None and len(results) >= limit:
            break
    return results


# --------------------------------------------------------------------------- #
#  Reporting
# --------------------------------------------------------------------------- #


def render_text_report(results: list[NotebookAlignment]) -> str:
    """Format results as markdown text."""
    total_findings = sum(r.total_findings for r in results)
    n_pathological = sum(1 for r in results if r.is_pathological)
    by_cat: dict[str, int] = {}
    for r in results:
        for f in r.findings:
            by_cat[f.category] = by_cat.get(f.category, 0) + 1
    lines: list[str] = []
    lines.append(f"Total notebooks analyses : {len(results)}")
    lines.append(f"Notebooks avec >= 1 finding : {n_pathological}")
    lines.append(f"Total findings : {total_findings}")
    if by_cat:
        lines.append("Repartition par categorie :")
        for k, v in sorted(by_cat.items()):
            lines.append(f"  - {k} : {v}")
    lines.append("")
    lines.append("## Notebooks avec findings")
    lines.append("")
    lines.append("| Notebook | Findings | n_prose | n_outputs | Top finding |")
    lines.append("|---|---|---|---|---|")
    for r in sorted(results, key=lambda x: -x.total_findings):
        if r.total_findings == 0:
            continue
        top = r.findings[0]
        snippet = f"{top.category}: {top.prose_number:.4g} (cell[{top.cell_index}])"
        lines.append(
            f"| `{os.path.basename(r.path)}` | {r.total_findings} | "
            f"{r.n_prose_numbers} | {r.n_output_numbers} | {snippet} |"
        )
    return "\n".join(lines) + "\n"


# --------------------------------------------------------------------------- #
#  CLI
# --------------------------------------------------------------------------- #


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--root", default="MyIA.AI.Notebooks",
        help="Racine du corpus a scanner (defaut: MyIA.AI.Notebooks).",
    )
    parser.add_argument(
        "--notebook", help="Cible un notebook precis (sinon full-corpus).",
    )
    parser.add_argument(
        "--json-out", help="Ecrire le rapport JSON a ce chemin.",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Mode CI : exit 1 si >= 1 finding, exit 2 si usage/erreur.",
    )
    parser.add_argument(
        "--limit", type=int, default=0,
        help="Limiter le nombre de notebooks analyses (0 = pas de limite).",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = Path(args.root)
    if not root.exists():
        print(f"ERREUR: racine '{root}' inexistante.", file=sys.stderr)
        return 2
    if args.notebook:
        nb_path = Path(args.notebook)
        if not nb_path.exists():
            print(f"ERREUR: notebook '{nb_path}' inexistant.", file=sys.stderr)
            return 2
        results = [analyze_notebook(nb_path)]
    else:
        results = scan_corpus(root)
        if args.limit > 0:
            results = results[:args.limit]
    if args.json_out:
        _dump_json(results, args.json_out)
    print(render_text_report(results))
    if args.check and any(r.is_pathological for r in results):
        return 1
    return 0


def _dump_json(results: list, json_out: str) -> None:
    """Serialise la liste des `NotebookAlignment` au format JSON prevu par
    `--json-out`. Helper isole du CLI pour permettre les tests directs
    (cf `TestJsonOutDetails`, #14222)."""
    Path(json_out).write_text(json.dumps([
        {
            "path": r.path,
            "total_findings": r.total_findings,
            "n_prose_numbers": r.n_prose_numbers,
            "n_output_numbers": r.n_output_numbers,
            "n_markdown_cells": r.n_markdown_cells,
            "n_code_cells": r.n_code_cells,
            "findings": [
                {
                    "cell_index": f.cell_index,
                    "cell_kind": f.cell_kind,
                    "category": f.category,
                    "prose_number": f.prose_number,
                    "closest_output_number": f.closest_output_number,
                    "prose_text": f.prose_text,
                    # #14222 -- `--json-out` ne serialisait PAS `details`
                    # (ni `tolerance_used`, ni `cell_kind`), ce qui obligeait
                    # a re-invoquer `analyze_notebook` pour trier. Champs
                    # completes maintenant -- le test d'acceptance a besoin
                    # de `details` (porte l'orphelin a la tolerance pres) et
                    # de `tolerance_used` (porte la regle appliquee).
                    "tolerance_used": f.tolerance_used,
                    "details": f.details,
                }
                for f in r.findings
            ],
            "error": r.error,
        }
        for r in results
    ], indent=2, ensure_ascii=False), encoding="utf-8")


if __name__ == "__main__":
    sys.exit(main())
