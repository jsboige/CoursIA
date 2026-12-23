#!/usr/bin/env python3
"""Garde anti-regression : tables « vainqueur » contre sortie commitee.

Calibrage CI de la campagne d'audit pedagogique #32488 (dispatch
coordinateur du 16/12/2026, « temoin aveugle »). Le hazard garde : une
table markdown declare un vainqueur par instance alors que la sortie
commitee d'une cellule de code voisine calcule un vainqueur different.

Cas fondateur (Tweety-02-Basic-Logics-Python, cellule 23 contre 22) :
la table declare « Pigeonhole : CaDiCaL » et « Latin Square : Glucose »,
alors que la sortie commitee calcule « MiniSat le plus rapide » sur
Pigeonhole (335.42ms contre 425.60ms a CaDiCaL) et « CaDiCaL le plus
rapide » sur Latin Square (2.62ms contre 2.71ms a Glucose).

Tranche 2 (calibrage #32488) : l'organe confronte aussi les quantificateurs
de prose (« aucune erreur », « tous les tests passent », « le seul echec »)
aux sorties voisines, et les contradictions markdown-contre-markdown (cas
SL-01, cellules 59 et 60). Le controle reste ADVISORY.

La PREUVE (extraction des affirmations, des preuves de sortie et de la
confrontation) vit dans un module PUR et teste :
`scripts/ci/universal_claims.py`. L'organe relit les memes noms depuis
ce module -- une seule definition, deux consommateurs, jamais deux
copies qui divergeraient.

Usage :
    python scripts/check_universal_claims_output.py <carnet.ipynb> [...]
    python scripts/check_universal_claims_output.py --json <carnet> [...]

Sortie : 0 CLEAN, 1 CONSTAT (contradiction -- advisory), 2 ERREUR.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

_CI_DIR = str(Path(__file__).resolve().parent / "ci")
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)
from universal_claims import (  # noqa: E402
    KIND_MARKDOWN,
    KIND_QUANTIFIER,
    WINDOW,
    check_notebook,
)


def _render_finding(finding: dict) -> str:
    """Une ligne par constat, selon la classe definie par le module."""
    kind = finding.get("kind", "winner")
    if kind == KIND_QUANTIFIER:
        return (
            f"  CONTRADICTION quantificateur (cell {finding['cell_idx']}, "
            f"sortie cell {finding['evidence_cell_idx']}) : "
            f"{finding['quantifier']} ... {finding['outcome']} -- "
            f"prose « {finding['declared']} », sortie « {finding['actual']} »"
        )
    if kind == KIND_MARKDOWN:
        return (
            f"  CONTRADICTION markdown (cell {finding['cell_idx']} vs cell "
            f"{finding['other_cell_idx']}) : {finding['criterion']} -- "
            f"table « {finding['entity']} : {finding['declared']} », "
            f"prose « {finding['actual']} »"
        )
    return (
        f"  CONTRADICTION (cell {finding['cell_idx']}) : {finding['instance']} -- "
        f"table « {finding['declared']} », sortie « {finding['actual']} » "
        f"({finding['source']})"
    )


def render(result: dict) -> str:
    lines = [f"{result.get('path', '?')}: {result['verdict']}"]
    if result["verdict"] == "ERROR":
        for err in result.get("errors", []):
            lines.append(f"  ERREUR: {err}")
        return "\n".join(lines)
    lines.append(f"  affirmations parcourues : {result['claims_scanned']}")
    lines.append(
        "  quantificateurs de prose : "
        f"{result.get('quantifier_claims_scanned', 0)}"
    )
    lines.append(
        "  lignes de comparaison markdown : "
        f"{result.get('markdown_rows_scanned', 0)}"
    )
    for finding in result.get("findings", []):
        lines.append(_render_finding(finding))
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Detecte les tables markdown « vainqueur » qui contredisent la "
            "sortie commitee des cellules de code voisines (#32488)."
        ),
        epilog=(
            "Exit: 0 CLEAN, 1 constat advisory (contradiction), 2 ERREUR. "
            "Utiliser --json pour la consommation CI."
        ),
    )
    ap.add_argument("notebooks", nargs="+", help="chemins de .ipynb")
    ap.add_argument(
        "--window", type=int, default=WINDOW,
        help=f"cellules de code precedentes aConsiderer (defaut {WINDOW})",
    )
    ap.add_argument(
        "--json", action="store_true", dest="as_json",
        help="sortie JSON (un resultat par carnet)",
    )
    args = ap.parse_args()
    if args.window < 1:
        ap.error("--window must be a positive integer")

    results: list[dict] = []
    for nb_path in args.notebooks:
        p = Path(nb_path)
        if not p.exists():
            results.append({
                "path": str(p),
                "verdict": "ERROR",
                "errors": [f"file not found: {p}"],
                "claims_scanned": 0,
                "findings": [],
            })
            continue
        try:
            nb = json.loads(p.read_text(encoding="utf-8"))
        except Exception as e:
            results.append({
                "path": str(p),
                "verdict": "ERROR",
                "errors": [f"json.loads failed: {e}"],
                "claims_scanned": 0,
                "findings": [],
            })
            continue
        result = check_notebook(nb, window=args.window)
        result["path"] = str(p)
        results.append(result)

    if args.as_json:
        print(json.dumps(results, ensure_ascii=False, indent=2))
    else:
        for r in results:
            print(render(r))
            print()

    errored = sum(1 for r in results if r["verdict"] == "ERROR")
    if errored:
        return 2
    contradicted = sum(
        1 for r in results if r["verdict"] == "CONTRADICTION_DETECTED"
    )
    return 1 if contradicted else 0


if __name__ == "__main__":
    sys.exit(main())