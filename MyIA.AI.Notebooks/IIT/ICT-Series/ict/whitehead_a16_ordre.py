"""Case 28c : sensibilite de l'instrument A16 a l'ordre des regions.

Protocole fixe avant mesure : docs/ict/whitehead-a16-ordre-pre-enregistrement.md.
L'oracle est borne a des relations finies de taille au plus six ; il utilise
les primitives de dissection de la case 28, sans modifier son instrument.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

from . import whitehead_calibrated_null as calibration
from . import whitehead_extensive_connection as wec

RESULTS = Path(__file__).parent / "results" / "whitehead_a16_ordre_results.json"


def reverse_mask(size: int, mask: int) -> int:
    """Reindexe les sommets en ordre inverse, sans changer les aretes."""
    edges = calibration._edges(size)
    positions = {edge: index for index, edge in enumerate(edges)}
    result = 0
    for index, (first, second) in enumerate(edges):
        if mask & (1 << index):
            edge = (size - 1 - second, size - 1 - first)
            result |= 1 << positions[edge]
    return result


def instrument(size: int, mask: int) -> str:
    relation = calibration.relation_from_mask(size, mask)
    statuses, _ = wec.assess(relation, want_witness=False)
    return statuses[16]


def oracle(size: int, mask: int) -> tuple[str, dict | None]:
    """Recherche exhaustive avec les primitives de l'organe ; temoins explicites."""
    relation = calibration.relation_from_mask(size, mask)
    relation.prepare()
    indeterminate = False
    witness = None
    for region in range(size):
        masks, state, _ = relation.dissection_masks(region, want=1 << size)
        if state != wec.ENUM_EXACTE:
            indeterminate = True
        if witness is not None:
            continue
        for members in masks:
            if not relation.dissects_mask(region, members):
                raise ValueError("dissection proposee invalide")
            for other in range(size):
                if other != region and relation.dissects_mask(other, members):
                    witness = {"region": region, "autre": other, "membres": members}
                    break
            if witness is not None:
                break
    if indeterminate:
        return "partiel", witness
    return ("false", witness) if witness is not None else ("true", None)


def census(size: int) -> dict:
    """Compte les graphes etiquetes et compare deux ordres au meme oracle."""
    pairs: Counter[str] = Counter()
    order_mismatch = false_negative = reverse_false_negative = false_positive = 0
    indeterminate = oracle_mismatch = 0
    first_order = first_false_negative = first_reverse_false_negative = None
    total = 1 << (size * (size - 1) // 2)
    for mask in range(total):
        reversed_mask = reverse_mask(size, mask)
        first = instrument(size, mask)
        second = instrument(size, reversed_mask)
        expected, witness = oracle(size, mask)
        reverse_expected, _ = oracle(size, reversed_mask)
        pairs[f"{first}/{second}"] += 1
        if expected != reverse_expected:
            oracle_mismatch += 1
        if "partiel" in (expected, reverse_expected, first, second):
            indeterminate += 1
            continue
        if first != second:
            order_mismatch += 1
            if first_order is None:
                first_order = {"masque": mask, "inverse": reversed_mask,
                               "normal": first, "inverse_statut": second,
                               "oracle": expected, "temoin": witness}
        if expected == "false" and first == "true":
            false_negative += 1
            if first_false_negative is None:
                first_false_negative = {"masque": mask, "temoin": witness}
        if expected == "false" and second == "true":
            reverse_false_negative += 1
            if first_reverse_false_negative is None:
                first_reverse_false_negative = {"masque": mask, "temoin": witness}
        if expected == "true" and (first == "false" or second == "false"):
            false_positive += 1
    return {
        "taille": size, "relations": total, "paires_statuts": dict(sorted(pairs.items())),
        "desaccords_ordre": order_mismatch, "premier_desaccord": first_order,
        "faux_negatifs": false_negative, "premier_faux_negatif": first_false_negative,
        "faux_negatifs_inverse": reverse_false_negative,
        "premier_faux_negatif_inverse": first_reverse_false_negative,
        "faux_positifs": false_positive, "indecis": indeterminate,
        "desaccords_oracle": oracle_mismatch,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=RESULTS)
    args = parser.parse_args()
    report = {"protocole": "docs/ict/whitehead-a16-ordre-pre-enregistrement.md",
              "recensements": [census(size) for size in (5, 6)]}
    args.output.write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8", newline="\n",
    )


if __name__ == "__main__":
    main()
