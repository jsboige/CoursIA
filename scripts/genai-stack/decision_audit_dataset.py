#!/usr/bin/env python3
"""Contrôler le jeu historique #488 et préparer des entrées sans étiquette.

Les constats sont des résumés figurant dans les commentaires de réévaluation,
pas les rapports d'audit originaux complets. Les étiquettes sont les décisions
rapportées en 2026, pas des vérités sur les carnets actuels ; certaines preuves
rapportées ne suffisent pas à établir seules le verdict. Ce petit échantillon de
convenance, déséquilibré et issu d'un seul audit, n'est pas un benchmark
représentatif et n'a pas de partition d'évaluation préenregistrée.
"""
from __future__ import annotations

import argparse
import json
from datetime import date
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

FIELDS = frozenset({"id", "finding", "target", "label", "evidence", "source", "label_date", "split_group"})
LABELS = frozenset({"false_positive", "confirmed"})


def load_dataset(path: Path) -> list[dict[str, str]]:
    """Lire les lignes JSON et refuser les identifiants répétés."""
    records: list[dict[str, str]] = []
    seen_ids: set[str] = set()
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            raise ValueError(f"Ligne {number} vide")
        record: Any = json.loads(line)
        if not isinstance(record, dict) or set(record) != FIELDS:
            raise ValueError(f"Ligne {number} : schéma invalide")
        if any(not isinstance(value, str) or not value.strip() for value in record.values()):
            raise ValueError(f"Ligne {number} : champ vide ou non textuel")
        if record["label"] not in LABELS:
            raise ValueError(f"Ligne {number} : étiquette inconnue")
        parsed = urlparse(record["source"])
        if (parsed.scheme != "https" or parsed.netloc != "github.com"
                or parsed.path != "/jsboige/CoursIA/issues/488"
                or not parsed.fragment.startswith("issuecomment-")
                or not parsed.fragment.removeprefix("issuecomment-").isdigit()):
            raise ValueError(f"Ligne {number} : source non reconnue")
        date.fromisoformat(record["label_date"])
        if record["id"] in seen_ids:
            raise ValueError(f"Ligne {number} : identifiant dupliqué")
        seen_ids.add(record["id"])
        records.append(record)
    if not records:
        raise ValueError("Jeu vide")
    return records


def check_disjoint_groups(left: list[dict[str, str]], right: list[dict[str, str]]) -> None:
    """Refuser les groupes partagés entre deux partitions proposées.

    Ce contrôle ne crée pas de partitions et ne garantit pas l'indépendance
    des groupes attribués, qui doit être examinée avant toute évaluation.
    """
    overlap = {r["split_group"] for r in left} & {r["split_group"] for r in right}
    if overlap:
        raise ValueError(f"Groupes présents dans les deux partitions : {sorted(overlap)}")


def model_input(record: dict[str, str]) -> dict[str, str]:
    """Ne transmettre ni verdict, ni justification, ni référence de réponse.

    La seule allégation ne suffit pas toujours à trancher : l'abstention et
    l'accès futur à des observations indépendantes doivent être étudiés.
    """
    return {key: record[key] for key in ("finding", "target")}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dataset", type=Path)
    args = parser.parse_args()
    records = load_dataset(args.dataset)
    counts = {label: sum(r["label"] == label for r in records) for label in sorted(LABELS)}
    print(json.dumps({"records": len(records), "labels": counts, "status": "historical_pilot_not_benchmark"}))


if __name__ == "__main__":
    main()
