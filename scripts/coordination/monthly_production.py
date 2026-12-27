#!/usr/bin/env python3
"""Comptage mensuel reproductible des PR fusionnées depuis un export GitHub.

L'export attendu est celui de ``gh api --paginate --slurp`` sur l'endpoint
``repos/OWNER/REPO/pulls?state=closed&per_page=100``. Les autres indicateurs de
production restent inconnus : ils ne sont ni déduits des PR ni assimilés à zéro.
"""

from __future__ import annotations

import argparse
import calendar
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


def count_month(pages: Any, month: str) -> dict[str, Any]:
    """Compte les PR d'un mois UTC ; l'exhaustivité de l'export reste à vérifier."""
    try:
        start = datetime.strptime(month, "%Y-%m").replace(tzinfo=timezone.utc)
    except ValueError as exc:
        raise ValueError("Le mois doit être au format AAAA-MM") from exc
    if start.strftime("%Y-%m") != month:
        raise ValueError("Le mois doit être au format AAAA-MM")
    if not isinstance(pages, list) or not all(isinstance(page, list) for page in pages):
        raise ValueError("L'export doit être une liste de pages GitHub")
    seen: dict[int, str] = {}
    closed_without_merge: set[int] = set()
    for page in pages:
        for pr in page:
            if (not isinstance(pr, dict) or type(pr.get("number")) is not int
                    or pr["number"] <= 0 or "merged_at" not in pr):
                raise ValueError("PR mal formée : number et merged_at sont requis")
            value = pr["merged_at"]
            if value is None:
                if pr["number"] in seen:
                    raise ValueError(f"États contradictoires pour la PR {pr['number']}")
                closed_without_merge.add(pr["number"])
                continue
            if pr["number"] in closed_without_merge:
                raise ValueError(f"États contradictoires pour la PR {pr['number']}")
            if not isinstance(value, str):
                raise ValueError("merged_at doit être une date ou null")
            try:
                date = datetime.fromisoformat(value.replace("Z", "+00:00"))
                if date.utcoffset() is None:
                    raise ValueError("fuseau manquant")
                normalized = date.astimezone(timezone.utc).isoformat()
            except ValueError as exc:
                raise ValueError(f"Date merged_at invalide pour la PR {pr['number']}") from exc
            number = pr["number"]
            if number in seen and seen[number] != normalized:
                raise ValueError(f"Dates de fusion contradictoires pour la PR {number}")
            seen[number] = normalized
    end = start.replace(day=calendar.monthrange(start.year, start.month)[1], hour=23, minute=59, second=59, microsecond=999999)
    numbers = sorted(n for n, value in seen.items() if start <= datetime.fromisoformat(value) <= end)
    return {
        "mois_utc": month,
        "source": "export GitHub pulls fermées, fourni par l'utilisateur",
        "date_export": None,
        "niveau": "rapporte depuis l'export ; exhaustivite non verifiee",
        "pr_fusionnees_dans_export": len(numbers),
        "numeros_pr": numbers,
        "exhaustivite_export": "non verifiee",
        "carnets_executes": None,
        "preuves_verifiees": None,
        "series_ouvertes_ou_consolidees": None,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="Export JSON paginé GitHub")
    parser.add_argument("mois", help="Mois UTC, AAAA-MM")
    args = parser.parse_args()
    try:
        result = count_month(json.loads(args.export.read_text(encoding="utf-8")), args.mois)
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
