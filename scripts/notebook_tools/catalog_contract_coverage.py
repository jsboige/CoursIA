"""Mesure de couverture des contrats de capacite sur le catalogue (#30992).

Livraison 2 de #30992 : une commande qui dit, sur les N entrees du catalogue,
combien portent un contrat de capacite COMPLET. Le nombre est DATÉ : c'est ce
qui rend la couverture falsifiable (pas de « complet » sans cette mesure).

La mesure croise deux sources, sans dependre du champ ``capability_contracts``
que le generateur ajoutera au catalogue (absent du catalogue committe sur une
branche feature) :

* le CATALOGUE (``COURSE_CATALOG.generated.json``) donne l'ensemble des chemins
  de carnets et le total N ;
* le REGISTRE des contrats (``docs/notebook-metadata/capability-contracts.json``)
  est la source de verite des capacites : chaque ``exposes`` nomme les carnets
  qu'elle expose.

Definitions :
  * ``total``         = nombre d'entrees du catalogue ;
  * ``with_contract`` = carnets exposes par au moins UN contrat declare
                        (complet ou non) ;
  * ``complete``      = carnets exposes par au moins un contrat COMPLET
                        (``validate_contract`` sans manques) ;
  * ``dangling_exposes`` = chemins declares dans un ``exposes`` mais absents
                        du catalogue, y compris par leur ancien chemin
                        (``exposes_ancien``) — incoherence a corriger.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from capability_contract import DEFAULT_CONTRACTS_PATH, validate_contract  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_CATALOG_PATH = REPO_ROOT / "COURSE_CATALOG.generated.json"


def measure(catalog_path: Path, registry_path: Path) -> dict[str, Any]:
    """Croise catalogue et registre ; renvoie le compte de couverture date."""
    catalog = json.loads(catalog_path.read_text(encoding="utf-8"))
    all_paths = {entry["path"].replace("\\", "/") for entry in catalog}
    total = len(catalog)

    doc = json.loads(registry_path.read_text(encoding="utf-8"))
    contracts = doc.get("contracts", [])
    if not isinstance(contracts, list):
        raise ValueError("registre : le champ 'contracts' doit etre une liste")

    with_contract: set[str] = set()
    complete: set[str] = set()
    dangling: set[str] = set()
    for contract in contracts:
        if not isinstance(contract, dict):
            continue
        is_complete = not validate_contract(contract)
        # Un carnet renomme porte son nouvel exposes ET son ancien chemin :
        # le catalogue genere, non regenere entre-temps, ne connait que
        # l'ancien. L'un ou l'autre suffit a rattacher le contrat.
        anciens = {str(raw).replace("\\", "/")
                   for raw in contract.get("exposes_ancien", [])}
        for raw in contract.get("exposes", []):
            path = str(raw).replace("\\", "/")
            if path not in all_paths and not anciens & all_paths:
                dangling.add(path)
                continue
            with_contract.add(path)
            if is_complete:
                complete.add(path)

    return {
        "date": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%d"),
        "total": total,
        "with_contract": len(with_contract),
        "complete": len(complete),
        "dangling_exposes": sorted(dangling),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="catalog_contract_coverage.py",
        description="Couverture des contrats de capacite sur le catalogue (nombre date).",
    )
    parser.add_argument("--catalog", default=str(DEFAULT_CATALOG_PATH),
                        help="chemin du catalogue genere (defaut : COURSE_CATALOG.generated.json)")
    parser.add_argument("--registry", default=str(DEFAULT_CONTRACTS_PATH),
                        help="chemin du registre des contrats de capacite")
    parser.add_argument("--json", action="store_true", help="sortie JSON (machine)")
    args = parser.parse_args(argv)

    result = measure(Path(args.catalog), Path(args.registry))
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(
            f"{result['date']}  "
            f"complete={result['complete']}  "
            f"with_contract={result['with_contract']}  "
            f"total={result['total']}"
        )
        if result["dangling_exposes"]:
            print("dangling (declares hors catalogue) : "
                  + ", ".join(result["dangling_exposes"]), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
