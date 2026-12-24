"""Travers complet d'un contrat de capacite : decouverte -> invocation -> verification (#30992).

Livraison 3 (pilote) de #30992. Le carnet MGS-07-TSP-CSharp est deja expose par un
bridge (``// POST /search/tsp``) ; il est ici invoque par une CLI qui REUTILISE
le meme coeur (``mgs_tsp_gateway_driver.py`` -> ``mgs_tsp_core.run``) au lieu de
dupliquer la logique. Ce script demontre le travers complet, publie AVEC SON
ECHEC :

  1. DECOUVERTE   — depuis le catalogue seul : quelle capacite le carnet expose,
                    son cout, ses etats d'echec declares (le contrat).
  2. INVOCATION   — un cas de SUCCES (payload valide -> tour) et un cas d'ECHEC
                    (payload hors bornes -> le code d'echec que le contrat declare).
  3. VERIFICATION — la sortie reelle est confrontee aux invariants du contrat ;
                    l'echec observe doit matcher un etat d'echec declare.

Le script sort 0 si le travers complet tient (succes verifie + echec conformes
au contrat), 1 sinon. Il est le temoin executable du contrat.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from capability_contract import contracts_for_entry  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
MGS_NOTEBOOK = "Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"
CLI_REL = "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/mgs_tsp_gateway_driver.py"

# Cas de SUCCES : 6 villes, GA de petite taille (rapide, deterministic par seed).
SUCCESS_PAYLOAD: dict[str, Any] = {
    "cities": [
        {"name": "a", "x": 0.0, "y": 0.0},
        {"name": "b", "x": 10.0, "y": 0.0},
        {"name": "c", "x": 10.0, "y": 10.0},
        {"name": "d", "x": 0.0, "y": 10.0},
        {"name": "e", "x": 5.0, "y": 5.0},
        {"name": "f", "x": 20.0, "y": 5.0},
    ],
    "algorithm": "ga",
    "params": {"population": 40, "generations": 60, "seed": 7},
}

# Cas d'ECHEC : 2 villes, sous le minimum declare (4) -> code 2 (entree invalide).
FAILURE_PAYLOAD: dict[str, Any] = {
    "cities": [
        {"name": "a", "x": 0.0, "y": 0.0},
        {"name": "b", "x": 1.0, "y": 1.0},
    ],
}


def _invoke(cli: Path, payload: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    """Invoque la CLI (corps JSON sur stdin) ; renvoie (code de sortie, doc JSON)."""
    env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
    proc = subprocess.run(
        [sys.executable, str(cli)],
        input=json.dumps(payload, ensure_ascii=False),
        capture_output=True, text=True, encoding="utf-8", timeout=120, env=env,
    )
    try:
        doc = json.loads(proc.stdout)
    except json.JSONDecodeError:
        doc = {"status": "unparsed", "raw": proc.stdout}
    return proc.returncode, doc


def run_crossing(notebook: str) -> int:
    problems: list[str] = []

    # 1. DECOUVERTE — le catalogue rattache ce carnet a une capacite contractee.
    contracts = contracts_for_entry(notebook)
    if not contracts:
        print("DECOUVERTE: aucune capacite contractee n'expose ce carnet", file=sys.stderr)
        return 1
    contract = contracts[0]
    declared_failure_codes = {f["code"] for f in contract.get("failures", [])}
    print(f"[1] DECOUVERTE  capacite={contract['id']}")
    print(f"    cout        : {contract.get('cost')}")
    print(f"    echecs      : {sorted(declared_failure_codes)}")

    cli = REPO_ROOT / CLI_REL

    # 2a. INVOCATION — cas de succes.
    rc_ok, ok_doc = _invoke(cli, SUCCESS_PAYLOAD)
    print(f"[2a] INVOCATION  succes : exit={rc_ok} status={ok_doc.get('status')}")
    # 3a. VERIFICATION — invariants du contrat sur la sortie reelle.
    if rc_ok != 0 or ok_doc.get("status") != "ok":
        problems.append(f"succes : exit={rc_ok} status={ok_doc.get('status')} inattendus")
    else:
        data = ok_doc.get("data", {})
        tour = data.get("best_tour", [])
        distance = data.get("distance", 0)
        input_names = sorted(c["name"] for c in SUCCESS_PAYLOAD["cities"])
        if sorted(tour) != input_names:
            problems.append("invariant : best_tour n'est pas une permutation des villes d'entree")
        if not (isinstance(distance, (int, float)) and distance > 0):
            problems.append(f"invariant : distance={distance!r} n'est pas > 0")
        else:
            print(f"[3a] VERIFICATION  permutation OK, distance={distance}")

    # 2b. INVOCATION — cas d'echec.
    rc_bad, bad_doc = _invoke(cli, FAILURE_PAYLOAD)
    print(f"[2b] INVOCATION  echec  : exit={rc_bad} status={bad_doc.get('status')}")
    # 3b. VERIFICATION — l'echec observe est un etat d'echec DECLARE par le contrat.
    if rc_bad not in declared_failure_codes:
        problems.append(f"echec : exit={rc_bad} hors des etats declares {sorted(declared_failure_codes)}")
    else:
        print(f"[3b] VERIFICATION  echec conforme au contrat (code {rc_bad})")

    if problems:
        for problem in problems:
            print("NON CONFORME : " + problem, file=sys.stderr)
        return 1
    print("TRAVERS COMPLET OK : decouverte -> invocation (succes + echec) -> verification, conforme au contrat.")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="capability_contract_crossing.py",
        description="Travers complet decouverte -> invocation -> verification d'un contrat de capacite.",
    )
    parser.add_argument("--notebook", default=MGS_NOTEBOOK,
                        help="carnet du catalogue a traverser (defaut : le pilote MGS-07-TSP-CSharp)")
    args = parser.parse_args(argv)
    return run_crossing(args.notebook)


if __name__ == "__main__":
    sys.exit(main())
