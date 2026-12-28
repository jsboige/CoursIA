"""Travers complet d'un contrat de capacite : decouverte -> invocation -> verification (#30992).

Livraison 3 (pilote) de #30992, branchee sur le service C# de #35056 (tranche 8).
Le carnet MGS-07-TSP-CSharp expose ``POST /search/tsp`` sous Kernel Gateway ; il
est ici invoque par une CLI (``mgs_tsp_gateway_driver.py``) qui est le client
HTTP de ce service. Ce script demontre le travers complet, publie AVEC SON ECHEC :

  1. DECOUVERTE   — depuis le catalogue seul : quelle capacite le carnet expose,
                    son cout, ses etats d'echec declares (le contrat).
  2. INVOCATION   — un cas de SUCCES (payload valide -> tour) et un cas d'ECHEC
                    (payload hors bornes -> le code d'echec que le contrat declare).
  3. VERIFICATION — la sortie reelle est confrontee aux invariants du contrat ;
                    l'echec observe doit matcher un etat d'echec declare.

Le service est vise par ``--url``, sinon par la variable d'environnement
``MGS_TSP_URL``, sinon lance ici : la passerelle demarre sur un port libre par
``serve()`` du driver (carnet C#, noyau .NET Interactive). Sans noyau C# ni DLL
du sous-module, le service n'est pas servable : sortie 3, message nommant ce qui
manque (c'est le cas en CI, ou le test correspondant se saute en citant #35056).

Le script sort 0 si le travers complet tient (succes verifie + echec conforme au
contrat), 1 sinon, 3 si le service n'a pas pu etre joint. Il est le temoin
executable du contrat.
"""

from __future__ import annotations

import argparse
import contextlib
import importlib.util
import json
import os
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from capability_contract import contracts_for_entry  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
MGS_NOTEBOOK = "Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"
CLI_REL = "MyIA.AI.Notebooks/Search/Part4-Metaheuristics/mgs_tsp_gateway_driver.py"
URL_ENV = "MGS_TSP_URL"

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


class ServiceUnavailable(Exception):
    """Le service TSP ne peut pas etre servi ici (preconditions absentes)."""


def _load_driver(cli: Path) -> Any:
    """Charge le module du driver (client HTTP + lanceur de la passerelle)."""
    spec = importlib.util.spec_from_file_location("mgs_tsp_gateway_driver", cli)
    if spec is None or spec.loader is None:
        raise ServiceUnavailable(f"driver introuvable : {cli}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@contextlib.contextmanager
def _service(cli: Path, url: str | None) -> Iterator[str]:
    """Rend l'URL du service : `url`, sinon MGS_TSP_URL, sinon la passerelle lancee ici."""
    explicit = url or os.environ.get(URL_ENV)
    if explicit:
        yield explicit
        return
    driver = _load_driver(cli)
    problems = driver.missing_prerequisites()
    if problems:
        raise ServiceUnavailable(" ; ".join(problems))
    with driver.serve() as base:
        yield base + driver.ROUTE


def _invoke(cli: Path, payload: dict[str, Any], url: str) -> tuple[int, dict[str, Any]]:
    """Invoque la CLI (corps JSON sur stdin, service a `url`) ; renvoie (code, doc)."""
    env = {**os.environ, "PYTHONIOENCODING": "utf-8"}
    proc = subprocess.run(
        [sys.executable, str(cli), "--url", url],
        input=json.dumps(payload, ensure_ascii=False),
        capture_output=True, text=True, encoding="utf-8", timeout=300, env=env,
    )
    try:
        doc = json.loads(proc.stdout)
    except json.JSONDecodeError:
        doc = {"status": "unparsed", "raw": proc.stdout}
    return proc.returncode, doc


def _check(contract: dict[str, Any], ok_doc: dict[str, Any], bad_rc: int,
           bad_doc: dict[str, Any], ok_rc: int) -> list[str]:
    """Verifie la sortie reelle contre les invariants et etats d'echec du contrat."""
    problems: list[str] = []
    declared_failure_codes = {f["code"] for f in contract.get("failures", [])}
    if ok_rc != 0 or ok_doc.get("status") != "ok":
        problems.append(f"succes : exit={ok_rc} status={ok_doc.get('status')} inattendus")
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
    if bad_rc not in declared_failure_codes:
        problems.append(f"echec : exit={bad_rc} hors des etats declares {sorted(declared_failure_codes)}")
    else:
        print(f"[3b] VERIFICATION  echec conforme au contrat (code {bad_rc})")
    return problems


def run_crossing(notebook: str, url: str | None = None) -> int:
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
    try:
        with _service(cli, url) as service_url:
            print(f"[2] INVOCATION  service={service_url}")
            # 2a. INVOCATION — cas de succes.
            rc_ok, ok_doc = _invoke(cli, SUCCESS_PAYLOAD, service_url)
            print(f"[2a] INVOCATION  succes : exit={rc_ok} status={ok_doc.get('status')}")
            # 2b. INVOCATION — cas d'echec.
            rc_bad, bad_doc = _invoke(cli, FAILURE_PAYLOAD, service_url)
            print(f"[2b] INVOCATION  echec  : exit={rc_bad} status={bad_doc.get('status')}")
    except ServiceUnavailable as exc:
        print(f"SERVICE INDISPONIBLE : {exc} (#35056)", file=sys.stderr)
        return 3

    problems = _check(contract, ok_doc, rc_bad, bad_doc, rc_ok)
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
    parser.add_argument("--url", default=None,
                        help=f"adresse du service TSP (defaut : {URL_ENV}, sinon passerelle lancee ici)")
    args = parser.parse_args(argv)
    return run_crossing(args.notebook, args.url)


if __name__ == "__main__":
    sys.exit(main())
