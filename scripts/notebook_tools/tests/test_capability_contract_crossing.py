"""Tests du travers complet d'un contrat de capacite (#30992, pilote MGS-07-TSP-CSharp)."""

import importlib.util
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from capability_contract_crossing import (  # noqa: E402
    CLI_REL,
    FAILURE_PAYLOAD,
    MGS_NOTEBOOK,
    REPO_ROOT,
    SUCCESS_PAYLOAD,
    run_crossing,
)


def _prerequisites_problems() -> list[str]:
    """Ce qui manque pour servir le carnet (noyau C#, DLL du sous-module, passerelle)."""
    spec = importlib.util.spec_from_file_location("mgs_tsp_gateway_driver", REPO_ROOT / CLI_REL)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.missing_prerequisites()


def test_crossing_holds_for_mgs_pilot() -> None:
    # Le travers complet (decouverte -> invocation succes+echec -> verification)
    # tient pour le pilote MGS-07-TSP-CSharp quand le service C# est servable :
    # la passerelle demarre sur un port libre et le script sort 0. Sans noyau C#
    # ni DLL du sous-module, le service ne peut pas etre servi (CI comprise) :
    # le test se saute en citant #35056.
    problems = _prerequisites_problems()
    if problems:
        pytest.skip("service TSP C# non servable ici : " + " ; ".join(problems) + " (#35056)")
    assert run_crossing(MGS_NOTEBOOK) == 0


def test_payloads_are_the_documented_cases() -> None:
    # Le cas de succes est valide (6 villes) ; le cas d'echec est sous le minimum
    # declare (4 villes) -> il doit produire le code d'echec 2 du contrat.
    assert len(SUCCESS_PAYLOAD["cities"]) == 6
    assert len(FAILURE_PAYLOAD["cities"]) == 2
