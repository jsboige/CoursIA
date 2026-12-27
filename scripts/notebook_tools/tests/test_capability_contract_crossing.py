"""Tests du travers complet d'un contrat de capacite (#30992, pilote MGS-07-TSP-CSharp)."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from capability_contract_crossing import (  # noqa: E402
    FAILURE_PAYLOAD,
    MGS_NOTEBOOK,
    SUCCESS_PAYLOAD,
    run_crossing,
)


def test_crossing_holds_for_mgs_pilot() -> None:
    # Le travers complet (decouverte -> invocation succes+echec -> verification)
    # tient pour le pilote MGS-07-TSP-CSharp : le script sort 0.
    assert run_crossing(MGS_NOTEBOOK) == 0


def test_payloads_are_the_documented_cases() -> None:
    # Le cas de succes est valide (6 villes) ; le cas d'echec est sous le minimum
    # declare (4 villes) -> il doit produire le code d'echec 2 du contrat.
    assert len(SUCCESS_PAYLOAD["cities"]) == 6
    assert len(FAILURE_PAYLOAD["cities"]) == 2
