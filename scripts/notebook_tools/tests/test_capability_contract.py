"""Tests du validateur de contrat de capacite (#30992).

Le point central est le CAS NEGATIF : une entree incomplete doit etre REFUSEE
(``validate_contract`` renvoie des manques ; ``load_contracts`` leve
``ValueError``). Le generateur, lui, est fail-ouvert : il n'attache que les
contrats complets.
"""

import json
import sys
from pathlib import Path

import pytest

# Raccord du module sous test (scripts/notebook_tools/).
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from capability_contract import (  # noqa: E402
    DEFAULT_CONTRACTS_PATH,
    contracts_for_entry,
    load_contracts,
    validate_contract,
)

MGS_NOTEBOOK = "Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"


def _load_real_contract() -> dict:
    doc = json.loads(DEFAULT_CONTRACTS_PATH.read_text(encoding="utf-8"))
    return doc["contracts"][0]


def test_real_registry_is_complete() -> None:
    contracts = load_contracts()
    assert len(contracts) >= 1
    assert all(not validate_contract(c) for c in contracts)


def test_valid_contract_has_no_problems() -> None:
    assert validate_contract(_load_real_contract()) == []


def test_missing_required_group_is_refused() -> None:
    contract = _load_real_contract()
    del contract["failures"]
    problems = validate_contract(contract)
    assert any("failures" in p for p in problems)


def test_no_cost_dimension_is_refused() -> None:
    contract = _load_real_contract()
    contract["cost"] = {}
    problems = validate_contract(contract)
    assert any("cost" in p for p in problems)


def test_incomplete_entry_refused_by_loader(tmp_path: Path) -> None:
    # Une entree incomplete, ecrite dans un registre, est REFUSEE par load_contracts.
    contract = _load_real_contract()
    del contract["invariants"]
    registry = tmp_path / "contracts.json"
    registry.write_text(json.dumps({"contracts": [contract]}), encoding="utf-8")
    with pytest.raises(ValueError):
        load_contracts(registry)


def test_contracts_for_entry_matches_exposes() -> None:
    assert [c["id"] for c in contracts_for_entry(MGS_NOTEBOOK)] == ["mgs-tsp-optimize"]
    assert contracts_for_entry("Search/Part1-Foundations/x.ipynb") == []


def test_unknown_root_field_is_refused() -> None:
    # additionalProperties: false — un champ inconnu en racine est refuse.
    contract = _load_real_contract()
    contract["champ_inconnu"] = "x"
    problems = validate_contract(contract)
    assert any("inconnu" in p for p in problems)


def test_duplicate_exposes_is_refused() -> None:
    # uniqueItems sur exposes — un doublon est refuse.
    contract = _load_real_contract()
    exposes = contract["exposes"]
    contract["exposes"] = [exposes[0], exposes[0]]
    problems = validate_contract(contract)
    assert any("doublon" in p for p in problems)
