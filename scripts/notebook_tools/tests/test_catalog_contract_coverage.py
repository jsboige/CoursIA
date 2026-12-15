"""Tests de la mesure de couverture des contrats de capacite (#30992).

Le point central : ``complete`` ne monte que sur un contrat VALIDE. Un registre
dont l'unique contrat est incomplet compte le carnet dans ``with_contract`` mais
pas dans ``complete`` — c'est ce qui rend la mesure sensible a la qualite des
contrats, pas seulement a leur presence.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from capability_contract import DEFAULT_CONTRACTS_PATH  # noqa: E402
from catalog_contract_coverage import DEFAULT_CATALOG_PATH, measure  # noqa: E402


def test_real_coverage_counts_mgs() -> None:
    result = measure(DEFAULT_CATALOG_PATH, DEFAULT_CONTRACTS_PATH)
    assert result["total"] > 0
    assert result["with_contract"] >= 1
    assert result["complete"] >= 1
    # Ici : un seul contrat, complet, sur un carnet present au catalogue.
    assert result["complete"] == result["with_contract"]
    assert result["dangling_exposes"] == []


def test_incomplete_contract_lowers_complete(tmp_path: Path) -> None:
    doc = json.loads(DEFAULT_CONTRACTS_PATH.read_text(encoding="utf-8"))
    contract = doc["contracts"][0]
    del contract["failures"]  # rend le contrat incomplet
    registry = tmp_path / "contracts.json"
    registry.write_text(json.dumps({"contracts": [contract]}), encoding="utf-8")
    result = measure(DEFAULT_CATALOG_PATH, registry)
    assert result["with_contract"] == 1
    assert result["complete"] == 0


def test_dangling_exposes_is_flagged(tmp_path: Path) -> None:
    # Un exposes vers un carnet absent du catalogue est signale, pas comptabilise.
    doc = json.loads(DEFAULT_CONTRACTS_PATH.read_text(encoding="utf-8"))
    contract = doc["contracts"][0]
    contract["exposes"] = ["Search/Part9-DoesNotExist/ghost.ipynb"]
    registry = tmp_path / "contracts.json"
    registry.write_text(json.dumps({"contracts": [contract]}), encoding="utf-8")
    result = measure(DEFAULT_CATALOG_PATH, registry)
    assert result["with_contract"] == 0
    assert result["complete"] == 0
    assert result["dangling_exposes"] == ["Search/Part9-DoesNotExist/ghost.ipynb"]
