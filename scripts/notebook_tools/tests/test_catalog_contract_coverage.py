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


def _catalogue_et_registre(tmp_path: Path, chemins_catalogue: list[str]):
    """Catalogue jetable + registre portant le contrat MGS-07 renomme."""
    doc = json.loads(DEFAULT_CONTRACTS_PATH.read_text(encoding="utf-8"))
    contract = doc["contracts"][0]
    contract["exposes"] = ["Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"]
    contract["exposes_ancien"] = ["Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"]
    catalogue = tmp_path / "catalog.json"
    catalogue.write_text(
        json.dumps([{"path": p} for p in chemins_catalogue]), encoding="utf-8")
    registre = tmp_path / "contracts.json"
    registre.write_text(json.dumps({"contracts": [contract]}), encoding="utf-8")
    return catalogue, registre


def test_exposes_ancien_rattache_avant_regeneration(tmp_path: Path) -> None:
    # Catalogue pas encore regenere : seul l'ancien nom y figure.
    catalogue, registre = _catalogue_et_registre(
        tmp_path, ["Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"])
    result = measure(catalogue, registre)
    assert result["with_contract"] == 1
    assert result["complete"] == 1
    assert result["dangling_exposes"] == []


def test_exposes_actuel_rattache_apres_regeneration(tmp_path: Path) -> None:
    # Catalogue regenere : seul le nouveau nom y figure.
    catalogue, registre = _catalogue_et_registre(
        tmp_path, ["Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"])
    result = measure(catalogue, registre)
    assert result["with_contract"] == 1
    assert result["complete"] == 1
    assert result["dangling_exposes"] == []


def test_ni_actuel_ni_ancien_reste_dangling(tmp_path: Path) -> None:
    catalogue, registre = _catalogue_et_registre(
        tmp_path, ["Search/Part4-Metaheuristics/Autre.ipynb"])
    result = measure(catalogue, registre)
    assert result["with_contract"] == 0
    assert result["dangling_exposes"] == [
        "Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb"]


def test_dangling_exposes_is_flagged(tmp_path: Path) -> None:
    # Un exposes vers un carnet absent du catalogue est signale, pas comptabilise.
    doc = json.loads(DEFAULT_CONTRACTS_PATH.read_text(encoding="utf-8"))
    contract = doc["contracts"][0]
    contract["exposes"] = ["Search/Part9-DoesNotExist/ghost.ipynb"]
    contract.pop("exposes_ancien", None)  # pas d'ancien chemin pour sauver le fantome
    registry = tmp_path / "contracts.json"
    registry.write_text(json.dumps({"contracts": [contract]}), encoding="utf-8")
    result = measure(DEFAULT_CATALOG_PATH, registry)
    assert result["with_contract"] == 0
    assert result["complete"] == 0
    assert result["dangling_exposes"] == ["Search/Part9-DoesNotExist/ghost.ipynb"]
