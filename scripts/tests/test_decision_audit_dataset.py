"""Contrôles du pilote historique de décisions d'audit."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "decision_audit_dataset", ROOT / "scripts/genai-stack/decision_audit_dataset.py"
)
assert SPEC and SPEC.loader
module = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(module)
DATA = ROOT / "scripts/results/decision_audit_488.jsonl"


def test_livrable_has_both_historical_labels() -> None:
    records = module.load_dataset(DATA)
    assert {record["label"] for record in records} == {"confirmed", "false_positive"}
    assert len(records) >= 10


def test_model_input_excludes_verdict_and_provenance() -> None:
    for record in module.load_dataset(DATA):
        assert module.model_input(record) == {
            "finding": record["finding"], "target": record["target"]
        }


def test_group_can_repeat_but_not_across_partitions(tmp_path: Path) -> None:
    records = module.load_dataset(DATA)
    records[1]["split_group"] = records[0]["split_group"]
    file = tmp_path / "groups.jsonl"
    file.write_text("\n".join(json.dumps(r) for r in records), encoding="utf-8")
    loaded = module.load_dataset(file)
    module.check_disjoint_groups(loaded[:2], loaded[2:])
    with pytest.raises(ValueError, match="deux partitions"):
        module.check_disjoint_groups(loaded[:1], loaded[1:])


def test_duplicate_id_is_rejected(tmp_path: Path) -> None:
    records = module.load_dataset(DATA)
    records[1]["id"] = records[0]["id"]
    path = tmp_path / "duplicate.jsonl"
    path.write_text("\n".join(json.dumps(r) for r in records), encoding="utf-8")
    with pytest.raises(ValueError, match="identifiant dupliqué"):
        module.load_dataset(path)


def test_label_and_source_validation(tmp_path: Path) -> None:
    record = module.load_dataset(DATA)[0]
    path = tmp_path / "invalid.jsonl"
    for key, value in (("label", "unknown"), ("source", "https://example.org/")):
        invalid = {**record, key: value}
        path.write_text(json.dumps(invalid), encoding="utf-8")
        with pytest.raises(ValueError):
            module.load_dataset(path)


@pytest.mark.parametrize("contents", ["", "\n", "not json", "{}"])
def test_invalid_file_is_rejected(tmp_path: Path, contents: str) -> None:
    path = tmp_path / "invalid.jsonl"
    path.write_text(contents, encoding="utf-8")
    with pytest.raises(ValueError):
        module.load_dataset(path)


def test_invalid_date_is_rejected(tmp_path: Path) -> None:
    record = {**module.load_dataset(DATA)[0], "label_date": "2026-02-30"}
    path = tmp_path / "invalid-date.jsonl"
    path.write_text(json.dumps(record), encoding="utf-8")
    with pytest.raises(ValueError):
        module.load_dataset(path)
