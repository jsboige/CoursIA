"""Témoins de la mesure mensuelle sur un export fictif paginé."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "monthly_production.py"
SPEC = importlib.util.spec_from_file_location("monthly_production", SCRIPT)
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


def test_month_boundaries_and_duplicates():
    pages = [
        [{"number": 1, "merged_at": "2026-01-01T00:00:00Z"},
         {"number": 2, "merged_at": "2026-02-01T00:00:00Z"},
         {"number": 3, "merged_at": None}],
        [{"number": 1, "merged_at": "2026-01-01T01:00:00+01:00"},
         {"number": 4, "merged_at": "2026-01-31T23:59:59Z"}],
    ]
    result = MODULE.count_month(pages, "2026-01")
    assert result["pr_fusionnees_dans_export"] == 2
    assert result["numeros_pr"] == [1, 4]
    assert result["exhaustivite_export"] == "non verifiee"
    assert result["preuves_verifiees"] is None


@pytest.mark.parametrize("pages", [
    {},
    [[{"number": 1}]],
    [[{"number": 1, "merged_at": "2026-01-01T00:00:00"}]],
    [[{"number": 1, "merged_at": "2026-01-01T00:00:00Z"},
      {"number": 1, "merged_at": "2026-01-02T00:00:00Z"}]],
    [[{"number": 1, "merged_at": None},
      {"number": 1, "merged_at": "2026-01-02T00:00:00Z"}]],
    [[{"number": True, "merged_at": None}]],
])
def test_invalid_exports_fail_closed(pages):
    with pytest.raises(ValueError):
        MODULE.count_month(pages, "2026-01")


def test_cli_replays_same_export(tmp_path):
    export = tmp_path / "pages.json"
    export.write_text(json.dumps([[{"number": 7, "merged_at": "2026-02-01T00:00:00Z"}]]), encoding="utf-8")
    command = [sys.executable, str(SCRIPT), str(export), "2026-02"]
    first = subprocess.check_output(command)
    assert first == subprocess.check_output(command)
    assert json.loads(first)["numeros_pr"] == [7]


def test_invalid_month_rejected():
    with pytest.raises(ValueError):
        MODULE.count_month([], "2026-2")
