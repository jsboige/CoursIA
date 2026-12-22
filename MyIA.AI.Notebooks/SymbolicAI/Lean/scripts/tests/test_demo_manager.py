"""Tests de demo_manager.py : `update` ne doit jamais faire regresser le carnet.

Run : python -m pytest scripts/tests/test_demo_manager.py  (depuis Lean/)
"""

import copy
import json
import sys
from pathlib import Path

import pytest

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS_DIR))

import demo_manager as dm  # noqa: E402

NOTEBOOK = dm.NOTEBOOK_PATH


@pytest.fixture
def notebook_copy(tmp_path, monkeypatch):
    """Copie du carnet : aucun test n'ecrit dans le depot."""
    path = tmp_path / NOTEBOOK.name
    path.write_bytes(NOTEBOOK.read_bytes())
    monkeypatch.setattr(dm, "NOTEBOOK_PATH", path)
    return path


def test_update_leaves_the_committed_notebook_untouched(notebook_copy, capsys):
    before = notebook_copy.read_bytes()
    dm.cmd_update(dm.DEFAULT_DEMOS)
    assert notebook_copy.read_bytes() == before
    assert "Total: 0 cells updated" in capsys.readouterr().out


def test_generated_code_cells_are_valid_python():
    for key, source in dm.generate_sources(dm.DEFAULT_DEMOS).items():
        if key.endswith("_code") or key == "comparison":
            compile(source, key, "exec")


def test_update_writes_only_the_changed_cells(notebook_copy, capsys):
    before = json.loads(notebook_copy.read_text(encoding="utf-8"))["cells"]
    demos = copy.deepcopy(dm.DEFAULT_DEMOS)
    demos[2].md_objective = "Autre objectif"
    dm.cmd_update(demos)
    after = json.loads(notebook_copy.read_text(encoding="utf-8"))["cells"]
    changed = [a["id"] for a, b in zip(before, after) if a != b]
    assert changed == [dm.CELL_IDS["demo3_md"]]
    assert "Total: 1 cells updated" in capsys.readouterr().out


def test_update_stops_when_a_cell_is_missing(notebook_copy):
    notebook = json.loads(notebook_copy.read_text(encoding="utf-8"))
    notebook["cells"] = [c for c in notebook["cells"] if c.get("id") != dm.CELL_IDS["intro"]]
    notebook_copy.write_text(json.dumps(notebook), encoding="utf-8")
    before = notebook_copy.read_bytes()
    with pytest.raises(SystemExit):
        dm.cmd_update(dm.DEFAULT_DEMOS)
    assert notebook_copy.read_bytes() == before
