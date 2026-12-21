"""Tests de l'inventaire des documents à traduire."""

import json
import subprocess
import sys
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "inventory_translatable.py"


def run(repo: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), "--repo", str(repo)],
        capture_output=True, text=True, encoding="utf-8", check=False,
    )


def test_inventory_lists_tracked_documents_and_cell_positions(tmp_path: Path) -> None:
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    (tmp_path / "série").mkdir()
    (tmp_path / "série" / "cours.ipynb").write_text(json.dumps({
        "cells": [
            {"cell_type": "markdown", "id": "intro", "source": ["Bonjour"]},
            {"cell_type": "raw", "source": ["ignoré"]},
            {"cell_type": "code", "source": ["print('bonjour')"]},
        ]
    }), encoding="utf-8")
    (tmp_path / "README.md").write_text("# Exemple", encoding="utf-8")
    (tmp_path / "NOTES.MD").write_text("# Notes", encoding="utf-8")
    (tmp_path / "non-suivi.md").write_text("privé", encoding="utf-8")
    subprocess.run(["git", "-C", str(tmp_path), "add", "README.md", "NOTES.MD", "série/cours.ipynb"], check=True)
    result = run(tmp_path)
    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    assert report["markdown_files"] == ["NOTES.MD", "README.md"]
    assert report["notebooks"] == [{"path": "série/cours.ipynb", "cells": [
        {"index": 0, "id": "intro", "type": "markdown"},
        {"index": 2, "id": None, "type": "code"},
    ]}]
    assert report["errors"] == []
    nested = run(tmp_path / "série")
    assert nested.returncode == 2
    assert "racine" in nested.stderr


def test_invalid_notebook_is_reported_and_fails(tmp_path: Path) -> None:
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    (tmp_path / "broken.ipynb").write_text("{", encoding="utf-8")
    subprocess.run(["git", "-C", str(tmp_path), "add", "broken.ipynb"], check=True)
    result = run(tmp_path)
    assert result.returncode == 1
    assert json.loads(result.stdout)["errors"][0]["path"] == "broken.ipynb"
