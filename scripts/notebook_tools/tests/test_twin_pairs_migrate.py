"""Tests du périmètre familial du migrateur twin."""

import importlib.util
import subprocess
import sys
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "migration" / "twin_pairs_migrate.py"
spec = importlib.util.spec_from_file_location("twin_pairs_migrate_test", SCRIPT)
migration = importlib.util.module_from_spec(spec)
spec.loader.exec_module(migration)


def test_family_selection_dry_run_apply_and_replay(tmp_path, monkeypatch):
    root = tmp_path
    registry = root / "scripts/notebook_tools/twin_pairs.d"
    myia = root / "MyIA.AI.Notebooks"
    registry.mkdir(parents=True)
    for family, slug in (("Alpha", "a"), ("Beta", "b")):
        (myia / family).mkdir(parents=True)
        (registry / f"{slug}.yaml").write_text(f"family: {family}\n", encoding="utf-8")
        audit = registry / slug
        audit.mkdir()
        (audit / "0001-2026-01-01-test.yaml").write_text("preuve\n", encoding="utf-8")
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    subprocess.run(["git", "-C", str(root), "add", "."], check=True)
    monkeypatch.setattr(migration, "REPO_ROOT", root)
    monkeypatch.setattr(migration, "REGISTRY", registry)
    monkeypatch.setattr(migration, "MYIA", myia)

    assert migration.migrate(False, "Alpha") == 0
    assert (registry / "a.yaml").exists()
    assert migration.migrate(True, "Alpha") == 0
    assert (registry / "Alpha/a.yaml").read_text(encoding="utf-8") == "family: Alpha\n"
    assert (registry / "Alpha/a/0001-2026-01-01-test.yaml").read_text(encoding="utf-8") == "preuve\n"
    assert (registry / "b.yaml").exists()
    assert (registry / "b/0001-2026-01-01-test.yaml").exists()
    assert migration.migrate(True, "Alpha") == 0
    assert migration.migrate(True, "Absente") == 1
    assert (registry / "b.yaml").exists()


def test_cli_requires_family():
    result = subprocess.run(
        [sys.executable, str(SCRIPT), "--apply"], capture_output=True,
        text=True, encoding="utf-8", errors="replace",
    )
    assert result.returncode == 2
    assert "--family" in result.stderr
