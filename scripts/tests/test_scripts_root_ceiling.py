"""Tests du plafond de scripts Python a la racine de scripts/ (#25366 T3)."""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

from scripts_root_ceiling import (  # noqa: E402
    MAX_ROOT_SCRIPTS,
    count_root_python_scripts,
    exceeds_script_ceiling,
    root_python_scripts,
)


def test_plafond_t3_correspond_a_la_mesure_main() -> None:
    """Le plafond est le cardinal mesure, pas un nombre arrondi ou declare."""
    assert MAX_ROOT_SCRIPTS == 44
    assert count_root_python_scripts(Path(__file__).resolve().parents[1]) == 44


def test_compte_uniquement_les_scripts_python_de_premier_niveau(tmp_path: Path) -> None:
    scripts = tmp_path / "scripts"
    scripts.mkdir()
    (scripts / "__init__.py").write_text("", encoding="utf-8")
    (scripts / "tool.py").write_text("", encoding="utf-8")
    (scripts / "README.md").write_text("", encoding="utf-8")
    nested = scripts / "ci"
    nested.mkdir()
    (nested / "nested.py").write_text("", encoding="utf-8")

    assert [path.name for path in root_python_scripts(scripts)] == [
        "__init__.py",
        "tool.py",
    ]
    assert count_root_python_scripts(scripts) == 2


def test_le_script_suivant_le_plafond_fait_echouer_le_plafond(
    tmp_path: Path,
) -> None:
    scripts = tmp_path / "scripts"
    scripts.mkdir()
    for index in range(MAX_ROOT_SCRIPTS + 1):
        (scripts / f"tool_{index}.py").write_text("", encoding="utf-8")

    assert count_root_python_scripts(scripts) == MAX_ROOT_SCRIPTS + 1
    assert exceeds_script_ceiling(scripts)


def test_la_voie_rapide_selectionne_la_garde_sur_une_nouvelle_entree_racine() -> None:
    """Le check-run absorbé lance aussi le contrôle T3 sur les scripts racine."""
    import fast_lane
    import fast_lane_registry
    from run_testpaths_and_scripts_root_guards import (
        SCRIPTS_ROOT_ARGS,
        TESTPATHS_ARGS,
        guard_commands,
    )

    guard = fast_lane_registry.TRANCHE5[0]
    assert guard.name == "testpaths vs CI coverage"
    assert guard.blocking is True
    assert guard.argv == [
        "python",
        "scripts/ci/run_testpaths_and_scripts_root_guards.py",
    ]
    assert fast_lane.guard_applies(guard, ["scripts/new_tool.py"])
    assert fast_lane.guard_applies(
        guard,
        ["scripts/ci/scripts_root_ceiling.py"],
    )
    assert fast_lane.guard_applies(
        guard,
        ["scripts/tests/test_scripts_root_ceiling.py"],
    )
    commands = guard_commands("python")
    assert commands == [
        ["python", *TESTPATHS_ARGS],
        ["python", *SCRIPTS_ROOT_ARGS],
    ]
    assert "--inventory" in TESTPATHS_ARGS
    assert "--baseline" in TESTPATHS_ARGS
    assert "scripts/ci/scripts_root_ceiling.py" in SCRIPTS_ROOT_ARGS
