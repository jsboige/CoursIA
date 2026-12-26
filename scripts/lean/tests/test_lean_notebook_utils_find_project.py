#!/usr/bin/env python3
"""Repli ``repo-wide`` de ``find_lean_project`` (lean_notebook_utils.py).

Un carnet qui vit hors de ``SymbolicAI/Lean`` (deplacement d'une sous-serie,
#29533) ne trouve plus son lac en remontant ses parents : ``find_lean_project``
tombe alors sur une recherche par nom sous la racine du depot. Ces deux tests
eprouvent ce repli ; les tests de la remontee parentale restent dans
``MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/tests/test_lean_notebook_utils.py``,
que la CI ne collecte pas (garde ``testpaths vs CI coverage``).

CPU only, no deps beyond stdlib.

Execution :
    pytest scripts/lean/tests/test_lean_notebook_utils_find_project.py -v
"""

import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(_HERE.parents[2] / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean"))
import lean_notebook_utils as lnu  # noqa: E402


def _make_project(root: Path, name: str) -> Path:
    proj = root / name
    proj.mkdir(parents=True)
    (proj / "lakefile.lean").write_text("{}", encoding="utf-8")
    return proj


def test_find_lean_project_repo_wide_fallback(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Un carnet deplace hors de SymbolicAI/Lean retrouve le lac d'une autre serie (#29533)."""
    repo = tmp_path / "repo"
    other = _make_project(
        repo / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "Grothendieck",
        "grothendieck_lean",
    )
    elsewhere = repo / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Mathematiques" / "Galois"
    elsewhere.mkdir(parents=True)
    monkeypatch.chdir(elsewhere)
    monkeypatch.setattr(lnu, "_repo_root_from_module", lambda: repo)
    assert lnu.find_lean_project("grothendieck_lean") == other.resolve()


def test_find_lean_project_repo_wide_fallback_raises_when_absent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """La recherche sous la racine du depot ne masque pas un nom absent."""
    repo = tmp_path / "repo"
    (repo / "MyIA.AI.Notebooks").mkdir(parents=True)
    monkeypatch.chdir(repo)
    monkeypatch.setattr(lnu, "_repo_root_from_module", lambda: repo)
    with pytest.raises(FileNotFoundError):
        lnu.find_lean_project("absent_xyz")
