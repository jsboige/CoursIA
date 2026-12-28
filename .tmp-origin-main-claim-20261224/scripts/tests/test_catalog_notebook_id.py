"""Identité stable dans les entrées du catalogue (#30906)."""

import json
from pathlib import Path

import pytest

from scripts.tests.test_catalog_analyze import _facts, _md, _nb, ca, gc


def test_catalogue_conserve_id_apres_deplacement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(gc, "NOTEBOOKS_DIR", tmp_path)
    ident = "nb-0123456789"
    notebook = _nb([_md("# Titre")], metadata={"coursia": {"id": ident}})
    path = tmp_path / "Serie" / "original.ipynb"
    path.parent.mkdir()
    path.write_text(json.dumps(notebook), encoding="utf-8")
    original = gc.analyze_notebook(path, pedagogical=True, git_meta={})

    new_path = tmp_path / "Autre" / "renomme.ipynb"
    new_path.parent.mkdir()
    path.rename(new_path)
    moved = gc.analyze_notebook(new_path, pedagogical=True, git_meta={})

    assert original is not None and moved is not None
    assert original["path"] == "Serie/original.ipynb"
    assert moved["path"] == "Autre/renomme.ipynb"
    assert original["id"] == moved["id"] == ident


@pytest.mark.parametrize("metadata", [
    {},
    {"coursia": {"issue": 30906}},
    {"coursia": "nb-0123456789"},
    {"coursia": {"id": 123}},
    {"coursia": {"id": "nb-0123456789\n"}},
    {"coursia": {"id": "nb-012345678X"}},
])
def test_catalogue_ne_publie_pas_d_id_absent_ou_invalide(metadata: dict) -> None:
    entry = ca.build_entry(_facts(_nb([_md("# Titre")], metadata=metadata)))
    assert entry["id"] is None
