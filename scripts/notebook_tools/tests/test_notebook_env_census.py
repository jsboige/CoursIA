# Tests des predicats de convergence du census de provenance (mode `--off-canon`).
#
# Ce que ces tests verrouillent :
# - les DEUX predicats sont distincts (A porte sur `kernelspec`, B sur `language_info`) ;
# - l'angle mort (B et NON A) est bien isole ;
# - une version **absente** est **inconnue**, pas « hors canon » ;
# - une metadonnee d'IPython ecrite en **liste** ne fait pas disparaitre le carnet ;
# - le perimetre (archives et repertoires de travail jetable) est exclu.

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from notebook_env_census import _expand, _scalar, off_canon  # noqa: E402


def _write(path: Path, kernel=None, language="python", version="3.12.3") -> Path:
    meta = {}
    if kernel is not None:
        meta["kernelspec"] = {"name": kernel, "display_name": kernel}
    if language is not None or version is not None:
        meta["language_info"] = {"name": language, "version": version}
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"metadata": meta, "cells": []}), encoding="utf-8")
    return path


def test_scalar_unwraps_list():
    assert _scalar(["3.12.3"]) == "3.12.3"
    assert _scalar("3.12.3") == "3.12.3"
    assert _scalar([]) is None
    assert _scalar(None) is None


def test_a_is_generic_kernel_and_off_canon(tmp_path):
    _write(tmp_path / "a.ipynb", kernel="python3", version="3.12.3")
    _write(tmp_path / "b.ipynb", kernel="python", version="3.13.16")
    data = off_canon([tmp_path / "a.ipynb", tmp_path / "b.ipynb"])
    assert len(data["a_literal"]) == 1
    assert len(data["a_declared"]) == 1
    # B suit le LANGAGE : le carnet au kernel generique hors canon y est aussi.
    assert len(data["b_literal"]) == 1
    assert data["blind_spot"] == []


def test_b_is_language_and_not_kernelspec(tmp_path):
    # kernel nomme, langage python : hors canon par B, invisible par A -> angle mort.
    _write(tmp_path / "named.ipynb", kernel="coursia-ml-training", version="3.11.9")
    data = off_canon([tmp_path / "named.ipynb"])
    assert data["a_literal"] == []
    assert len(data["b_literal"]) == 1
    assert len(data["blind_spot"]) == 1
    assert len(data["blind_spot_kernel_named"]) == 1


def test_absent_kernelspec_is_also_blind_spot(tmp_path):
    _write(tmp_path / "nokernel.ipynb", kernel=None, version="3.10.0")
    data = off_canon([tmp_path / "nokernel.ipynb"])
    assert len(data["blind_spot"]) == 1
    assert len(data["blind_spot_kernel_absent"]) == 1


def test_version_absent_is_unknown_not_off_canon(tmp_path):
    # Sans version declaree : hors canon litteral (elle ne commence par rien), mais
    # **inconnue** : elle ne compte ni comme dette declaree ni comme convergence.
    _write(tmp_path / "nover.ipynb", kernel="python3", version=None)
    data = off_canon([tmp_path / "nover.ipynb"])
    assert len(data["a_literal"]) == 1
    assert data["a_declared"] == []
    assert len(data["version_absente"]) == 1


def test_version_written_as_list_is_still_counted(tmp_path):
    # Metadonnee ecrite en liste : sans normalisation, le predicat compare une liste a
    # une chaine et le carnet disparait du residuel.
    path = tmp_path / "listy.ipynb"
    path.write_text(
        json.dumps(
            {
                "metadata": {
                    "kernelspec": {"name": ["python3"]},
                    "language_info": {"name": ["python"], "version": ["3.12.3"]},
                },
                "cells": [],
            }
        ),
        encoding="utf-8",
    )
    data = off_canon([path])
    assert len(data["a_literal"]) == 1
    assert len(data["a_declared"]) == 1
    assert len(data["b_literal"]) == 1


def test_non_python_language_is_not_off_canon(tmp_path):
    _write(tmp_path / "dotnet.ipynb", kernel="dotnet-csharp", language="C#", version="3.12.3")
    data = off_canon([tmp_path / "dotnet.ipynb"])
    assert data["a_literal"] == []
    assert data["b_literal"] == []
    assert data["blind_spot"] == []


def test_expand_excludes_archives_and_scratch_dirs(tmp_path):
    _write(tmp_path / "keep.ipynb", kernel="python3")
    _write(tmp_path / "_archive" / "old.ipynb", kernel="python3")
    _write(tmp_path / "sub" / "_archive-2026" / "old2.ipynb", kernel="python3")
    _write(tmp_path / ".tmp" / "scratch.ipynb", kernel="python3")
    found = {p.name for p in _expand(str(tmp_path))}
    assert found == {"keep.ipynb"}
