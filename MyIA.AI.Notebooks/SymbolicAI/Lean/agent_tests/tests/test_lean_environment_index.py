"""Tests de prover/lean_environment_index.py -- lecture de l'oracle exact (#31082).

Aucun Lean, aucun lac construit : les vidages sont synthetiques. Ce qui est
epingle ici, c'est ce qui rend un index perime **inoffensif** :

* une cle egale a celle du lac rend l'index consultable ;
* une cle differente leve ``EnvironmentIndexError`` et dit STALE -- un oracle
  perime qui refuserait refuserait de vrais noms, le defaut meme de #31082 ;
* un index absent ou vide est un etat nomme, jamais un ensemble vide qu'on
  prendrait pour « rien n'existe » ;
* l'index charge est memorise (le vidage fait 795 212 lignes).
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import prover.lean_environment_index as oracle  # noqa: E402


def _lake(tmp_path, toolchain="leanprover/lean4:v4.33.0", rev="a" * 40):
    lake = tmp_path / "lake"
    lake.mkdir(exist_ok=True)
    (lake / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (lake / "lake-manifest.json").write_text(
        json.dumps({"packages": [{"name": "mathlib", "rev": rev}]}),
        encoding="utf-8")
    return lake


def _write_index(index_dir, key, names, declared_key=None, constants=None,
                 complete=True):
    root = Path(index_dir) / key
    root.mkdir(parents=True, exist_ok=True)
    (root / "env_names.txt").write_text(
        f"-- constants: {len(names)}\n" + "".join(n + "\n" for n in names),
        encoding="utf-8")
    (root / "manifest.json").write_text(json.dumps({
        "key": declared_key or key,
        "toolchain": "leanprover/lean4:v4.33.0",
        "mathlib_rev": "a" * 40,
        "constants": len(names) if constants is None else constants,
        "names": len(names),
        "complete": complete,
    }), encoding="utf-8")
    return root / "env_names.txt"


def test_key_agrees_with_the_writer_organ():
    """The consumer and the writer must compute the same key, or a current
    index would read as stale."""
    assert oracle.index_key("leanprover/lean4:v4.33.0", "a" * 40) == \
        "leanprover-lean4-v4.33.0__aaaaaaaaaaaa"
    assert oracle.index_key(None, None) == "unknown-toolchain__local"


def test_matching_index_is_loadable_and_answers_membership(tmp_path):
    lake = _lake(tmp_path)
    key = oracle.lake_key(lake)
    path = _write_index(tmp_path / "idx", key, ["Nat.add_zero", "Eq.refl"])
    index = oracle.load_index(lake, path=path)
    assert len(index) == 2
    assert index.contains("Nat.add_zero") is True
    assert index.contains("Nat.add_zeroo") is False
    assert index.key == key


def test_stale_index_is_refused_by_key_not_silently_consulted(tmp_path):
    """Toolchain bumped after the dump: the index must not answer."""
    lake = _lake(tmp_path, toolchain="leanprover/lean4:v4.34.0")
    stale_key = oracle.index_key("leanprover/lean4:v4.33.0", "a" * 40)
    path = _write_index(tmp_path / "idx", stale_key, ["Nat.add_zero"])
    with pytest.raises(oracle.EnvironmentIndexError) as excinfo:
        oracle.load_index(lake, path=path)
    assert "STALE" in str(excinfo.value)
    assert stale_key in str(excinfo.value)
    assert oracle.lake_key(lake) in str(excinfo.value)


def test_manifest_key_is_what_is_compared(tmp_path):
    """A directory named after the right key but carrying another key in its
    manifest is stale too: the manifest is the record, not the folder name."""
    lake = _lake(tmp_path)
    key = oracle.lake_key(lake)
    path = _write_index(tmp_path / "idx", key, ["Nat.add_zero"],
                        declared_key="unknown-toolchain__local")
    with pytest.raises(oracle.EnvironmentIndexError):
        oracle.load_index(lake, path=path)


def test_empty_index_is_not_an_oracle(tmp_path):
    lake = _lake(tmp_path)
    path = _write_index(tmp_path / "idx", oracle.lake_key(lake), [])
    with pytest.raises(oracle.EnvironmentIndexError) as excinfo:
        oracle.load_index(lake, path=path)
    assert "EMPTY" in str(excinfo.value)


def test_absent_index_names_the_build_command(tmp_path):
    lake = _lake(tmp_path)
    with pytest.raises(oracle.EnvironmentIndexError) as excinfo:
        oracle.load_index(lake, path=tmp_path / "absent" / "env_names.txt")
    message = str(excinfo.value)
    assert "not found" in message
    assert "scripts/lean/lean_environment_index.py" in message


def test_directory_resolution_picks_the_single_key_subdirectory(tmp_path):
    lake = _lake(tmp_path)
    key = oracle.lake_key(lake)
    _write_index(tmp_path / "idx", key, ["Nat.add_zero"])
    index = oracle.load_index(lake, path=tmp_path / "idx")
    assert index.contains("Nat.add_zero")


def test_loaded_index_is_memoised(tmp_path):
    lake = _lake(tmp_path)
    path = _write_index(tmp_path / "idx", oracle.lake_key(lake),
                        ["Nat.add_zero"])
    first = oracle.load_index(lake, path=path)
    second = oracle.load_index(lake, path=path)
    assert first is second


def test_environment_variable_is_the_default_lookup(tmp_path, monkeypatch):
    lake = _lake(tmp_path)
    key = oracle.lake_key(lake)
    index_dir = tmp_path / "idx"
    _write_index(index_dir, key, ["Eq.refl"])
    monkeypatch.setenv(oracle.ENVIRONMENT_INDEX_ENV_VAR, str(index_dir))
    index = oracle.load_index(lake)
    assert index.contains("Eq.refl")


def test_incomplete_index_is_not_an_oracle(tmp_path):
    """The writer proves the dump complete (header count == names written).
    A truncated dump would refuse true names, so it is never an oracle."""
    lake = _lake(tmp_path)
    path = _write_index(tmp_path / "idx", oracle.lake_key(lake),
                        ["Nat.add_zero"], complete=False)
    with pytest.raises(oracle.EnvironmentIndexError) as excinfo:
        oracle.load_index(lake, path=path)
    assert "INCOMPLETE" in str(excinfo.value)
