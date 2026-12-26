"""`engines:` / `implementation_independence:` du registre des jumeaux (#34219).

Chaque refus demande par l'issue a son test : valeur inconnue, cote sans moteur,
`same-engine` sur des moteurs differents, `distinct-engines` sur des moteurs
identiques, entree nouvelle sans les champs. Les entrees anciennes sont
seulement comptees.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_twin_parity as ctp  # noqa: E402
from jumeaux import twin_parity_base as tpb  # noqa: E402


def _moteur(engine: str, entry: str = "cellule 1") -> dict:
    return {"engine": engine, "entry": entry}


def _pair(value, python="M", csharp="M", **extra) -> dict:
    pair = {
        "name": "P", "python": "a.ipynb", "csharp": "b.ipynb",
        "engines": {"python": _moteur(python), "csharp": _moteur(csharp)},
        "implementation_independence": value,
    }
    pair.update(extra)
    return pair


@pytest.mark.parametrize("value,python,csharp", [
    ("same-engine", "CP-SAT", "CP-SAT"),
    ("same-engine", "CP-SAT", " cp-sat "),
    ("distinct-engines", "pyperplan", "Fast Downward"),
    ("independent-rewrite", "code du carnet", "code du carnet"),
    ("independent-rewrite", "numpy", "BigInteger"),
])
def test_coherent_declaration_is_accepted(value, python, csharp):
    assert ctp.validate_pair_fields(_pair(value, python, csharp)) == []


def test_entry_without_either_field_is_accepted():
    assert ctp.validate_pair_fields({"name": "P", "python": "a", "csharp": "b"}) == []


def test_unknown_value_is_refused():
    errs = ctp.validate_pair_fields(_pair("mostly-same"))
    assert len(errs) == 1 and "hors enum" in errs[0]


def test_engines_without_value_is_refused():
    pair = _pair("same-engine")
    del pair["implementation_independence"]
    errs = ctp.validate_pair_fields(pair)
    assert len(errs) == 1 and "hors enum" in errs[0]


@pytest.mark.parametrize("engines", [None, "CP-SAT", ["CP-SAT"]])
def test_value_without_engines_mapping_is_refused(engines):
    errs = ctp.validate_pair_fields(_pair("same-engine", engines=engines))
    assert len(errs) == 1 and "engines doit associer" in errs[0]


@pytest.mark.parametrize("fiche", [
    None, {}, {"engine": "M"}, {"entry": "cellule 1"},
    {"engine": " ", "entry": "cellule 1"}, {"engine": 5, "entry": "cellule 1"}, "M",
])
def test_side_without_engine_is_refused(fiche):
    pair = _pair("same-engine")
    pair["engines"]["csharp"] = fiche
    errs = ctp.validate_pair_fields(pair)
    assert len(errs) == 1 and "engines.csharp requiert" in errs[0]


def test_rust_side_needs_its_engine():
    errs = ctp.validate_pair_fields(_pair("same-engine", rust="c.ipynb"))
    assert len(errs) == 1 and "engines.rust requiert" in errs[0]


def test_engine_for_an_undeclared_side_is_refused():
    pair = _pair("same-engine")
    pair["engines"]["rust"] = _moteur("M")
    errs = ctp.validate_pair_fields(pair)
    assert len(errs) == 1 and "engines.rust nomme un cote" in errs[0]


def test_same_engine_with_different_engines_is_refused():
    errs = ctp.validate_pair_fields(_pair("same-engine", "pyperplan", "Fast Downward"))
    assert len(errs) == 1 and "same-engine" in errs[0]


def test_distinct_engines_with_identical_engines_is_refused():
    errs = ctp.validate_pair_fields(_pair("distinct-engines", "CP-SAT", "cp-sat"))
    assert len(errs) == 1 and "distinct-engines" in errs[0]


def test_triplet_with_one_differing_side_is_distinct_not_same():
    triplet = {"rust": "c.ipynb"}
    for value, refused in (("same-engine", True), ("distinct-engines", False)):
        pair = _pair(value, "pyperplan", "pyperplan", **triplet)
        pair["engines"]["rust"] = _moteur("miniplan")
        assert bool(ctp.validate_pair_fields(pair)) is refused


def test_new_entry_needs_both_fields():
    bare = {"name": "P", "python": "a", "csharp": "b"}
    errs = tpb.erreurs_entree_nouvelle(bare)
    assert len(errs) == 1 and "`engines:`" in errs[0]
    assert "`implementation_independence:`" in errs[0]
    assert tpb.erreurs_entree_nouvelle(_pair("same-engine")) == []


# --- modes de l'organe ---------------------------------------------------------


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.email=t@t", "-c", "user.name=t", *args],
                   cwd=repo, check=True, capture_output=True)


def _write_entry(registry: Path, name: str, fields: dict) -> None:
    entry = {"name": name, "family": "Test", "python": f"{name}.py.ipynb",
             "csharp": f"{name}.cs.ipynb", "parity_level": "surface", **fields}
    (registry / f"{ctp._slug(name)}.yaml").write_text(
        yaml.safe_dump([entry], sort_keys=False), encoding="utf-8")


def _repo_with_old_entry(tmp_path: Path) -> tuple[Path, Path]:
    repo = tmp_path / "repo"
    registry = repo / "twin_pairs.d"
    registry.mkdir(parents=True)
    _git(repo, "init", "-q")
    _write_entry(registry, "old", {})
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")
    return repo, registry


def _per_pair(repo: Path, registry: Path) -> int:
    return ctp.main(["--per-pair", "--base", "HEAD", "--registry", str(registry),
                     "--repo-root", str(repo)])


def test_per_pair_refuses_a_new_entry_without_fields(tmp_path, capsys):
    repo, registry = _repo_with_old_entry(tmp_path)
    _write_entry(registry, "new", {})
    assert _per_pair(repo, registry) == 2
    err = capsys.readouterr().err
    assert "new: entree nouvelle sans" in err
    assert "old: entree nouvelle" not in err


def test_per_pair_only_counts_old_entries(tmp_path, capsys):
    repo, registry = _repo_with_old_entry(tmp_path)
    assert _per_pair(repo, registry) == 0
    assert "SCHEMA ERROR" not in capsys.readouterr().err


def test_summary_counts_categories_and_separates_attested(tmp_path, capsys):
    registry = tmp_path / "twin_pairs.d"
    registry.mkdir()
    audit = {"last_audit": {"date": "2026-12-24", "by": "t:t"}}
    engines = {side: _moteur("M") for side in ("python", "csharp")}
    other = {"python": _moteur("A"), "csharp": _moteur("B")}
    _write_entry(registry, "same", {**audit, "engines": engines,
                                    "implementation_independence": "same-engine"})
    _write_entry(registry, "distinct", {**audit, "engines": other,
                                        "implementation_independence": "distinct-engines"})
    _write_entry(registry, "rewrite", {"engines": engines,
                                       "implementation_independence": "independent-rewrite"})
    _write_entry(registry, "unfilled", audit)

    assert ctp.main(["--summary-by-verdict", "--json", "--registry", str(registry)]) == 0
    got = json.loads(capsys.readouterr().out)["independence"]
    assert got == {
        "counts": {"same-engine": 1, "distinct-engines": 1, "independent-rewrite": 1},
        "unfilled": 1,
        "attested": 3,
        # `rewrite` n'a aucun audit : declaree independante, pas attestee.
        "independent": 1,
    }

    assert ctp.main(["--summary-by-verdict", "--registry", str(registry)]) == 0
    text = capsys.readouterr().out
    assert "paires attestees" in text and "implementations independantes" in text


def test_summary_refuses_an_incoherent_registry(tmp_path, capsys):
    registry = tmp_path / "twin_pairs.d"
    registry.mkdir()
    _write_entry(registry, "bad", {
        "engines": {side: _moteur("M") for side in ("python", "csharp")},
        "implementation_independence": "distinct-engines"})
    assert ctp.main(["--summary-by-verdict", "--registry", str(registry)]) == 2
    assert "SCHEMA ERROR" in capsys.readouterr().err
