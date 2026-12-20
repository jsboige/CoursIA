"""Tests for source-only notebook size census."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import importlib.util

MODULE_PATH = Path(__file__).parents[1] / "notebook_size_census.py"
SPEC = importlib.util.spec_from_file_location("notebook_size_census", MODULE_PATH)
assert SPEC is not None and SPEC.loader is not None
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
census = MODULE.census
dashboard_line = MODULE.dashboard_line
read_notebooks = MODULE.read_notebooks
growth = MODULE.growth
growth_line = MODULE.growth_line
parse_rev_list_objects = MODULE._parse_rev_list_objects


def _write_notebook(path: Path, cells: list[dict[str, object]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"cells": cells}), encoding="utf-8")


def _cell(kind: str, source: str, **extra: object) -> dict[str, object]:
    return {"cell_type": kind, "source": source, **extra}


def _repo(path: Path) -> str:
    subprocess.run(["git", "init", "-q", "--template", "", str(path)], check=True)
    subprocess.run(["git", "-C", str(path), "config", "core.hooksPath", "NUL"], check=True)
    subprocess.run(["git", "-C", str(path), "config", "filter.lfs.smudge", "cat"], check=True)
    subprocess.run(["git", "-C", str(path), "config", "user.email", "tests@example.invalid"], check=True)
    subprocess.run(["git", "-C", str(path), "config", "user.name", "Census Tests"], check=True)
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "--show-toplevel"], text=True, encoding="utf-8", errors="replace").strip()


def _commit(path: Path) -> str:
    subprocess.run(["git", "-C", str(path), "add", "."], check=True)
    subprocess.run(["git", "-C", str(path), "commit", "-qm", "fixture"], check=True)
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True, encoding="utf-8", errors="replace").strip()


def test_reads_sources_not_outputs_and_excludes_variants(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    _write_notebook(root / "A.ipynb", [
        _cell("markdown", "## Heading\nalpha beta"),
        _cell("code", "print(1)\n\nprint(2)", outputs=[{"text": "secret output"}]),
    ])
    _write_notebook(root / "SymbolicAI" / "Tweety" / "_probes" / "Probe.ipynb", [_cell("markdown", "probe")])
    _write_notebook(root / "QuantConnect" / "projects" / "Q.ipynb", [_cell("markdown", "quant")])
    _write_notebook(root / "QuantConnect" / "ML-Training-Pipeline" / "excluded.ipynb", [_cell("markdown", "excluded")])
    _write_notebook(root / "ML" / "DataScienceWithAgents" / "03-Deep-Learning" / "_archive" / "excluded.ipynb", [_cell("markdown", "excluded")])
    _write_notebook(root / "GameTheory" / "Variant-CSharp.ipynb", [_cell("markdown", "variant")])
    _write_notebook(root / "GameTheory" / "Variant_en.ipynb", [_cell("markdown", "variant")])
    ref = _commit(repo)

    rows = read_notebooks(ref, "MyIA.AI.Notebooks/", str(repo))

    assert {row["path"] for row in rows} == {
        "MyIA.AI.Notebooks/A.ipynb",
    }
    assert rows[0]["markdown_words"] == 3
    assert rows[0]["code_lines"] == 2
    assert rows[0]["h2_titles"] == 1
    assert rows[0]["source_load"] == 19
    assert "secret output" not in str(rows)


def test_default_perimeter_is_the_notebooks_root(tmp_path: Path) -> None:
    included = MODULE.included

    assert MODULE.DEFAULT_EXTRA_PATHS == ()
    assert included("MyIA.AI.Notebooks/A.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("docker-configurations/notebook-runner/witness/witness-rust.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("scripts/notebook_tools/probes/dotnet-restore-bug-17361.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("scripts/notebook_tools/tests/test_fake.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("docker-configurations/other/notebook.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/QuantConnect/projects/example.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/example.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/QuantConnect/ml-training-pipeline/example.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/GameTheory/Variant-CSharp.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/GameTheory/Variant_en.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/GameTheory/Variant-Rust.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/Search/_archive/legacy.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-90-Notebook-Template-Python.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert not included("MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-91-Workbook-Template-Python.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert included("MyIA.AI.Notebooks/SciencesCalcul/Informatique/Template-Matching.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)
    assert included("MyIA.AI.Notebooks/SciencesCalcul/Informatique/How-To-Use-A-Template.ipynb", "MyIA.AI.Notebooks/", MODULE.DEFAULT_EXTRA_PATHS)


def test_vendored_partner_course_tree_is_excluded() -> None:
    included = MODULE.included
    extras = MODULE.DEFAULT_EXTRA_PATHS

    assert not included(
        "MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples/Sector-Momentum/research.ipynb",
        "MyIA.AI.Notebooks/", extras)
    assert included("MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-01-Strategy.ipynb", "MyIA.AI.Notebooks/", extras)


def test_class_thresholds_verdicts_and_dashboard_summary(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    _write_notebook(root / "small.ipynb", [_cell("markdown", "tiny")])
    _write_notebook(root / "middle.ipynb", [_cell("markdown", "word " * 30)])
    _write_notebook(root / "large.ipynb", [_cell("markdown", "word " * 100)])
    ref = _commit(repo)
    verdicts = repo / "verdicts.yaml"
    verdicts.write_text("verdicts:\n  MyIA.AI.Notebooks/large.ipynb:\n    garde: exemple\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(repo), "add", "verdicts.yaml"], check=True)
    subprocess.run(["git", "-C", str(repo), "commit", "-qm", "verdicts"], check=True)
    ref = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True, encoding="utf-8", errors="replace").strip()

    report = census(ref, "MyIA.AI.Notebooks/", "verdicts.yaml", 3, 100, 0.95, 75, 3, 12, str(repo))

    assert report["notebook_count"] == 3
    assert report["median_source_load"] == 30
    assert report["classes"]["behemoth"]["count"] == 1
    assert report["classes"]["behemoth"]["without_verdict"] == 0
    assert report["classes"]["large"]["count"] == 1
    assert report["classes"]["small"]["count"] == 3
    assert report["classes_primary"]["behemoth"]["count"] == 1
    assert report["classes_primary"]["large"]["count"] == 0
    assert report["classes_primary"]["small"]["count"] == 2
    assert dashboard_line(report) == ("taille : béhémoths 1 (sans verdict 0) · gros 0 (sans verdict 0) · "
                                     "trop petits 2 (sans verdict 2) · médiane 30 · p95 100 · carnets 3")


def test_absent_verdicts_file_yields_no_verdict_and_no_error(tmp_path: Path) -> None:
    """A verdicts file absent from the ref is tolerated, whatever git's wording.

    The organ reads the tree to decide, it does not sniff git's error message.
    """
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    _write_notebook(root / "small.ipynb", [_cell("markdown", "tiny")])
    _write_notebook(root / "middle.ipynb", [_cell("markdown", "word " * 30)])
    ref = _commit(repo)

    report = census(ref, "MyIA.AI.Notebooks/", "verdicts.yaml", 3, 100, 0.95, 75, 3, 12, str(repo))

    assert report["notebook_count"] == 2
    assert report["classes"]["behemoth"]["without_verdict"] == report["classes"]["behemoth"]["count"]
    assert all(not row["verdict"] for row in report["notebooks"])


def test_median_on_an_even_population_follows_the_documented_truncation(tmp_path: Path) -> None:
    """The median of an even population is truncated, and the rule is documented."""
    assert MODULE.statistics_median([1, 2, 5, 9]) == 3.5

    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    for name, words in (("a.ipynb", 1), ("b.ipynb", 2), ("c.ipynb", 5), ("d.ipynb", 9)):
        _write_notebook(root / name, [_cell("markdown", " ".join(["w"] * words))])
    ref = _commit(repo)

    report = census(ref, "MyIA.AI.Notebooks/", None, 3, 100, 0.95, 75, 3, 12, str(repo))

    assert report["median_source_load"] == 3


def test_primary_classes_are_mutually_exclusive(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    # Un carnet qui depasse a la fois le seuil de behemoth et celui de la
    # taille : une seule classe primaire, la priorite behemoth.
    _write_notebook(root / "huge.ipynb", [_cell("markdown", "word " * 100)] * 100)
    _write_notebook(root / "small.ipynb", [_cell("markdown", "tiny")])
    ref = _commit(repo)

    report = census(ref, "MyIA.AI.Notebooks/", None, 3, 100, 0.95, 75, 3, 12, str(repo))

    labels = {row["path"]: row["primary_class"] for row in report["notebooks"]}
    assert labels["MyIA.AI.Notebooks/huge.ipynb"] == "behemoth"
    assert labels["MyIA.AI.Notebooks/small.ipynb"] == "small"
    assert report["classes_primary"]["behemoth"]["count"] == 1
    assert report["classes_primary"]["large"]["count"] == 0
    assert report["classes_primary"]["small"]["count"] == 1
    assert sum(report["classes_primary"][label]["count"] for label in ("behemoth", "large", "small")) \
        <= report["notebook_count"]


def test_small_class_uses_or_and_reports_its_two_diagnostics(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    # Douze cellules mais charge au-dessus du seuil : classé petit par cellules.
    _write_notebook(root / "sparse.ipynb", [_cell("markdown", "word " * 4) for _ in range(12)])
    _write_notebook(root / "tiny.ipynb", [_cell("markdown", "word")])
    ref = _commit(repo)

    report = census(ref, "MyIA.AI.Notebooks/", None, 3, 100, 0.95, 75, 3, 12, str(repo))
    compatible = census(ref, "MyIA.AI.Notebooks/", None, 3, 100, 0.95, 75, 3, -1, str(repo))

    assert report["median_source_load"] == 24
    assert report["classes"]["small"]["count"] == 2
    assert report["small_by_cells"]["count"] == 2
    assert report["small_by_load"]["count"] == 1
    assert report["classes_primary"]["small"]["count"] == 1
    assert compatible["classes"]["small"]["count"] == 1
    assert compatible["small_by_cells"]["count"] == 0
    assert compatible["small_by_load"]["paths"] == report["small_by_load"]["paths"]
    assert "MyIA.AI.Notebooks/sparse.ipynb" in report["small_by_cells"]["paths"]


def test_small_class_inclusive_boundaries_and_negative_disable_option() -> None:
    classify = MODULE.classify
    at_load_threshold = {"source_load": 10, "cells": 13}
    over_load_threshold = {"source_load": 11, "cells": 13}
    at_cell_threshold = {"source_load": 11, "cells": 12}
    zero_cells = {"source_load": 11, "cells": 0}

    assert classify(at_load_threshold, 30, 100, 3, 100, 75, 3, 12)["small_by_load"]
    assert classify(at_load_threshold, 30, 100, 3, 100, 75, 3, 12)["small"]
    assert classify(over_load_threshold, 30, 100, 3, 100, 75, 3, 12)["small"] is False
    assert classify(at_cell_threshold, 30, 100, 3, 100, 75, 3, 12)["small_by_cells"]
    assert classify(at_cell_threshold, 30, 100, 3, 100, 75, 3, 12)["small"]
    zero_threshold = classify(zero_cells, 30, 100, 3, 100, 75, 3, 0)
    assert zero_threshold["small_by_cells"]
    assert zero_threshold["small"]
    disabled = classify(zero_cells, 30, 100, 3, 100, 75, 3, -1)
    assert disabled["small_by_cells"] is False
    assert disabled["small"] is False


def test_cli_json_and_dashboard_preserve_charge_only_option(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    root = repo / "MyIA.AI.Notebooks"
    _write_notebook(root / "few-cells.ipynb", [_cell("markdown", "word " * 40)])
    _write_notebook(root / "small.ipynb", [_cell("markdown", "tiny")])
    ref = _commit(repo)

    result = subprocess.run(
        [sys.executable, str(MODULE_PATH), "--repository", str(repo), "--ref", ref,
         "--small-cells", "-1", "--json", "--dashboard-line", "--verdicts", ""],
        check=True, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    line, json_report = result.stdout.split("\n", maxsplit=1)
    report = json.loads(json_report)
    assert line == dashboard_line(report)
    assert report["classes"]["small"]["count"] == report["small_by_load"]["count"]
    assert report["small_by_cells"]["count"] == 0
    assert report["notebooks"]


def test_invalid_notebook_json_fails_closed(tmp_path: Path, monkeypatch) -> None:
    class ProcessFixture:
        returncode = 0

        def __init__(self, *args, **kwargs) -> None:
            pass

        def communicate(self, payload: bytes) -> tuple[bytes, bytes]:
            assert payload == b"deadbeef\n"
            return b"deadbeef blob 8\nnot json\n", b""

    monkeypatch.setattr(MODULE, "git_bytes", lambda *args, **kwargs: (
        b"100644 blob deadbeef\tMyIA.AI.Notebooks/broken.ipynb\0"
    ))
    monkeypatch.setattr(MODULE.subprocess, "Popen", ProcessFixture)

    try:
        read_notebooks("fixture", "MyIA.AI.Notebooks/")
    except RuntimeError as exc:
        assert "Invalid notebook JSON" in str(exc)
    else:
        raise AssertionError("Malformed notebook must fail the census")


# ---------------------------------------------------------------------------
# CROISSANCE (#33009) : les octets de blobs AJOUTES a l'historique
# ---------------------------------------------------------------------------


def _blob_size(repo: Path, rev: str) -> int:
    return int(subprocess.check_output(["git", "-C", str(repo), "cat-file", "-s", rev],
                                       text=True, encoding="utf-8").strip())


def test_growth_counts_only_the_blobs_added_by_the_window(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    first = _commit(repo)
    (repo / "a.txt").write_text("a" * 30, encoding="utf-8")
    (repo / "sub").mkdir()
    (repo / "sub" / "b.txt").write_text("b" * 20, encoding="utf-8")
    second = _commit(repo)

    report = growth(first, second, str(repo))

    assert report["total_bytes"] == 30 + 20
    assert report["blob_count"] == 2
    assert report["path_count"] == 2
    top = {entry["path"]: entry["bytes"] for entry in report["top_paths"]}
    assert top["a.txt"] == 30
    assert top["sub/b.txt"] == 20


def test_growth_over_an_empty_window_is_zero(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    only = _commit(repo)

    report = growth(only, only, str(repo))

    assert report["total_bytes"] == 0
    assert report["blob_count"] == 0
    assert report["path_count"] == 0
    assert report["notebook_share"] == 0.0


def test_growth_separates_notebooks_and_groups_by_directory(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    first = _commit(repo)
    notebook = repo / "MyIA.AI.Notebooks" / "ML" / "Serie" / "N.ipynb"
    notebook.parent.mkdir(parents=True)
    notebook.write_text("x" * 100, encoding="utf-8")
    (repo / "scripts").mkdir()
    (repo / "scripts" / "o.py").write_text("y" * 40, encoding="utf-8")
    second = _commit(repo)

    report = growth(first, second, str(repo), depth=2)

    assert report["notebook_bytes"] == 100
    assert report["notebook_share"] == round(100 / 140, 4)
    roots = {entry["path"]: entry["bytes"] for entry in report["by_root"]}
    assert roots["MyIA.AI.Notebooks/ML"] == 100
    assert roots["scripts"] == 40


def test_growth_reports_a_path_with_a_space_and_an_accent_verbatim(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    first = _commit(repo)
    awkward = repo / "notebooks" / "modele accentue.ipynb"
    awkward.parent.mkdir()
    awkward.write_text("z" * 12, encoding="utf-8")
    second = _commit(repo)

    report = growth(first, second, str(repo))

    paths = [entry["path"] for entry in report["top_paths"]]
    assert "notebooks/modele accentue.ipynb" in paths


def test_growth_line_names_both_refs_and_the_total() -> None:
    report = {
        "since": "base", "head": "tip", "total_bytes": 2 * 1024 * 1024,
        "blob_count": 3, "path_count": 4, "notebook_share": 0.5,
        "by_root": [{"path": "MyIA.AI.Notebooks/ML", "bytes": 1024 * 1024}],
    }

    line = growth_line(report)

    assert "base" in line and "tip" in line
    assert "2.0 Mio" in line
    assert "MyIA.AI.Notebooks/ML" in line


def test_rev_list_objects_parsing_pairs_names_with_their_object() -> None:
    raw = "aaaa\0path=sub/fichier accentue.ipynb\0bbbb\0cccc\0path=racine.txt\0"

    entries = parse_rev_list_objects(raw)

    assert entries == [
        ("aaaa", "sub/fichier accentue.ipynb"),
        ("bbbb", ""),
        ("cccc", "racine.txt"),
    ]


def test_le_parseur_lit_la_forme_ancienne_des_runners_ci() -> None:
    """git 2.43.0 (runner CI) ecrit `<oid> SP <chemin>` dans un seul
    enregistrement ; git recent ecrit `<oid>` puis `path=<chemin>`.

    Mesure 2026-12-20 : le parseur ne lisait que la forme recente. Sur le
    runner, il rendait 0 blob et 0 chemin -- les trois tests de croissance
    de #33078 y echouaient alors qu'ils passaient en local. L'instrument
    doit etre independant de la version de git du runner.
    """
    ancien = "aaaa SP sub/fichier accentue.ipynb\0bbbb\0"
    moderne = "aaaa\0path=sub/fichier accentue.ipynb\0bbbb\0"

    attendu = [("aaaa", "sub/fichier accentue.ipynb"), ("bbbb", "")]

    assert parse_rev_list_objects(ancien) == attendu
    assert parse_rev_list_objects(moderne) == attendu

