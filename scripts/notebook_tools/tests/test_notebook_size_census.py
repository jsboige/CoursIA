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
preload_missing_objects = MODULE.preload_missing_objects
missing_oids = MODULE._missing_oids
growth_text = MODULE.growth_text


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
    # Revue de #33078 : la coquille « HEBERgee » du champ `measure`.
    assert "HEBERGEE" in report["measure"]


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
    """git 2.43.0 (runner CI) ecrit `<oid>` ESPACE `<chemin>` dans un seul
    enregistrement, suivi d'un retour ligne ; git recent ecrit `<oid>` puis
    `path=<chemin>`.

    Mesure 2026-12-20 : le parseur ne lisait que la forme recente. Sur le
    runner, il rendait 0 blob et 0 chemin -- les trois tests de croissance
    de #33078 y echouaient alors qu'ils passaient en local. L'instrument
    doit etre independant de la version de git du runner.
    """
    ancien = "aaaa sub/fichier accentue.ipynb\nbbbb\n"
    moderne = "aaaa\0path=sub/fichier accentue.ipynb\0bbbb\0"

    attendu = [("aaaa", "sub/fichier accentue.ipynb"), ("bbbb", "")]

    assert parse_rev_list_objects(ancien) == attendu
    assert parse_rev_list_objects(moderne) == attendu


# Sorties REELLES mesurees le 2026-12-20, octet pour octet.
#
# 1. WSL de ce siege, git 2.43.0 -- la version exacte des runners CI :
#    `git rev-list --objects -z` y rend la forme CLASSIQUE, `<oid> SP <chemin>`
#    suivi d'un RETOUR LIGNE. L'option `-z` n'a aucun effet sur la liste des
#    objets dans cette version. Le parseur d'avant coupait sur `\0`, lisait
#    donc UN SEUL enregistrement, et prenait tout ce qui precedait le
#    premier espace pour un oid -- un oid inexistant. `cat-file
#    --batch-check` repondait `missing`, et la mesure rendait 0 blob.
SORTIE_MESUREE_GIT_243 = (
    "af1c308557bdef2887f5244e0568e73800f73b50\n"
    "71fc63c504024ff4da9c7ea26a4253609f1186c1\n"
    "0b0753c620a5359734285583c9661ecf18942505 a.txt\n"
    "77f9cc109c350c65d7e356820367ce939d6d6f9f sub\n"
    "62f4de6fdc2de52b877b9da20428f9f656a803ef sub/b.txt\n"
)
# 2. Poste de dev, git 2.50.1 : la forme moderne, un enregistrement par
#    champ, le chemin dans l'enregistrement qui suit l'oid.
SORTIE_MESUREE_GIT_250 = (
    "5e20a4c09b6df6f0e6cf710f02d06c8d36cc897b\0"
    "71fc63c504024ff4da9c7ea26a4253609f1186c1\0"
    "0b0753c620a5359734285583c9661ecf18942505\0path=a.txt\0"
    "77f9cc109c350c65d7e356820367ce939d6d6f9f\0path=sub\0"
    "62f4de6fdc2de52b877b9da20428f9f656a803ef\0path=sub/b.txt\0"
)
ATTENDU_MESURE = [
    ("af1c308557bdef2887f5244e0568e73800f73b50", ""),
    ("71fc63c504024ff4da9c7ea26a4253609f1186c1", ""),
    ("0b0753c620a5359734285583c9661ecf18942505", "a.txt"),
    ("77f9cc109c350c65d7e356820367ce939d6d6f9f", "sub"),
    ("62f4de6fdc2de52b877b9da20428f9f656a803ef", "sub/b.txt"),
]


def test_le_parseur_lit_la_sortie_reelle_du_runner_ci() -> None:
    """Le parseur lit la sortie REELLE de git 2.43.0, mesuree le 2026-12-20.

    Cette sortie est la cause du rouge de #33078 : lue comme un seul
    enregistrement, elle rendait 0 blob et 0 chemin sur le runner, et les
    trois tests de croissance y echouaient.
    """
    assert parse_rev_list_objects(SORTIE_MESUREE_GIT_243) == ATTENDU_MESURE


def test_le_parseur_lit_la_sortie_reelle_du_poste_de_dev() -> None:
    """La forme moderne donne exactement les memes couples (oid, chemin)."""
    assert parse_rev_list_objects(SORTIE_MESUREE_GIT_250) == [
        ("5e20a4c09b6df6f0e6cf710f02d06c8d36cc897b", ""),
        *ATTENDU_MESURE[1:],
    ]


def test_la_croissance_ne_dépend_pas_de_la_version_de_git(tmp_path: Path) -> None:
    """Le meme depot, mesure par deux lectures de `rev-list` differentes.

    La mesure de la croissance doit etre la MEME quel que soit le git du
    poste qui la lit : c'est le contrat de l'instrument, verifie ici sans
    dependre du runner.
    """
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    first = _commit(repo)
    (repo / "a.txt").write_text("a" * 30, encoding="utf-8")
    (repo / "sub").mkdir()
    (repo / "sub" / "b.txt").write_text("b" * 20, encoding="utf-8")
    awkward = repo / "notebooks" / "modele accentue.ipynb"
    awkward.parent.mkdir()
    awkward.write_text("z" * 12, encoding="utf-8")
    second = _commit(repo)

    brut = subprocess.check_output(
        ["git", "-C", str(repo), "-c", "core.quotePath=false", "rev-list",
         "--objects", "-z", f"{first}..{second}"],
    ).decode("utf-8", "replace")

    report = growth(first, second, str(repo))

    assert report["total_bytes"] == 30 + 20 + 12
    assert report["blob_count"] == 3
    assert {entry["path"] for entry in report["top_paths"]} == {
        "a.txt", "sub/b.txt", "notebooks/modele accentue.ipynb",
    }
    # La sortie brute, lue par le parseur, doit nommer les memes chemins.
    lus = {path for _, path in parse_rev_list_objects(brut) if path}
    assert "notebooks/modele accentue.ipynb" in lus
    assert "sub/b.txt" in lus


# ---------------------------------------------------------------------------
# Revue de la PR #33078 : bords du parseur, prechargement, texte derive du JSON
# ---------------------------------------------------------------------------


def test_le_parseur_garde_entier_un_chemin_portant_un_saut_de_ligne() -> None:
    """Forme moderne : un champ NUL `path=...` est verbatim, saut de ligne compris.

    Mesure 2026-12-21, git 2.50.1 : `git rev-list --objects -z` ecrit
    `path=notebooks/saut\\na\\nb.ipynb\\0`. Un decoupage sur `\\n` tronquait le
    chemin a `notebooks/saut` et fabriquait deux faux objets (`a`, `b.ipynb`).
    Un `\\r` final d'un champ NUL fait partie du nom : il n'est pas retire.
    """
    brut = "aaaa\0path=notebooks/saut\na\nb.ipynb\0bbbb\0path=x\r\0"

    entries = parse_rev_list_objects(brut)

    assert entries == [("aaaa", "notebooks/saut\na\nb.ipynb"), ("bbbb", "x\r")]


def test_le_parseur_retire_le_retour_chariot_des_lignes_de_la_forme_ancienne() -> None:
    """Forme ancienne : une fin de ligne CRLF ne laisse pas de `\\r` dans le chemin.

    Ce retrait n'etait tenu par aucun test (revue de #33078) : le mutant qui
    le supprime survivait.
    """
    brut = "aaaa sub/fichier accentue.ipynb\r\nbbbb\r\n"

    assert parse_rev_list_objects(brut) == [
        ("aaaa", "sub/fichier accentue.ipynb"),
        ("bbbb", ""),
    ]


def _commit_a_newline_named_notebook(repo: Path) -> str:
    """Un commit dont l'arbre porte `notebooks/saut\\na\\nb.ipynb` (12 o) et `k.txt` (1 o).

    L'arbre est fabrique par les commandes de plomberie : Windows refuse un
    tel nom dans l'index (`update-index --cacheinfo` : Invalid path), et le
    fsck a l'ecriture le refuse aussi (`--literally` passe).
    """
    def oid(args: list[str], data: bytes = b"") -> str:
        return subprocess.run(["git", "-C", str(repo), *args], input=data, check=True,
                              capture_output=True).stdout.decode("utf-8").strip()

    blob = oid(["hash-object", "-w", "--stdin"], b"z" * 12)
    keep = oid(["hash-object", "-w", "--stdin"], b"k")
    # Entrees triees comme git les trie : k.txt avant notebooks/...
    tree_bytes = (b"100644 k.txt\0" + bytes.fromhex(keep)
                  + b"100644 notebooks/saut\na\nb.ipynb\0" + bytes.fromhex(blob))
    tree = oid(["hash-object", "-t", "tree", "-w", "--literally", "--stdin"], tree_bytes)
    commit = oid(["commit-tree", tree, "-p", "HEAD", "-m", "saut de ligne"])
    subprocess.run(["git", "-C", str(repo), "update-ref", "refs/heads/saut-de-ligne", commit],
                   check=True)
    return commit


def test_la_croissance_rend_le_chemin_que_git_ecrit_meme_avec_un_saut_de_ligne(
        tmp_path: Path) -> None:
    """Un nom de fichier portant un saut de ligne ne fabrique aucun objet faux.

    Le parseur rend exactement ce que git ecrit : le chemin ENTIER dans la
    forme moderne (git >= 2.50, `-z` delimite par NUL) ; le chemin coupe au
    saut de ligne dans la forme ancienne (git 2.43 des runners, qui ignore
    `-z`) -- la coupe est alors celle de git (mesuree 2026-12-21), pas celle
    du parseur, et les 12 octets restent comptes sous ce nom tronque.
    """
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("base", encoding="utf-8")
    base = _commit(repo)
    tip = _commit_a_newline_named_notebook(repo)
    brut = subprocess.check_output(
        ["git", "-C", str(repo), "-c", "core.quotePath=false", "rev-list",
         "--objects", "-z", f"{base}..{tip}"],
    ).decode("utf-8", "replace")

    report = growth(base, tip, str(repo))

    paths = {entry["path"]: entry["bytes"] for entry in report["top_paths"]}
    assert report["total_bytes"] == 12 + 1
    assert report["blob_count"] == 2
    assert report["path_count"] == 2          # k.txt et le carnet : rien d'autre
    assert paths["k.txt"] == 1
    if "\0path=notebooks/saut\na\nb.ipynb\0" in brut:
        assert paths["notebooks/saut\na\nb.ipynb"] == 12
        assert report["notebook_bytes"] == 12
    else:
        assert brut.rstrip("\0").endswith(" notebooks/saut\n")
        assert paths == {"k.txt": 1, "notebooks/saut": 12}
        assert report["notebook_bytes"] == 0    # git a coupe le nom avant le `.ipynb`


def test_la_croissance_ne_compte_comme_carnet_que_ce_qui_finit_par_ipynb(
        tmp_path: Path) -> None:
    """Seul un chemin qui FINIT par `.ipynb` est un carnet (revue de #33078).

    `notebooks/.ipynb_checkpoints/keep.txt` contient `.ipynb` et
    `notebooks/x.ipynb.md` le porte avant son extension : ni l'un ni l'autre
    n'est un carnet, tous deux restent comptes dans le total. Le mutant
    `".ipynb" in path` survivait : il tombe ici.
    """
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("base", encoding="utf-8")
    first = _commit(repo)
    checkpoints = repo / "notebooks" / ".ipynb_checkpoints" / "keep.txt"
    checkpoints.parent.mkdir(parents=True)
    checkpoints.write_text("x" * 10, encoding="utf-8")
    (repo / "notebooks" / "x.ipynb.md").write_text("y" * 7, encoding="utf-8")
    (repo / "notebooks" / "real.ipynb").write_text("z" * 12, encoding="utf-8")
    second = _commit(repo)

    report = growth(first, second, str(repo))

    assert report["total_bytes"] == 10 + 7 + 12
    assert report["notebook_bytes"] == 12
    assert report["notebook_share"] == round(12 / 29, 4)
    assert {entry["path"] for entry in report["top_paths"]} == {
        "notebooks/.ipynb_checkpoints/keep.txt", "notebooks/x.ipynb.md", "notebooks/real.ipynb",
    }


def _partial_clone(tmp_path: Path) -> tuple[Path, str, str, dict[str, str]]:
    """Un clone `blob:none` d'historique complet, puis checkout de HEAD : ce que
    `actions/checkout` laisse sur le runner du workflow repo-growth-cron.

    origin : base <- since <- mid <- head. Apres le checkout de HEAD, les
    versions intermediaires de la fenetre `since..head` (a.txt et N.ipynb de
    `mid`) sont absentes, et aussi tout ce qui n'est plus a HEAD (old.txt).
    Aucun reseau : origin est servi en file://.
    """
    src = tmp_path / "src"
    _repo(src)
    (src / "notebooks").mkdir()
    (src / "old.txt").write_text("old-zero", encoding="utf-8")
    (src / "notebooks" / "N.ipynb").write_text("n-zero", encoding="utf-8")
    _commit(src)
    (src / "old.txt").write_text("old-one", encoding="utf-8")
    since = _commit(src)
    (src / "a.txt").write_text("a-one", encoding="utf-8")
    (src / "notebooks" / "N.ipynb").write_text("n-one", encoding="utf-8")
    mid = _commit(src)
    (src / "a.txt").write_text("a-two", encoding="utf-8")
    (src / "notebooks" / "N.ipynb").write_text("n-two", encoding="utf-8")
    (src / "old.txt").unlink()
    head = _commit(src)

    def blob(commit: str, path: str) -> str:
        return subprocess.check_output(["git", "-C", str(src), "rev-parse", f"{commit}:{path}"],
                                       text=True, encoding="utf-8").strip()

    oids = {"old_zero": blob(f"{since}~1", "old.txt"),
            "n_zero": blob(f"{since}~1", "notebooks/N.ipynb"),
            "old_one": blob(since, "old.txt"),
            "a_one": blob(mid, "a.txt"), "n_one": blob(mid, "notebooks/N.ipynb")}
    origin = tmp_path / "origin.git"
    subprocess.run(["git", "clone", "-q", "--bare", str(src), str(origin)], check=True)
    # Ce que GitHub accepte pour un clone partiel et pour un fetch paresseux.
    for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
        subprocess.run(["git", "-C", str(origin), "config", key, "true"], check=True)
    work = tmp_path / "work"
    subprocess.run(["git", "clone", "-q", "--filter=blob:none", "--no-checkout",
                    origin.as_uri(), str(work)], check=True)
    subprocess.run(["git", "-C", str(work), "checkout", "-q"], check=True)
    return work, since, head, oids


def _packs(work: Path) -> int:
    return len(list((work / ".git" / "objects" / "pack").glob("*.pack")))


def _refs(work: Path) -> str:
    return subprocess.check_output(
        ["git", "-C", str(work), "for-each-ref", "--format=%(refname) %(objectname)"],
        text=True, encoding="utf-8")


def _missing(work: Path, *revs: str) -> list[str]:
    """Les oids absents du clone, atteignables depuis `revs` (lecture, sans fetch)."""
    listing = subprocess.check_output(
        ["git", "-C", str(work), "rev-list", "--objects", "--missing=print", *revs],
        text=True, encoding="utf-8", errors="replace")
    return sorted(line[1:] for line in listing.splitlines() if line.startswith("?"))


def test_le_prechargement_demande_les_blobs_absents_en_une_seule_requete(tmp_path: Path) -> None:
    """Sur un clone `blob:none`, la mesure demande chaque blob absent un par un
    -- `rev-list --objects` sans `--missing=print` comme `cat-file --batch-check`
    lancent un fetch paresseux PAR blob (mesure 2026-12-21, git 2.43.0 du
    runner et 2.50.1 : un pack de plus par blob). Le prechargement les demande
    en UNE requete, et ne touche a rien d'autre : ni ref, ni FETCH_HEAD, ni
    blob hors fenetre.
    """
    work, since, head, oids = _partial_clone(tmp_path)
    assert _missing(work, f"{since}..{head}") == sorted([oids["a_one"], oids["n_one"]])

    refs_before = _refs(work)
    packs_before = _packs(work)
    result = preload_missing_objects(since, head, str(work))

    assert result == {"missing": 2, "fetched": True}
    assert _packs(work) == packs_before + 1              # une requete, un pack
    assert _refs(work) == refs_before                    # aucune ref modifiee
    assert not (work / ".git" / "FETCH_HEAD").exists()
    assert _missing(work, f"{since}..{head}") == []      # la fenetre est complete
    # Les blobs absents HORS fenetre restent absents : rien d'etranger n'est demande.
    assert _missing(work, head) == sorted(
        [oids["old_zero"], oids["old_one"], oids["n_zero"]])
    report = growth(since, head, str(work))
    assert _packs(work) == packs_before + 1              # la mesure ne fetch plus
    assert report["blob_count"] == 4
    assert report["total_bytes"] == 4 * 5


def test_le_prechargement_ne_demande_rien_quand_la_fenetre_est_complete(
        tmp_path: Path, monkeypatch) -> None:
    """Fenetre vide ou clone complet : aucun absent, donc aucun fetch du tout.

    Un fetch `--stdin` a l'entree vide ne change rien (mesure 2026-12-21 sur
    les deux gits) ; il n'est pourtant pas lance -- le mutant qui le lance
    quand meme tombe ici.
    """
    work, since, head, _ = _partial_clone(tmp_path)
    calls: list[list[str]] = []
    real = MODULE.git_bytes

    def spy(args: list[str], **kwargs: object) -> bytes:
        calls.append(args)
        return real(args, **kwargs)

    monkeypatch.setattr(MODULE, "git_bytes", spy)
    packs_before = _packs(work)

    assert preload_missing_objects(head, head, str(work)) == {"missing": 0, "fetched": False}
    assert _packs(work) == packs_before
    assert not any("fetch" in args for args in calls)


def test_seuls_des_oids_hexa_nus_partent_vers_le_fetch() -> None:
    """`git fetch --stdin` lirait un chemin comme une refspec : seul un oid hexa
    de 40 (SHA-1) ou 64 (SHA-256) caracteres, seul sur sa ligne `?`, est garde."""
    sha1, sha256, court = "b" * 40, "c" * 64, "d" * 39

    assert missing_oids("\n".join([
        "aaaa sub/f.ipynb", f"?{sha1}", f"?{sha256}", f"?{court}",
        f"?{sha1} notebooks/N.ipynb", "?not-hex",
    ])) == [sha1, sha256]


def test_le_cli_derive_le_releve_texte_du_json_sans_remesurer(tmp_path: Path) -> None:
    """`--growth-from-json` rejoue exactement la sortie texte de `--growth-since`
    depuis le rapport `--json` : le workflow ne mesure plus qu'une fois."""
    repo = tmp_path / "repo"
    _repo(repo)
    (repo / "a.txt").write_text("a" * 10, encoding="utf-8")
    first = _commit(repo)
    (repo / "a.txt").write_text("a" * 30, encoding="utf-8")
    second = _commit(repo)

    def run(*extra: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(MODULE_PATH), "--repository", str(repo), "--ref", second,
             *extra], check=True, capture_output=True, text=True, encoding="utf-8")

    direct = run("--growth-since", first).stdout
    report_path = tmp_path / "growth.json"
    report_path.write_text(run("--growth-since", first, "--json").stdout, encoding="utf-8")
    from_json = run("--growth-from-json", str(report_path)).stdout

    assert from_json == direct
    assert from_json.count("\n") == 2
    assert "Chemins distincts : 1" in from_json
    assert growth_text(json.loads(report_path.read_text(encoding="utf-8"))) == from_json.rstrip("\n")


def test_le_cli_precharge_avant_de_mesurer_et_le_dit_dans_le_rapport(tmp_path: Path) -> None:
    """Avec `--preload-missing`, le rapport JSON porte une cle `preload` et la
    mesure ne decline plus aucun fetch ; sans le drapeau, le rapport n'a pas
    cette cle (la sortie par defaut est inchangee)."""
    work, since, head, _ = _partial_clone(tmp_path)
    packs_before = _packs(work)
    command = [sys.executable, str(MODULE_PATH), "--repository", str(work), "--ref", head,
               "--growth-since", since]

    preloaded = subprocess.run([*command, "--preload-missing", "--preload-remote", "origin",
                                "--json"], check=True, capture_output=True, text=True,
                               encoding="utf-8")

    report = json.loads(preloaded.stdout)
    assert report["preload"] == {"missing": 2, "fetched": True}
    assert report["total_bytes"] == 20
    assert _packs(work) == packs_before + 1
    assert "Prechargement : 2 objet(s) absent(s) dans la fenetre, 1 requete." in preloaded.stderr

    plain = subprocess.run([*command, "--json"], check=True, capture_output=True, text=True,
                           encoding="utf-8")

    assert "preload" not in json.loads(plain.stdout)
    assert _packs(work) == packs_before + 1
    assert plain.stderr == ""

