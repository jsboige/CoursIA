"""Tests de l'organe rust_twin_page (couche CLI/runner : fichiers, dryrun, amorce, verrou, controles).

La couche d'analyse pure (layout, assemblage, patchs d'octets, mesures, textes
des sorties) est testee seule dans ``test_rust_twin_page_analyse.py``. Ici,
chaque test touche le disque (tmp_path) ou le processus : chargement d'une
specification, build, registres, dryrun avec un runner injecte, amorce,
verrou d'execution, controles qui lisent le depot, ligne de commande.

Toutes les fixtures de carnets sont generees ici (nbformat v4 minimal, JSON
construit dans le test) : aucun carnet reel du depot n'est copie. Les organes
externes ne sont jamais invoques (dryrun teste avec un runner injecte).
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import rust_twin_page as rtp  # noqa: E402


# ------------------------------------------------------------------ fixtures

def md_cell(src: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "id": "md", "source": rtp.to_lines(src)}


def code_cell(src: str, outputs: list | None = None, exec_count: int | None = None,
              metadata: dict | None = None) -> dict:
    return {"cell_type": "code", "metadata": metadata or {}, "id": "code",
            "execution_count": exec_count, "outputs": outputs or [], "source": rtp.to_lines(src)}


def notebook(cells: list[dict], metadata: dict | None = None) -> dict:
    return {"cells": cells, "metadata": metadata or {"kernelspec": {"name": "rust"}},
            "nbformat": 4, "nbformat_minor": 5}


def write_nb(path: Path, nb: dict) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return path


def nb_bytes(nb: dict) -> bytes:
    return (json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8")


PY_FRONT = "# Titre du carnet\n\n**Navigation** | [Index](../README.md)\n\nTexte d'intro.\n"


def python_twin(output: str = "42\n") -> dict:
    return notebook([
        md_cell(PY_FRONT),
        code_cell("print(42)", outputs=[{"output_type": "stream", "name": "stdout", "text": [output]}]),
        md_cell("Constat : la valeur est 42."),
    ])


def amorce_nb(output: str = "42\n") -> dict:
    return notebook([
        code_cell('println!("{}", 42);',
                  outputs=[{"output_type": "stream", "name": "stdout", "text": [output]}],
                  exec_count=1,
                  metadata={"papermill": {"duration": 0.2}}),
    ], metadata={"kernelspec": {"display_name": "Rust", "language": "rust", "name": "rust"},
                 "language_info": {"name": "rust"},
                 "papermill": {"duration": 0.2, "version": "test"},
                 "coursia": {"id": "amorce-42"}})


PAIR_YAML = """name: TestPage C#
python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
known_differences: []
"""


# ------------------------------------------------------------------ build / registries / dryrun

def make_scene(tmp_path: Path, py_output: str = "42\n", am_output: str = "42\n") -> tuple[Path, Path]:
    repo = tmp_path / "repo"
    series = repo / "MyIA.AI.Notebooks/GameTheory/S"
    write_nb(series / "TestPage-Python.ipynb", python_twin(py_output))
    write_nb(series / "TestPage-CSharp.ipynb", notebook([
        md_cell("# Titre C#\n"), code_cell("Console.WriteLine(42);"), md_cell("Constat C#.")]))
    (series / "README.md").write_text(
        "| Carnet | Cotes |\n|---|---|\n| [TestPage](TestPage-Python.ipynb) | Python, [C#](TestPage-CSharp.ipynb) |\n",
        encoding="utf-8")
    amorce = tmp_path / "amorce.p1.ipynb"
    write_nb(amorce, amorce_nb(am_output))
    pair = repo / "scripts/notebook_tools/twin_pairs.d/testpage.yaml"
    pair.parent.mkdir(parents=True)
    pair.write_text(PAIR_YAML, encoding="utf-8")
    (repo / "scripts/notebook_tools/rust_conformance.d").mkdir(parents=True)
    return repo, amorce


def make_worktree(repo: Path, tmp_path: Path) -> Path:
    wt = tmp_path / "wt"
    for rel in ("MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb",
                "MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb",
                "MyIA.AI.Notebooks/GameTheory/S/README.md",
                "scripts/notebook_tools/twin_pairs.d/testpage.yaml"):
        src = repo / rel
        dst = wt / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())
    return wt


def write_spec(path: Path, spec: dict, measures_src: str = "whole(1, 'm1', 'sortie entiere')") -> Path:
    tools = Path(__file__).resolve().parents[1]
    body = (
        "import sys\n"
        f"sys.path.insert(0, r'{tools}')\n"
        "from rust_twin_page import whole\n"
        f"SPEC = {spec!r}\n"
        "def measures():\n"
        f"    return [{measures_src}]\n"
        "def known_difference(nb):\n"
        "    return 'difference connue suffisamment longue ' + 'x' * 250\n"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    return path


def spec_dict(amorce_rel: str) -> dict:
    return dict(
        key="tp", series="MyIA.AI.Notebooks/GameTheory/S", stem="TestPage",
        amorce=amorce_rel, rust_label="", py_label="jumeau Python", py_nav_label="jumeau Rust",
        readme_label="Rust",
        pair_rel="scripts/notebook_tools/twin_pairs.d/testpage.yaml", pair_name="TestPage C#",
        conf_name="TestPage C#", conf_family="GameTheory/S",
        conf_rel="scripts/notebook_tools/rust_conformance.d/testpage.yaml",
    )


def test_fence_patch_and_idempotence(tmp_path):
    nb = notebook([md_cell("Diagramme :\n\n```\nepsilon(alpha, rho)\nfin du schema\n```\n\nSuite.\n")])
    out, n = rtp.patch_fence(nb_bytes(nb), ["epsilon("])
    assert n == 1
    assert b'"```text\\n",' in out
    out2, n2 = rtp.patch_fence(out, ["epsilon("])
    assert n2 == 0 and out2 == out  # idempotent : seules les fences nues


def test_build(tmp_path):
    repo, amorce = make_scene(tmp_path)
    wt = make_worktree(repo, tmp_path)
    nb = rtp.build(wt, spec_dict(str(amorce)), repo)
    rs = wt / "MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb"
    assert rs.exists()
    assert len(nb["cells"]) == 3 and len(rtp.code_cells(nb)) == 1
    assert b"TestPage-Rust.ipynb" in (wt / "MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb").read_bytes()
    assert b"Rust.ipynb" in (wt / "MyIA.AI.Notebooks/GameTheory/S/README.md").read_bytes()


def test_registries(tmp_path):
    repo, amorce = make_scene(tmp_path)
    wt = make_worktree(repo, tmp_path)
    spec = spec_dict(str(amorce))
    rtp.build(wt, spec, repo)
    spec_path = write_spec(tmp_path / "tp" / "spec.py", spec)
    mod = rtp.load_spec_module(spec_path)
    rtp.registries(wt, mod.SPEC, mod)
    pair = (wt / "scripts/notebook_tools/twin_pairs.d/testpage.yaml").read_text(encoding="utf-8")
    assert "rust:" in pair and "known_differences:" in pair
    conf = (wt / "scripts/notebook_tools/rust_conformance.d/testpage.yaml").read_text(encoding="utf-8")
    assert "- id: m1" in conf and "rust: MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb" in conf


def test_dryrun_with_injected_runner(tmp_path):
    repo, amorce = make_scene(tmp_path)
    spec_path = write_spec(tmp_path / "tp" / "spec.py", spec_dict(str(amorce)))
    mod = rtp.load_spec_module(spec_path)
    calls: list[list[str]] = []

    def fake_organ(cmd, cwd):
        calls.append(cmd)
        return 0, "organe OK"

    out = tmp_path / "dry"
    rc = rtp.dryrun(repo, mod, out, organ_runner=fake_organ)
    assert rc == 0
    report = (tmp_path / "dryrun_report.txt").read_text(encoding="utf-8")
    assert report.rstrip().endswith("DRYRUN OK")
    assert len(calls) == 2
    assert calls[0][1].endswith("check_rust_notebook_contract.py")
    assert calls[1][1].endswith("check_rust_conformance.py")
    # La copie d'essai ecrit l'entree de conformite dans `<out>/conf/<nom>` (conf_dir, comme
    # les arbres dry de la station) et passe ce dossier a l'organe en --registry.
    assert (out / "conf" / "testpage.yaml").exists()


def test_dryrun_failing_organ(tmp_path):
    repo, amorce = make_scene(tmp_path)
    spec_path = write_spec(tmp_path / "tp" / "spec.py", spec_dict(str(amorce)))
    mod = rtp.load_spec_module(spec_path)
    assert rtp.dryrun(repo, mod, tmp_path / "dry2", organ_runner=lambda cmd, cwd: (1, "finding")) == 1


# ------------------------------------------------------------------ amorce

def test_build_amorce_and_split_round_trip(tmp_path):
    cells = tmp_path / "tp" / "cells"
    cells.mkdir(parents=True)
    (cells / "00.md").write_text("# amorce\n", encoding="utf-8")
    (cells / "01.rs").write_text("let a = 1;\n", encoding="utf-8")
    (cells / "02.rs").write_text("println!(\"{}\");\n", encoding="utf-8")
    facts = rtp.build_amorce(cells, tmp_path / "tp" / "amorce.ipynb")
    assert facts["cells"] == 3 and facts["code_cells"] == 2
    nb = rtp.nb_load(tmp_path / "tp" / "amorce.ipynb")
    assert nb["metadata"]["kernelspec"]["name"] == "rust"
    assert nb["cells"][1]["execution_count"] is None

    target = tmp_path / "split" / "cells"
    assert rtp.split_amorce(tmp_path / "tp" / "amorce.ipynb", target) == 0
    assert (target / "01.rs").read_text(encoding="utf-8") == "let a = 1;\n"
    with pytest.raises(SystemExit):  # refuse d'ecraser
        rtp.split_amorce(tmp_path / "tp" / "amorce.ipynb", target)


def test_build_amorce_refuses_gaps(tmp_path):
    cells = tmp_path / "bad" / "cells"
    cells.mkdir(parents=True)
    (cells / "00.md").write_text("# amorce\n", encoding="utf-8")
    (cells / "03.rs").write_text("x\n", encoding="utf-8")
    with pytest.raises(AssertionError):
        rtp.build_amorce(cells, tmp_path / "bad" / "amorce.ipynb")


def test_amorce_state(tmp_path):
    nb = amorce_nb()
    nb["cells"][0]["execution_count"] = None
    st = rtp.amorce_state(write_nb(tmp_path / "am.p1.ipynb", nb))
    assert st["code_cells"] == 1 and st["unexecuted"] == 1 and st["errors"] == 0


# ------------------------------------------------------------------ verrou

def test_acquire_and_release_lock(tmp_path):
    lock = tmp_path / "amorce.lock"
    assert rtp.acquire_lock(lock, stale_after=3600, poll=0.01) == 0
    assert lock.exists()
    rtp.release_lock(lock)
    assert not lock.exists()
    rtp.release_lock(lock)  # liberer deux fois reste silencieux


def test_lock_stale_takeover(tmp_path):
    lock = tmp_path / "amorce.lock"
    lock.write_text("ancien\n", encoding="utf-8")
    past = time.time() - 7200
    os.utime(lock, (past, past))
    assert rtp.acquire_lock(lock, stale_after=3600, poll=0.01) == 0  # verrou perdu : remplace
    rtp.release_lock(lock)


# ------------------------------------------------------------------ check_identifiers

def identifiers_scene(tmp_path: Path) -> tuple[Path, Path]:
    serie = tmp_path / "serie"
    cs = notebook([
        md_cell("# Titre\n"),
        code_cell("int LinearSumAssignment = Solve();"),
        md_cell("Le `LinearSumAssignment` exact fait la paire avec `QuotaDroop`."),
        md_cell("Cellule inchangee cote C#."),
    ])
    rs = notebook([
        md_cell("# Titre\n"),
        code_cell("let linear_sum_assignment = solve();"),
        md_cell("Le `LinearSumAssignment` exact fait la paire avec `QuotaDroop`."),
        md_cell("Cellule inchangee cote C#."),
    ])
    return serie, write_nb(tmp_path / "T-Rust.ipynb", rs) if write_nb(serie / "T-CSharp.ipynb", cs) else None


def test_check_identifiers_finding(tmp_path):
    serie, rs = identifiers_scene(tmp_path)
    report: list[str] = []
    # md[2] du Rust est identique a celui du C# : le mode par defaut saute les cellules
    # inchangees (docstring, option --all cote CLI) ; `everything=True` examine toutes les cellules.
    assert rtp.check_identifiers(serie, "T", rs, report=report, everything=True) == 1
    text = "\n".join(report)
    assert "IDENTIFIANT | md[2] | LinearSumAssignment" in text
    assert "QuotaDroop" not in text.split("finding(s)")[0]  # absent du code C# : pas un finding


def test_check_identifiers_recit_and_csharp_output(tmp_path):
    serie, _ = identifiers_scene(tmp_path)
    rs = notebook([
        md_cell("# Titre\n"),
        code_cell("let x = 1; // voir #32246 (EPIC du marathon myia-po-2026)\n",
                  outputs=[{"output_type": "stream", "name": "stdout", "text": ["fait en C# et .NET\n"]}]),
    ])
    rs_path = write_nb(tmp_path / "T2-Rust.ipynb", rs)
    report: list[str] = []
    assert rtp.check_identifiers(serie, "T", rs_path, report=report) == 1
    text = "\n".join(report)
    assert "RECIT |" in text and "#32246" in text
    assert "C_SHARP_SORTIE" in text


def test_check_identifiers_clean(tmp_path):
    serie, _ = identifiers_scene(tmp_path)
    rs = notebook([
        md_cell("# Titre\n"),
        code_cell("let linear_sum_assignment = solve();"),
        md_cell("Le `linear_sum_assignment` exact."),
        md_cell("Cellule inchangee cote C#."),
    ])
    rs_path = write_nb(tmp_path / "T3-Rust.ipynb", rs)
    assert rtp.check_identifiers(serie, "T", rs_path, report=[]) == 0


# ------------------------------------------------------------------ check_spec

def test_check_spec_perime_and_duplicates(tmp_path):
    # sorties divergentes : le markdown non surcharge cite 42, le Rust n'imprime que 43
    repo, amorce = make_scene(tmp_path, py_output="42\n", am_output="43\n")
    spec = spec_dict(str(amorce))
    spec["code_rep"] = {1: [("42", "43")]}
    spec["commit_title"] = "Add(#1): titre"
    spec["one_line"] = "une ligne"
    spec["markdown_note"] = "note"
    spec["attestation_reason"] = "raison"
    spec_path = write_spec(tmp_path / "tp" / "spec.py", spec,
                           measures_src="whole(1, 'm1', 'a'), whole(1, 'm1', 'b')")
    report: list[str] = []
    assert rtp.check_spec(repo, spec_path, report) == 0
    text = "\n".join(report)
    assert "1 remplacements interceptes ; overrides = []" in text
    assert "identifiants dupliques : ['m1']" in text
    assert "PERIME ? md[2] nombres des sorties Python absents des sorties Rust ['42']" in text
    assert "commit_title" in text


# ------------------------------------------------------------------ compare_sides

def test_compare_sides_identical_after_crlf_normalization(tmp_path):
    repo, _ = make_scene(tmp_path)
    cs = notebook([md_cell("# C#\n"), code_cell("C", outputs=[
        {"output_type": "stream", "name": "stdout", "text": ["resultat\r\n42\r\n"]}])])
    write_nb(repo / "MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb", cs)
    am = amorce_nb()
    am["cells"][0]["outputs"][0]["text"] = ["resultat\n42\n"]
    am_path = write_nb(tmp_path / "am.p1.ipynb", am)
    out = tmp_path / "compare.txt"
    assert rtp.compare_sides(repo, "MyIA.AI.Notebooks/GameTheory/S", "TestPage", am_path, out) == 0
    assert "IDENTIQUE" in out.read_text(encoding="utf-8")


def test_compare_sides_diff(tmp_path):
    repo, _ = make_scene(tmp_path)
    am = amorce_nb()
    am["cells"][0]["outputs"][0]["text"] = ["autre chose\n"]
    am_path = write_nb(tmp_path / "am.p2.ipynb", am)
    out = tmp_path / "compare2.txt"
    rtp.compare_sides(repo, "MyIA.AI.Notebooks/GameTheory/S", "TestPage", am_path, out)
    text = out.read_text(encoding="utf-8")
    assert "DIFFERENT" in text and "resemblance" in text


# ------------------------------------------------------------------ CLI

def test_cli_help_rends_description():
    r = subprocess.run([sys.executable, str(Path(rtp.__file__)), "--help"], capture_output=True, text=True,
                       encoding="utf-8", errors="replace", timeout=60)
    assert r.returncode == 0
    assert "rust-twin" in r.stdout and "amorce-build" in r.stdout
