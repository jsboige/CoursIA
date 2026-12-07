"""#30675 -- option (c) : avertissement non bloquant des cellules de
chronometrage non declarees.

La declaration `# kernel-drift: <classe>` reste la SEULE voie
d'exoneration, le controle de forme et le fail-closed sont intacts, et
une cellule non declaree reste ROUGE a la re-execution. L'avertissement
ajoute la CAUSE : il liste les cellules dont la source chronometre sans
porter le marqueur, avec le chemin du carnet, l'identifiant et l'indice
de la cellule, et la ligne exacte a ajouter -- sans jamais toucher au
verdict.

Les temoins couvrent les trois cas de l'arbitrage : cellule declaree
(aucun avertissement), cellule non declaree (avertissement + rouge
maintenu), aucune cellule de chronometrage (aucun avertissement) --
plus le controle d'anti-double-rapportage (marqueur invalide deja porte
par declaration_errors) et la preuve que l'avertissement est non
bloquant (rc 0 quand rien ne derive).
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_kernel_drift as ckd

MARKER = ("# kernel-drift: machine -- temps d'horloge murale, "
          "non reproductible\n")
TIMING_SOURCE = "import time\nprint(time.perf_counter())\n"


def _cell(cid, source, output=None):
    return {
        "cell_type": "code",
        "id": cid,
        "execution_count": 1,
        "source": [source],
        "outputs": ([] if output is None else
                    [{"output_type": "stream", "name": "stdout",
                      "text": output}]),
    }


def _nb(cells, version="3.13.3"):
    return {
        "cells": cells,
        "metadata": {
            "kernelspec": {"name": "python3", "display_name": "Python 3"},
            "language_info": {"version": version},
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _timing_nb(interval, version="3.13.3", marker=True):
    source = (MARKER if marker else "") + TIMING_SOURCE
    return _nb([
        _cell("boot", source,
              f"Intervalle = {interval} ms\n"),
        _cell("stable", "grille()\n", "[3.000, 4.000]\n"),
    ], version=version)


# --- lecture des motifs de chronometrage ---------------------------------


def test_each_pattern_is_detected():
    for snippet in ("t = time.time()", "t = perf_counter()",
                    "%timeit x()", "t = datetime.now()"):
        nb = _nb([_cell("c", snippet + "\n")])
        warnings = ckd.undeclared_timing_cells(nb)
        assert len(warnings) == 1, snippet
        assert warnings[0]["cell"] == "c"
        assert warnings[0]["index"] == 0
        assert warnings[0]["add_line"] == "# kernel-drift: machine"


def test_one_cell_with_several_patterns_yields_one_warning():
    source = ("a = time.time()\nb = perf_counter()\n"
              "c = datetime.now()\n")
    warnings = ckd.undeclared_timing_cells(_nb([_cell("c", source)]))
    assert len(warnings) == 1
    assert warnings[0]["patterns"] == ["time.time()", "perf_counter",
                                       "datetime.now()"]


def test_declared_cell_is_not_warned():
    nb = _nb([_cell("boot", MARKER + TIMING_SOURCE)])
    assert ckd.undeclared_timing_cells(nb) == []


def test_cell_with_invalid_marker_is_not_also_warned():
    """Un marqueur invalide porte deja declaration_errors (bloquant) :
    le signaler en avertissement aussi serait un double rapportage."""
    nb = _nb([_cell("boot", "# kernel-drift: timing -- horloge\n"
                            + TIMING_SOURCE)])
    assert ckd.undeclared_timing_cells(nb) == []


def test_no_timing_cell_no_warning():
    nb = _nb([_cell("stable", "grille()\n", "[3.000, 4.000]")])
    assert ckd.undeclared_timing_cells(nb) == []


def test_marker_in_a_markdown_cell_is_ignored():
    nb = _nb([
        {"cell_type": "markdown", "id": "md",
         "source": ["t = time.time()"], "metadata": {}},
        _cell("boot", "grille()\n", "[3.000, 4.000]"),
    ])
    assert ckd.undeclared_timing_cells(nb) == []


# --- bout en bout sur un vrai depot --------------------------------------


def _run_git(tmp_path, *args):
    return subprocess.run(["git", *args], cwd=tmp_path, check=True,
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def _commit_notebook(tmp_path, notebook):
    path = tmp_path / "nb.ipynb"
    path.write_text(json.dumps(notebook), encoding="utf-8")
    _run_git(tmp_path, "add", "nb.ipynb")
    _run_git(tmp_path, "commit", "-qm", "notebook")


def _repo_with_base(tmp_path, base_notebook):
    _run_git(tmp_path, "init", "-q")
    _run_git(tmp_path, "config", "user.email", "t@t")
    _run_git(tmp_path, "config", "user.name", "t")
    _commit_notebook(tmp_path, base_notebook)
    return _run_git(tmp_path, "rev-parse", "HEAD").stdout.strip()


def _measure(tmp_path, monkeypatch, base_notebook, head_notebook):
    base = _repo_with_base(tmp_path, base_notebook)
    _commit_notebook(tmp_path, head_notebook)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)
    result = ckd._run(type("A", (), {"base_ref": base, "explain": False})())
    return result


def test_declared_timing_cell_produces_no_warning(tmp_path, monkeypatch):
    """Témoin 1 : cellule déclarée -> aucun avertissement (et vert)."""
    base = _timing_nb("[1.629, 2.135]")
    head = _timing_nb("[1.700, 2.400]")
    result = _measure(tmp_path, monkeypatch, base, head)
    assert result["timing_warnings"] == []
    assert result["findings"] == []


def test_undeclared_timing_cell_warns_and_stays_red(tmp_path, monkeypatch):
    """Témoin 2 : non déclarée -> avertissement AVEC chemin, id, indice
    et ligne a ajouter, et la cellule reste rouge."""
    base = _timing_nb("[1.629, 2.135]", marker=False)
    head = _timing_nb("[1.700, 2.400]", marker=False)
    result = _measure(tmp_path, monkeypatch, base, head)

    assert result["findings"][0]["signature_drift_cells"] == ["boot"]
    assert result["timing_warnings"] == [{
        "notebook": "nb.ipynb", "cell": "boot", "index": 0,
        "add_line": "# kernel-drift: machine",
        "patterns": ["perf_counter"],
    }]


def test_no_timing_cell_no_warning_end_to_end(tmp_path, monkeypatch):
    """Témoin 3 : aucune cellule de chronométrage -> aucun avertissement
    (carnet modifie par une cellule markdown, donc bien examine)."""
    base = _nb([_cell("stable", "grille()\n", "[3.000, 4.000]")])
    head = _nb([
        {"cell_type": "markdown", "id": "md",
         "source": ["doc"], "metadata": {}},
        _cell("stable", "grille()\n", "[3.000, 4.000]"),
    ])
    result = _measure(tmp_path, monkeypatch, base, head)
    assert result["timing_warnings"] == []
    assert result["findings"] == []


def test_warning_is_non_blocking_when_there_is_no_drift(
        tmp_path, monkeypatch, capsys):
    """La source ajoute du chronometrage, les sorties ne bougent pas :
    aucun drift, rc 0, et l'avertissement est la -- il n'a ajoute aucun
    rouge."""
    base = _nb([_cell("boot", "mesure()\n", "[1.000, 2.000]")])
    head = _nb([_cell("boot",
                      "import time\nt = time.perf_counter()\nmesure()\n",
                      "[1.000, 2.000]")])
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref])
    out = capsys.readouterr().out

    assert rc == 0
    assert "(advisory)" in out
    assert "add the line" in out
    assert "# kernel-drift: machine" in out


def test_text_mode_prints_the_warning_on_the_red_run(
        tmp_path, monkeypatch, capsys):
    base = _timing_nb("[1.629, 2.135]", marker=False)
    head = _timing_nb("[1.700, 2.400]", marker=False)
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref])
    out = capsys.readouterr().out

    assert rc == 1
    assert "code index 0" in out
    assert "add the line" in out


def test_warning_is_in_the_json_artifact(tmp_path, monkeypatch, capsys):
    base = _timing_nb("[1.629, 2.135]", marker=False)
    head = _timing_nb("[1.700, 2.400]", marker=False)
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref, "--json"])
    payload = json.loads(capsys.readouterr().out)

    assert rc == 1
    assert payload["timing_warnings"][0]["add_line"] == \
        "# kernel-drift: machine"
    assert payload["timing_warnings"][0]["notebook"] == "nb.ipynb"
