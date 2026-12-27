"""#29907 -- la classe « cellule qui chronometre » dans le garde kernel-drift.

Un carnet qui mesure des temps d'horloge murale imprime une signature float
differente a chaque execution correcte : le garde le rougissait a chaque PR
qui le re-execute (C.2 l'impose des qu'une cellule change), alors que le
carnet est sain. La cellule se declare dans sa propre source, et le garde ne
compare plus que la FORME de sa signature.

Les tests couvrent les deux directions : la declaration eteint le rouge de la
mesure (controle positif), et elle ne l'eteint QUE sur la cellule declaree,
QUE si la forme est preservee, et jamais pour un drift de noyau.
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_kernel_drift as ckd

MARKER = ("# kernel-drift: machine -- temps d'horloge murale "
          "(perf_counter), non reproductible\n")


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
    source = (MARKER if marker else "") + "mesure_wall_clock()\n"
    return _nb([
        _cell("boot", source,
              f"Temps moyen = 1.879 ms\n"
              f"Intervalle = {interval} ms\n"
              f"Largeur = 0.506 ms\n"),
        _cell("stable", "grille()\n", "[3.000, 4.000]\n"),
    ], version=version)


# --- lecture du marqueur --------------------------------------------------


def test_marker_is_read_with_class_and_justification():
    nb = _timing_nb("[1.629, 2.135]")
    declarations, errors = ckd.declared_non_reproducible_cells(nb)
    assert errors == []
    assert declarations == {
        "boot": {"class": "machine",
                 "justification": ("temps d'horloge murale (perf_counter), "
                                   "non reproductible")},
    }


def test_marker_without_justification_is_still_a_declaration():
    nb = _nb([_cell("boot", "# kernel-drift: stochastic\nx()\n", "[1.0, 2.0]")])
    declarations, errors = ckd.declared_non_reproducible_cells(nb)
    assert errors == []
    assert declarations["boot"]["class"] == "stochastic"
    assert declarations["boot"]["justification"] == ""


def test_unknown_class_exempts_nothing_and_is_reported():
    nb = _nb([_cell("boot", "# kernel-drift: timing -- horloge\nx()\n",
                    "[1.0, 2.0]")])
    declarations, errors = ckd.declared_non_reproducible_cells(nb)
    assert declarations == {}
    assert len(errors) == 1
    assert errors[0]["cell"] == "boot"
    assert errors[0]["class"] == "timing"
    assert "classe inconnue" in errors[0]["reason"]


def test_marker_on_a_cell_without_id_is_reported():
    cell = _cell("boot", MARKER + "x()\n", "[1.0, 2.0]")
    del cell["id"]
    declarations, errors = ckd.declared_non_reproducible_cells(_nb([cell]))
    assert declarations == {}
    assert errors and errors[0]["cell"] is None
    assert "sans id" in errors[0]["reason"]


def test_marker_in_a_markdown_cell_is_ignored():
    nb = _nb([
        {"cell_type": "markdown", "id": "md",
         "source": [MARKER], "metadata": {}},
        _cell("boot", "x()\n", "[1.0, 2.0]"),
    ])
    declarations, errors = ckd.declared_non_reproducible_cells(nb)
    assert declarations == {} and errors == []


# --- forme de la signature ------------------------------------------------


def test_signature_shape_ignores_values_keeps_arity_and_kind():
    shape = ckd.signature_shape(("[1.629, 2.135]",))
    assert shape == ckd.signature_shape(("[9.000, 8.000]",))
    # arite differente
    assert shape != ckd.signature_shape(("[1.629, 2.135, 2.900]",))
    # nombre d'arrays different
    assert shape != ckd.signature_shape(("[1.629, 2.135]", "[0.5, 0.6]"))
    # complexe vs reel
    assert shape != ckd.signature_shape(("[1.0+0.0j, 2.0+0.0j]",))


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


def test_declared_re_measure_is_green_and_reported(tmp_path, monkeypatch):
    """Controle positif #29907 : une re-mesure declaree ne rougit plus."""
    base = _timing_nb("[1.629, 2.135]")
    head = _timing_nb("[1.700, 2.400]")
    result = _measure(tmp_path, monkeypatch, base, head)

    assert result["findings"] == []
    assert result["declaration_errors"] == []
    assert result["non_reproducible_cells"] == [{
        "notebook": "nb.ipynb", "cell": "boot", "class": "machine",
        "justification": ("temps d'horloge murale (perf_counter), "
                          "non reproductible"),
    }]


def test_undeclared_re_measure_still_fails(tmp_path, monkeypatch):
    """Garde contre le remede qui rendrait l'organe muet."""
    base = _timing_nb("[1.629, 2.135]", marker=False)
    head = _timing_nb("[1.700, 2.400]", marker=False)
    result = _measure(tmp_path, monkeypatch, base, head)

    assert len(result["findings"]) == 1
    assert result["findings"][0]["signature_drift_cells"] == ["boot"]
    assert result["non_reproducible_cells"] == []


def test_declared_cell_whose_shape_changes_still_fails(tmp_path, monkeypatch):
    base = _timing_nb("[1.629, 2.135]")
    head = _timing_nb("[1.700, 2.400, 2.900]")
    result = _measure(tmp_path, monkeypatch, base, head)

    finding = result["findings"][0]
    assert finding["signature_drift_cells"] == ["boot"]
    assert finding["declared_shape_changed_cells"] == ["boot"]
    assert result["non_reproducible_cells"] == []


def test_declaration_does_not_excuse_a_kernel_change(tmp_path, monkeypatch):
    base = _timing_nb("[1.629, 2.135]", version="3.13.3")
    head = _timing_nb("[1.700, 2.400]", version="3.12.0")
    result = _measure(tmp_path, monkeypatch, base, head)

    finding = result["findings"][0]
    assert finding["kernel_diffs"]
    # la mesure declaree reste hors du drift, mais le noyau rougit seul
    assert finding["signature_drift_cells"] == []


def test_invalid_marker_fails_the_run_even_without_drift(tmp_path, monkeypatch,
                                                        capsys):
    """Un marqueur qui n'exempte rien est un defaut de la source, pas un no-op.

    Sans cette regle, une faute de frappe sur la classe resterait invisible
    jusqu'a la re-execution suivante, ou elle se lirait comme une derive
    inexpliquee. Elle doit rougir la PR qui l'a ecrite.
    """
    base = _nb([_cell("boot", "mesure()\n", "[1.000, 2.000]")])
    head = _nb([_cell("boot", "# kernel-drift: timing -- horloge\nmesure()\n",
                      "[1.000, 2.000]")])
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref])
    err = capsys.readouterr().err

    assert rc == 1
    assert "[WARN]" in err and "classe inconnue" in err
    assert "invalid kernel-drift declaration" in err


def test_invalid_marker_is_in_the_json_artifact(tmp_path, monkeypatch, capsys):
    base = _nb([_cell("boot", "mesure()\n", "[1.000, 2.000]")])
    head = _nb([_cell("boot", "# kernel-drift: timing -- horloge\nmesure()\n",
                      "[1.000, 2.000]")])
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref, "--json"])
    payload = json.loads(capsys.readouterr().out)

    assert rc == 1
    assert payload["findings"] == []
    assert payload["declaration_errors"][0]["class"] == "timing"


def test_text_mode_prints_the_advisory(tmp_path, monkeypatch, capsys):
    base = _timing_nb("[1.629, 2.135]")
    head = _timing_nb("[1.700, 2.400]")
    base_ref = _repo_with_base(tmp_path, base)
    _commit_notebook(tmp_path, head)
    monkeypatch.chdir(tmp_path)
    monkeypatch.delenv("PR_BODY_FILE", raising=False)

    rc = ckd.main_with_args([base_ref])
    out = capsys.readouterr().out

    assert rc == 0
    assert "(advisory)" in out and "cell boot" in out
    assert "declared non-reproducible (machine)" in out
