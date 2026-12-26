# -*- coding: utf-8 -*-
"""Tests du recensement des sections dupliquees.

Couvre le mode cliquet ``--base`` (#32037) : les controles positifs prouvent
que l'organe mord sur un nouveau double ; les negatifs prouvent que le cliquet
n'impute PAS a la PR un double herite de la base (critere 3).
"""
import json
import sys

from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_duplicate_sections import (  # noqa: E402
    REPO_ROOT,
    analyse_cells,
    filter_new_findings,
    load_notebook_at_ref,
    main,
    repo_relative,
    self_test,
)


def nb(*markdown_sources):
    cells = [{"cell_type": "markdown", "source": [s]} for s in markdown_sources]
    return {"cells": cells}


def rec(analysis, name="n"):
    return {"notebook": name,
            "findings": analysis["findings"],
            "advisory": analysis["advisory"]}


CONCLUSION = "## Conclusion\n\nCe qu'il faut retenir."
INTRO = "## Introduction\n\nLe sujet."
INTERPRETATION = "### Interpretation\n\nOn observe un resultat."


# --- analyse_cells : les trois signaux -----------------------------------------

def test_dup_closing_detecte():
    f = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))["findings"]
    assert len(f) == 1
    assert f[0]["kind"] == "dup_closing"
    assert f[0]["occurrences"] == 2


def test_dup_reading_detecte():
    f = analyse_cells(nb(INTRO, INTERPRETATION, INTERPRETATION))["findings"]
    assert any(x["kind"] == "dup_reading" for x in f)


def test_pas_de_double_est_vert():
    assert analyse_cells(nb(INTRO, CONCLUSION))["findings"] == []


# --- filter_new_findings : le cliquet (#32037 critere 3) -----------------------

def test_cliquet_nouveau_double_reporte():
    head = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))
    base = analyse_cells(nb(INTRO, CONCLUSION))  # la base n'avait qu'une conclusion
    new = filter_new_findings(rec(head), rec(base))
    assert len(new["findings"]) == 1
    assert new["findings"][0]["kind"] == "dup_closing"


def test_cliquet_double_herite_non_impute():
    """Fondateur du critere 3 : un double deja present dans la base (2->2) n'est
    pas reporte -- il est herite, pas ajoute par la PR."""
    head = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))
    base = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))
    new = filter_new_findings(rec(head), rec(base))
    assert new["findings"] == []


def test_cliquet_aggravation_reporte():
    """Un double herite qui s'aggrave (2->3) EST reporte : la PR l'a rendu pire."""
    head = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION, CONCLUSION))
    base = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))
    new = filter_new_findings(rec(head), rec(base))
    assert len(new["findings"]) == 1
    assert new["findings"][0]["occurrences"] == 3


def test_cliquet_carnet_neuf_tout_reporte():
    head = analyse_cells(nb(INTRO, CONCLUSION, CONCLUSION))
    new = filter_new_findings(rec(head), None)
    assert len(new["findings"]) == 1


# --- helpers git ----------------------------------------------------------------

def test_repo_relative_sous_la_racine():
    sous = REPO_ROOT / "scripts" / "notebook_tools" / "x.ipynb"
    assert repo_relative(sous) == "scripts/notebook_tools/x.ipynb"


def test_load_notebook_at_ref_rend_none_sur_non_carnet():
    assert load_notebook_at_ref(
        "HEAD", "scripts/notebook_tools/check_duplicate_sections.py") is None


def test_load_notebook_at_ref_rend_none_sur_ref_inexistant():
    assert load_notebook_at_ref("refs/heads/ref-inexistante-32037", "x.ipynb") is None


# --- mode CLI --base ------------------------------------------------------------

def test_cli_base_mode_reporte_un_carnet_neuf(tmp_path, capsys):
    """Carnet absent de la base -> tous ses constats sont neufs. Sans
    ``--fail-on-findings`` l'organe reste advisory (rc 0) mais le double
    apparait dans la sortie publiee."""
    nb_file = tmp_path / "neuf.ipynb"
    nb_file.write_text(json.dumps(nb(INTRO, CONCLUSION, CONCLUSION)),
                       encoding="utf-8")
    rc = main(["--base", "HEAD", "--json", str(nb_file)])
    assert rc == 0
    sortie = json.loads(capsys.readouterr().out)
    carriers = [r for r in sortie["records"] if r["findings"]]
    assert carriers
    assert carriers[0]["findings"][0]["kind"] == "dup_closing"


def test_self_test_du_cliquet_passe():
    assert self_test() == 0