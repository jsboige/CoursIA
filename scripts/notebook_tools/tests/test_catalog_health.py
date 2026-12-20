"""Le verdict recalibre de #29415 : ce qu'il demote, ce qu'il ne demote pas."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import catalog_health as health  # noqa: E402


def _stream(text="2\n"):
    return {"output_type": "stream", "name": "stdout", "text": text}


def _code(source, outputs=None, execution_count=1):
    cell = {"cell_type": "code", "source": source, "outputs": outputs if outputs is not None else [_stream()]}
    if execution_count is not None:
        cell["execution_count"] = execution_count
    return cell


def _notebook(*cells):
    return {"cells": list(cells), "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def test_carnet_sain_est_ready():
    veredict, motifs = health.demonstrability(_notebook(_code("print(1 + 1)")))
    assert veredict == "READY"
    assert motifs == []


def test_cellule_effective_sans_sortie_est_demote():
    """La bascule de l'etape 3 : la regle historique rendait READY (ramasse-tout final)."""
    nb = _notebook(_code("print(1 + 1)"), _code("print(2)"))
    nb["cells"][1]["outputs"] = []
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "sortie absente" in motifs[0]
    assert "aucun service declare" in motifs[0]


def test_import_sans_sortie_ne_demote_pas():
    """`import numpy as np` est sans sortie par conception : ce n'est pas un defaut."""
    nb = _notebook(_code("import numpy as np", outputs=[]), _code("print(1 + 1)"))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "READY"


def test_banniere_de_repli_sans_cellule_effective_est_demote():
    """Le repli masque par `if not effective: return READY` (reserve Hermes, #31740) :
    un carnet sans cellule effective dont les sorties portent une banniere de repli
    reste DEMO -- le scan passe avant le retour READY."""
    nb = _notebook(_code("import numpy as np",
                         outputs=[_stream("zsh: command not found: dotnet\n")]))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "banniere de repli" in motifs[0]


def test_chemin_machine_sans_cellule_effective_est_demote():
    """Meme trou, classe MACHINE_PATH : un chemin machine dans les sorties d'un carnet
    sans cellule effective reste DEMO apres le fix (#31740)."""
    nb = _notebook(_code("import numpy as np",
                         outputs=[_stream("voir /home/agent/CoursIA/x.ipynb\n")]))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "chemin machine" in motifs[0]


def test_cellule_non_executee_est_demote():
    nb = _notebook(_code("print(1 + 1)", execution_count=None))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "non executee" in motifs[0]


def test_banniere_de_repli_est_demote():
    nb = _notebook(_code("print(1 + 1)", outputs=[_stream("zsh: command not found: dotnet\n")]))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "banniere de repli" in motifs[0]


def test_repli_declare_est_demote_malgre_l_exemption_du_cliquet():
    """L'organe exempte un repli declare parce qu'il compare a une base ; le catalogue, non."""
    source = 'print("sympy non disponible")'
    nb = _notebook(_code(source, outputs=[_stream("sympy non disponible\n")]))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "DEMO"
    assert "repli declare" in motifs[0]


def test_sortie_en_erreur_reste_broken():
    nb = _notebook(_code("print(1 + 1)", outputs=[{"output_type": "error", "ename": "ValueError"}]))
    veredict, motifs = health.demonstrability(nb)
    assert veredict == "BROKEN"
    assert "ValueError" in motifs[0]


def test_carnet_sans_code_n_est_pas_broken():
    nb = _notebook({"cell_type": "markdown", "source": "# Titre", "metadata": {}})
    veredict, _ = health.demonstrability(nb)
    assert veredict == "NO_CODE"


def test_attestations_compte_les_axes_satisfaits():
    entry = {"reproducibility": "EXECUTED", "forensic_category": "A_ALL_EXEC_OK",
             "editorial": "FINAL", "scientific_review": "UNASSESSED", "production_signed": False}
    count, satisfied = health.attestations(entry)
    assert count == 3
    assert satisfied == ["execution", "forensic", "editorial"]


def test_survey_ne_demote_que_ready():
    """Un BROKEN qui porte une cellule sans sortie reste BROKEN : seule la regle READY est resserree."""
    entries = [
        {"path": "a.ipynb", "status": "READY", "cells_without_outputs": 2},
        {"path": "b.ipynb", "status": "BROKEN", "cells_without_outputs": 2},
        {"path": "c.ipynb", "status": "READY", "cells_without_outputs": 0},
        {"path": "d.ipynb", "status": "READY", "cells_without_outputs": 1, "requires_cloud": True},
    ]
    report = health.survey(entries)
    assert report["recalibrated"] == {"READY": 2, "BROKEN": 1, "DEMO": 1}
    assert [f[0] for f in report["flips"]] == ["a.ipynb"]


def test_demonstrability_accepte_cellules_et_exigences_du_site_dappel():
    """Le cablage (#29415, critere 2) : l'appelant passe sa mesure, l'organe tranche dessus."""
    nb = _notebook(_code("print(1 + 1)"))
    verdict, motifs = health.demonstrability(nb, code_cells=[], requirements={})
    assert verdict == "NO_CODE"
    assert "aucune cellule de code" in motifs[0]


def test_le_ledger_nest_pas_a_sens_unique():
    """Une regression signalee par l'organe fait descendre le carnet ; reparee, il remonte.

    C'est le critere 3 de #29415 : le statut n'est pas un one-way. Le carnet
    ci-dessous est le meme avant et apres ; seul l'etat de l'organe change.
    """
    sain = _notebook(_code("print(1 + 1)"))
    regresse = _notebook(
        _code("print(1 + 1)", outputs=[_stream("zsh: command not found: dotnet\n")]),
    )
    assert health.demonstrability(sain)[0] == "READY"
    assert health.demonstrability(regresse)[0] == "DEMO"
    assert health.demonstrability(sain)[0] == "READY"


def test_pilot_series_measure_les_bascules_dans_une_serie(tmp_path, monkeypatch):
    """La serie pilote : statut publie contre verdict de l'organe, carnet par carnet."""
    import generate_catalog as catalog

    notebooks = tmp_path / "ML" / "Demo"
    notebooks.mkdir(parents=True)
    sain = notebooks / "a.ipynb"
    sain.write_text(json.dumps(_notebook(_code("print(1 + 1)"))), encoding="utf-8")
    muet = notebooks / "b.ipynb"
    muet.write_text(json.dumps(_notebook(
        _code("print(1 + 1)"),
        _code("print(2 + 2)", outputs=[]),  # effective, sans sortie
    )), encoding="utf-8")
    monkeypatch.setattr(catalog, "NOTEBOOKS_DIR", tmp_path)
    entries = [
        {"path": "ML/Demo/a.ipynb", "status": "READY"},
        {"path": "ML/Demo/b.ipynb", "status": "READY"},
    ]
    report = health.pilot_series(tmp_path / "ML" / "Demo", entries)
    assert report["notebooks"] == 2
    assert report["published"] == {"READY": 2}
    assert report["verdict"] == {"READY": 1, "DEMO": 1}
    assert [row["path"] for row in report["descents"]] == ["ML/Demo/b.ipynb"]
