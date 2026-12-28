#!/usr/bin/env python3
"""Temoins de la COUVERTURE du registre de conformite Rust (#27933).

Scindes de `test_check_rust_conformance.py` quand le module a passe le
plafond des scripts neufs (800 lignes, `test_script_size_ratchet.py`) : le
garde de couverture (tout carnet `*-Rust.ipynb` suivi est declare dans le
registre, un scan vide rend 2, une cle `rust:` sans carnet est rendue a part)
a ses propres temoins ici ; les controles positif / negatif du harnais restent
dans le module d'origine.

Run: python -m pytest scripts/tests/test_check_rust_conformance_coverage.py -q
"""
import json
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import check_rust_conformance as crc  # noqa: E402

REGISTRY = ROOT / "scripts" / "notebook_tools" / "rust_conformance.d"


def _write_registry(directory: Path, entries: list[dict]) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "entries.yaml"
    path.write_text(yaml.safe_dump(entries, allow_unicode=True, sort_keys=False),
                    encoding="utf-8")
    return directory


def _mini_notebook(path: Path, output_text: str) -> Path:
    """Ecrit un carnet minimal : une cellule de code, une sortie texte."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": [{
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [{"name": "stdout", "output_type": "stream", "text": [output_text]}],
            "source": ["print(1)"],
        }],
        "metadata": {"kernelspec": {"name": "python3"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    return path


# --- couverture du registre (#27933) ----------------------------------------


def test_la_couverture_du_registre_reel_est_complete():
    """Le registre REEL declare TOUS les carnets Rust suivis par git.

    Mesure du 11/12/2026 sur l'arbre fusionne avec `main` : 133 carnets
    suivis, 133 declares, 0 non declare -- le carnet SW-11 (#31245), arrive
    sur `main` apres l'ouverture de #31448, y est declare par une entree. A
    la livraison du 10/12/2026, la branche portait 132 carnets pour 132
    declares ; le plancher ci-dessous reste 132, le compte n'est pas fige.
    Sans ce garde, un carnet Rust peut entrer dans le depot sans entree de
    registre et rester invisible a l'organe : la conformite d'un triplet
    importe peu s'il n'est pas dans le registre. La couverture est la borne du
    silence, et ce temoin la tient.
    """
    rc, report = crc.run(REGISTRY, ROOT, coverage=True)

    couverture = report["coverage"]
    assert rc == 0, f"carnet(s) Rust non declare(s) : {couverture['uncovered']}"
    assert couverture["complete"] is True
    assert couverture["uncovered"] == []
    assert couverture["rust_notebooks"] == couverture["declared"]
    assert couverture["rust_notebooks"] >= 132, (
        f"{couverture['rust_notebooks']} carnet(s) Rust suivi(s) : le parcours "
        "a perdu des carnets, la couverture ne mesure plus tout le depot")


def _depot_avec_deux_rust(tmp_path):
    """Depot jetable, hors git : deux carnets Rust, un seul sera declare."""
    root = tmp_path / "repo"
    _mini_notebook(root / "MyIA.AI.Notebooks/serie/A-Rust.ipynb", "ok\n")
    _mini_notebook(root / "MyIA.AI.Notebooks/serie/B-Rust.ipynb", "ok\n")
    return root


def _registre_un_seul_rust(tmp_path):
    return _write_registry(tmp_path / "registry", [{
        "name": "factice",
        "python": "MyIA.AI.Notebooks/serie/A-Rust.ipynb",
        "rust": "MyIA.AI.Notebooks/serie/A-Rust.ipynb",
        "measures": [{
            "id": "ok",
            "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(ok)", "transform": "text"},
                "rust": {"cell": 0, "pattern": "(ok)", "transform": "text"},
            },
        }],
    }])


def test_un_carnet_rust_non_declare_rougit_la_couverture(tmp_path):
    """NEGATIF : un carnet Rust suivi que le registre ne declare pas fait
    rougir l'organe, et son chemin est NOMME -- un compte seul ne dirait pas
    lequel ajouter.
    """
    root = _depot_avec_deux_rust(tmp_path)
    registry = _registre_un_seul_rust(tmp_path)

    rc, report = crc.run(registry, root, coverage=True)

    assert rc == 1, "un carnet couvert par aucune entree doit rendre 1"
    couverture = report["coverage"]
    assert couverture["complete"] is False
    assert couverture["rust_notebooks"] == 2
    assert couverture["declared"] == 1
    assert couverture["uncovered"] == ["MyIA.AI.Notebooks/serie/B-Rust.ipynb"]
    # La conformite des triplets declares reste mesuree : le rouge vient du
    # trou de couverture, pas d'une mesure fausse.
    assert report["divergences"] == 0


def test_no_coverage_desactive_le_garde(tmp_path):
    """`--no-coverage` rend la mesure de conformite seule : la couverture n'est
    ni calculee ni rendue dans le rapport. Le geste est explicite, jamais
    implicite -- un vert obtenu en desactivant un garde se lit dans la commande.
    """
    root = _depot_avec_deux_rust(tmp_path)
    registry = _registre_un_seul_rust(tmp_path)

    rc, report = crc.run(registry, root, coverage=False)

    assert rc == 0
    assert "coverage" not in report


def test_la_selection_par_entree_n_active_pas_le_garde(tmp_path, capsys):
    """Controler UN triplet ne rend pas la couverture du registre entier :
    sinon toute selection en mode CLI rougirait sur les carnets des autres
    entrees, et l'organe deviendrait inutilisable pour son usage unitaire.
    """
    root = _depot_avec_deux_rust(tmp_path)
    registry = _registre_un_seul_rust(tmp_path)

    rc = crc.main(["--registry", str(registry), "--repo-root", str(root),
                   "--entry", "factice", "--json"])

    rapport = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert "coverage" not in rapport
    assert len(rapport["entries"]) == 1


def test_une_couverture_non_mesurable_rend_2(tmp_path, capsys):
    """Un depot ni git ni arbre de carnets ne permet PAS de mesurer la
    couverture : l'organe rend 2 et nomme la cause.

    Ni 0 (le vert muet d'un garde qui n'a rien regarde) ni un traceback (le
    rouge forge d'un plantage, que le cablage lirait comme un defaut du
    depot).
    """
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "ok\n")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "a.ipynb",
        "measures": [{
            "id": "ok", "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(ok)", "transform": "text"},
                "rust": {"cell": 0, "pattern": "(ok)", "transform": "text"},
            },
        }],
    }])

    rc = crc.main(["--registry", str(registry), "--repo-root", str(root), "--json"])

    rapport = json.loads(capsys.readouterr().out)
    assert rc == 2, "une couverture non mesurable n'est pas une conformite"
    assert "couverture non mesurable" in rapport["error"]


def test_un_scan_vide_rend_2_et_ne_rend_pas_un_vert_muet(tmp_path, capsys):
    """NEGATIF : git repond, ne voit AUCUN carnet Rust, et l'organe ne doit pas
    en conclure « registre complet ».

    C'est la panne d'instrument la plus silencieuse du garde : checkout
    clairseme, glob mal resolu, racine fautive -- `ls-files` rend alors une
    liste vide sans erreur. Le cas « ni git ni arbre » etait deja couvert par
    `test_une_couverture_non_mesurable_rend_2` ; celui-ci couvre le scan qui
    REUSSIT en ne voyant rien, et qui rendait auparavant rc=0.
    """
    root = _depot_avec_deux_rust(tmp_path)
    for notebook in root.rglob("*-Rust.ipynb"):
        notebook.unlink()
    registry = _registre_un_seul_rust(tmp_path)

    rc = crc.main(["--registry", str(registry), "--repo-root", str(root), "--json"])

    rapport = json.loads(capsys.readouterr().out)
    assert rc == 2, "un scan qui ne voit rien n'est pas une couverture complete"
    assert "couverture non mesurable" in rapport["error"]
    assert "0 carnet Rust suivi" in rapport["error"]


def test_une_cle_rust_sans_carnet_est_rendue_a_part(tmp_path):
    """Une cle `rust:` qui ne designe aucun carnet suivi ne couvre rien : elle
    est rendue dans `orphan` plutot que comptee comme une couverture.
    """
    root = _depot_avec_deux_rust(tmp_path)
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice",
        "python": "MyIA.AI.Notebooks/serie/A-Rust.ipynb",
        "rust": "MyIA.AI.Notebooks/serie/A-Rust.ipynb",
        "measures": [{
            "id": "ok", "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(ok)", "transform": "text"},
                "rust": {"cell": 0, "pattern": "(ok)", "transform": "text"},
            },
        }],
    }, {
        "name": "fantome",
        "python": "MyIA.AI.Notebooks/serie/A-Rust.ipynb",
        "rust": "MyIA.AI.Notebooks/serie/disparu-Rust.ipynb",
        "measures": [{
            "id": "ok", "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(ok)", "transform": "text"},
                "rust": {"cell": 0, "pattern": "(ok)", "transform": "text"},
            },
        }],
    }])

    _rc, report = crc.run(registry, root, coverage=True)

    couverture = report["coverage"]
    assert couverture["declared"] == 2
    assert couverture["orphan"] == ["MyIA.AI.Notebooks/serie/disparu-Rust.ipynb"]
    assert couverture["uncovered"] == ["MyIA.AI.Notebooks/serie/B-Rust.ipynb"]


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))
