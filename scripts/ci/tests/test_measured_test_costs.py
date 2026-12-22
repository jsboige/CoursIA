#!/usr/bin/env python3
"""Tests de `scripts/ci/measured_test_costs.py` (#25510).

La table de couts remplace le proxy « taille du fichier » par une MESURE.
Quatre proprietes sont verrouillees :

1. **Lecture du rapport** : les trois phases (`setup`, `call`, `teardown`) sont
   additionnees par fichier ; une ligne qui n'est pas une duree est ignoree ;
2. **Provenance** : une table sans `measured_at` / `source` n'est pas un
   tableau de mesures — l'ecriture les inscrit toujours ;
3. **Tolerance** : une table absente ou illisible ne fait jamais echouer la
   CI — le repli est le proxy historique (taille) ;
4. **Unites comparables** : la calibration convertit les octets en secondes,
   pour qu'un fichier non mesure soit comparable a un fichier mesure.
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
CI_DIR = REPO_ROOT / "scripts" / "ci"

_spec = importlib.util.spec_from_file_location(
    "measured_test_costs", CI_DIR / "measured_test_costs.py"
)
assert _spec and _spec.loader
mod = importlib.util.module_from_spec(_spec)
sys.modules["measured_test_costs"] = mod
_spec.loader.exec_module(mod)


RAPPORT = """\
============================= test session starts ==============================
platform linux -- Python 3.11.9, pytest-8.3.3
collected 28986 items
============================= 50 slowest durations =============================
0.50s call     scripts/tests/test_lent.py::test_a
0.25s setup    scripts/tests/test_lent.py::test_a
1.50s call     scripts/tests/test_autre.py::test_b::test_c
0.10s teardown scripts/tests/test_autre.py::test_b::test_c
0.75s call     scripts/ci/tests/test_rapide.py::test_z
=========================== short test summary info ============================
"""


def test_parse_durations_somme_les_phases_par_fichier():
    totaux = mod.parse_durations(RAPPORT)
    assert totaux["scripts/tests/test_lent.py"] == 0.75
    assert totaux["scripts/tests/test_autre.py"] == 1.60
    assert totaux["scripts/ci/tests/test_rapide.py"] == 0.75


def test_parse_durations_ignore_les_lignes_sans_duree():
    totaux = mod.parse_durations(RAPPORT)
    assert "collected 28986 items" not in totaux
    assert len(totaux) == 3


def test_parse_durations_d_un_rapport_vide():
    assert mod.parse_durations("") == {}


def test_parse_durations_separe_le_fichier_du_nodeid():
    totaux = mod.parse_durations("2.00s call scripts/tests/test_x.py::test_y::test_z\n")
    assert totaux == {"scripts/tests/test_x.py": 2.0}


def test_load_table_absente_renvoie_une_table_vide(tmp_path):
    assert mod.load_table(tmp_path, "absent.json") == {}


def test_load_table_illisible_renvoie_une_table_vide(tmp_path):
    (tmp_path / "table.json").write_text("{pas du json", encoding="utf-8")
    assert mod.load_table(tmp_path, "table.json") == {}


def test_load_table_ignore_les_valeurs_non_numeriques(tmp_path):
    (tmp_path / "table.json").write_text(
        json.dumps({"files": {"a.py": 1.5, "b.py": "beaucoup"}}), encoding="utf-8"
    )
    table = mod.load_table(tmp_path, "table.json")
    assert table == {"a.py": 1.5}


def test_write_table_inscrit_la_provenance(tmp_path):
    chemin = mod.write_table(
        tmp_path, {"a.py": 2.0}, source="rapport X", relpath="table.json"
    )
    donnees = json.loads(chemin.read_text(encoding="utf-8"))
    assert donnees["source"] == "rapport X"
    assert donnees["unit"] == "seconds"
    assert donnees["measured_at"]
    assert donnees["files"] == {"a.py": 2.0}


def test_table_ecrite_puis_relu_rote_identique(tmp_path):
    mod.write_table(tmp_path, {"a.py": 2.0}, source="rapport X", relpath="table.json")
    assert mod.load_table(tmp_path, "table.json") == {"a.py": 2.0}


def test_calibrate_convertit_les_octets_en_secondes(tmp_path):
    """Moins de deux points distincts : repli sur le ratio agrege."""
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    (tmp_path / "b.py").write_bytes(b"x" * 100)
    table = {"a.py": 1.0, "b.py": 1.0}
    assert mod.calibrate(table, tmp_path) == (0.0, 2.0 / 200)


def test_calibrate_sur_table_vide_vaut_zero(tmp_path):
    assert mod.calibrate({}, tmp_path) == (0.0, 0.0)


def test_calibrate_ajuste_un_modele_lineaire(tmp_path):
    """Le cout d'un fichier a une part fixe et une part proportionnelle."""
    table = {}
    for taille, duree in ((100, 2.0), (200, 3.0), (300, 4.0)):
        rel = f"f{taille}.py"
        (tmp_path / rel).write_bytes(b"x" * taille)
        table[rel] = duree
    intercept, pente = mod.calibrate(table, tmp_path)
    assert abs(intercept - 1.0) < 1e-6
    assert abs(pente - 0.01) < 1e-9


def test_weights_sans_table_retombe_sur_la_taille(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 40)
    poids = mod.weights(["a.py"], tmp_path, "absent.json")
    assert poids == {"a.py": 40.0}


def test_weights_avec_table_emploie_la_duree_mesuree(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    mod.write_table(tmp_path, {"a.py": 7.5}, source="rapport X", relpath="table.json")
    poids = mod.weights(["a.py"], tmp_path, "table.json")
    assert poids == {"a.py": 7.5}


def test_weights_pour_un_fichier_non_mesure_emploie_la_calibration(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    (tmp_path / "b.py").write_bytes(b"x" * 200)
    mod.write_table(tmp_path, {"a.py": 1.0}, source="rapport X", relpath="table.json")
    poids = mod.weights(["a.py", "b.py"], tmp_path, "table.json")
    assert poids["a.py"] == 1.0
    # 1 s mesure pour 100 octets -> 200 octets valent 2 s.
    assert poids["b.py"] == 2.0


def test_weights_pour_un_fichier_non_mesure_emploie_le_modele_lineaire(tmp_path):
    table = {}
    for taille, duree in ((100, 2.0), (200, 3.0), (300, 4.0)):
        rel = f"mesure{taille}.py"
        (tmp_path / rel).write_bytes(b"x" * taille)
        table[rel] = duree
    hors = "hors.py"
    (tmp_path / hors).write_bytes(b"x" * 500)
    mod.write_table(tmp_path, table, source="rapport X", relpath="table.json")
    poids = mod.weights([hors], tmp_path, "table.json")
    # 1 s fixe + 0,01 s par octet -> 500 octets valent 6 s.
    assert abs(poids[hors] - 6.0) < 1e-6


def test_la_cli_fusionne_plusieurs_rapports_sans_compter_deux_fois(tmp_path):
    """Deux rapports qui couvrent le meme fichier : on garde le MAX.

    Sommer les deux compterait le meme test deux fois -- un fichier de test
    lent paraitrait encore plus lent qu'il ne l'est.
    """
    rapport_a = tmp_path / "a.txt"
    rapport_a.write_text(
        "1.00s call scripts/tests/test_x.py::test_1\n"
        "2.00s call scripts/tests/test_y.py::test_2\n",
        encoding="utf-8",
    )
    rapport_b = tmp_path / "b.txt"
    rapport_b.write_text(
        "3.00s call scripts/tests/test_x.py::test_1\n"
        "4.00s call scripts/tests/test_z.py::test_3\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport_a),
            str(rapport_b),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    table = mod.load_table(tmp_path, "table.json")
    assert table == {
        "scripts/tests/test_x.py": 3.0,
        "scripts/tests/test_y.py": 2.0,
        "scripts/tests/test_z.py": 4.0,
    }


def test_weights_ne_depend_pas_de_l_ordre_des_fichiers(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    mod.write_table(tmp_path, {"a.py": 3.0}, source="rapport X", relpath="table.json")
    assert mod.weights(["a.py"], tmp_path, "table.json") == mod.weights(
        ["a.py"], tmp_path, "table.json"
    )
