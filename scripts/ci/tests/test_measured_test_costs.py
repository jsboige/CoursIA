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
    """Deux fichiers, un mesure et un non mesure : l'ordre ne doit rien changer.

    Un seul fichier ne permettait pas de permuter quoi que ce soit : le test
    ne verifiait qu'un determinisme trivial, pas ce que son nom annonce.
    """
    (tmp_path / "mesure.py").write_bytes(b"x" * 100)
    (tmp_path / "autre.py").write_bytes(b"x" * 400)
    mod.write_table(
        tmp_path,
        {"mesure.py": 3.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=10.0,
        corpus_files=2,
    )
    assert mod.weights(["mesure.py", "autre.py"], tmp_path, "table.json") == mod.weights(
        ["autre.py", "mesure.py"], tmp_path, "table.json"
    )


def test_le_budget_residuel_reproduit_le_total_mesure_du_corpus(tmp_path):
    """La somme des poids vaut le total mesure du run source.

    C'est le contrat de l'ancre : la repartition compare des durees de CI
    reelles, pas des estimations croissantes. Le modele lineaire, lui,
    surestimait d'environ 30 fois (revue du 22/12 sur #33593).
    """
    (tmp_path / "lent.py").write_bytes(b"x" * 100)
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    (tmp_path / "b.py").write_bytes(b"x" * 300)
    mod.write_table(
        tmp_path,
        {"lent.py": 60.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=100.0,
        corpus_files=3,
    )
    poids = mod.weights(["lent.py", "a.py", "b.py"], tmp_path, "table.json")
    assert poids["lent.py"] == 60.0
    # Le residuel (40 s) se repartit au prorata des octets : 100 et 300.
    assert abs(poids["a.py"] - 10.0) < 1e-6
    assert abs(poids["b.py"] - 30.0) < 1e-6
    assert abs(sum(poids.values()) - 100.0) < 1e-6


def test_sans_ancre_le_repli_par_modele_s_applique(tmp_path):
    """Table sans ancre : le modele lineaire reste le repli (et il est biaise)."""
    (tmp_path / "mesure.py").write_bytes(b"x" * 100)
    (tmp_path / "autre.py").write_bytes(b"x" * 200)
    mod.write_table(tmp_path, {"mesure.py": 1.0}, source="rapport X", relpath="table.json")
    poids = mod.weights(["mesure.py", "autre.py"], tmp_path, "table.json")
    assert poids["mesure.py"] == 1.0
    # Repli sur le ratio agrege : 1 s pour 100 octets -> 200 octets valent 2 s.
    assert abs(poids["autre.py"] - 2.0) < 1e-6


def test_l_ancre_absente_est_signalee(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    mod.write_table(tmp_path, {"a.py": 1.0}, source="rapport X", relpath="table.json")
    assert mod.ancre_manquante(tmp_path, "table.json") is True
    mod.write_table(
        tmp_path,
        {"a.py": 1.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=5.0,
        corpus_files=2,
    )
    assert mod.ancre_manquante(tmp_path, "table.json") is False


def test_le_fondement_des_poids_est_dit_en_clair(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    assert mod.fondement(tmp_path, "absent.json") == "taille"
    mod.write_table(tmp_path, {"a.py": 1.0}, source="rapport X", relpath="table.json")
    assert mod.fondement(tmp_path, "table.json") == "modele"
    mod.write_table(
        tmp_path,
        {"a.py": 1.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=5.0,
        corpus_files=2,
    )
    assert mod.fondement(tmp_path, "table.json") == "budget_residuel"


def test_une_charge_utile_non_objet_est_refusee(tmp_path):
    """Une table qui est une liste n'est pas une table : elle est lue vide."""
    (tmp_path / "table.json").write_text("[]", encoding="utf-8")
    assert mod.load_table(tmp_path, "table.json") == {}
    assert mod.load_measure(tmp_path, "table.json") == {}


def test_une_ancre_non_numerique_est_ignoree(tmp_path):
    (tmp_path / "a.py").write_bytes(b"x" * 100)
    (tmp_path / "table.json").write_text(
        json.dumps({"files": {"a.py": 1.0}, "corpus_total_seconds": "beaucoup"}),
        encoding="utf-8",
    )
    assert mod.ancre_manquante(tmp_path, "table.json") is True


def test_est_ambiant_detecte_un_test_qui_appelle_l_api_github(tmp_path):
    """Un APPEL HTTP sur l'API GitHub : le fichier est ambiant."""
    (tmp_path / "ambiant.py").write_text(
        "import requests\n"
        "def test_x():\n"
        "    assert requests.get('https://api.github.com/repos/x/y').status_code == 200\n",
        encoding="utf-8",
    )
    (tmp_path / "pur.py").write_text("def test_y():\n    assert 1 == 1\n", encoding="utf-8")
    assert mod.est_ambiant(tmp_path, "ambiant.py") is True
    assert mod.est_ambiant(tmp_path, "pur.py") is False
    assert mod.est_ambiant(tmp_path, "absent.py") is False


def test_est_ambiant_ignore_une_donnee_qui_porte_le_mot(tmp_path):
    """Une DONNEE qui contient `api.github.com` n'est pas un appel a l'API.

    C'est le faux positif que la revue a releve sur le test de la PR
    elle-meme : le motif cherchait un MOT dans le source, il voyait donc un
    test dont les fixtures mentionnaient l'API sans jamais l'interroger.
    """
    (tmp_path / "donnee.py").write_text(
        "URL = 'https://api.github.com/repos/x/y'\n"
        "def test_x():\n"
        "    assert URL.startswith('https://')\n",
        encoding="utf-8",
    )
    assert mod.est_ambiant(tmp_path, "donnee.py") is False


def test_est_ambiant_ne_confond_pas_une_url_qui_porte_la_chaine(tmp_path):
    """Le predicat compare le NOM D'HOTE, pas une sous-chaine.

    `https://exemple.fr/?api.github.com` porte la chaine `api.github.com`
    sans interroger l'API GitHub : avant le correctif, ce fichier etait
    classe AMBIANT a tort (CodeQL `py/incomplete-url-substring-sanitization`).
    """
    (tmp_path / "leurre.py").write_text(
        "import requests\n"
        "def test_x():\n"
        "    assert requests.get('https://exemple.fr/?api.github.com').status_code == 200\n",
        encoding="utf-8",
    )
    assert mod.est_ambiant(tmp_path, "leurre.py") is False


def test_le_predicat_de_l_api_compare_le_nom_d_hote():
    """Le predicat accepte l'API GitHub et repousse son leurre."""
    assert mod._interroge_l_api_github("https://api.github.com/repos/x/y") is True
    assert mod._interroge_l_api_github("https://exemple.fr/?api.github.com") is False
    assert mod._interroge_l_api_github("api.github.com/repos/x/y") is True
    assert mod._interroge_l_api_github("https://API.GitHub.com/repos/x") is True
    assert mod._interroge_l_api_github("pas une url du tout") is False


def test_est_ambiant_voit_un_test_qui_lit_origin_main(tmp_path):
    """Un test qui lit `origin/main` lit un etat que le runner ne garantit pas.

    C'est le faux negatif que la revue a releve : le motif ne voyait ni les
    appels de commande git, ni les references du clone.
    """
    (tmp_path / "lit.py").write_text(
        "def test_x():\n    problemes = cas.findings('origin/main')\n",
        encoding="utf-8",
    )
    (tmp_path / "commande.py").write_text(
        "import subprocess\n"
        "def test_y():\n"
        "    subprocess.run(['git', 'show', 'origin/main:README.md'], check=True)\n",
        encoding="utf-8",
    )
    assert mod.est_ambiant(tmp_path, "lit.py") is True
    assert mod.est_ambiant(tmp_path, "commande.py") is True


def test_est_ambiant_voit_la_cli_github_et_les_commandes_git(tmp_path):
    """`gh` sur donnees vives, `git fetch` sur le reseau : ambiant."""
    (tmp_path / "gh.py").write_text(
        "import subprocess\n"
        "def test_x():\n"
        "    subprocess.run(['gh', 'api', 'repos/x/y'], check=True)\n",
        encoding="utf-8",
    )
    (tmp_path / "git.py").write_text(
        "import subprocess\n"
        "def test_y():\n"
        "    subprocess.run(['git', 'fetch', 'origin', 'main'], check=True)\n",
        encoding="utf-8",
    )
    (tmp_path / "pur.py").write_text(
        "import subprocess\n"
        "def test_z():\n"
        "    subprocess.run(['python', '-c', 'print(1)'], check=True)\n",
        encoding="utf-8",
    )
    assert mod.est_ambiant(tmp_path, "gh.py") is True
    assert mod.est_ambiant(tmp_path, "git.py") is True
    assert mod.est_ambiant(tmp_path, "pur.py") is False


def test_un_fichier_ambiant_recoit_un_cout_realiste_hors_du_budget_residuel(tmp_path):
    """Le cout d'un fichier ecarte est donne, et ne mange pas le budget des autres.

    Avant la correction, un fichier ecarte se partagent le budget residuel :
    `scripts/tests/test_pr_gate.py` (415 s mesurees) y prenait 1,6 s, et les
    229 fichiers ecartees recevaient 67,8 s ensemble au lieu de leur cout
    reeliste (revue du 22/12 sur #33593).
    """
    (tmp_path / "mesure.py").write_bytes(b"x" * 100)
    (tmp_path / "ambiant.py").write_bytes(b"x" * 100)
    (tmp_path / "a.py").write_bytes(b"x" * 300)
    mod.write_table(
        tmp_path,
        {"mesure.py": 60.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=100.0,
        corpus_files=3,
        excluded_files=["ambiant.py"],
        ambient_costs={"ambiant.py": 20.0},
    )
    poids = mod.weights(["mesure.py", "ambiant.py", "a.py"], tmp_path, "table.json")
    assert poids["mesure.py"] == 60.0
    # Le cout realiste de l'ambiant : 20 s, et pas une part du residuel.
    assert poids["ambiant.py"] == 20.0
    # Le residuel (40 s) ne se partage qu'entre les fichiers non mesures et
    # non ambiants : ici le seul est `a.py`, qui le recoit en entier.
    assert poids["a.py"] == 40.0
    # La population TRANSPORTABLE reproduit exactement l'ancre ; le cout de
    # l'ambiant s'y ajoute, hors du budget residuel.
    assert abs(60.0 + 40.0 - 100.0) < 1e-6
    assert abs(sum(poids.values()) - 120.0) < 1e-6


def test_la_cli_inscrit_le_cout_realiste_des_fichiers_ambiants(tmp_path):
    """La CLI inscrit le cout moyen mesure du corpus pour chaque fichier ecarte.

    Le cout retenu est `ancre / effectif` : le cout MOYEN MESURE d'un fichier
    du corpus. C'est une mesure, pas un modele, et elle est lisible dans la
    table (section `ambient_files`).
    """
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "5.00s call scripts/tests/test_ambiant.py::test_x\n"
        "3.00s call scripts/tests/test_pur.py::test_y\n",
        encoding="utf-8",
    )
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_ambiant.py").write_text(
        "import subprocess\n"
        "def test_x():\n"
        "    subprocess.run(['gh', 'api', 'repos/x/y'], check=True)\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
            "--exclude-ambiant",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    assert donnees["ambient_files"] == {"scripts/tests/test_ambiant.py": 3.0}


def test_la_cli_inscrit_l_ancre_et_le_seuil_de_table(tmp_path):
    """Le rapport alimente l'ancre en TOTAL ; la table ne garde que les lents."""
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "0.10s call scripts/tests/test_rapide.py::test_a\n"
        "12.00s call scripts/tests/test_lent.py::test_b\n"
        "2.50s call scripts/tests/test_moyen.py::test_c\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    # Seuls les fichiers au-dessus du seuil (1 s) sont tabules.
    assert set(donnees["files"]) == {"scripts/tests/test_lent.py", "scripts/tests/test_moyen.py"}
    # L'ancre, elle, compte TOUT le run mesure.
    assert donnees["corpus_total_seconds"] == 14.6
    assert donnees["corpus_files"] == 3


def test_la_cli_ecarte_les_fichiers_ambiants_de_l_ancre(tmp_path):
    (tmp_path / "scripts").mkdir()
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_ambiant.py").write_text(
        "import requests\n"
        "def test_x():\n"
        "    requests.get('https://api.github.com/repos/x/y')\n",
        encoding="utf-8",
    )
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "5.00s call scripts/tests/test_ambiant.py::test_x\n"
        "3.00s call scripts/tests/test_pur.py::test_y\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
            "--exclude-ambiant",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    assert "scripts/tests/test_ambiant.py" not in donnees["files"]
    assert donnees["excluded_files"] == ["scripts/tests/test_ambiant.py"]
    # L'ancre ne compte pas le fichier ecarte : sa duree locale ne vaut pas
    # celle d'un runner CI neuf.
    assert donnees["corpus_total_seconds"] == 3.0
    assert donnees["corpus_files"] == 1


def test_load_table_dune_liste_json_renvoie_une_table_vide(tmp_path):
    """Une liste n'est pas une table : elle ne doit pas faire echouer la lecture."""
    (tmp_path / "table.json").write_text("[]", encoding="utf-8")
    assert mod.load_table(tmp_path, "table.json") == {}


def test_la_cli_fusionne_selon_la_politique_min(tmp_path):
    """Politique `min` : l'accident de mesure d'un passage ne survit pas.

    Un passage sature (une machine chargee) gonfle la duree d'un fichier ;
    la politique `max` la propagerait a toutes les jambes. La politique
    `min` retient la mesure la plus basse des passages.
    """
    rapport_a = tmp_path / "a.txt"
    rapport_a.write_text("10.00s call scripts/tests/test_x.py::test_1\n", encoding="utf-8")
    rapport_b = tmp_path / "b.txt"
    rapport_b.write_text("4.00s call scripts/tests/test_x.py::test_1\n", encoding="utf-8")
    code = mod.main(
        [
            "--write-from",
            str(rapport_a),
            str(rapport_b),
            "--politique-fusion",
            "min",
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    assert mod.load_table(tmp_path, "table.json") == {"scripts/tests/test_x.py": 4.0}


def test_la_cli_fusionne_selon_la_politique_dernier(tmp_path):
    """Politique `dernier` : la mesure du code le plus recent prime."""
    rapport_a = tmp_path / "a.txt"
    rapport_a.write_text("30.00s call scripts/tests/test_x.py::test_1\n", encoding="utf-8")
    rapport_b = tmp_path / "b.txt"
    rapport_b.write_text("5.00s call scripts/tests/test_x.py::test_1\n", encoding="utf-8")
    code = mod.main(
        [
            "--write-from",
            str(rapport_a),
            str(rapport_b),
            "--politique-fusion",
            "dernier",
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    assert mod.load_table(tmp_path, "table.json") == {"scripts/tests/test_x.py": 5.0}


def test_la_cli_fusionne_selon_la_politique_mediane(tmp_path):
    """Politique `mediane` : l'ecart-type robuste de trois passages."""
    for nom, valeur in (("a.txt", "10.00s"), ("b.txt", "12.00s"), ("c.txt", "900.00s")):
        (tmp_path / nom).write_text(
            f"{valeur} call scripts/tests/test_x.py::test_1\n", encoding="utf-8"
        )
    code = mod.main(
        [
            "--write-from",
            str(tmp_path / "a.txt"),
            str(tmp_path / "b.txt"),
            str(tmp_path / "c.txt"),
            "--politique-fusion",
            "mediane",
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    assert mod.load_table(tmp_path, "table.json") == {"scripts/tests/test_x.py": 12.0}


def test_une_mesure_au_dela_du_plafond_est_refusee(tmp_path):
    """Une duree qui depasse une jambe entiere est un accident : elle est refusee.

    Le plafond par defaut est le tiers du corpus mesure (une jambe) : il se
    lit dans la meme unite que la mesure, quel que soit son facteur d'echelle.
    """
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_lent.py").write_bytes(b"x" * 100)
    (tmp_path / "scripts/tests/test_moyen.py").write_bytes(b"x" * 100)
    (tmp_path / "scripts/tests/test_rapide.py").write_bytes(b"x" * 100)
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "1000.00s call scripts/tests/test_lent.py::test_1\n"
        "10.00s call scripts/tests/test_moyen.py::test_1\n"
        "0.50s call scripts/tests/test_rapide.py::test_1\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    # Le fichier refuse n'entre pas dans la table...
    assert "scripts/tests/test_lent.py" not in donnees["files"]
    # ... mais la valeur refusee est inscrite, pour etre relue.
    assert donnees["refused_files"]["scripts/tests/test_lent.py"] == 1000.0
    # L'ancre ne porte pas la mesure refusee.
    assert donnees["corpus_total_seconds"] == 10.5
    assert donnees["corpus_files"] == 3


def test_un_fichier_refuse_porte_son_poids_du_budget_residuel(tmp_path):
    """Un fichier refuse ne recoit PAS sa mesure bogus : il redevient non mesure."""
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_lent.py").write_bytes(b"x" * 100)
    (tmp_path / "scripts/tests/test_moyen.py").write_bytes(b"x" * 100)
    (tmp_path / "scripts/tests/test_rapide.py").write_bytes(b"x" * 100)
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "1000.00s call scripts/tests/test_lent.py::test_1\n"
        "10.00s call scripts/tests/test_moyen.py::test_1\n"
        "0.50s call scripts/tests/test_rapide.py::test_1\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    poids = mod.weights(
        [
            "scripts/tests/test_lent.py",
            "scripts/tests/test_moyen.py",
            "scripts/tests/test_rapide.py",
        ],
        tmp_path,
        "table.json",
    )
    assert poids["scripts/tests/test_moyen.py"] == 10.0
    assert 0.0 < poids["scripts/tests/test_lent.py"] < 1.0
    assert poids["scripts/tests/test_lent.py"] < 1000.0


def test_le_plafon_explicite_remplace_le_tiers_du_corpus(tmp_path):
    """Un plafond donne en secondes remplace la borne relative."""
    (tmp_path / "scripts/tests").mkdir(parents=True)
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "100.00s call scripts/tests/test_x.py::test_1\n"
        "5.00s call scripts/tests/test_y.py::test_1\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--plafon-fichier",
            "50",
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    assert "scripts/tests/test_x.py" not in donnees["files"]
    assert donnees["refused_files"]["scripts/tests/test_x.py"] == 100.0


def test_le_verdict_ambiant_prime_sur_l_appartenance_a_la_table(tmp_path):
    """Un fichier tabule dont la duree ne se transporte pas perd sa duree.

    Revue du 23/12 sur #33593 : 48 des entrees tabulees etaient ambiantes
    pour le detecteur livre, et `weights()` testait l'appartenance a la table
    AVANT les ambiants -- ces durees locales restaient des poids.
    """
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_ambiant.py").write_text(
        "def test_x():\n    problemes = cas.findings('origin/main')\n",
        encoding="utf-8",
    )
    (tmp_path / "scripts/tests/test_pur.py").write_text(
        "def test_y():\n    assert True\n",
        encoding="utf-8",
    )
    mod.write_table(
        tmp_path,
        {
            "scripts/tests/test_ambiant.py": 3830.03,
            "scripts/tests/test_pur.py": 12.0,
        },
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=4000.0,
        corpus_files=2,
    )
    poids = mod.weights(
        ["scripts/tests/test_ambiant.py", "scripts/tests/test_pur.py"],
        tmp_path,
        "table.json",
    )
    # L'ambiant ne garde pas sa duree tabulee : il porte son cout realiste
    # (ancre / effectif = 4 000 / 2).
    assert poids["scripts/tests/test_ambiant.py"] == 2000.0
    # Le fichier ordinaire garde la sienne.
    assert poids["scripts/tests/test_pur.py"] == 12.0


def test_le_taux_du_corpus_empeche_une_portee_restreinte_de_rafler_le_budget(
    tmp_path,
):
    """Une portee restreinte ne recoit plus tout le budget du corpus.

    Revue du 23/12 sur #33593 : les 7 fichiers non mesures de
    `scripts/secrets/tests` recevaient 181,8 s pour 1,5 s mesurees. Le taux
    inscrit dans la table les ramene a leur part de taille dans le CORPUS.
    """
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_a.py").write_bytes(b"x" * 1000)
    (tmp_path / "scripts/tests/test_b.py").write_bytes(b"x" * 1000)
    mod.write_table(
        tmp_path,
        {"scripts/tests/test_mesure.py": 60.0},
        source="rapport X",
        relpath="table.json",
        corpus_total_seconds=100.0,
        corpus_files=3,
        taux_par_octet=0.01,
    )
    poids = mod.weights(["scripts/tests/test_a.py"], tmp_path, "table.json")
    # Le budget residuel (40 s) ne part plus dans la portee demandee : le
    # fichier pese 1 000 octets au taux du corpus.
    assert poids["scripts/tests/test_a.py"] == 10.0


def test_la_cli_inscrit_le_taux_du_corpus(tmp_path):
    """La table porte le taux du corpus : secondes par octet, pour un non mesure.

    Le taux vaut le budget residuel (l'ancre moins les durees tabulees)
    reparti sur les octets des fichiers que la table ne detaille pas.
    """
    (tmp_path / "scripts/tests").mkdir(parents=True)
    (tmp_path / "scripts/tests/test_lent.py").write_bytes(b"x" * 200)
    (tmp_path / "scripts/tests/test_rapide.py").write_bytes(b"x" * 1000)
    rapport = tmp_path / "rapport.txt"
    rapport.write_text(
        "5.00s call scripts/tests/test_lent.py::test_x\n"
        "0.50s call scripts/tests/test_rapide.py::test_y\n",
        encoding="utf-8",
    )
    code = mod.main(
        [
            "--write-from",
            str(rapport),
            "--repo-root",
            str(tmp_path),
            "--cost-table",
            "table.json",
        ]
    )
    assert code == 0
    donnees = json.loads((tmp_path / "table.json").read_text(encoding="utf-8"))
    # L'ancre est la somme des durees mesurees ; le fichier rapide est sous
    # le seuil de table, il reste donc dans le budget residuel.
    assert donnees["corpus_total_seconds"] == 5.5
    # Budget residuel 0,5 s pour 1 000 octets.
    assert abs(donnees["taux_par_octet"] - 0.0005) < 1e-9
