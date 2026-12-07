"""Tests du script de mesure des cinq criteres de lecture (#27589).

Le script est le livrable technique distinct de la mesure (§11 du carnet
Riemann200 14) : ces tests gardent ses deux proprietes load-bearing —
les statuts sont DERIVES des marqueurs, et un incident d'entree sort en 2
plutot que de produire un rapport vide.
"""

from __future__ import annotations

import importlib.util
import tempfile
from pathlib import Path

import pytest

SCRIPT = (Path(__file__).resolve().parents[1] / "rh_27589_cinq_criteres.py")


def _charger():
    spec = importlib.util.spec_from_file_location("rh_27589_cinq_criteres", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


module = _charger()


def test_les_cinq_criteres_sont_declares():
    assert module.CRITERES == (
        "C1_rejeu_par_noyau",
        "C2_axiomes",
        "C3_sorry",
        "C4_enonce_publie",
        "C5_relecture",
    )
    assert set(module.LIBELLES) == set(module.CRITERES)


def test_le_statut_dune_source_vient_de_ses_marqueurs():
    assert module.statut_source([("by hand", 1, "atteste")]) == ("declare par la source", 1)
    assert module.statut_source([("consulted", 1, "consultation")]) == ("mentionne, sans relecture", 0)
    assert module.statut_source([]) == ("non etabli", 0)
    # Un marqueur incidental ne vaut pas etablissement : il se range a cote.
    assert module.statut_source([("only language model", 1, "incidental")]) == ("non etabli", 0)


def test_les_statuts_locaux_suivent_la_mesure():
    mesure_ok = {"cellules_executees": 4, "cellules_code": 4, "anomalies": 0,
                 "certificats": ["propext", "Quot.sound"], "commandes_axiomes": 3}
    lac_ok = {"sorry": 0, "axiomes": []}
    statuts = module.statuts_locaux(lac_ok, mesure_ok, hors_perimetre=True)
    assert statuts["C1_rejeu_par_noyau"] == "verifie par nous"
    assert statuts["C2_axiomes"] == "verifie par nous"
    assert statuts["C3_sorry"] == "verifie par nous"
    assert statuts["C4_enonce_publie"].startswith("hors perimetre")
    assert statuts["C5_relecture"].startswith("non etabli")

    lac_sorry = {"sorry": 2, "axiomes": []}
    mesure_partielle = dict(mesure_ok, cellules_executees=3)
    statuts = module.statuts_locaux(lac_sorry, mesure_partielle, hors_perimetre=False)
    assert statuts["C1_rejeu_par_noyau"] == "partiellement verifie"
    assert statuts["C3_sorry"] == "non verifie"
    assert statuts["C4_enonce_publie"] == "a verifier"


def test_mesure_lac_ignore_sorry_dans_un_commentaire(tmp_path):
    racine = tmp_path
    lac = racine / "MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/gkdim_lean"
    lac.mkdir(parents=True)
    (lac / "Commentaire.lean").write_text(
        "-- Le mot sorry dans ce commentaire ne signale pas de preuve admise.\\n"
        "theorem valide : True := by trivial\\n",
        encoding="utf-8",
    )

    mesure = module.mesure_lac(racine)

    assert mesure["sorry"] == 0


def test_un_repertoire_hors_depot_est_un_incident_entree():
    hors_depot = Path(tempfile.gettempdir()) / "zzz_hors_depot_27589"
    code = module.main(["--repo-root", str(hors_depot),
                        "--gisement", str(hors_depot / "gisement-absent")])
    assert code == 2


def test_chaque_source_archivee_declare_son_empreinte():
    for nom, source in module.SOURCES_ARCHIVEES.items():
        assert len(source["sha256"]) == 64, nom
        assert source["octets"] > 0, nom
        assert set(source["marqueurs"]) == set(module.CRITERES), nom
