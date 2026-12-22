"""Le pilote de `02-ML-Cours` se désigne par son identifiant stable, pas par son
nom de fichier (#33250).

Le témoin qui **discrimine** : sur `main`, l'organe porte une liste `PILOTES`
de six chemins en dur. Un renommage de tranche (le renommage canonique de
`02-ML-Cours`, #27170) fait disparaître l'un d'eux, et le carnet pilote sort
du comptage -- silencieusement, en mode advisory. Ici, un pilote dont le
chemin déclaré a disparu se retrouve par son `metadata.coursia.id`, sans que
la liste soit éditée.
"""
import json
import os
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_auto_evaluation_presence as organe  # noqa: E402


def _carnet(chemin, identifiant):
    with open(chemin, "w", encoding="utf-8") as f:
        json.dump({"cells": [], "metadata": {"coursia": {"id": identifiant}}}, f)
    return chemin


def _carnet_sans_id(chemin):
    """Un carnet qui ne porte pas d'identifiant stable : la voie du registre
    reste alors la seule qui puisse le retrouver."""
    with open(chemin, "w", encoding="utf-8") as f:
        json.dump({"cells": [], "metadata": {"kernelspec": {"name": "python"}}}, f)
    return chemin


def test_auto_test_de_l_organe_passe():
    """L'auto-test de l'organe reste vert (détection + résolution)."""
    assert organe.self_test() == 0


def test_pilote_renomme_retrouve_par_identifiant():
    """Le chemin déclaré a disparu : l'identifiant stable désigne le carnet."""
    with tempfile.TemporaryDirectory() as tmp:
        serie = os.path.join(tmp, "serie")
        os.makedirs(serie)
        renomme = _carnet(os.path.join(serie, "MLC-99-Nouveau-Nom.ipynb"), "nb-test-0001")
        trouve, motif = organe.resoudre_pilote(
            "02-ML-Cours/ancien-nom.ipynb", "nb-test-0001", racine=serie, mapping={})
        assert trouve == renomme
        assert motif == "identifiant stable"


def test_pilote_introuvable_signale_absent():
    """Aucun carnet ne porte l'identifiant : le pilote est signalé, jamais deviné."""
    with tempfile.TemporaryDirectory() as tmp:
        serie = os.path.join(tmp, "serie")
        os.makedirs(serie)
        _carnet(os.path.join(serie, "Autre.ipynb"), "nb-autre-0001")
        trouve, motif = organe.resoudre_pilote(
            "02-ML-Cours/absent.ipynb", "nb-test-9999", racine=serie, mapping={})
        assert trouve is None
        assert motif == "absent"


def test_chemin_declare_prend_le_premier_sur_tout():
    """Le chemin déclaré l'emporte quand il existe et porte l'identifiant annoncé."""
    with tempfile.TemporaryDirectory() as tmp:
        serie = os.path.join(tmp, "serie")
        os.makedirs(os.path.join(serie, "02-ML-Cours"))
        declare = os.path.join(serie, "02-ML-Cours", "Direct.ipynb")
        _carnet(declare, "nb-direct-01")
        trouve, motif = organe.resoudre_pilote(
            "02-ML-Cours/Direct.ipynb", "nb-direct-01", racine=serie, mapping={})
        assert trouve == declare
        assert motif == "chemin déclaré"


def test_registre_resout_une_chaine_de_renommages():
    """Un renommage suivi d'un autre s'enchaîne jusqu'au point fixe."""
    with tempfile.TemporaryDirectory() as tmp:
        serie = os.path.join(tmp, "serie")
        os.makedirs(os.path.join(serie, "02-ML-Cours"))
        final = os.path.join(serie, "02-ML-Cours", "MLC-05-Final.ipynb")
        _carnet_sans_id(final)
        prefixe = "02-ML-Cours/"
        mapping = {
            prefixe + "2.5-Ancien.ipynb": prefixe + "MLC-05-Intermediaire.ipynb",
            prefixe + "MLC-05-Intermediaire.ipynb": prefixe + "MLC-05-Final.ipynb",
        }
        trouve, motif = organe.resoudre_pilote(
            "02-ML-Cours/2.5-Ancien.ipynb", "nb-sans-id-0001", racine=serie, mapping=mapping)
        assert motif == "registre des renommages"
        assert os.path.basename(trouve) == "MLC-05-Final.ipynb"


def test_les_six_pilotes_declares_sont_trouves():
    """Aucun des six pilotes n'a disparu du dépôt."""
    for declare, identifiant in organe.PILOTES:
        chemin, motif = organe.resoudre_pilote(declare, identifiant)
        assert chemin is not None, f"{declare} introuvable (motif : {motif})"
        assert os.path.exists(chemin)


def test_comptes_des_pilotes_inchanges():
    """Les trois moments restent comptés comme avant le changement de résolution.

    Les valeurs sont celles mesurées sur `main` au 2026-12-21 (6/6 pilotes
    complets) : la résolution ne doit rien changer au verdict.
    """
    attendu = {
        "MLC-01-Workflow-ML-Python.ipynb": (1, 2, 1),
        "MLC-02-Descente-de-gradient-Python.ipynb": (1, 2, 1),
        "MLC-03-Regression-lineaire-logistique-Python.ipynb": (1, 2, 1),
        "MLC-04-Arbres-Forets-Ensembles-Python.ipynb": (1, 2, 1),
        "MLC-05-Biais-Variance-CV-ROC-Python.ipynb": (1, 2, 1),
        "MLC-06-Clustering-KMeans-PCA-Python.ipynb": (1, 3, 1),
    }
    resultats = organe.bilan([organe.resoudre_pilote(d, i)[0]
                               for d, i in organe.PILOTES])
    assert len(resultats) == len(attendu)
    for verdict in resultats:
        nom = os.path.basename(verdict["carnet"])
        assert nom in attendu, f"pilote inattendu : {nom}"
        comptes = verdict["comptes"]
        assert (comptes["avant"], comptes["pendant"], comptes["apres"]) == attendu[nom], nom
        assert verdict["present"], nom
