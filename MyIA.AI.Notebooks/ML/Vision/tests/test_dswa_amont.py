"""Temoins des lectures ancrees des sorties d'amont (serie 04-Vision, #32352).

Le module `dswa_amont.py` est partage par CV-05, CV-05b et CV-05d : il lit les
sorties commitees des carnets amont. Ces tests prouvent le comportement que le
grain exige :

* une lecture ancree ne se deplace pas quand une ligne parasite est ajoutee
  ailleurs dans le carnet amont (le mutant decrit par le grain) ;
* une lecture absente est signalee "introuvables", une lecture repetee
  "en double" -- jamais l'une pour l'autre ;
* une cellule ancree tronquee (journal d'entrainement interrompu) est
  signalee, au lieu d'etre lue comme une mesure complete ;
* la lecture ne depend pas du repertoire courant.
"""

import json
import os
import re
import shutil
import sys
from pathlib import Path

import pytest

SERIE = Path(__file__).resolve().parents[1]
if str(SERIE) not in sys.path:
    sys.path.insert(0, str(SERIE))

import dswa_amont as A  # noqa: E402

NB_44 = "CV-04-Detection-Anchor-From-Scratch-Python.ipynb"
NB_45 = "CV-05-Detection-SOTA-Torchvision-Python.ipynb"
NB_45B = "CV-05b-Detection-SOTA-Ultralytics-Python.ipynb"
NB_45D = "CV-05d-Detection-SOTA-LibreYOLO-Python.ipynb"

#: Les trois carnets de la chaine de lecture amont -> aval.
CHAINE = (NB_45, NB_45B, NB_45D)

#: Un index perime dans une source de carnet : « 4.4 », « 4.5 », « 4.5b »...
#: Le (?<![\w.]) empeche de capturer un nombre comme « 0.45 » ou « 2.4.5 ».
MOTIF_INDEX_PERIME = re.compile(r"(?<![\w.])4\.(?:4|5[bc]?|d|6[bc]?)(?![\w.])")

MOTIF_VOC = r"VOC07 11-point ([\d.]+) \| VOC10 all-point ([\d.]+)"


def _copie(carnet: Path, dossier: Path, mutation=None) -> Path:
    """Copie d'un carnet amont, eventuellement mutee, dans `dossier`."""
    cible = dossier / carnet.name
    shutil.copy2(carnet, cible)
    if mutation is not None:
        contenu = json.loads(cible.read_text(encoding="utf-8"))
        mutation(contenu)
        cible.write_text(json.dumps(contenu, indent=1, ensure_ascii=False),
                         encoding="utf-8")
    return cible


def _mutant_voc07(contenu: dict) -> None:
    """Ajoute une ligne VOC07 parasite dans une cellule code du CV-04."""
    for cellule in contenu["cells"]:
        if cellule.get("cell_type") == "code" and cellule.get("id") != A.C44_VOC:
            cellule.setdefault("outputs", []).append({
                "output_type": "stream",
                "name": "stdout",
                "text": ["VOC07 11-point 0.111 | VOC10 all-point 0.222\n"],
            })
            return
    raise AssertionError("aucune cellule code trouvee dans le CV-04")


def _sorties_stream(cellule: dict) -> str:
    """Texte des sorties stream d'une cellule de carnet."""
    return "".join("".join(sortie.get("text", []))
                   for sortie in cellule.get("outputs", [])
                   if sortie.get("output_type") == "stream")


def _mutant_journal(contenu: dict, transformation) -> None:
    """Applique `transformation` aux lignes d'epoque du journal ancre du CV-04."""
    for cellule in contenu["cells"]:
        if cellule.get("id") == A.C44_EPOQUES:
            lignes = [ligne for ligne in _sorties_stream(cellule).splitlines()
                      if ligne.startswith("epoque")]
            cellule["outputs"] = [{
                "output_type": "stream",
                "name": "stdout",
                "text": ["\n".join(transformation(lignes)) + "\n"],
            }]
            return
    raise AssertionError("cellule ancree introuvable dans le CV-04")


def test_un_journal_tronque_est_signale(tmp_path):
    """Journal interrompu : la lecture est refusee, pas lue comme complete.

    Sans cette garde, la derniere occurrence d'un journal tronque donnerait un
    budget faux ("9 ep" au lieu de "12 ep") sans aucune erreur.
    """
    copie = _copie(SERIE / NB_44, tmp_path,
                   lambda contenu: _mutant_journal(contenu, lambda lignes: lignes[:9]))
    with pytest.raises(A.ErreurLectureAmont) as echec:
        A.sorties_committees(copie, cellule=A.C44_EPOQUES)
    message = str(echec.value)
    assert "tronque" in message
    assert "9" in message and "12" in message
    assert NB_44 in message
    assert "re-executer" in message


def test_une_ligne_d_epoque_incomplete_est_signalee(tmp_path):
    """Ligne d'epoque sans duree (execution interrompue en cours de ligne)."""
    def transformer(lignes):
        derniere = lignes[-1]
        return lignes[:-1] + [derniere[:derniere.index("(")].rstrip()]

    copie = _copie(SERIE / NB_44, tmp_path,
                   lambda contenu: _mutant_journal(contenu, transformer))
    with pytest.raises(A.ErreurLectureAmont) as echec:
        A.sorties_committees(copie, cellule=A.C44_EPOQUES)
    message = str(echec.value)
    assert "incomplet" in message
    assert NB_44 in message


def test_le_budget_attendu_suit_la_source_du_44():
    """Le nombre d'epoques attendu est lu dans la source du CV-04, pas invente.

    Le module ne lit pas la source du carnet amont : il porte une attente, et
    ce temoin la relie a son critere (`EPOCHS` dans la source du CV-04). Un
    changement du budget du CV-04 fait donc echouer ce test.
    """
    source = (SERIE / NB_44).read_text(encoding="utf-8")
    trouve = re.search(r"EPOCHS = (\d+)", source)
    assert trouve is not None, "EPOCHS introuvable dans la source du CV-04"
    assert int(trouve.group(1)) == A.C44_EPOQUES_ATTENDUES


def test_le_mutant_voc07_ne_deplace_pas_la_mesure(tmp_path):
    """Le mutant du grain : la mesure ancree reste celle de la cellule ancree."""
    copie = _copie(SERIE / NB_44, tmp_path, _mutant_voc07)
    mesure = A.mesure_amont(
        A.sorties_committees(copie, cellule=A.C44_VOC), MOTIF_VOC, "mAP", copie.name)
    assert mesure.group(1) == "0.853"
    assert mesure.group(2) == "0.914"


def test_sans_ancrage_le_mutant_deplacerait_la_lecture(tmp_path):
    """Temoin du contraire : lecture non ancree, le mutant serait lu.

    Il montre que c'est bien l'ancrage qui protege la mesure, et non un
    hasard du carnet amont.
    """
    copie = _copie(SERIE / NB_44, tmp_path, _mutant_voc07)
    texte = A.sorties_committees(copie)
    assert len(re.findall(MOTIF_VOC, texte)) == 2


def test_une_sortie_absente_est_signalee_introuvable(tmp_path):
    """Sortie absente : le message nomme le carnet amont et le geste attendu."""
    copie = _copie(SERIE / NB_44, tmp_path, lambda c: c["cells"][5].update(outputs=[]))
    with pytest.raises(A.ErreurLectureAmont) as echec:
        A.sorties_committees(copie, cellule=A.C44_SPLIT)
    message = str(echec.value)
    assert "introuvables" in message
    assert NB_44 in message
    assert "executer" in message


def test_une_mesure_repetee_est_signalee_en_double(tmp_path):
    """Mesure repetee dans la cellule ancree : "en double", pas "introuvable"."""
    def mutation(contenu):
        for cellule in contenu["cells"]:
            if cellule.get("id") == A.C44_VOC:
                cellule["outputs"].append({
                    "output_type": "stream",
                    "name": "stdout",
                    "text": ["VOC07 11-point 0.853 | VOC10 all-point 0.914\n"],
                })
                return
        raise AssertionError("cellule ancree introuvable dans le CV-04")

    copie = _copie(SERIE / NB_44, tmp_path, mutation)
    with pytest.raises(A.ErreurLectureAmont) as echec:
        A.mesure_amont(A.sorties_committees(copie, cellule=A.C44_VOC), MOTIF_VOC,
                       "mAP", copie.name)
    message = str(echec.value)
    assert "en double" in message
    assert "introuvables" not in message
    assert NB_44 in message


def test_la_lecture_ne_depend_pas_du_repertoire_courant(tmp_path, monkeypatch):
    """Les chemins sont resolus par le module, pas par le repertoire courant."""
    mesure = A.mesure_amont(
        A.sorties_committees(NB_44, cellule=A.C44_VOC), MOTIF_VOC, "mAP", NB_44)
    monkeypatch.chdir(tmp_path)
    mesure_depuis_un_autre_repertoire = A.mesure_amont(
        A.sorties_committees(NB_44, cellule=A.C44_VOC), MOTIF_VOC, "mAP", NB_44)
    assert mesure_depuis_un_autre_repertoire.group(1) == mesure.group(1)
    assert mesure_depuis_un_autre_repertoire.group(2) == mesure.group(2)
    assert os.getcwd() == str(tmp_path)


def test_les_rangees_amont_sont_lues_modele_par_modele():
    """Chaque modele attendu est lu une fois ; un modele absent est signale."""
    rangees = A.mesures_amont(
        A.sorties_committees(NB_45, cellule=A.C45_TABLEAU), A.MOTIF_LIGNE_45,
        "rangees du CV-05", NB_45, ("faster-rcnn", "retinanet", "fcos"))
    assert set(rangees) == {"faster-rcnn", "retinanet", "fcos"}
    assert rangees["faster-rcnn"].group(1) == "faster-rcnn"

    rangees_45b = A.mesures_amont(
        A.sorties_committees(NB_45B, cellule=A.C45B_TABLEAU), A.MOTIF_LIGNE_45B,
        "rangees du CV-05b", NB_45B, ("yolo11n", "yolo11s", "yolov5nu", "yolov8s"))
    assert set(rangees_45b) == {"yolo11n", "yolo11s", "yolov5nu", "yolov8s"}

    with pytest.raises(A.ErreurLectureAmont) as echec:
        A.mesures_amont(
            A.sorties_committees(NB_45, cellule=A.C45_TABLEAU), A.MOTIF_LIGNE_45,
            "rangees du CV-05", NB_45, ("faster-rcnn", "retinanet", "fcos", "yolov8s"))
    assert "introuvables" in str(echec.value)
    assert "yolov8s" in str(echec.value)


def test_aucun_index_perime_dans_les_sources_de_la_chaine():
    """Les sources de la chaine n'affichent plus l'ancien index (#35635).

    Le renommage de serie a change le NOM des carnets ; l'index affiche dans
    les commentaires, les libelles de tableau et les messages devait suivre.
    Ce temoin echoue si un « 4.5 » revient dans une des trois sources : la
    lecture d'amont repose sur la coherence du libelle affiche et du motif de
    lecture, et c'est cette coherence que le renommage brise en silence.
    """
    for nom in CHAINE:
        contenu = json.loads((SERIE / nom).read_text(encoding="utf-8"))
        for cellule in contenu["cells"]:
            for ligne in "".join(cellule["source"]).splitlines():
                trouve = MOTIF_INDEX_PERIME.search(ligne)
                assert trouve is None, (
                    f"{nom} porte encore l'index perime « {trouve.group(0)} » : "
                    f"{ligne.strip()}")
