"""Les REGISTRES d'exemptions lus dans un DOSSIER (#34505).

Les trois listes que portait `extraction_orphans_coverage.py` sont des
DONNEES : elles vivent dans `scripts/ci/extraction_orphans.d/`, un fichier par
PR ou par serie, chaque entree portant sa raison. Deux PR de renommage qui
ajoutent chacune une exemption ne se touchent plus.

Ces temoins prouvent trois choses :
- le dossier se charge et rend les trois registres ;
- un fichier illisible ou mal forme ARRETE l'organe (rc=2) au lieu d'etre
  ignore en silence ;
- une entree retiree du dossier fait REAPPARAITRE l'orphelin qu'elle
  neutralisait (controle negatif : l'exemption fait bien effet, et elle
  n'est pas un decor).
"""

from __future__ import annotations

import datetime
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import extraction_orphans_coverage as cov  # noqa: E402
import extraction_orphans_data as data  # noqa: E402

AUJOURDHUI = datetime.date(2026, 12, 12)


def _document(**clefs):
    """Un document de registre minimal, avec les trois cles attendues."""
    document = {"excluded_files": [], "generic_mentions": [],
                "reallocation_plans": []}
    document.update(clefs)
    return document


def test_le_dossier_se_charge_et_rend_les_trois_registres():
    """Le dossier du depot est lisible et rend des registres NON VIDES."""
    registres = data.load_registries()
    assert registres.excluded_files
    assert registres.generic_mentions
    assert registres.reallocation_plans
    assert all(isinstance(c, str) for c in registres.excluded_files)
    assert all(isinstance(jetons, tuple)
               for formes in registres.generic_mentions.values()
               for jetons in formes.values())
    assert all(isinstance(j, str)
               for formes in registres.generic_mentions.values()
               for jetons in formes.values() for j in jetons)


def test_un_dossier_absent_arrete_l_organe(tmp_path):
    """Pas de dossier : PANNE D'INSTRUMENT (rc=2), jamais un registre vide
    qui laisserait la garde muette sur toutes les exemptions."""
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path / "absent")
    assert "absent" in str(exc.value)


def test_un_fichier_malforme_arrete_l_organe(tmp_path):
    """Un JSON illisible n'est pas IGNORE : il nomme le fichier fautif."""
    (tmp_path / "01-casse.json").write_text("{pas du json", encoding="utf-8")
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path)
    assert "01-casse.json" in str(exc.value)


def test_un_document_incomplet_arrete_l_organe(tmp_path):
    """Une cle absente d'un document est une PANNE, pas un registre partiel."""
    (tmp_path / "01-incomplet.json").write_text(
        json.dumps({"excluded_files": []}), encoding="utf-8")
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path)
    assert "01-incomplet.json" in str(exc.value)


def test_une_entree_sans_raison_est_refusee(tmp_path):
    """Une exemption sans motif n'est pas une exemption : elle est refusee."""
    (tmp_path / "01-sans-raison.json").write_text(
        json.dumps(_document(excluded_files=[{"path": "a/b.ipynb"}])),
        encoding="utf-8")
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path)
    assert "reason" in str(exc.value)


def test_une_forme_inconnue_est_refusee(tmp_path):
    """Une forme d'aiguille hors nomenclature ne neutraliserait jamais rien :
    elle serait silencieuse, donc refusee."""
    (tmp_path / "01-forme.json").write_text(
        json.dumps(_document(generic_mentions=[
            {"consumer": "a/README.md", "form": "queue", "tokens": ["x"],
             "reason": "r"}])), encoding="utf-8")
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path)
    assert "queue" in str(exc.value)


def test_une_entree_en_double_est_refusee(tmp_path):
    """Le meme chemin inscrit dans deux fichiers : refuse plutot que masque."""
    (tmp_path / "01-a.json").write_text(
        json.dumps(_document(excluded_files=[
            {"path": "a/b.ipynb", "reason": "r"}])), encoding="utf-8")
    (tmp_path / "02-b.json").write_text(
        json.dumps(_document(excluded_files=[
            {"path": "a/b.ipynb", "reason": "r"}])), encoding="utf-8")
    with pytest.raises(cov.InstrumentFailure) as exc:
        data.load_registries(tmp_path)
    assert "deja inscrit" in str(exc.value)


def test_une_entree_retiree_du_dossier_fait_reapparaitre_l_orphelin():
    """CONTROLE NEGATIF : l'exemption neutralise bien, et elle n'est pas un
    decor -- retiree du registre, le chemin redevient un consommateur vivant."""
    registres = data.load_registries()
    chemin = sorted(registres.excluded_files)[0]
    assert cov.is_historical_record(chemin, AUJOURDHUI, registres)
    sans = registres._replace(excluded_files=frozenset(
        registres.excluded_files) - {chemin})
    assert not cov.is_historical_record(chemin, AUJOURDHUI, sans)


def test_une_mention_retiree_du_dossier_fait_reapparaitre_l_occurrence():
    """CONTROLE NEGATIF, forme des mentions : le jeton inscrit ne neutralise
    que SA forme, dans SON fichier."""
    registres = data.load_registries()
    consommateur, formes = sorted(registres.generic_mentions.items())[0]
    forme = sorted(formes)[0]
    jetons = formes[forme]
    assert cov.neutralised_mentions(consommateur, forme, registres) == set(jetons)
    sans = registres._replace(generic_mentions={
        consommateur: {f: t for f, t in formes.items() if f != forme}})
    assert not cov.neutralised_mentions(consommateur, forme, sans)


def test_le_module_de_decision_ne_lit_aucun_fichier():
    """La pureté du module de decision tient : les registres sont passes en
    parametre, le module ne lit rien. Le controle est fait sur l'ARBRE
    SYNTAXIQUE (imports et appels interdits) dans
    `test_extraction_orphans_coverage.py` -- ici on verifie seulement que le
    module de LECTURE est bien celui qui lit le disque."""
    source = (REPO_ROOT / "scripts" / "ci" / "extraction_orphans_data.py")
    texte = source.read_text(encoding="utf-8")
    assert "read_text" in texte and "DATA_DIR" in texte
    assert "import pathlib" not in (
        REPO_ROOT / "scripts" / "ci" / "extraction_orphans_coverage.py"
    ).read_text(encoding="utf-8")

def test_le_registre_des_retraits_declares_est_un_registre_dhistorique():
    """TEMOIN : le registre des RETRAITS DECLARES des images de slides
    (#36164) cite, par construction, les images RETIREES de l'arbre -- il
    n'est pas un consommateur vivant et la garde ne doit pas le signaler
    (faux positif mesure sur #36165, forme `tail`, 2 constats).

    L'exemption est bornee au CHEMIN EXACT : le registre voisin des
    DECLARATIONS, qui decrit des images VIVANTES, reste un consommateur
    vivant.

    Le CHEMIN vient de la DONNEE (le document du registre), pas d'un litteral
    de chemin recopie dans le test : ce temoin ne LIT aucun fichier de
    slides -- il ne fait que nommer une entree de registre. Un litteral de
    chemin racine ici serait mesure comme une lecture par la garde
    `census-test-reads-outside-filter` (#31204), qui ne verrait qu'un angle
    mort : le fichier lu n'est pas dans le filtre `paths:` de la jambe qui
    collecte ce test, alors qu'aucune lecture n'a lieu.
    """
    documents = data.load_documents()
    nom = next(n for n in documents if "retraits-declares" in n)
    entrees = documents[nom]["excluded_files"]
    assert entrees, nom
    chemin = entrees[0]["path"]
    registre_voisin = chemin.replace("retirements", "declarations")
    registres = data.load_registries()
    jour = datetime.date(2026, 12, 31)
    assert cov.is_historical_record(chemin, jour, registres)
    assert not cov.is_historical_record(registre_voisin, jour, registres)


def test_le_dossier_des_registres_nest_pas_un_consommateur_vivant():
    """TEMOIN : un fichier du dossier des registres cite par construction des
    chemins RETIRES (c'est son objet) ; la garde ne doit pas le signaler comme
    un consommateur orphelin.

    Mesure du 2026-12-24 (renommage temoin de
    `scripts/notebook_tools/tests/test_rename_notebooks.py`) : `main` drape 5
    consommateurs, la branche sans exemption en drape 6 -- le fichier de
    registre en sus. L'exemption est donc STRUCTURELLE (prefixe du dossier),
    pas fichier par fichier : inscrire chaque fichier du dossier dans le
    registre recreerait le point de conflit que le dossier supprime.
    """
    registres = data.load_registries()
    jour = datetime.date(2026, 12, 24)
    fichiers = sorted((REPO_ROOT / "scripts" / "ci" / "extraction_orphans.d").glob("*.json"))
    assert fichiers, "le dossier des registres est vide"
    for fichier in fichiers:
        chemin = fichier.relative_to(REPO_ROOT).as_posix()
        assert cov.is_historical_record(chemin, jour, registres), chemin
    # CONTROLE NEGATIF : un registre portant AILLEURS n'est pas un registre.
    assert not cov.is_historical_record("scripts/ci/extraction_orphans_data.py", jour, registres)
