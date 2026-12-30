"""Test du contrat de chargement d'un jeu de prompts externe (capture dense).

Ce que ce test prouve
---------------------
  1. **Controle positif** : un jeu de prompts externe bien forme est charge,
     et les sets sont rendus tels quels (le nom du set devient le prefixe des
     cles de trace).
  2. **Controles negatifs** : six formes invalides sont **refusees** chacune
     par une `ValueError` qui nomme le set fautif -- un jeu de prompts a
     moitie accepte produirait une trace dont on ne sait pas ce qu'elle
     mesure.
  3. **Aucune fuite de chemin de poste** : la description de la source porte
     un chemin **relatif au depot** quand le fichier y est, et l'empreinte
     SHA-256 du fichier ; un chemin absolu local n'y figure jamais.

Le module teste (`scripts/dense_prompt_sets.py`) est **sans torch** : ce test
tourne sur CPU, comme les autres tests de la serie.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import dense_prompt_sets as dsp  # noqa: E402


def _ecrire(tmp_path: Path, contenu: str, nom: str = "prompts.json") -> Path:
    chemin = tmp_path / nom
    chemin.write_text(contenu, encoding="utf-8")
    return chemin


def test_controle_positif(tmp_path):
    """Un jeu de prompts externe bien forme est charge tel quel."""
    chemin = _ecrire(tmp_path, json.dumps({
        "game_history_fr": ["Partie 1", "Partie 2"],
        "dialogue": ["Bonjour"],
    }, ensure_ascii=False))
    sets = dsp.load_prompt_sets(chemin)
    assert sets == {"game_history_fr": ["Partie 1", "Partie 2"],
                    "dialogue": ["Bonjour"]}
    assert all(isinstance(v, list) and v for v in sets.values())


def test_refus_json_invalide(tmp_path):
    """Un fichier qui n'est pas du JSON est refuse."""
    chemin = _ecrire(tmp_path, "ceci n'est pas du json")
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "illisible" in str(exc.value)


def test_refus_objet_vide(tmp_path):
    """Un objet JSON vide est refuse : il ne decrit aucun prompt."""
    chemin = _ecrire(tmp_path, json.dumps({}))
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "objet JSON non vide" in str(exc.value)


def test_refus_valeur_pas_une_liste(tmp_path):
    """Une valeur qui n'est pas une liste de prompts est refusee, set nomme."""
    chemin = _ecrire(tmp_path, json.dumps({"s": "une chaine"}))
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "'s'" in str(exc.value)


def test_refus_liste_vide(tmp_path):
    """Une liste de prompts vide est refusee."""
    chemin = _ecrire(tmp_path, json.dumps({"s": []}))
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "'s'" in str(exc.value)


def test_refus_prompt_vide(tmp_path):
    """Une chaine vide (ou seulement des espaces) est refusee."""
    chemin = _ecrire(tmp_path, json.dumps({"s": ["   ", "ok"]}))
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "'s'" in str(exc.value)


def test_refus_nom_reserve(tmp_path):
    """Un nom de set reserve (prefixe `__`) est refuse : il heurterait les
    metadonnees de trace."""
    chemin = _ecrire(tmp_path, json.dumps({"__meta__": ["x"]}))
    with pytest.raises(ValueError) as exc:
        dsp.load_prompt_sets(chemin)
    assert "reserve" in str(exc.value)


def test_description_sans_chemin_de_poste(tmp_path):
    """La description de la source ne contient aucun chemin absolu local."""
    chemin = _ecrire(tmp_path, json.dumps({"s": ["x"]}))
    description = dsp.decrire_source(chemin)
    assert description.startswith("prompts.json sha256:")
    assert str(tmp_path) not in description
    assert str(tmp_path).replace("\\", "/") not in description


def test_description_relative_dans_le_depot(tmp_path, monkeypatch):
    """Un fichier place sous la racine du depot est decrit par un chemin
    RELATIF a cette racine."""
    racine = tmp_path / "depot"
    (racine / "sous" / "dossier").mkdir(parents=True)
    fichier = racine / "sous" / "dossier" / "prompts.json"
    fichier.write_text(json.dumps({"s": ["x"]}), encoding="utf-8")
    monkeypatch.setattr(dsp, "RACINE_DEPOT", racine)
    description = dsp.decrire_source(fichier)
    assert description.startswith("sous/dossier/prompts.json sha256:")
    assert str(racine) not in description
