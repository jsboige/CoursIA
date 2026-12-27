"""Tests de l'organe d'alignement de structure des jumeaux (#29531 fille 1).

Le temoin doit **tomber** quand la regle qu'il verifie est desactivee : chaque
detection sensible (ancres d'interpretation, durees des titres, clause
d'asymetrie de famille) a son contre-temoin par mutation. Un test qui passe
que la detection soit presente ou absente ne prouve rien.

Le corpus de test est SYNTHETIQUE (un mini registre ecrit sur disque) : le
releve sur le corpus reel est un test de fumee, pas une assertion de contenu
(le corpus bouge tous les jours).
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import pytest
import yaml

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import check_twin_alignment as organ  # noqa: E402


def _notebook(cells: list[tuple[str, str]]) -> dict:
    """Un carnet ipynb minimal : une liste de (type, source)."""
    built = []
    for cell_type, source in cells:
        cell = {
            "cell_type": cell_type,
            "metadata": {},
            "source": source.splitlines(keepends=True),
        }
        if cell_type == "code":
            cell["execution_count"] = 1
            cell["outputs"] = []
        built.append(cell)
    return {"cells": built, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def _write_notebook(path: Path, cells: list[tuple[str, str]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(_notebook(cells)), encoding="utf-8")


def _write_registry(repo: Path, entry: dict) -> None:
    registry = repo / "scripts" / "notebook_tools" / "twin_pairs.d"
    registry.mkdir(parents=True, exist_ok=True)
    (registry / "paire.yaml").write_text(
        yaml.safe_dump([entry], allow_unicode=True, sort_keys=False), encoding="utf-8"
    )


def _pair_repo(tmp_path: Path, py_cells, cs_cells, known_differences=None) -> Path:
    repo = tmp_path / "depot"
    _write_notebook(repo / "carnets" / "py.ipynb", py_cells)
    _write_notebook(repo / "carnets" / "cs.ipynb", cs_cells)
    _write_registry(repo, {
        "name": "Paire Test",
        "python": "carnets/py.ipynb",
        "csharp": "carnets/cs.ipynb",
        "known_differences": known_differences or [],
    })
    return repo


def _exercise_cells(number: int, subject: str) -> list[tuple[str, str]]:
    """Un exercice complet : un header markdown et son stub de code.

    L'organe natif `count_exercises` n'unifie un header d'exercice que s'il
    est APPAIRE a un stub (une cellule de code d'une ligne effective) : un
    header seul ne compte pas. Les fixtures doivent donc reproduire le
    layout reel, sinon le test mesurerait autre chose que l'organe.
    """
    return [
        ("markdown", f"### Exercice {number} : {subject}\n"),
        ("code", f"# Exercice {number} : {subject}\npass\n"),
    ]


# --------------------------------------------------------------------------
# Forme canonique des libelles
# --------------------------------------------------------------------------

def test_la_duree_ne_different_pas_deux_titres_identiques():
    assert organ.normalize_title("1. Introduction (~3 min)") == organ.normalize_title("Introduction")
    assert organ.normalize_title("Approche 1 : Backtracking (7 min)") == \
        organ.normalize_title("Approche 1 : Backtracking")


def test_le_numero_de_section_est_efface_mais_le_contenu_est_conserve():
    assert organ.normalize_title("3. Modelisation") == organ.normalize_title("Modelisation")
    assert organ.normalize_title("Modelisation") != organ.normalize_title("Resolution")


def test_les_accents_et_les_mots_vides_ne_portent_pas_de_difference():
    assert organ.normalize_title("Règle du jeu") == organ.normalize_title("Regle du jeu")
    assert organ.normalize_title("Le plateau") == organ.normalize_title("plateau")


# --------------------------------------------------------------------------
# Sections et interpretations
# --------------------------------------------------------------------------

def test_une_cellule_porte_plusieurs_sections_et_toutes_sont_lues():
    carnet = _notebook([
        ("markdown", "## 1. Introduction\n\ntexte\n\n### 1.1 Modele\n"),
    ])
    assert organ.section_titles(carnet) == ["introduction", "modele"]


def test_les_ancres_d_interpretation_ne_sont_pas_des_sections():
    carnet = _notebook([
        ("markdown", "## 1. Introduction\n"),
        ("markdown", "### Interpretation : Moteur de jeu\n\nsortie\n"),
    ])
    assert organ.section_titles(carnet) == ["introduction"]
    assert organ.interpretation_count(carnet) == 1


def test_l_ancre_d_interpretation_suit_la_premiere_ligne_non_vide():
    carnet = _notebook([
        ("markdown", "\n\n### Lecture du resultat\n"),
    ])
    assert organ.interpretation_count(carnet) == 1
    assert organ.section_titles(carnet) == []


def test_la_duree_estimee_est_une_metadonnee_pas_une_section():
    carnet = _notebook([("markdown", "## Duree estimee : 30 minutes\n")])
    assert organ.section_titles(carnet) == []


# --------------------------------------------------------------------------
# Appariement
# --------------------------------------------------------------------------

def test_deux_titres_qui_se_contiennent_sont_apparies():
    apparies, non_a, non_b = organ.align_titles(
        ["representation plateau", "moteur jeu"], ["plateau", "moteur jeu"]
    )
    assert len(apparies) == 2
    assert non_a == [] and non_b == []


def test_un_titre_generique_ne_consomme_pas_le_candidat_d_un_titre_precis():
    # "plateau" apparie a "representation plateau", et non l'inverse.
    apparies, non_a, non_b = organ.align_titles(
        ["plateau"], ["plateau", "representation plateau"]
    )
    assert apparies == [("plateau", "plateau")]
    assert non_b == ["representation plateau"]


def test_deux_titres_sans_recouvrement_ne_sont_pas_apparies():
    apparies, non_a, non_b = organ.align_titles(["jeu de go"], ["tour de tai chi"])
    assert apparies == []
    assert non_a == ["jeu de go"] and non_b == ["tour de tai chi"]


# --------------------------------------------------------------------------
# Exercices
# --------------------------------------------------------------------------

def test_la_cle_d_un_exercice_vient_de_son_libelle_pas_de_son_index():
    assert organ.exercise_key("### Exercice 1 : Negamax") == "negamax"
    assert organ.exercise_key("# Exercice : Apprendre mother/2 (la mere)") == \
        organ.normalize_title("Apprendre mother/2 (la mere)")
    # Le NUMERO n'entre pas dans la cle : la renumerotation est un ecart a
    # part, mesure par `exercise_ordinal`, pas une difference de sujet.
    assert organ.exercise_key("### Exercice 1 : Negamax") == organ.exercise_key("### Exercice 2 : Negamax")
    assert organ.exercise_ordinal("### Exercice 1 : Negamax") != organ.exercise_ordinal("### Exercice 2 : Negamax")
    # Deux sujets differents n'ont PAS la meme cle, meme a des indices voisins.
    assert organ.exercise_key("### Exercice 1 : Negamax") != organ.exercise_key("### Exercice 2 : Alpha beta")


def test_le_numero_d_un_exercice_est_lu():
    assert organ.exercise_ordinal("### Exercice 3 : Negamax") == 3
    assert organ.exercise_ordinal("### Exercice : Negamax") is None


# --------------------------------------------------------------------------
# Releve de bout en bout (corpus synthetique)
# --------------------------------------------------------------------------

def test_un_ecart_de_structure_non_declare_est_signale(tmp_path):
    repo = _pair_repo(
        tmp_path,
        [("markdown", "## 1. Introduction\n"), ("markdown", "## 2. Backtracking\n")],
        [("markdown", "## 1. Introduction\n")],
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    non_declares = [e for e in ecarts if e["statut"] == "non_declare"]
    assert len(non_declares) == 1
    assert non_declares[0]["type"] == "section_absente"
    assert "backtracking" in non_declares[0]["detail"]


def test_une_clause_d_asymetrie_de_famille_declare_toute_la_paire(tmp_path):
    repo = _pair_repo(
        tmp_path,
        [("markdown", "## 1. Introduction\n"), ("markdown", "## 2. Backtracking\n")],
        [("markdown", "## 1. Introduction\n")],
        known_differences=["Asymetrie de couverture : Python (2 cellules) couvre le backtracking, "
                           "C# (1 cellule) ne le couvre pas."],
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    assert [e for e in ecarts if e["statut"] == "non_declare"] == []
    assert [e for e in ecarts if e["statut"] == "declare"]


def test_une_declaration_nominative_declare_un_ecart_precis(tmp_path):
    repo = _pair_repo(
        tmp_path,
        [("markdown", "## 1. Introduction\n"), ("markdown", "## 2. Backtracking\n")],
        [("markdown", "## 1. Introduction\n")],
        known_differences=["Le carnet Python porte en plus une section Backtracking."],
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    assert [e for e in ecarts if e["statut"] == "non_declare"] == []


def test_une_declaration_qui_cite_un_compte_perime_est_un_finding(tmp_path):
    repo = _pair_repo(
        tmp_path,
        [("markdown", "## 1. Introduction\n")],
        [("markdown", "## 1. Introduction\n")],
        known_differences=["Asymetrie de couverture : Python (54 cellules) couvre plus de contenu."],
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    perimees = [e for e in ecarts if e["type"] == "declaration_perimee"]
    assert len(perimees) == 1
    assert perimees[0]["statut"] == "non_declare"


def test_la_renumerotation_d_un_exercice_est_un_ecart(tmp_path):
    repo = _pair_repo(tmp_path, _exercise_cells(1, "Negamax"), _exercise_cells(4, "Negamax"))
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    renumerotes = [e for e in ecarts if e["type"] == "exercice_renumerote"]
    assert len(renumerotes) == 1
    assert "1" in renumerotes[0]["detail"] and "4" in renumerotes[0]["detail"]


def test_deux_exercices_de_sujet_differents_sont_deux_ecarts(tmp_path):
    repo = _pair_repo(
        tmp_path,
        _exercise_cells(1, "Negamax") + _exercise_cells(2, "Alpha beta"),
        _exercise_cells(1, "Negamax"),
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    absents = [e for e in ecarts if e["type"] == "exercice_absent"]
    assert len(absents) == 1
    assert "alpha beta" in absents[0]["detail"]


def test_un_ecart_de_nombre_d_interpretations_est_signale(tmp_path):
    repo = _pair_repo(
        tmp_path,
        [("markdown", "### Lecture du resultat\n")],
        [("markdown", "## 1. Introduction\n")],
    )
    ecarts = organ.alignment_gaps(repo, organ.families(repo)[0])
    ecarts_interp = [e for e in ecarts if e["type"] == "interpretation_ecart"]
    assert len(ecarts_interp) == 1


def test_le_releve_ne_rouge_pas_sur_un_carnet_illisible(tmp_path):
    repo = _pair_repo(tmp_path, [("markdown", "## 1. Introduction\n")], [("markdown", "## 1. Introduction\n")])
    (repo / "carnets" / "cs.ipynb").write_text("{ pas du json", encoding="utf-8")
    with pytest.raises(organ.Incident):
        organ.alignment_gaps(repo, organ.families(repo)[0])


# --------------------------------------------------------------------------
# Contre-temoins par mutation : le temoin doit TOMBER quand la regle tombe
# --------------------------------------------------------------------------

def test_contre_temoin_sans_la_detection_des_ancres_d_interpretation(monkeypatch):
    # L'ancre n'est PAS en tete de cellule : seule l'exclusion par TITRE peut
    # l'ecarter des sections. C'est ce second garde que ce contre-temoin
    # desactive.
    carnet = _notebook([
        ("markdown", "## 1. Introduction\n\n### Interpretation : Moteur de jeu\n"),
    ])
    assert organ.section_titles(carnet) == ["introduction"]
    monkeypatch.setattr(organ, "_INTERP_ANCHOR_TITLE_RE", re.compile(r"^zzz-inexistant"))
    assert organ.section_titles(carnet) != ["introduction"]


def test_contre_temoin_sans_le_retrait_de_la_duree(monkeypatch):
    assert organ.normalize_title("Introduction (~3 min)") == "introduction"
    monkeypatch.setattr(organ, "_DURATION_PAREN_RE", re.compile(r"a jamais"))
    monkeypatch.setattr(organ, "_DURATION_SUFFIX_RE", re.compile(r"a jamais"))
    assert organ.normalize_title("Introduction (~3 min)") != "introduction"


def test_contre_temoin_sans_la_clause_d_asymetrie_de_famille(monkeypatch, tmp_path):
    # La clause ne nomme AUCUN titre de section : seule la reconnaissance de
    # la clause de famille peut declarer l'ecart.
    repo = _pair_repo(
        tmp_path,
        [("markdown", "## 1. Introduction\n"), ("markdown", "## 2. Backtracking\n")],
        [("markdown", "## 1. Introduction\n")],
        known_differences=["Asymetrie de couverture : les deux cotes ne couvrent pas la meme chose."],
    )
    famille = organ.families(repo)[0]
    assert [e for e in organ.alignment_gaps(repo, famille) if e["statut"] == "non_declare"] == []
    monkeypatch.setattr(organ, "FAMILY_ASYMMETRY_RE", re.compile(r"^zzz-inexistant"))
    ecarts = organ.alignment_gaps(repo, famille)
    assert [e for e in ecarts if e["statut"] == "non_declare"] != []


def test_contre_temoin_sans_le_premier_ligne_non_vide(monkeypatch):
    carnet = _notebook([("markdown", "\n\n### Lecture du resultat\n")])
    assert organ.interpretation_count(carnet) == 1
    monkeypatch.setattr(organ, "_first_line", lambda text: text.splitlines()[0] if text.splitlines() else "")
    assert organ.interpretation_count(carnet) == 0


# --------------------------------------------------------------------------
# Fumee sur le corpus reel
# --------------------------------------------------------------------------

def test_le_releve_complet_du_corpus_reel_aboutit():
    repo = organ.REPO_ROOT
    rapport = organ.census(repo)
    assert rapport["total_familles"] > 100
    assert rapport["ecarts_non_declares"] >= 0
    types = set(rapport["par_type"])
    assert types <= {
        "section_absente", "exercice_absent", "exercice_renumerote",
        "interpretation_ecart", "ordre_divergent", "declaration_perimee",
    }
    for famille in rapport["familles"]:
        for ecart in famille["non_declares"]:
            assert ecart["statut"] == "non_declare"
            assert ecart["detail"]
