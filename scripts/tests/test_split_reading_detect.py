#!/usr/bin/env python3
"""La COUCHE de DÉTECTION des cellules de lecture, testée sur son module pur.

"scripts/notebook_tools/split_reading_detect.py" porte ce qui se DÉCIDE quand
on regarde les cellules markdown d'un carnet : ce qu'est une lecture, ce qu'est
un énoncé d'exercice, ce qu'est une transition, ce qu'est une lecture AJOUTÉE
entre une base et une tête.

Ces tests sont unitaires et HORS ligne : ils ne lisent aucun carnet du dépôt,
ne parlent à git et ne touchent pas au disque -- ils construisent des
cellules en mémoire et interrogent le module. La comparaison de l'ancien
organe et du nouveau se joue dans le harnais d'équivalence, hors dépôt.

Le CONTRÔLE DE PURETÉ est fait sur l'ARBRE SYNTAXIQUE du module : un module
pur ne LIT rien, n'ÉCRIT rien, ne rend aucun code de sortie et ne consulte
aucune horloge. Ce contrôle a son TÉMOIN NÉGATIF : la même fonction de
détection, appliquée à des sources volontairement impures, doit les signaler
-- sinon le contrôle ne prouverait rien.

Run: python -m pytest scripts/tests/test_split_reading_detect.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import split_reading_detect as srd  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "split_reading_detect.py"


# --- fabrique de cellules ---------------------------------------------------

def md(texte: str, **extra) -> dict:
    """Cellule markdown."""
    cellule = {"cell_type": "markdown", "source": texte, "metadata": {}}
    cellule.update(extra)
    return cellule


def code(texte: str = "print(1)", sortie: bool = True, **extra) -> dict:
    """Cellule de code executee (avec sortie) -- une sortie a quoi lire."""
    cellule = {"cell_type": "code", "source": texte, "metadata": {}}
    if sortie:
        cellule["execution_count"] = 1
        cellule["outputs"] = [{"output_type": "stream", "text": "1\n"}]
    cellule.update(extra)
    return cellule


def stub(texte: str = "# Exercice 1 - a faire\n# TODO", **extra) -> dict:
    """Cellule de code qui est un stub d'exercice (pas de sortie)."""
    return code(texte, sortie=False, **extra)


def nb(*cellules) -> dict:
    """Carnet minimal."""
    return {"cells": list(cellules)}


LECTURE = "### Lecture\nLe total vaut 1."
LECTURE_CHIFFREE = "### Lecture chiffree\nLe total vaut 1, mesure."
PROSE_LONGUE = ("Ce paragraphe explique la sortie passee en detail, avec assez "
                "de texte pour depasser le seuil historique de 80 caracteres.")


# --- detect : le classement en paires consecutives --------------------------

def test_detect_paire_nommee_lecture_puis_lecture_chiffree():
    """Les deux en-tetes canoniques forment une paire NOMMEE."""
    carnet = nb(md(LECTURE), md(LECTURE_CHIFFREE))
    constats = srd.detect(carnet)
    assert [c["type"] for c in constats] == ["named_split"]
    assert constats[0]["cells"] == [0, 1]


def test_detect_paire_generique_quand_le_premier_titre_nest_pas_lecture():
    """« Analyse » puis « Interpretation » : paire GENERIQUE, pas nommee."""
    carnet = nb(md("### Analyse\nA."), md("### Interpretation\nB."))
    constats = srd.detect(carnet)
    assert [c["type"] for c in constats] == ["generic_pair"]


def test_detect_variante_separee_par_une_cellule_de_code():
    """Le meme couple separe par UNE cellule de code : separated_by_code."""
    carnet = nb(md(LECTURE), code(), md(LECTURE_CHIFFREE))
    constats = srd.detect(carnet)
    assert [c["type"] for c in constats] == ["separated_by_code"]
    assert constats[0]["cells"] == [0, 2]


def test_detect_sur_un_carnet_vide_ne_rend_rien():
    """Carnet vide : aucun constat, pas d'exception."""
    assert srd.detect({}) == []
    assert srd.detect(nb()) == []


def test_detect_ignore_les_cellules_de_code():
    """Deux markdown non consecutives ne sont pas un doublonnage."""
    carnet = nb(md(LECTURE), code(), md(LECTURE_CHIFFREE))
    types = [c["type"] for c in srd.detect(carnet)]
    assert "named_split" not in types


def test_detect_rend_le_recouvrement_avec_les_memes_cles():
    """Chaque constat porte les metriques de recouvrement."""
    carnet = nb(md(LECTURE), md(LECTURE_CHIFFREE))
    constat = srd.detect(carnet)[0]
    assert set(constat) == {"type", "cells", "titles", "jaccard",
                             "rare_containment", "shared_rare_words",
                             "shared_rare_sample"}


def test_detect_tronque_les_titres_a_70_caracteres():
    """Les titres rendus sont tronques a 70 caracteres (forme stable du JSON)."""
    titre = "### Lecture " + "x" * 200
    carnet = nb(md(titre), md(LECTURE_CHIFFREE))
    constat = srd.detect(carnet)[0]
    assert all(len(t) <= 70 for t in constat["titles"])


def test_detect_ne_voit_pas_une_titre_non_lecture():
    """« Conclusion » n'est pas un en-tete d'interpretation : aucune paire."""
    carnet = nb(md("## Conclusion\nBilan."), md("### Lecture\nA."))
    assert srd.detect(carnet) == []


# --- detect_added_readings : le DIFF base / tete -----------------------------

def test_detect_added_readings_sans_base_ne_rend_rien():
    """Sans base, il n'y a pas d'ajout mesurable : la liste est vide."""
    assert srd.detect_added_readings(nb(md(LECTURE)), None) == []


def test_detect_added_readings_sur_des_carnets_vides():
    """Deux carnets vides : rien a dire, pas d'exception."""
    assert srd.detect_added_readings({}, {}) == []
    assert srd.detect_added_readings(nb(), nb()) == []


def test_detect_added_readings_signale_la_lecture_nommee_empilee():
    """Une lecture nommee posee derriere une lecture existante : SECOND_READING."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE), md(LECTURE_CHIFFREE))
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["SECOND_READING"]
    assert constats[0]["cells"] == [2]


def test_detect_added_readings_voit_la_lecture_sans_entete():
    """Une lecture AJOUTEE sans en-tete est invisible au classement
    consecutif : le mode DIFF, lui, la voit."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE),
              md("Le total vaut 1, et c'est bien le total attendu ici."))
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["SECOND_READING"]


def test_detect_added_readings_laisse_passer_la_premiere_lecture():
    """La PREMIERE lecture posee sous un code neuf est le geste prescrit :
    aucun constat."""
    base = nb(code())
    tete = nb(code(), md(LECTURE))
    assert srd.detect_added_readings(tete, base) == []


def test_detect_added_readings_signale_la_lecture_avant_un_code_avec_sortie():
    """Une lecture posee DEVANT un code qui a une sortie : READING_BEFORE_CODE."""
    base = nb(code())
    tete = nb(md(LECTURE), code())
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["READING_BEFORE_CODE"]
    assert constats[0]["cells"] == [0]


def test_detect_added_readings_signale_la_lecture_apres_un_exercice():
    """Une lecture posee juste APRES un stub d'exercice : EXERCISE_READING."""
    base = nb(md("## Titre\n"))
    tete = nb(md("## Titre\n"), stub(), md(LECTURE))
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["EXERCISE_READING"]
    assert constats[0]["cells"] == [2]


def test_detect_added_readings_exempte_l_enonce_d_exercice():
    """Carve-out #17777 : l'enonce d'exercice place a cote de son stub
    n'est pas une lecture ajoutee."""
    base = nb(md("## Titre\n"))
    tete = nb(md("## Titre\n"), md("## Exercice 1\nL'enonce."), stub())
    assert srd.detect_added_readings(tete, base) == []


def test_detect_added_readings_exempte_la_transition_d_etape():
    """Carve-out #24164 : une transition annonce le code qui suit, elle ne
    commente pas la sortie qui la precede."""
    base = nb(code())
    tete = nb(code(), md("***\n\n## 2. Formulation du probleme"))
    assert srd.detect_added_readings(tete, base) == []


# --- #34563 : une barre de navigation n'est pas une lecture ------------------

# Barre reelle (SC-23-Cross-Chain-Python, cellule 29). Elle depasse les 80
# caracteres au-dela desquels une cellule sans titre compte apres un exercice.
BARRE_LONGUE = (
    "***\n\n[<< Solana & Anchor]"
    "(../05-Alternative-Chains/SC-22-Solana-Anchor-Python.ipynb) | "
    "[Testnet Deploy >>](SC-24-Testnet-Deploy-Python.ipynb) | "
    "[jumeau Rust](SC-23-Cross-Chain-Rust.ipynb) | "
    "[jumeau C#](SC-23-Cross-Chain-CSharp.ipynb)"
)

# Formes relevees sur le corpus.
BARRES = [
    "[Retour au sommaire](README.md)",
    "***\n\n**Navigation** : [<< 01](a.ipynb) | [Index](README.md) | [03 >>](c.ipynb)",
    "[<< Precedent](a.ipynb) · [Suivant >>](c.ipynb)",
    "***\n\n**Notebook précédent**: [A](a.ipynb)\n**Notebook suivant**: [C](c.ipynb)",
    "| [<- Précédent](a.ipynb) | [Suivant ->](c.ipynb) |",
    "**Navigation** : [<< 01](a.ipynb) | **02 (ce notebook)** | [03 >>](c.ipynb)",
    "**Navigation** : [A](a.ipynb) - **LINEAR-02**",
    "***\n\n**Série GenAI Texte** | Précédent : [A](a.ipynb) | Suivant : [C](c.ipynb)",
    "**Retour** : [Série (mise en oeuvre)](README.md)",
    "<hr>\n\n[Sommaire](README.md) | [Suite (partie 2)](suite_(v2).ipynb)",
    BARRE_LONGUE,
]

# Une phrase, meme courte et suivie d'un lien, reste une lecture.
PHRASES_AVEC_LIEN = [
    "Le total vaut 1. [Retour au sommaire](README.md)",
    "La courbe plafonne [ici](a.ipynb).",
    "**Navigation** : [A](a.ipynb)\n\nLe solveur converge en trois pas.",
    "***\n\n[A](a.ipynb) montre le meme ecart.",
    "Retour du solveur : voir [A](a.ipynb)",
    # Une phrase en gras qui commence par « Serie » n'est pas un nom de serie.
    "**Série de tirages : la moyenne converge** [A](a.ipynb)",
    # Une image n'est pas un lien de navigation.
    "![Le solveur plafonne apres trois pas](courbe.png)",
]


@pytest.mark.parametrize("barre", BARRES)
def test_une_barre_de_navigation_ne_compte_pour_aucune_sortie(barre):
    assert srd.readings_by_output(nb(code(), md(barre))) == {}


@pytest.mark.parametrize("phrase", PHRASES_AVEC_LIEN)
def test_une_phrase_suivie_d_un_lien_compte_toujours(phrase):
    """Controle negatif : l'exemption ne doit pas avaler une lecture."""
    assert srd.readings_by_output(nb(code(), md(phrase))) == {"print(1)": 1}


def test_un_mot_de_navigation_sans_lien_reste_une_lecture():
    """Sans lien il n'y a pas de barre : le paragraphe compte."""
    assert srd.readings_by_output(nb(code(), md("Retour"))) == {"print(1)": 1}


def test_detacher_le_lien_de_retour_ne_fait_pas_rougir():
    """Cas de #34546 : le lien quitte la cellule titree qui le portait."""
    base = nb(code(), md(PROSE_LONGUE),
              md("## Conclusion\n\nFin.\n\n[Retour](README.md)"))
    tete = nb(code(), md(PROSE_LONGUE), md("## Conclusion\n\nFin."),
              md("[Retour au sommaire](README.md)"))
    assert srd.detect_added_readings(tete, base) == []


def test_une_barre_ajoutee_devant_un_code_n_est_pas_signalee():
    base = nb(code())
    tete = nb(md(BARRES[1]), code())
    assert srd.detect_added_readings(tete, base) == []


def test_une_barre_ajoutee_apres_un_exercice_n_est_pas_signalee():
    """La barre depasse 80 caracteres : sans l'exemption elle serait une
    EXERCISE_READING."""
    assert len(BARRE_LONGUE) > 80
    base = nb(md("## Titre\n"))
    tete = nb(md("## Titre\n"), stub(), md(BARRE_LONGUE))
    assert srd.detect_added_readings(tete, base) == []


def test_la_barre_ne_masque_pas_la_lecture_ajoutee_a_cote():
    """Controle negatif du mode diff : la lecture neuve reste nommee, et
    c'est elle -- pas la barre -- que le constat designe."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(BARRES[1]), md(LECTURE),
              md("Le total vaut 1, et c'est bien le total attendu ici."))
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["SECOND_READING"]
    assert constats[0]["cells"] == [3]


def test_detect_added_readings_exempte_la_meta_note_et_la_rend():
    """Carve-out #18606 : une cellule ajoutee portant un tag de meta-note
    n'est pas signalee, et l'exemption est RENDUE."""
    base = nb(code())
    tete = nb(code(), md(LECTURE, metadata={"tags": ["audit-notice"]}))
    exemptes: list[dict] = []
    constats = srd.detect_added_readings(tete, base, exempted_out=exemptes)
    assert constats == []
    assert len(exemptes) == 1
    assert exemptes[0]["tag"] == "audit-notice"
    assert exemptes[0]["cell_index"] == 1


def test_detect_added_readings_exempte_la_lecture_ajoutee_sans_tag():
    """Contre-exemple du carve-out meta-note : une lecture sans tag reste
    signalee."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE),
              md(LECTURE_CHIFFREE, metadata={"tags": ["pas-un-tag"]}))
    constats = srd.detect_added_readings(tete, base)
    assert [c["type"] for c in constats] == ["SECOND_READING"]


def test_detect_added_readings_exempte_la_conversion_code_vers_markdown():
    """Carve-out #18602 : un code execute converti en fence markdown, a la
    meme place et sous le meme id, n'est pas une lecture ajoutee."""
    base = nb(code("print(2)", id="c1"), md(LECTURE, id="m1"))
    tete = nb(md("```python\nprint(2)\n```", id="c1"), md(LECTURE, id="m1"))
    assert srd.detect_added_readings(tete, base) == []


def test_detect_added_readings_exempte_la_revision_en_place():
    """Une cellule REVISEE sur place n'est pas un ajout."""
    base = nb(md(LECTURE))
    tete = nb(md("### Lecture\nLe total vaut 2, revise."))
    assert srd.detect_added_readings(tete, base) == []


def test_detect_added_readings_classe_les_constats_par_position():
    """Les constats sont rendus tries par position de cellule."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE), md(LECTURE_CHIFFREE),
              md("### Lecture\nEncore une lecture ajoutee, plus bas."))
    constats = srd.detect_added_readings(tete, base)
    positions = [c["cells"][0] for c in constats]
    assert positions == sorted(positions)


def test_detect_added_readings_renseigne_le_contexte_du_constat():
    """Chaque constat porte son contexte immediat (roles voisins)."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE), md(LECTURE_CHIFFREE))
    constat = srd.detect_added_readings(tete, base)[0]
    assert constat["prev_role"] == "md"
    assert constat["next_role"] == "BOUNDARY"
    assert constat["src_first_120"].startswith("### Lecture chiffree")


# --- looks_like_reading_after_exercise -------------------------------------

def test_looks_like_reading_after_exercise_accepte_une_lecture_titree():
    """Un en-tete d'interpretation est une lecture, sans regard pour la
    longueur du corps."""
    assert srd.looks_like_reading_after_exercise(md(LECTURE)) is True


def test_looks_like_reading_after_exercise_accepte_une_prose_longue():
    """Une prose de plus de 80 caracteres sans titre est une lecture."""
    assert srd.looks_like_reading_after_exercise(md(PROSE_LONGUE)) is True


def test_looks_like_reading_after_exercise_refuse_une_prose_courte():
    """Sous le seuil historique, la prose n'est pas une lecture."""
    assert srd.looks_like_reading_after_exercise(md("Une phrase courte.")) is False


def test_looks_like_reading_after_exercise_refuse_un_titre_de_section():
    """« ## Conclusion » reste structurel, meme suivi d'un long corps."""
    assert srd.looks_like_reading_after_exercise(
        md("## Conclusion\n" + PROSE_LONGUE)) is False


def test_looks_like_reading_after_exercise_refuse_un_titre_de_navigation():
    """Les titres de navigation de fin de carnet ne sont pas des lectures."""
    assert srd.looks_like_reading_after_exercise(
        md("## Navigation\n" + PROSE_LONGUE)) is False


def test_looks_like_reading_after_exercise_refuse_une_cellule_vide():
    """Entrees vides : ni cellule de code, ni source, ni titre."""
    assert srd.looks_like_reading_after_exercise(code()) is False
    assert srd.looks_like_reading_after_exercise(md("")) is False
    assert srd.looks_like_reading_after_exercise(md("   \n  \n")) is False


def test_looks_like_reading_after_exercise_saute_l_ancre_html():
    """#26602 : une ancre HTML seule ne porte pas de titre ; c'est la ligne
    suivante qui est testee."""
    assert srd.looks_like_reading_after_exercise(
        md('<a id="exercice-2"></a>\n### Lecture\nUn corps.')) is True


# --- is_step_transition ------------------------------------------------------

def test_is_step_transition_accepte_un_separateur_seul():
    """Un separateur horizontal seul est une transition."""
    assert srd.is_step_transition(md("***")) is True


def test_is_step_transition_accepte_un_separateur_avant_un_titre():
    """La forme mesuree : « *** » puis un titre de section."""
    assert srd.is_step_transition(md("***\n\n## 2. Formulation du probleme")) is True


def test_is_step_transition_accepte_un_libelle_d_etape_en_gras():
    """Un libelle d'etape entierement en gras annonce l'etape suivante."""
    assert srd.is_step_transition(md("**Etape 2 : contrainte de couverture (C1)**")) is True


def test_is_step_transition_refuse_un_separateur_suivi_de_prose():
    """Un separateur suivi de PROSE (et non d'un titre) reste du texte."""
    assert srd.is_step_transition(md("***\n\nConstruisons maintenant le modele.")) is False


def test_is_step_transition_refuse_une_lecture_titree():
    """Une lecture titree reste une lecture : le carve-out ne l'attrape pas."""
    assert srd.is_step_transition(md(LECTURE)) is False


def test_is_step_transition_refuse_un_titre_d_interpretation_dissimule():
    """Un en-tete d'interpretation cache dans le corps disqualifie."""
    assert srd.is_step_transition(
        md("***\n\n### Lecture : le detail\nDu texte.")) is False


def test_is_step_transition_refuse_une_citation_de_sortie():
    """Citer une sortie est le geste de l'interpretation, pas de la transition."""
    assert srd.is_step_transition(
        md("***\n\n## Titre\nComme le montre la sortie, la valeur est bonne.")) is False


def test_is_step_transition_refuse_une_cellule_vide_ou_un_code():
    """Entrees vides : ni source, ni cellule markdown."""
    assert srd.is_step_transition(md("")) is False
    assert srd.is_step_transition(code()) is False


# --- is_exercise_statement ---------------------------------------------------

def test_is_exercise_statement_accepte_l_enonce_place_avant_son_stub():
    """La forme canonique du depot : l'enonce, puis son stub."""
    cellules = [md("## Exercice 1\nL'enonce."), stub()]
    assert srd.is_exercise_statement(cellules[0], cellules, 0) is True


def test_is_exercise_statement_accepte_l_enonce_place_apres_son_stub():
    """L'enonce peut suivre son stub : la forme miroir compte aussi."""
    cellules = [stub(), md("## Exercice 1\nL'enonce.")]
    assert srd.is_exercise_statement(cellules[1], cellules, 1) is True


def test_is_exercise_statement_refuse_un_enonce_sans_stub_voisin():
    """Sans stub voisin, le titre d'exercice n'est pas l'enonce canonique."""
    cellules = [md("## Exercice 1\nL'enonce."), md("## Autre\nDu texte.")]
    assert srd.is_exercise_statement(cellules[0], cellules, 0) is False


def test_is_exercise_statement_refuse_une_interpretation_deguisee():
    """Un en-tete d'interpretation dissimule dans le corps disqualifie."""
    cellules = [md("## Exercice 1\n### Lecture : le detail\nDu texte."), stub()]
    assert srd.is_exercise_statement(cellules[0], cellules, 0) is False


def test_is_exercise_statement_refuse_une_citation_de_sortie():
    """Citer une sortie disqualifie : c'est le geste de l'interpretation."""
    cellules = [md("## Exercice 1\nLa sortie affiche le total."), stub()]
    assert srd.is_exercise_statement(cellules[0], cellules, 0) is False


def test_is_exercise_statement_refuse_une_cellule_de_code():
    """Une cellule de code n'est jamais un enonce."""
    cellules = [stub(), code()]
    assert srd.is_exercise_statement(cellules[1], cellules, 1) is False


def test_is_exercise_statement_accepte_la_forme_anglaise():
    """#20777 : les jumeaux _en ecrivent « Exercise », le carve-out suit."""
    cellules = [md("## Exercise 1\nStatement."), stub()]
    assert srd.is_exercise_statement(cellules[0], cellules, 0) is True


def test_is_exercise_statement_refuse_sur_une_liste_vide():
    """Entree vide : aucune cellule voisine, aucun plantage."""
    assert srd.is_exercise_statement(md("## Exercice 1\n"), [], 0) is False


# --- les autres predicats ----------------------------------------------------

def test_is_reading_cell_ne_vrai_qu_avec_un_en_tete_d_interpretation():
    """Un en-tete d'interpretation fait une lecture ; un titre de section non."""
    assert srd.is_reading_cell(md(LECTURE)) is True
    assert srd.is_reading_cell(md("## Conclusion\nBilan.")) is False
    assert srd.is_reading_cell(code()) is False


def test_is_reading_or_prose_ne_vrai_qu_avec_une_prose_non_titree():
    """Une prose non titree commente une sortie ; un titre de section non."""
    assert srd.is_reading_or_prose(md(PROSE_LONGUE)) is True
    assert srd.is_reading_or_prose(md("## 2. Tests statistiques\n" + PROSE_LONGUE)) is False
    assert srd.is_reading_or_prose(code()) is False


def test_is_section_intro_ne_vrai_qu_avec_un_titre_de_section():
    """Un titre d'organisation introduit le code qui suit."""
    assert srd.is_section_intro(md("## 2. Tests statistiques\nDu texte.")) is True
    assert srd.is_section_intro(md(LECTURE)) is False


def test_is_exercise_cell_reconnait_le_stub_et_le_message_a_completer():
    """Un stub TODO est un exercice ; un message « Exercice a completer » aussi."""
    assert srd.is_exercise_cell(stub()) is True
    assert srd.is_exercise_cell(
        code("print(1)", sortie=True,
             outputs=[{"output_type": "stream", "text": "Exercice a completer\n"}]),
    ) is True
    assert srd.is_exercise_cell(code("print(1)")) is False
    assert srd.is_exercise_cell(md("TODO")) is False


def test_is_credited_example_code_blanche_le_code_d_un_exemple_credite():
    """#23378 : le code d'un exemple guide credite n'est pas un exercice."""
    entete = md("### Exemple guide 1 - Comparer deux modeles\nLe role du code.",
                metadata={"credited_from": "#23248"})
    cellules = [entete, code("# Exercice 2 : ma solution\n# TODO")]
    assert srd.is_credited_example_code(cellules, 1) is True
    assert srd.is_exercise_cell(cellules[1], cellules, 1) is False


def test_meta_notice_tag_reconnait_la_liste_fermee():
    """#18606 : la liste des tags de meta-note est fermee."""
    assert srd.meta_notice_tag(md("x", metadata={"tags": ["audit-notice"]})) == "audit-notice"
    assert srd.meta_notice_tag(md("x", metadata={"tags": ["sota-notice"]})) == "sota-notice"
    assert srd.meta_notice_tag(md("x", metadata={"tags": ["source-notice"]})) == "source-notice"
    assert srd.meta_notice_tag(md("x", metadata={"tags": ["autre"]})) is None
    assert srd.meta_notice_tag(md("x")) is None


def test_cell_source_accepte_une_liste_ou_une_chaine():
    """La source d'une cellule peut etre une liste de lignes ou une chaine."""
    assert srd.cell_source(md("une\ndeux")) == "une\ndeux"
    assert srd.cell_source({"cell_type": "markdown", "source": ["a\n", "b"]}) == "a\nb"
    assert srd.cell_source({"cell_type": "markdown"}) == ""


def test_deaccent_retire_les_accents():
    """L'accentuation est neutralisee avant les comparaisons de titres."""
    assert srd.deaccent("Étape 2") == "Etape 2"
    assert srd.deaccent("Exercice à compléter") == "Exercice a completer"


def test_cell_title_ignore_les_separateurs_de_tete():
    """Un separateur en tete de cellule ne porte pas de titre."""
    assert srd.cell_title("***\n\n## Titre\nDu texte.") == "Titre"
    assert srd.cell_title("") == ""


def test_title_line_index_saute_les_ancres_et_les_vides():
    """#26602 : la ligne de titre est la premiere ligne non vide NON ANCRE."""
    lignes = ["", '<a id="x"></a>', "## Titre"]
    assert srd.title_line_index(lignes) == 2
    assert srd.title_line_index(["", "  "]) is None


# --- le compte par sortie ----------------------------------------------------

def test_readings_by_output_compte_les_lectures_par_sortie():
    """Le compte par sortie (#17044) est la base du constat SECOND_READING."""
    carnet = nb(code("print(1)"), md(LECTURE), md(LECTURE_CHIFFREE))
    assert dict(srd.readings_by_output(carnet)) == {"print(1)": 2}


def test_increased_outputs_ne_dit_rien_sur_une_sortie_absente_de_la_base():
    """Une sortie absente de la base n'a pas de compte anterieur : rien a dire."""
    base = nb(code("print(1)"))
    tete = nb(code("print(1)"), md(LECTURE))
    assert srd.increased_outputs(base, tete) == {}
    assert srd.increased_outputs(None, tete) == {}


def test_increased_outputs_voit_le_compte_qui_monte():
    """Le compte qui monte est le discriminant du constat."""
    base = nb(code("print(1)"), md(LECTURE))
    tete = nb(code("print(1)"), md(LECTURE), md(LECTURE_CHIFFREE))
    assert srd.increased_outputs(base, tete) == {"print(1)": 1}


def test_overlap_metrics_rend_le_recouvrement_de_deux_cellules():
    """Les metriques de recouvrement sont rendues sous leurs quatre cles."""
    carnet = nb(md("Le chat dort sur le tapis rouge."),
                md("Le chien dort sur le tapis rouge."))
    mesures = srd.overlap_metrics(carnet, 0, 1)
    assert set(mesures) == {"jaccard", "rare_containment", "shared_rare_words",
                             "shared_rare_sample"}
    assert mesures["jaccard"] > 0


# --- le contrat de purete ----------------------------------------------------

#: Modules dont l'import trahit une impurete : disque, reseau, horloge,
#: journal, environnement, hasard.
MODULES_INTERDITS = {
    "time", "subprocess", "urllib", "requests", "socket", "datetime", "os",
    "sys", "shutil", "pathlib", "logging", "random", "http", "ftplib",
    "smtplib", "tempfile", "pickle", "csv",
}

#: Appels dont le NOM trahit une impurete. La comparaison se fait sur le nom
#: simple ET sur la racine de l'appel pointe (time.time -> time).
APPELS_INTERDITS = {
    "print", "sleep", "exit", "open", "read_text", "read_bytes", "write_text",
    "write_bytes", "unlink", "remove", "rmdir", "readlines", "getenv",
    "environ", "now", "monotonic", "time", "run", "Popen", "system",
    "urlopen", "get", "post", "read",
}


def _violations(source: str) -> list[str]:
    """Liste des manquements de purete d'une source Python.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de open et de time pour dire ce que le module ne
    fait PAS, et un tri par motif confondrait une mention avec un appel reel.
    """
    arbre = ast.parse(source)
    manquements: list[str] = []

    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    manquements.append("import:" + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                manquements.append("import:" + str(noeud.module))

    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                manquements.append("appel:" + nom)
            if nom.split(".")[0] in MODULES_INTERDITS:
                manquements.append("appel:" + nom)
    return sorted(manquements)


def test_le_module_de_detection_est_pur():
    """Le module ne LIT rien, n'ECRIT rien, ne rend aucun code de sortie et
    ne consulte aucune horloge : son ARBRE SYNTAXIQUE est le temoin."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert _violations(source) == []


def test_temoin_negatif_le_controle_de_purete_mord_sur_une_lecture_de_fichier():
    """TEMOIN NEGATIF : la meme detection appliquee a un module qui LIT un
    fichier doit le signaler. Sans ce temoin, le controle ne prouverait rien."""
    source = (
        "import time\n\n"
        "def lecture():\n"
        "    with open('carnets.txt') as f:\n"
        "        return f.read(), time.time()\n"
    )
    manquements = _violations(source)
    assert "import:time" in manquements
    assert "appel:open" in manquements
    assert "appel:time.time" in manquements


def test_temoin_negatif_le_controle_de_purete_mord_sur_un_code_de_sortie():
    """TEMOIN NEGATIF : un module qui ecrit et qui rend un code de sortie
    est signale lui aussi."""
    source = (
        "import sys\n\n"
        "def sortir(code):\n"
        "    print('fin')\n"
        "    sys.exit(code)\n"
    )
    manquements = _violations(source)
    assert "import:sys" in manquements
    assert "appel:print" in manquements
    assert "appel:sys.exit" in manquements


def test_temoin_negatif_le_controle_de_purete_accepte_un_module_pur():
    """TEMOIN NEGATIF, vers l'autre sens : le controle ne signale pas un
    module pur (il ne mord pas sur tout)."""
    source = "def addition(a, b):\n    return a + b\n"
    assert _violations(source) == []


def test_le_module_de_detection_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de
    l'environnement."""
    base = nb(code(), md(LECTURE))
    tete = nb(code(), md(LECTURE), md(LECTURE_CHIFFREE))
    premier = srd.detect_added_readings(tete, base)
    second = srd.detect_added_readings(tete, base)
    assert premier == second


def test_organe_reexporte_les_noms_extraits():
    """L'organe continue d'exposer les noms extraits : son espace de noms
    public ne change pas (les appelants historiques importent encore)."""
    import check_split_reading_cells as csr

    for nom in ("detect", "detect_added_readings", "is_exercise_statement",
                "is_step_transition", "looks_like_reading_after_exercise",
                "is_reading_cell", "is_reading_or_prose", "is_section_intro",
                "is_exercise_cell", "is_credited_example_code",
                "meta_notice_tag", "overlap_metrics", "readings_by_output",
                "increased_outputs", "cell_source", "cell_title",
                "deaccent", "MAX_DF", "META_NOTICE_TAGS"):
        assert hasattr(csr, nom), "l'organe n'expose plus " + nom
        assert getattr(csr, nom) is getattr(srd, nom)


def test_le_module_pur_ne_depend_d_aucun_module_de_l_organe():
    """Le module pur ne depend d'aucun module de l'organe : il s'importe
    seul, sans tirer l'organe derriere lui."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_split_reading_cells" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_split_reading_cells" not in (noeud.module or "")


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
