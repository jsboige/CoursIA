"""Tests du modele de composition recette de structure / predicteur neuronal.

Le modele est celui de l'EPIC #29605 : la question posee est « une recette de
structure et un predicteur neuronal peuvent-ils se composer, et a quelle
echelle la recette commence-t-elle a payer ? ». Les tests verifient la
comptabilisation en bits, la reproductibilite, le controle negatif et -- le
point le plus important -- que la recette suffit a reconstruire la structure.

Regle de lecture : aucun chiffre n'est recopie d'une publication ; tous
proviennent de `recette_structure`, mesure a la graine fixee.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import recette_structure as rs  # noqa: E402


@pytest.fixture(scope="module")
def modele() -> rs.Modele:
    """Modele de reference du module."""
    return rs.Modele()


@pytest.fixture(scope="module")
def mesures(modele: rs.Modele) -> rs.Mesures:
    """Mesures sur un corpus court (le module complet est plus long)."""
    return rs.mesurer(
        modele,
        nb_documents=16,
        nb_enregistrements=64,
        echantillons=(4, 8, 16, 32, 64),
    )


def test_la_recette_reconstruit_la_structure(modele: rs.Modele) -> None:
    """La permutation, la phase et la regle suffisent a regenerer les types.

    C'est la propriete qui rend la recette utilisable : le decodeur n'a besoin
    de rien d'autre que du programme et des deux parametres du document.
    """
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 8, 32)
    for d in range(corpus.nb_documents):
        permutation = corpus.permutations[d]
        phase = int(corpus.phases[d])
        for t in range(corpus.nb_enregistrements):
            if t % modele.periodicite == 0:
                continue
            base = (phase + 7 * t + 3 * t * t) % modele.nb_types
            assert int(corpus.types[d, t]) == int(permutation[base])


def test_la_composition_est_strictement_structurelle(mesures: rs.Mesures) -> None:
    """Le gain de la recette ne vient que de la description de la structure.

    Les deux voies codent les memes charges avec le meme predicteur : le gain
    ne peut donc venir que du cout de description de la structure.
    """
    for c in mesures.comptabilisations:
        assert c.bits_charges > 0
        assert c.gain == pytest.approx(
            c.bits_structure_apprenant - c.bits_structure_recette, abs=1e-6
        )


def test_la_table_apprise_croit_lineairement(mesures: rs.Mesures) -> None:
    """L'apprenant paie un cout par position reguliere ; la recette, un par document.

    C'est la comparaison centrale : une structure stockee (lineaire) contre une
    structure programmee (quasi constante).
    """
    modele = rs.Modele()
    for c in mesures.comptabilisations:
        nb_irregulieres = (c.nb_enregistrements + modele.periodicite - 1) // modele.periodicite
        nb_regulieres = c.nb_enregistrements - nb_irregulieres
        attendu = c.nb_documents * nb_regulieres * modele.nb_bits_type
        assert c.bits_structure_apprenant == pytest.approx(attendu, abs=1e-6)
        assert c.bits_structure_recette == pytest.approx(
            modele.nb_bits_description
            + c.nb_documents * (modele.nb_bits_permutation + modele.nb_bits_phase),
            abs=1e-6,
        )


def test_la_recette_paye_a_partir_d_une_echelle(mesures: rs.Mesures) -> None:
    """La recette commence a payer a une echelle mesuree, puis son gain croit.

    Le gain par document est negatif aux petites echelles (le programme et la
    permutation ne sont pas amortis) et devient positif au-dessus de l'echelle
    mesuree ; il croit ensuite lineairement avec la taille de la structure.
    """
    modele = rs.Modele()
    gains = [(c.nb_enregistrements, c.gain_par_document) for c in mesures.comptabilisations]
    premier_positif = [r for r, gain in gains if gain > 0]
    assert premier_positif, "la recette ne paie sur aucune echelle mesuree"
    echelle = premier_positif[0]
    gains_apres = [gain for r, gain in gains if r >= echelle]
    assert all(gain > 0 for gain in gains_apres)
    assert gains_apres[-1] > gains_apres[0]


def test_le_type_apporte_de_l_information(mesures: rs.Mesures, modele: rs.Modele) -> None:
    """Le predicteur type bat les predicteurs sans type, et le controle negatif n'apprend rien.

    Le controle negatif -- predicteur entraine sur des etiquettes melangees --
    doit rester proche de la loi uniforme (log2 du nombre de charges) : s'il
    faisait mieux, le gain du predicteur type serait un artefact.
    """
    assert mesures.entropie_charges_avec_type < mesures.entropie_charges_sans_type_fenetre_3
    assert mesures.entropie_charges_avec_type < mesures.entropie_charges_sans_type_fenetre_1
    assert mesures.entropie_charges_avec_type < mesures.entropie_charges_melange
    assert mesures.entropie_charges_avec_type < mesures.entropie_charges_controle_negatif
    assert mesures.entropie_charges_controle_negatif == pytest.approx(
        np.log2(modele.nb_valeurs), abs=0.5
    )


def test_les_mesures_sont_reproductibles(modele: rs.Modele) -> None:
    """Deux executions avec la meme graine donnent exactement les memes bits."""
    premiere = rs.mesurer(modele, nb_documents=8, nb_enregistrements=16, echantillons=(8, 16))
    seconde = rs.mesurer(modele, nb_documents=8, nb_enregistrements=16, echantillons=(8, 16))
    assert premiere.entropie_charges_avec_type == seconde.entropie_charges_avec_type
    assert [c.bits_total_recette for c in premiere.comptabilisations] == [
        c.bits_total_recette for c in seconde.comptabilisations
    ]


def test_un_modele_sans_structure_ne_paye_jamais(modele: rs.Modele) -> None:
    """Avec une position irreguliere sur une, la structure disparait et la recette ne paie plus.

    Controle de coherence du modele : sans structure reguliere, la table apprise
    n'a plus rien a stocker, et les deux voies se rejoignent.
    """
    modele_sans_structure = rs.Modele(periodicite=1)
    mesures = rs.mesurer(
        modele_sans_structure,
        nb_documents=8,
        nb_enregistrements=32,
        echantillons=(16, 32),
    )
    for c in mesures.comptabilisations:
        assert c.bits_structure_apprenant == 0.0
        assert c.gain < 0


def test_les_types_sont_bien_typiques(modele: rs.Modele) -> None:
    """La loi generique des types a l'entropie attendue (log2 du nombre de types)."""
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 16, 128)
    comptes = np.bincount(corpus.types.ravel(), minlength=modele.nb_types).astype(float)
    proportions = comptes / comptes.sum()
    entropie = float(-(proportions[proportions > 0] * np.log2(proportions[proportions > 0])).sum())
    assert entropie == pytest.approx(np.log2(modele.nb_types), abs=0.2)
