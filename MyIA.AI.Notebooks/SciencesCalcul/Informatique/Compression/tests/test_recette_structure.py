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

import math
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


def test_les_positions_regulieres_n_utilisent_que_quatre_types(modele: rs.Modele) -> None:
    """La regle de la source ne prend que quatre valeurs sur une periode.

    `c(t) = (7 t + 3 t^2) mod 8` vaut `[0, 2, 2, 0, 4, 6, 6, 4]` pour
    `t = 0..7` : les positions regulieres d'un document n'utilisent donc que
    la moitie des types. Une table qui l'ignore paie `log2(8) = 3` bits par
    position la ou `log2(4) = 2` bits suffisent.
    """
    images = {(7 * t + 3 * t * t) % modele.nb_types for t in range(modele.nb_types)}
    assert images == {0, 2, 4, 6}
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 16, 64)
    for r in (12, 16, 32, 64):
        regulieres = [t for t in range(r) if t % modele.periodicite != 0]
        alphabets = {len(set(int(corpus.types[d, t]) for t in regulieres)) for d in range(16)}
        assert alphabets == {4}


def test_le_cout_de_la_table_a_alphabet_est_celui_de_sa_formule(
    mesures: rs.Mesures, modele: rs.Modele
) -> None:
    """La table qui apprend l'alphabet paie l'alphabet, puis chaque position dans cet alphabet.

    La formule est recalculee ici independamment du module : par document,
    `plafond(log2 C(K, A))` bits pour nommer les `A` types utilises, puis
    `plafond(log2 A)` bits par position reguliere.
    """
    for c in mesures.comptabilisations:
        nb_irregulieres = (c.nb_enregistrements + modele.periodicite - 1) // modele.periodicite
        nb_regulieres = c.nb_enregistrements - nb_irregulieres
        attendu = 0.0
        for alphabet in c.alphabets:
            attendu += math.ceil(np.log2(math.comb(modele.nb_types, alphabet)))
            attendu += nb_regulieres * math.ceil(np.log2(alphabet))
        assert c.bits_structure_apprenant_alphabet == pytest.approx(attendu, abs=1e-9)


def test_la_table_a_alphabet_est_la_table_plate_quand_tous_les_types_sont_utilises(
    modele: rs.Modele,
) -> None:
    """Avec l'alphabet complet, la table a alphabet est exactement la table plate."""
    complet = (modele.nb_types,) * 5
    assert rs.bits_table_alphabet(complet, modele.nb_types, 40) == pytest.approx(
        5 * 40 * modele.nb_bits_type
    )


def test_la_phase_est_absorbee_par_la_permutation(modele: rs.Modele) -> None:
    """La phase et la permutation ne decrivent qu'une seule permutation effective.

    Le type d'une position reguliere est `pi[(phi + c(t)) mod K]`, c'est-a-dire
    `pi'[c(t)]` avec `pi' = pi composee avec le decalage de `phi`. Le code
    declare paie pourtant la permutation et la phase : il porte trois bits
    redondants par document.
    """
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 8, 32)
    for d in range(corpus.nb_documents):
        permutation = corpus.permutations[d]
        phase = int(corpus.phases[d])
        effective = permutation[(np.arange(modele.nb_types) + phase) % modele.nb_types]
        for t in range(corpus.nb_enregistrements):
            if t % modele.periodicite == 0:
                continue
            assert int(corpus.types[d, t]) == int(effective[(7 * t + 3 * t * t) % modele.nb_types])
    assert modele.nb_bits_phase == modele.nb_bits_type


def test_le_gain_contre_la_table_a_alphabet_est_inferieur_et_annonce(
    mesures: rs.Mesures, modele: rs.Modele
) -> None:
    """Contre l'apprenant qui apprend l'alphabet, le gain de la recette est plus petit.

    A la plus grande echelle mesuree, les documents utilisent quatre types sur
    leurs positions regulieres : l'apprenant paie `plafond(log2 70) = 7` bits
    pour les nommer, puis `2` bits par position. Le gain par document vaut
    donc exactement ce cout moins le cout declare de la recette.
    """
    dernier = mesures.comptabilisations[-1]
    nb_irregulieres = (dernier.nb_enregistrements + modele.periodicite - 1) // modele.periodicite
    nb_regulieres = dernier.nb_enregistrements - nb_irregulieres
    cout_apprenant = 7 + nb_regulieres * 2
    cout_recette = (
        modele.nb_bits_permutation
        + modele.nb_bits_phase
        + modele.nb_bits_description / dernier.nb_documents
    )
    assert set(dernier.alphabets) == {4}
    assert dernier.gain_alphabet_par_document == pytest.approx(
        cout_apprenant - cout_recette, abs=1e-9
    )
    assert dernier.gain_alphabet_par_document < dernier.gain_par_document


def test_les_deux_echelles_de_rentabilite_coincident(mesures: rs.Mesures) -> None:
    """L'echelle a laquelle la recette commence a payer ne depend pas de la table.

    Sur la grille mesuree, la recette paie a partir de la meme echelle contre
    la table plate et contre la table qui apprend l'alphabet : ce qui change
    d'un apprenant a l'autre est la pente du gain, pas le seuil.
    """
    assert mesures.echelle_rentabilite is not None
    assert mesures.echelle_rentabilite_alphabet == mesures.echelle_rentabilite


def test_le_seuil_echantillonne_ne_depend_pas_de_la_taille_du_corpus(
    mesures: rs.Mesures, modele: rs.Modele
) -> None:
    """Le point de rentabilite echantillonne ne bouge pas avec l'ampleur du corpus.

    Le gain de la recette ne lit ni les charges ni les types : il est la
    difference des deux couts de structure, qui ne dependent que du nombre de
    documents evalues et du nombre d'enregistrements. Le seuil se calcule donc
    sans generer de corpus, pour autant de documents qu'on veut. La suite
    mesure sur un corpus court (8 documents evalues) ; le corpus de reference
    du module en a 32. Sur la grille des puissances de deux, les deux seuils
    sont le meme ; le seuil exact, lui, bouge d'un enregistrement au plus,
    parce que le programme est amorti sur moins de documents.
    """
    echantillons = (2, 4, 8, 16, 32, 64, 128, 256, 512)

    def premier_gain_positif(nb_documents: int, grille: tuple[int, ...]) -> int:
        for r in grille:
            nb_irregulieres = (r + modele.periodicite - 1) // modele.periodicite
            nb_regulieres = r - nb_irregulieres
            gain = (
                nb_documents * nb_regulieres * modele.nb_bits_type
                - rs.bits_recette(modele, nb_documents)
            )
            if gain > 0:
                return r
        raise AssertionError("la recette ne paie sur aucune echelle de la grille")

    assert mesures.echelle_rentabilite is not None
    for nb_documents in (8, 32, 64, 512):
        assert premier_gain_positif(nb_documents, echantillons) == mesures.echelle_rentabilite
    seuils_exacts = [
        premier_gain_positif(nb_documents, tuple(range(1, 513)))
        for nb_documents in (8, 32, 64, 512)
    ]
    assert max(seuils_exacts) - min(seuils_exacts) <= 1
