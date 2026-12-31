"""Tests de la recherche de programme cote apprenant.

Le module est celui de l'EPIC #29605, en residu de #35801 : la recette de
structure paie-t-elle encore quand l'apprenant, lui, cherche un programme ?
Les tests verifient la recherche elle-meme (la regle trouvee, les erreurs, le
cout), la comparaison avec la recette, et deux controles : une reference
independante pour l'appariement de poids maximal, et un controle negatif sur
des types dont la structure a ete detruite.

Regle de lecture : aucun chiffre n'est recopie d'une publication ; tous
proviennent de `recherche_programme`, mesure a la graine fixee.
"""

from __future__ import annotations

import itertools
import math
import sys
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import recherche_programme as rp  # noqa: E402
import recette_structure as rs  # noqa: E402


@pytest.fixture(scope="module")
def modele() -> rs.Modele:
    """Modele de reference du module de composition."""
    return rs.Modele()


@pytest.fixture(scope="module")
def evaluation(modele: rs.Modele) -> np.ndarray:
    """Types des documents d'evaluation (la moitie non entrainement)."""
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 64, 512)
    return corpus.types[corpus.nb_documents // 2 :, :]


def test_la_famille_quadratique_decrit_la_regle_sans_erreur(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """La regle de la source est dans la famille quadratique : zero erreur.

    C'est le resultat central : l'apprenant qui sait chercher cette famille
    retrouve la structure de la source, position par position.
    """
    resultat = rp.chercher_programme(evaluation, modele, degre=2)
    assert resultat.nb_erreurs == 0
    assert resultat.taux_erreur == 0.0
    assert rp.fibres(resultat.regle, modele.nb_types) == rp.fibres((7, 3), modele.nb_types)


def test_la_famille_affine_ne_decrit_pas_la_regle(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """La famille affine ne contient pas la regle : la moitie des positions echoue.

    Une regle affine ne peut decrire que quatre des huit residus de la
    regle quadratique de la source : le taux d'erreur reste autour de la
    moitie, quel que soit l'echelle.
    """
    resultat = rp.chercher_programme(evaluation, modele, degre=1)
    assert resultat.nb_erreurs > 0
    assert 0.45 <= resultat.taux_erreur <= 0.55


def test_le_cout_du_chercheur_ne_croit_pas_avec_l_echelle(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Le cout du chercheur quadratique est constant : la structure est decrite une fois.

    C'est ce qui rend la recherche proche de la recette : l'une et l'autre
    decrivent la structure une fois pour tout le corpus, quel que soit le
    nombre d'enregistrements.
    """
    court = rp.chercher_programme(evaluation[:, :16], modele, degre=2)
    long = rp.chercher_programme(evaluation, modele, degre=2)
    assert long.bits_total == pytest.approx(court.bits_total, abs=1e-9)
    assert long.nb_positions > court.nb_positions


def test_la_recette_ne_paie_plus_contre_le_chercheur_quadratique(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Contre un apprenant qui trouve la regle, la recette ne paie plus rien.

    La recette declaree paie `nb_bits_phase` bits de phase par document --
    une information que la permutation absorbe deja -- et une description de
    programme plus lourde que celle du chercheur. La perte est donc connue a
    l'avance et vaut la somme de ces deux ecarts, moins le bit que le
    chercheur paie, lui, pour dire au decodeur qu'il n'y a aucune exception.
    """
    n_doc = evaluation.shape[0]
    resultat = rp.chercher_programme(evaluation, modele, degre=2)
    bits_recette = rs.bits_recette(modele, n_doc)
    ecart = (
        bits_recette
        - resultat.bits_total
        - n_doc * modele.nb_bits_phase
        - (modele.nb_bits_description - resultat.bits_famille)
        + resultat.bits_nombres
    )
    assert ecart == pytest.approx(0.0, abs=1e-6)
    assert bits_recette > resultat.bits_total


def test_deux_regles_de_memes_fibres_sont_confondues() -> None:
    """Les regles qui ne different que par un renommage des valeurs sont une seule.

    `(7 t + 3 t^2)` et `(1 t + 5 t^2)` induisent la meme partition de `Z_8` :
    elles decrivent la meme structure, la permutation du document absorbant la
    difference. Le module les compte donc comme une seule regle.
    """
    assert rp.fibres((7, 3), 8) == rp.fibres((1, 5), 8)
    regles = rp.regles_distinctes(8, 2)
    assert len(regles) < 8**2
    assert (1, 5) in regles
    assert (7, 3) not in regles


def test_l_appariement_est_exact() -> None:
    """L'affectation de poids maximal est verifiee par force brute.

    La reference (exhaustive sur les permutations) est independante de
    l'implementation : elle vit dans le test, pas dans le module.
    """
    rng = np.random.default_rng(11)
    nb_types = 6
    comptes = rng.integers(0, 5, size=(3, nb_types, nb_types)).astype(np.int64)
    permutations, matches = rp.affectation_maximale(comptes)
    for d in range(comptes.shape[0]):
        reference = max(
            int(comptes[d][np.arange(nb_types), permutation].sum())
            for permutation in itertools.permutations(range(nb_types))
        )
        assert int(matches[d]) == reference
        assert sorted(permutations[d].tolist()) == list(range(nb_types))


def test_le_controle_negatif_ne_trouve_pas_de_structure(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Sur des types melanges, aucune regle ne decrit la structure.

    Sans structure, le chercheur ne peut que se tromper : son taux d'erreur
    reste eleve. C'est le controle qui garantit que le resultat de la
    recherche n'est pas un artefact.
    """
    melanges = evaluation.copy()
    rng = np.random.default_rng(5)
    for d in range(melanges.shape[0]):
        melanges[d] = rng.permutation(melanges[d])
    resultat = rp.chercher_programme(melanges, modele, degre=2)
    assert resultat.taux_erreur >= 0.6
    reference = rp.chercher_programme(evaluation, modele, degre=2)
    assert resultat.nb_erreurs > reference.nb_erreurs


def test_le_paiement_decrit_le_document_entier(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Ce que le chercheur paie suffit a reconstruire les types.

    Le decodeur recoit la regle, la permutation du document, le nombre
    d'exceptions, leurs types et le rang de leur placement -- rien d'autre.
    Il doit retrouver la suite des types aux positions regulieres, a
    l'identique. Le nombre d'exceptions lui est donne : il ne le lit pas
    dans la longueur de la liste des types, qui lui arrive comme un flux,
    sans longueur.
    """
    positions = [
        t for t in range(evaluation.shape[1]) if t % modele.periodicite != 0
    ]
    for degre in (1, 2):
        resultat = rp.chercher_programme(evaluation, modele, degre=degre)
        details = rp.details_documents(evaluation, modele, resultat)
        assert len(details) == evaluation.shape[0]
        for d, detail in enumerate(details):
            attendu = tuple(int(v) for v in evaluation[d, positions])
            nb_exceptions = len(detail.positions_exceptions)
            decode = rp.decoder_document(
                resultat.regle,
                detail.permutation,
                nb_exceptions,
                iter(detail.types_exceptions),
                detail.rang_placement,
                positions,
                modele.nb_types,
            )
            assert decode == attendu
            # Le decodeur prend exactement le nombre de types paye : ce qui
            # suit dans le flux n'est pas lu.
            decode_flux_long = rp.decoder_document(
                resultat.regle,
                detail.permutation,
                nb_exceptions,
                itertools.chain(detail.types_exceptions, [-1, -1, -1]),
                detail.rang_placement,
                positions,
                modele.nb_types,
            )
            assert decode_flux_long == attendu
            if nb_exceptions:
                # Un flux plus court que le nombre paye est refuse.
                with pytest.raises(ValueError):
                    rp.decoder_document(
                        resultat.regle,
                        detail.permutation,
                        nb_exceptions,
                        iter(detail.types_exceptions[:-1]),
                        detail.rang_placement,
                        positions,
                        modele.nb_types,
                    )


def test_le_cout_des_emplacements_est_celui_quil_est_annonce(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Les exceptions sont payees comme annonce : placement et nombre.

    Par document, `log2(C(n, e))` bits pour le rang du placement, avec `n`
    positions regulieres et `e` exceptions ; et le nombre `e` lui-meme, que
    le decodeur doit recevoir au lieu de le lire dans une longueur de liste :
    un bit pour tout le corpus, puis, s'il y a une exception quelque part,
    `log2(n + 1)` bits par document. Le total du resultat contient ces deux
    termes, avec les autres.
    """
    n_doc = evaluation.shape[0]
    nb_regulieres = len(
        [t for t in range(evaluation.shape[1]) if t % modele.periodicite != 0]
    )
    bits_d_un_nombre = rs.bits_choix(nb_regulieres + 1)
    resultats = {}
    for degre in (1, 2):
        resultat = rp.chercher_programme(evaluation, modele, degre=degre)
        resultats[degre] = resultat
        attendu = sum(
            rs.bits_choix(math.comb(nb_regulieres, e))
            for e in resultat.exceptions_par_document
        )
        assert resultat.bits_emplacements == pytest.approx(attendu, abs=1e-9)
        assert resultat.bits_total == pytest.approx(
            resultat.bits_famille
            + resultat.bits_permutations
            + resultat.bits_erreurs
            + resultat.bits_emplacements
            + resultat.bits_nombres,
            abs=1e-9,
        )
    affine, quadratique = resultats[1], resultats[2]
    assert affine.bits_emplacements > 0
    # Avec des exceptions : le bit de corpus, puis un nombre par document.
    assert affine.bits_nombres == pytest.approx(
        rs.bits_choix(2) + n_doc * bits_d_un_nombre, abs=1e-9
    )
    # Sans exception : le bit de corpus seul.
    assert quadratique.nb_erreurs == 0
    assert quadratique.bits_nombres == pytest.approx(rs.bits_choix(2), abs=1e-9)
    # Le nombre est code par un choix uniforme qui distingue `n + 1` valeurs,
    # et aucun choix uniforme plus court ne le pourrait.
    assert 2 ** int(bits_d_un_nombre) >= nb_regulieres + 1
    assert 2 ** (int(bits_d_un_nombre) - 1) < nb_regulieres + 1


def test_le_rang_se_decode_comme_une_reference_exhaustive() -> None:
    """Le rang du placement est l'index, dans l'ordre lexicographique.

    La reference est exhaustive : elle enumere les combinaisons, elle ne
    reutilise pas l'implementation du module.
    """
    for nb_positions in range(1, 8):
        for nb_exceptions in range(nb_positions + 1):
            for rang, combinaison in enumerate(
                itertools.combinations(range(nb_positions), nb_exceptions)
            ):
                assert rp.rang_placement(combinaison, nb_positions) == rang
                assert (
                    rp.positions_depuis_rang(rang, nb_exceptions, nb_positions)
                    == combinaison
                )


def test_la_recherche_est_reproductible(evaluation: np.ndarray, modele: rs.Modele) -> None:
    """Deux recherches avec la meme graine donnent le meme resultat."""
    premiere = rp.chercher_programme(evaluation, modele, degre=2)
    seconde = rp.chercher_programme(evaluation, modele, degre=2)
    assert premiere.regle == seconde.regle
    assert premiere.bits_total == pytest.approx(seconde.bits_total, abs=1e-9)


def test_la_comparaison_place_les_quatre_couts(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Le tableau de comparaison ordonne les couts comme le modele l'annonce.

    A la plus grande echelle mesuree : la table plate est la plus chere, puis
    le chercheur affine -- qui paie l'emplacement de ses exceptions -- puis
    la table qui apprend l'alphabet, puis la recette declaree, puis le
    chercheur quadratique. Chercher dans une famille qui ne contient pas la
    regle ne rapporte rien, face a une simple table.
    """
    lignes = rp.comparer(evaluation, modele, echantillons=(16, 512), degres=(1, 2))
    grande = lignes[-1]
    assert grande["bits_table"] > grande["bits_recherche_1"]
    assert grande["bits_recherche_1"] > grande["bits_alphabet"]
    assert grande["bits_alphabet"] > grande["bits_recette"]
    assert grande["bits_recette"] > grande["bits_recherche_2"]
    assert grande["gain_table_par_document"] > 0
    assert grande["gain_alphabet_par_document"] > 0
    assert grande["gain_recherche_1_par_document"] > 0
    assert grande["gain_recherche_2_par_document"] < 0


def test_le_gain_annonce_par_la_table_plate_est_surestime(
    evaluation: np.ndarray, modele: rs.Modele
) -> None:
    """Le gain annonce contre la table plate est plus grand que le gain reel.

    L'apprenant qui apprend l'alphabet de chaque document est moins cher que
    la table plate : le gain de la recette, mesure contre lui, est donc
    inferieur a celui annonce contre la table plate. L'ecart vaut exactement
    la difference des deux couts d'apprenant.
    """
    lignes = rp.comparer(evaluation, modele, echantillons=(512,), degres=(2,))
    ligne = lignes[0]
    n_doc = evaluation.shape[0]
    ecart = (ligne["bits_table"] - ligne["bits_alphabet"]) / n_doc
    assert ecart == pytest.approx(
        ligne["gain_table_par_document"] - ligne["gain_alphabet_par_document"],
        abs=1e-6,
    )
    assert ecart > 0
    assert math.isfinite(ligne["gain_alphabet_par_document"])
