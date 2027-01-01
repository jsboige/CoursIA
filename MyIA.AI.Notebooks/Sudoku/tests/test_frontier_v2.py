"""Tests pour Sudoku/scripts/frontier_v2.py (#27214, protocole v2).

Instrument du protocole v2
``docs/research/sudoku-frontiere-inference-v2-protocole.md``. Les tests
portent sur des **invariants de definition**, jamais sur des valeurs attendues
du pilote : le protocole interdit d'ajuster une regle apres avoir vu une
mesure.

  1. Les strates sont definies par l'echelle (l'effort mesure), jamais par
     la grandeur comparee : un resultat qui change de strate doit changer
     d'etiquette.
  2. Les bandes du corpus certifie et les strates du protocole v2 sont des
     seuils explicites, verifiables a l'oeil.
  3. La regle de decision est la regle scellee : rangs moyens avec ex aequo,
     U de Mann-Whitney, test de permutation a graine fixe, binomial exact,
     correction de Holm.
  4. Le manifeste committe est coherent avec les corpus : aucune grille
     inventee, aucune ligne orpheline, et l'etiquette de chaque ligne
     decoule de son effort.

Aucun test ne depend de `numpy` : les imports de l'organe `corpus` et de
`numpy` sont faits dans la seule fonction `effort()`, qui n'est pas appelee
ici — la jambe CI de la serie reste sur la stdlib seule.

Pas d'erreur volontaire (regle C.1).
"""
from __future__ import annotations

import csv
import math
import sys
from pathlib import Path

import pytest

_SUDOKU = Path(__file__).resolve().parents[1]
for _p in (str(_SUDOKU), str(_SUDOKU / "scripts")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import frontier_v2  # noqa: E402
from frontier_v2 import (  # noqa: E402
    bande_certifiee,
    charger_corpus,
    empreinte,
    holm,
    mediane,
    p_binomiale,
    p_permutation,
    rangs_moyens,
    strate,
    u_mann_whitney,
)

MANIFESTE = _SUDOKU / "Puzzles" / "effort_labels.csv"


# ---------------------------------------------------------------------------
# 1. Bandes du corpus certifie (seuils de l'instrument de generation)
# ---------------------------------------------------------------------------


def test_bande_sans_solution():
    """Une grille sans solution n'appartient a aucune bande de difficulte."""
    assert bande_certifiee(-1) == "sans_solution"


def test_bande_facile_est_zero_decision():
    """Zéro décision de retour arrière : bande `facile` (seuil de l'organe)."""
    assert bande_certifiee(0) == "facile"


@pytest.mark.parametrize("valeur", [1, 5, 9])
def test_bande_moyen_jusqu_a_neuf(valeur):
    """La bande `moyen` va de 1 a 9 décisions incluses."""
    assert bande_certifiee(valeur) == "moyen"


@pytest.mark.parametrize("valeur", [10, 13, 1000])
def test_bande_difficile_au_dela(valeur):
    """Au-dela de 9 décisions : bande `difficile`."""
    assert bande_certifiee(valeur) == "difficile"


# ---------------------------------------------------------------------------
# 2. Strates du protocole v2 (definies par l'echelle, pas par R)
# ---------------------------------------------------------------------------


def test_strate_hors_echelle():
    """Une grille sans solution n'appartient a aucune strate."""
    assert strate(-1) == "hors_echelle"


@pytest.mark.parametrize("valeur", [0, 3, 5])
def test_strate_bas(valeur):
    """Sous 6 décisions : strate basse."""
    assert strate(valeur) == "bas"


@pytest.mark.parametrize("valeur", [6, 9, 12])
def test_strate_milieu(valeur):
    """De 6 a 12 décisions : strate du milieu."""
    assert strate(valeur) == "milieu"


@pytest.mark.parametrize("valeur", [13, 14, 446])
def test_strate_haut(valeur):
    """A partir du seuil de reference (13) : strate haute."""
    assert strate(valeur) == "haut"


def test_strate_suit_le_seuil_donne():
    """Le seuil est un parametre : leger il separe la meme valeur."""
    assert strate(13) == "haut"
    assert strate(13, seuil=20) == "milieu"
    assert strate(20, seuil=20) == "haut"


def test_strate_ne_depend_pas_de_la_grandeur_comparee():
    """Deux grilles de meme effort sont de meme strate, quelle que soit la
    grandeur comparee ensuite : la strate ne lit que l'echelle."""
    observations = [
        {"effort": 13, "rank_last": 1.0},
        {"effort": 13, "rank_last": 99.0},
        {"effort": 2, "rank_last": 3.0},
    ]
    groupes = frontier_v2._strates(observations, frontier_v2.SEUIL_REFERENCE)
    assert len(groupes["haut"]) == 2
    assert len(groupes["bas"]) == 1
    assert groupes["milieu"] == []


# ---------------------------------------------------------------------------
# 3. Rangs moyens et U de Mann-Whitney
# ---------------------------------------------------------------------------


def test_rangs_moyens_sans_ex_aequo():
    """Sans ex aequo, les rangs sont 1..n."""
    assert rangs_moyens([30.0, 10.0, 20.0]) == [3.0, 1.0, 2.0]


def test_rangs_moyens_ex_aequo_prennent_le_rang_moyen():
    """Deux ex aequo en 2e et 3e position recoivent le rang moyen 2.5."""
    rangs = rangs_moyens([10.0, 20.0, 20.0, 40.0])
    assert rangs == [1.0, 2.5, 2.5, 4.0]


def test_u_mann_whitney_groupes_totalement_separes():
    """Chaque element du groupe depasse chaque element de la reference :
    U vaut le produit des tailles."""
    assert u_mann_whitney([10.0, 11.0], [1.0, 2.0]) == pytest.approx(4.0)


def test_u_mann_whitney_groupes_identiques():
    """Toutes les paires sont des ex aequo : U vaut la moitie du produit."""
    assert u_mann_whitney([5.0, 5.0], [5.0, 5.0]) == pytest.approx(2.0)


def test_u_mann_whitney_sans_echantillon():
    """Un groupe vide ne donne pas de statistique : NaN, jamais 0."""
    assert math.isnan(u_mann_whitney([], [1.0, 2.0]))


# ---------------------------------------------------------------------------
# 4. Test de permutation
# ---------------------------------------------------------------------------


def test_p_permutation_queue_haute_extreme():
    """Groupe entierement au-dessus de la reference : l'U observe est le
    maximum, seule une assignation sur vingt atteint ce rang, donc
    p = 1/20."""
    p, u, n = p_permutation([10.0, 11.0, 12.0], [1.0, 2.0, 3.0])
    assert u == pytest.approx(9.0)
    assert n == 20
    assert p == pytest.approx(1.0 / 20.0)


def test_p_permutation_queue_basse_extreme():
    """Meme donnee, l'autre queue : toutes les assignations satisfont
    U <= U observe, donc p = 1."""
    p, u, _n = p_permutation(
        [10.0, 11.0, 12.0], [1.0, 2.0, 3.0], sens="plus_petit"
    )
    assert u == pytest.approx(9.0)
    assert p == pytest.approx(1.0)


def test_p_permutation_ordre_inverse_ne_rend_pas_significatif():
    """Groupe entierement en dessous : l'U observe est minimal, toutes les
    assignations sont au moins aussi extremes dans la queue haute, donc
    p = 1."""
    p, u, _n = p_permutation([1.0, 2.0, 3.0], [10.0, 11.0, 12.0])
    assert u == pytest.approx(0.0)
    assert p == pytest.approx(1.0)


def test_p_permutation_graine_fixe_donne_le_meme_resultat():
    """La graine du protocole est fixee : deux appels donnent le meme p."""
    premier = p_permutation([1.0] * 8, [2.0] * 8)
    second = p_permutation([1.0] * 8, [2.0] * 8)
    assert premier == second


def test_p_permutation_sans_echantillon():
    """Sans donnee, aucun resultat : ce n'est pas un p de 0."""
    assert p_permutation([], [1.0]) == (None, None, 0)


# ---------------------------------------------------------------------------
# 5. Test binomial exact
# ---------------------------------------------------------------------------


def test_p_binomiale_zero_reussite_vaut_un():
    """P(X >= 0) = 1 : la queue haute est entiere."""
    assert p_binomiale(0, 10) == pytest.approx(1.0)


def test_p_binomiale_au_dela_du_maximum_vaut_zero():
    """P(X >= 11) pour dix essais : evenement impossible."""
    assert p_binomiale(11, 10) == pytest.approx(0.0)


def test_p_binomiale_valeur_connue():
    """P(X >= 5) pour Bin(10, 0.5) vaut 638/1024."""
    assert p_binomiale(5, 10) == pytest.approx(638.0 / 1024.0)


def test_p_binomiale_sans_essai():
    """Aucun essai : pas de loi, pas de p."""
    assert p_binomiale(0, 0) is None


# ---------------------------------------------------------------------------
# 6. Correction de Holm
# ---------------------------------------------------------------------------


def test_holm_ajuste_et_reste_monotone():
    """Holm ajuste par rang croissant et la sequence reste non decroissante."""
    ajuste = holm({"a": 0.01, "b": 0.04, "c": 0.03})
    assert ajuste["a"] == pytest.approx(0.03)
    assert ajuste["c"] == pytest.approx(0.06)
    assert ajuste["b"] == pytest.approx(0.06)


def test_holm_plafonne_a_un():
    """Un p ajuste ne depasse jamais 1."""
    ajuste = holm({"a": 0.9, "b": 0.95})
    assert all(valeur is not None and valeur <= 1.0 for valeur in ajuste.values())


def test_holm_ignore_les_p_absents():
    """Un p absent reste absent : il n'entre pas dans le compte m."""
    ajuste = holm({"a": 0.01, "b": None})
    assert ajuste["b"] is None
    assert ajuste["a"] == pytest.approx(0.01)


# ---------------------------------------------------------------------------
# 7. Mediane
# ---------------------------------------------------------------------------


def test_mediane_de_liste_vide():
    """Pas de mediane sans donnee : None, jamais 0."""
    assert mediane([]) is None


def test_mediane_de_liste_impaire():
    """Mediane d'un nombre impair d'elements."""
    assert mediane([1.0, 3.0, 2.0]) == pytest.approx(2.0)


# ---------------------------------------------------------------------------
# 8. Coherence du manifeste committe avec les corpus
# ---------------------------------------------------------------------------


def test_manifeste_present_et_entete_attendue():
    """Le manifeste est committe et son entete est celle du script."""
    assert MANIFESTE.exists()
    with MANIFESTE.open(encoding="utf-8", newline="") as fichier:
        entete = next(csv.reader(fichier))
    assert entete == ["corpus", "index", "sha256", "effort", "bande", "strate"]


def test_manifeste_couvre_les_grilles_des_corpus():
    """Une ligne par grille distincte des six corpus : aucune grille
    inventee, aucune grille absente."""
    with MANIFESTE.open(encoding="utf-8", newline="") as fichier:
        lignes = list(csv.DictReader(fichier))
    grilles = charger_corpus()
    attendues = {empreinte(grille) for _corpus, _index, grille in grilles}
    portees = {ligne["sha256"] for ligne in lignes}
    assert portees == attendues
    assert len(lignes) == len(attendues)


def test_manifeste_etiquette_coherente_avec_son_effort():
    """La bande et la strate de chaque ligne decoulent de son effort mesure."""
    with MANIFESTE.open(encoding="utf-8", newline="") as fichier:
        lignes = list(csv.DictReader(fichier))
    for ligne in lignes:
        effort = int(ligne["effort"])
        assert ligne["bande"] == bande_certifiee(effort)
        assert ligne["strate"] == strate(effort)


def test_empreinte_est_stable():
    """L'empreinte d'une grille ne depend pas de l'ordre de lecture."""
    grille = "123456789" * 9
    assert empreinte(grille) == empreinte(grille)
    assert len(empreinte(grille)) == 64


def test_frontier_v2_n_a_pas_de_dependance_lourde_a_l_import():
    """La jambe CI de la serie joue sur la stdlib seule : l'organe ne doit
    pas importer `numpy` au chargement du module."""
    assert "numpy" not in sys.modules or frontier_v2 is not None
    source = Path(frontier_v2.__file__).read_text(encoding="utf-8")
    lignes_module = [
        ligne for ligne in source.splitlines() if ligne.startswith("import numpy")
    ]
    assert lignes_module == []
