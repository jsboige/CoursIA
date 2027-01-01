"""Tests pytest pour causal_pairwise_organs.py -- pli 6 de #19309 (graine C1).

Le module repond a une question de faisabilite lineaire : quelles lois
jointes sur trois variables binaires sont compatibles avec les trois tables
de probabilites deux a deux, et que sait-on de p(1, 1, 1) ?

Les temoins verifies ici sont ceux qu'annonce la feuille des graines du
30/12/2026 pour la serie Causalite (graine C1, commentaire sur #19309),
recalcules ici en arithmetique rationnelle exacte :

* trois paires (4, 1, 1, 4)/10  -> p(1, 1, 1) dans [3/10, 2/5] ;
* trois paires (1, 4, 4, 1)/10  -> aucune loi compatible ;
* trois paires uniformes (1/4) -> p(1, 1, 1) dans [0, 1/4].

Aucune tolerance n'est necessaire : les bornes sont rationnelles exactes.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

# Import direct sans packaging : on ajoute le dossier parent
# (Probas/Causalite/) au sys.path.
_PARENT_DIR = Path(__file__).resolve().parent.parent
if str(_PARENT_DIR) not in sys.path:
    sys.path.insert(0, str(_PARENT_DIR))

import causal_pairwise_organs as cpo

# Table (4, 1, 1, 4)/10 : la table deux a deux du temoin A.
TABLE_A = (Fraction(4, 10), Fraction(1, 10), Fraction(1, 10), Fraction(4, 10))
# Table (1, 4, 4, 1)/10 : la table deux a deux du temoin B.
TABLE_B = (Fraction(1, 10), Fraction(4, 10), Fraction(4, 10), Fraction(1, 10))
# Table uniforme : le temoin C.
TABLE_U = (Fraction(1, 4),) * 4


# ---------------------------------------------------------------------------
# (a) Temoin A : un intervalle, pas une valeur
# ---------------------------------------------------------------------------
def test_temoin_a_intervalle_p111():
    """(4, 1, 1, 4)/10 sur les trois paires : p(111) dans [3/10, 2/5]."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert res.faisable
    assert res.p111_min == Fraction(3, 10)
    assert res.p111_max == Fraction(2, 5)
    assert res.p111_largeur == Fraction(1, 10)


def test_temoin_a_lois_aux_bornes():
    """Les deux lois rendues sont non negatives et respectent les marges."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert len(res.lois) == 2
    for loi in res.lois:
        assert sum(loi) == 1
        assert all(m >= 0 for m in loi)
        # Marge XY : (0,0), (0,1), (1,0), (1,1).
        assert loi[0] + loi[1] == TABLE_A[0]
        assert loi[2] + loi[3] == TABLE_A[1]
        assert loi[4] + loi[5] == TABLE_A[2]
        assert loi[6] + loi[7] == TABLE_A[3]


def test_temoin_a_p111_aux_bornes():
    """Les bornes sont atteintes par les lois rendues (pas seulement approchees)."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    valeurs = sorted(loi[7] for loi in res.lois)
    assert valeurs[0] == res.p111_min
    assert valeurs[-1] == res.p111_max


# ---------------------------------------------------------------------------
# (b) Temoin B : aucune loi compatible
# ---------------------------------------------------------------------------
def test_temoin_b_infeasible():
    """(1, 4, 4, 1)/10 sur les trois paires : aucune loi compatible."""
    res = cpo.analyser_paires(TABLE_B, TABLE_B, TABLE_B)
    assert not res.faisable
    assert res.p111_min is None
    assert res.p111_max is None
    assert res.obstruction == "positivite"


def test_temoin_b_contradiction_nommee():
    """La contradiction est nommee, et elle vient de la non-negativite.

    Les tables (1, 4, 4, 1)/10 ne contredisent pas le systeme lineaire : il
    admet des solutions. Aucune de ces solutions n'a toutes ses masses
    positives ou nulles -- l'impossibilite est donc une impossibilite de
    probabilite, pas une impossibilite d'algebre.
    """
    res = cpo.analyser_paires(TABLE_B, TABLE_B, TABLE_B)
    assert res.contradictions
    assert "non-negative" in res.contradictions[0]
    assert res.rang == 7
    assert res.dimension_noyau == 1


# ---------------------------------------------------------------------------
# (c) Temoin C : le cas uniforme
# ---------------------------------------------------------------------------
def test_temoin_c_intervalle_uniforme():
    """Trois paires uniformes : p(111) dans [0, 1/4]."""
    res = cpo.analyser_paires(TABLE_U, TABLE_U, TABLE_U)
    assert res.faisable
    assert res.p111_min == Fraction(0)
    assert res.p111_max == Fraction(1, 4)


def test_temoin_c_extremites_parite():
    """Les deux bornes sont les lois concentrees sur une parite."""
    res = cpo.analyser_paires(TABLE_U, TABLE_U, TABLE_U)
    # Atomes de parite impaire (somme impaire) : (0,0,1), (0,1,0), (1,0,0), (1,1,1).
    impairs = (1, 2, 4, 7)
    pairs = (0, 3, 5, 6)
    loi_impaire = tuple(
        Fraction(1, 4) if i in impairs else Fraction(0) for i in range(8)
    )
    loi_paire = tuple(
        Fraction(1, 4) if i in pairs else Fraction(0) for i in range(8)
    )
    assert loi_impaire in res.lois
    assert loi_paire in res.lois
    # La loi impaire porte p(1, 1, 1) = 1/4, la loi paire porte 0.
    assert loi_impaire[7] == res.p111_max
    assert loi_paire[7] == res.p111_min


# ---------------------------------------------------------------------------
# (d) Le noyau : dimension 1, porte par la parite
# ---------------------------------------------------------------------------
def test_noyau_dimension_et_porteur():
    """Le noyau est de dimension 1 et porte le caractere de parite."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert res.rang == 7
    assert res.dimension_noyau == 1
    assert len(res.noyau) == 1
    # Orientation canonique : le vecteur est le caractere de parite lui-meme.
    assert res.noyau[0] == cpo.PARITE
    # Toutes les composantes sont entieres (aucun Fraction a l'affichage).
    assert all(isinstance(c, int) for c in res.noyau[0])


def test_noyau_a_marges_nulles():
    """Le vecteur du noyau a des marges deux a deux nulles."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    v = res.noyau[0]
    assert v[0] + v[1] == 0 and v[2] + v[3] == 0
    assert v[4] + v[5] == 0 and v[6] + v[7] == 0
    assert v[0] + v[2] == 0 and v[1] + v[3] == 0
    assert v[4] + v[6] == 0 and v[5] + v[7] == 0
    assert v[0] + v[4] == 0 and v[1] + v[5] == 0
    assert v[2] + v[6] == 0 and v[3] + v[7] == 0


def test_toutes_les_lois_partagent_les_marges():
    """Toute combinaison p0 + t * noyau garde les trois marges deux a deux."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    p0 = res.lois[0]
    v = res.noyau[0]
    for t in (Fraction(0), Fraction(1, 7), Fraction(-1, 3)):
        loi = tuple(p0[i] + t * v[i] for i in range(8))
        assert loi[0] + loi[1] == TABLE_A[0]
        assert loi[4] + loi[6] == TABLE_A[2]


# ---------------------------------------------------------------------------
# (e) Une observation de plus : la parite fixe la valeur
# ---------------------------------------------------------------------------
def test_parite_compatible_borne_le_temoin_a():
    """La plage de parite est un intervalle, pas une valeur unique."""
    plage = cpo.parite_compatible(TABLE_A, TABLE_A, TABLE_A)
    assert plage is not None
    bas, haut = plage
    assert bas < haut
    # Les deux bornes sont atteintes par les lois extremes.
    assert bas >= 0 and haut <= 1


def test_parite_fixe_p111_a_linterieur():
    """Une parite observee donne un p(111) unique, dans l'intervalle."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    bas, haut = cpo.parite_compatible(TABLE_A, TABLE_A, TABLE_A)
    q = (bas + haut) / 2
    valeur = cpo.p111_determine_par_parite(TABLE_A, TABLE_A, TABLE_A, q)
    assert valeur is not None
    assert res.p111_min <= valeur <= res.p111_max
    # Deux parites differentes donnent deux valeurs differentes.
    autre = cpo.p111_determine_par_parite(TABLE_A, TABLE_A, TABLE_A, bas)
    assert autre is not None
    assert autre != valeur


def test_parite_hors_plage_refusee():
    """Une parite incompatible avec les marges ne rend aucune valeur."""
    assert cpo.p111_determine_par_parite(TABLE_A, TABLE_A, TABLE_A, Fraction(0)) is None


def test_parite_refusee_si_marges_incoherentes():
    """Sans loi compatible, la parite ne peut rien determiner."""
    assert cpo.p111_determine_par_parite(TABLE_B, TABLE_B, TABLE_B, Fraction(1, 2)) is None


# ---------------------------------------------------------------------------
# (f) La quatrieme issue : la loi unique
# ---------------------------------------------------------------------------
# Table (1, 0, 0, 0) : la marginale de X est toujours nulle.
TABLE_POINT = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
# Table (1/6, 1/3, 1/3, 1/6) : marges symetriques, aucune variable deterministe.
TABLE_UNIF_2 = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 3), Fraction(1, 6))


def test_loi_unique_marges_point():
    """Les tables (1, 0, 0, 0) : une seule loi, et p(1, 1, 1) = 0."""
    res = cpo.analyser_paires(TABLE_POINT, TABLE_POINT, TABLE_POINT)
    assert res.faisable
    assert res.p111_min == res.p111_max == Fraction(0)
    assert res.p111_largeur == 0
    assert res.lois[0] == (Fraction(1), Fraction(0), Fraction(0), Fraction(0),
                           Fraction(0), Fraction(0), Fraction(0), Fraction(0))


def test_loi_unique_sans_variable_deterministe():
    """Les tables (1/6, 1/3, 1/3, 1/6) : une seule loi, et aucune variable
    deterministe -- les six atomes qui portent un ou deux 1 se partagent la
    masse a parts egales.
    """
    res = cpo.analyser_paires(TABLE_UNIF_2, TABLE_UNIF_2, TABLE_UNIF_2)
    assert res.faisable
    assert res.p111_min == res.p111_max
    assert res.p111_largeur == 0
    assert res.lois[0] == (Fraction(0), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6),
                           Fraction(1, 6), Fraction(1, 6), Fraction(1, 6), Fraction(0))


def test_marges_strictement_comprises():
    """Sur la loi unique (1/6, 1/3, 1/3, 1/6), chaque variable prend ses deux
    valeurs : aucune n'est deterministe.
    """
    res = cpo.analyser_paires(TABLE_UNIF_2, TABLE_UNIF_2, TABLE_UNIF_2)
    loi = res.lois[0]
    for variable in range(3):
        un = sum(loi[i] for i in range(8) if cpo.ATOMS[i][variable] == 1)
        zero = sum(loi[i] for i in range(8) if cpo.ATOMS[i][variable] == 0)
        assert 0 < un < 1
        assert 0 < zero < 1


def test_parite_reduite_a_un_point():
    """Quand la loi est unique, la plage de parite se reduit a un point."""
    assert cpo.parite_compatible(TABLE_POINT, TABLE_POINT, TABLE_POINT) == (
        Fraction(0), Fraction(0),
    )
    assert cpo.parite_compatible(TABLE_UNIF_2, TABLE_UNIF_2, TABLE_UNIF_2) == (
        Fraction(1, 2), Fraction(1, 2),
    )


# ---------------------------------------------------------------------------
# (g) Les deux obstructions, distinguees
# ---------------------------------------------------------------------------
def test_obstruction_de_positivite():
    """Le temoin B : le systeme est soluble, aucune solution n'est positive."""
    res = cpo.analyser_paires(TABLE_B, TABLE_B, TABLE_B)
    assert res.obstruction == "positivite"
    assert res.rang == 7
    assert res.dimension_noyau == 1


def test_obstruction_lineaire():
    """Les tables (1/2, 1/2, 0, 0) : contradiction algebrique (0 = b)."""
    table = (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0))
    res = cpo.analyser_paires(table, table, table)
    assert not res.faisable
    assert res.obstruction == "lineaire"
    assert res.contradictions[0].startswith("0 = ")


# ---------------------------------------------------------------------------
# (h) Le carnet consomme l'organe (anti-derive)
# ---------------------------------------------------------------------------
NB_PATH = _PARENT_DIR / "Causalite-04d-Paires-Et-Triplet-Python.ipynb"


def _sources_code_carnet() -> str:
    """Concatene les sources des cellules de code du carnet."""
    nb = json.loads(NB_PATH.read_text(encoding="utf-8"))
    return "\n".join(
        "".join(cell["source"]) for cell in nb["cells"] if cell["cell_type"] == "code"
    )


def test_carnet_importe_lorgane():
    """Le carnet importe l'organe de la serie."""
    assert "import causal_pairwise_organs as cpo" in _sources_code_carnet()


def test_carnet_ne_reimplemente_pas_lalgebre():
    """Le carnet ne redonne ni l'elimination ni les equations des marges."""
    source = _sources_code_carnet()
    assert "def _rref" not in source
    assert "def _equations" not in source
    assert "import numpy" not in source  # carnet sur la bibliotheque standard


def test_sorties_commitees_conformes_a_lorgane():
    """Les sorties commitees portent les valeurs que l'organe calcule."""
    nb = json.loads(NB_PATH.read_text(encoding="utf-8"))

    def texte(sortie: dict) -> str:
        brut = sortie.get("text", "")
        return "".join(brut) if isinstance(brut, list) else brut

    sorties = "\n".join(
        "".join(
            texte(sortie)
            for sortie in cell.get("outputs", [])
            if sortie.get("output_type") == "stream"
        )
        for cell in nb["cells"]
        if cell["cell_type"] == "code"
    )
    assert "Rang 7, noyau de dimension 1" in sorties
    assert "[3/10, 2/5]" in sorties
    assert "[0, 1/4]" in sorties


# ---------------------------------------------------------------------------
# (i) Validation des entrees
# ---------------------------------------------------------------------------
def test_table_qui_ne_somme_pas_a_un():
    """Une table qui ne somme pas a 1 est refusee a l'appel."""
    table = (Fraction(1, 3),) * 4
    with pytest.raises(ValueError):
        cpo.analyser_paires(table, TABLE_A, TABLE_A)


def test_table_de_comptes_normalisee():
    """Une table de comptes (4, 1, 1, 4) est lue comme (4, 1, 1, 4)/10."""
    res = cpo.analyser_paires((4, 1, 1, 4), (4, 1, 1, 4), (4, 1, 1, 4))
    assert res.faisable
    assert res.p111_min == Fraction(3, 10)
    assert res.p111_max == Fraction(2, 5)


def test_table_negative_refusee():
    """Une entree negative est refusee a l'appel."""
    with pytest.raises(ValueError):
        cpo.analyser_paires((-1, 1, 1, 0), TABLE_A, TABLE_A)


def test_table_de_mauvaise_taille_refusee():
    """Une table qui n'a pas quatre entrees est refusee a l'appel."""
    with pytest.raises(ValueError):
        cpo.analyser_paires((1, 2, 3), TABLE_A, TABLE_A)


def test_flottant_refuse():
    """Un flottant est refuse : les bornes doivent etre rationnelles."""
    with pytest.raises(TypeError):
        cpo.analyser_paires((0.4, 0.1, 0.1, 0.4), TABLE_A, TABLE_A)


def test_entiers_acceptes():
    """Des entiers sont acceptes et convertis en fractions."""
    res = cpo.analyser_paires((4, 1, 1, 4), (4, 1, 1, 4), (4, 1, 1, 4))
    assert res.faisable
    assert res.p111_min == Fraction(3, 10)


# ---------------------------------------------------------------------------
# (j) La famille canonique : origine et le parametre s
# ---------------------------------------------------------------------------
def test_origine_a_masse_nulle_en_111():
    """L'origine est la solution algebrique dont l'atome (1, 1, 1) est vide."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert res.origine is not None
    assert res.origine[7] == 0
    assert sum(res.origine) == 1


def test_lois_sont_origine_moins_s_parite():
    """Chaque loi rendue est origine - s * PARITE, avec s = p(1, 1, 1)."""
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert res.origine is not None
    for loi in res.lois:
        s = loi[7]
        for i in range(8):
            assert loi[i] == res.origine[i] - s * cpo.PARITE[i]


def test_origine_nest_pas_une_loi():
    """L'origine porte des masses negatives : c'est un point de depart, pas
    un point du segment.
    """
    res = cpo.analyser_paires(TABLE_A, TABLE_A, TABLE_A)
    assert res.origine is not None
    assert any(m < 0 for m in res.origine)


def test_origine_est_une_loi_sur_le_temoin_uniforme():
    """L'origine n'est pas une loi en general, mais elle peut l'etre.

    Sur les marges uniformes, la borne basse de p(1, 1, 1) vaut 0 : le point
    de la famille ou s = 0 est alors la loi extreme basse.
    """
    res = cpo.analyser_paires(TABLE_U, TABLE_U, TABLE_U)
    assert res.origine is not None
    assert all(m >= 0 for m in res.origine)
    assert tuple(res.origine) == tuple(res.lois[0])


def test_origine_absente_si_contradiction_algebrique():
    """Une contradiction lineaire ne laisse pas de famille canonique."""
    table = (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0))
    res = cpo.analyser_paires(table, table, table)
    assert res.obstruction == "lineaire"
    assert res.origine is None


def test_origine_present_meme_si_il_ny_a_pas_de_loi():
    """Le temoin B : famille algebrique presente, famille probabiliste vide.

    Le certificat du carnet s'y lit : p(0, 0, 0) + p(1, 1, 1) vaut -1/5 sur
    toute la famille, donc aucune de ses solutions n'est une distribution.
    """
    res = cpo.analyser_paires(TABLE_B, TABLE_B, TABLE_B)
    assert res.origine is not None
    assert res.origine[0] < 0
    assert res.origine[0] + res.origine[7] == Fraction(-1, 5)


def test_rref_renvoie_les_colonnes_pivots():
    """La reduction echelonnee renvoie les colonnes pivots, pas les indices
    de ligne : un systeme dont la premiere colonne est nulle doit pivoter en
    colonnes 1 et 2.
    """
    eqs = [
        ([0, 1, 0], Fraction(3)),
        ([0, 0, 1], Fraction(4)),
        ([0, 1, 1], Fraction(7)),
    ]
    lignes, membres, pivots, contradictions = cpo._rref(eqs)
    assert pivots == [1, 2]
    assert contradictions == []
