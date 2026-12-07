"""Tests de la comparaison des institutions (comparaison_institutions).

Chaque attendu est une sortie mesuree du module, figee ici pour detecter toute
derive : issue de chacun des cinq bras sur les cinq profils de reference de
l'oracle, ensembles accessibles, identite et gain du compositeur, tours et
longueur de cycle.
"""
import sys
from itertools import permutations
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent.parent / "examples"))

import comparaison_institutions as ci  # noqa: E402
import oracle_paquets as op  # noqa: E402

SQ = op.STATU_QUO
V3 = op.V3
ABC = frozenset({"A", "B", "C"})
AB = frozenset({"A", "B"})
AC = frozenset({"A", "C"})
BC = frozenset({"B", "C"})
DF = frozenset({"D", "F"})


def test_mesures_du_profil() -> None:
    assert ci.mesures(op.P1) == ["A", "B", "C"]
    assert ci.mesures(op.P2) == ["D", "F"]
    assert ci.mesures(op.E) == ["A", "B"]


def test_aucune_primitive_de_vote_redefinie() -> None:
    # Organ-first : le module importe l'oracle, il ne recopie aucune de ses primitives.
    for nom in (
        "majorite",
        "battu_par",
        "battent_le_statu_quo",
        "gagnants_pour_tous",
        "carte_sincere",
        "carte_sophistiquee",
    ):
        assert nom not in vars(ci), nom
    assert ci.op is op


def test_p1_les_trois_ensembles() -> None:
    m = ci.mesurer("P1", op.P1, V3)
    assert m.existe == (ABC,)
    # A la carte, aucun ordre ne fait passer une mesure : accessible = statu quo.
    assert m.accessible_sincere == {SQ}
    assert m.accessible_anticipe == {SQ}
    assert m.carte_sincere == SQ and m.carte_anticipe == SQ
    # Quatre paquets battent le statu quo : l'accord est accessible sans etre choisi.
    assert m.accessible_paquets == {AB, AC, BC, ABC}
    assert m.carte_separes == SQ


def test_p1_compositeur_et_gain_propre() -> None:
    for agent in V3:
        choix = ci.bras_paquet(op.P1, V3, agent)
        assert choix.gain_propre == 4
        assert choix.issue in (AB, AC)
    assert ci.bras_paquet(op.P1, V3, 0).issue == AB
    assert ci.bras_paquet(op.P1, V3, 2).issue == AC
    impartial = ci.bras_paquet(op.P1, V3, None)
    assert impartial.issue == ABC
    assert impartial.gain_propre is None


def test_p1_une_seule_proposition_ne_sort_pas_le_compromis() -> None:
    # Information privee : chaque proposant commence par sa mesure seule, qui echoue.
    m = ci.mesurer("P1", op.P1, V3)
    assert [c.issue for c in m.paquets_stricts] == [SQ, SQ, SQ]
    assert [c.gain_propre for c in m.paquets_stricts] == [0, 0, 0]
    # Deux essais suffisent : A propose A (rejetee), puis A+B (4, 4, -2), qui passe.
    assert ci.bras_paquet(op.P1, V3, 0, essais=1).issue == SQ
    assert ci.bras_paquet(op.P1, V3, 0, essais=2).issue == AB
    # Sans borne, le resultat est celui du meilleur paquet gagnant pour le proposant.
    assert ci.bras_paquet(op.P1, V3, 0, essais=None) == ci.bras_paquet(op.P1, V3, 0)


def test_t_et_e_une_seule_proposition_rend_le_statu_quo() -> None:
    assert ci.bras_paquet(op.T, V3, 0, essais=1).issue == SQ
    assert ci.bras_paquet(op.E, V3, 0, essais=1).issue == SQ
    # En P2, D+F est la premiere preference de chacun : un seul essai suffit.
    assert ci.bras_paquet(op.P2, V3, 0, essais=1).issue == DF


def test_proposant_informe_le_nombre_d_essais_compte() -> None:
    # Deux essais suffisent a P1b aussi : A propose A (rejetee), puis A+B (4, 4, -2, -6).
    assert ci.bras_paquet(op.P1B, V3, 0, essais=1).issue == SQ
    choix = ci.bras_paquet(op.P1B, V3, 0, essais=2)
    assert choix.issue == AB and choix.gain_propre == 4
    # Et au temoin : A+B laisse 1 au proposant, C paie -2.
    choix_t = ci.bras_paquet(op.T, V3, 0, essais=2)
    assert choix_t.issue == AB and choix_t.gain_propre == 1


def test_p1_amendements_derivent_du_compromis() -> None:
    am = ci.bras_amendements(op.P1, V3)
    assert am.depart == ABC
    assert am.cycle and am.cycle_longueur == 6
    assert am.tours == 7 and am.deplacements == 7
    assert am.issue == AB
    assert am.sequence == (ABC, AB, frozenset({"B"}), AC, frozenset({"A"}), BC, frozenset({"C"}), AB)


def test_p1_negociation_retrouve_le_compromis() -> None:
    neg = ci.bras_negociation(op.P1, V3)
    assert neg.issue == ABC and neg.gains == (3, 3, 3)
    assert neg.candidats == (ABC,)
    assert neg.cout_absent == 0


def test_p1b_le_non_votant_paie_et_l_engagement_le_voit() -> None:
    m = ci.mesurer("P1b", op.P1B, V3, op.TOUS4)
    assert m.existe == (ABC,)
    # Chez les votants seuls, A+B+C passe et coute 9 a l'absent.
    assert m.negociation_votants.issue == ABC
    assert m.negociation_votants.gains == (3, 3, 3, -9)
    assert m.negociation_votants.cout_absent == -9
    # Des engagements verifiables par tous les agents excluent l'accord.
    assert m.negociation_tous.issue == SQ
    assert m.negociation_tous.candidats == ()
    # Le proposant impartial ne regarde que les votants : il propose le paquet paye par l'absent.
    assert ci.bras_paquet(op.P1B, V3, None).issue == ABC


def test_t_aucun_accord_et_amendements_qui_tournent() -> None:
    m = ci.mesurer("T", op.T, V3)
    assert m.existe == ()
    assert m.carte_separes == SQ and m.carte_sincere == SQ and m.carte_anticipe == SQ
    # Le proposant impartial ne propose rien : tout paquet gagnant fait perdre quelqu'un.
    assert ci.bras_paquet(op.T, V3, None).issue == SQ
    # Un proposant interesse, lui, propose : A+B (1,1,-2) passe et C paie.
    assert ci.bras_paquet(op.T, V3, 0).issue == AB
    assert ci.bras_paquet(op.T, V3, 2).issue == AC
    am = ci.bras_amendements(op.T, V3)
    assert am.depart == SQ and am.cycle and am.cycle_longueur == 6
    assert m.negociation_votants.issue == SQ
    assert m.negociation_tous.issue == SQ


def test_e_extraction_et_cycle_avec_le_statu_quo() -> None:
    m = ci.mesurer("E", op.E, V3)
    assert m.existe == ()
    assert m.accessible_paquets == {AB}
    # A et B proposent l'extraction ; C et un proposant impartial ne proposent rien.
    assert ci.bras_paquet(op.E, V3, 0).issue == AB
    assert ci.bras_paquet(op.E, V3, 1).issue == AB
    assert ci.bras_paquet(op.E, V3, 2).issue == SQ
    assert ci.bras_paquet(op.E, V3, None).issue == SQ
    am = ci.bras_amendements(op.E, V3)
    assert am.depart == SQ
    assert am.issue == SQ and am.cycle and am.cycle_longueur == 3
    assert am.sequence == (SQ, AB, frozenset({"B"}), SQ)
    assert m.negociation_votants.issue == SQ


def test_p2_comptes_disjoints_et_comptes_consolides() -> None:
    for ordre in permutations([op.D, op.F]):
        m = ci.mesurer("P2", op.P2, V3, V3, op.AFFICHE_P2, list(ordre))
        assert m.existe == (DF,)
        # Comptes separes : la depense seule est affichee gagnante et passe.
        assert m.carte_separes == frozenset({op.D})
        assert m.accessible_separes == {frozenset({op.D})}
        # Comptes consolides : le votant sincere refuse, l'anticipateur fait passer D+F.
        assert m.carte_sincere == SQ
        assert m.accessible_sincere == {SQ}
        assert m.carte_anticipe == DF
        assert m.accessible_anticipe == {DF}
        assert ci.bras_paquet(op.P2, V3, None).issue == DF
        assert m.negociation_votants.issue == DF


def test_p2_amendements_stables() -> None:
    am = ci.bras_amendements(op.P2, V3)
    assert am.depart == DF and am.issue == DF
    assert not am.cycle and am.deplacements == 0 and am.tours == 3


def test_mesure_deterministe() -> None:
    assert ci.mesurer("P1", op.P1, V3) == ci.mesurer("P1", op.P1, V3)
    assert ci.mesurer("E", op.E, V3) == ci.mesurer("E", op.E, V3)


def test_tableau_affiche_le_choix_de_chaque_bras(capsys) -> None:
    ci.tableau([ci.mesurer("P1", op.P1, V3)])
    sortie = capsys.readouterr().out
    assert "existe" in sortie and "A+B+C" in sortie
    lignes = {ligne.split(":")[0].strip(): ligne for ligne in sortie.splitlines() if ":" in ligne}
    assert "[choisi]" in lignes["3 impartial"]
    assert lignes["4 amendements"].endswith("A+B")


def test_rapport_s_execute_sans_erreur(capsys) -> None:
    for titre, profil, votants, tous, affiche, ordre in (
        ("P1", op.P1, V3, None, None, None),
        ("P1b", op.P1B, V3, op.TOUS4, None, None),
        ("T", op.T, V3, None, None, None),
        ("E", op.E, V3, None, None, None),
        ("P2", op.P2, V3, V3, op.AFFICHE_P2, [op.D, op.F]),
    ):
        ci.rapport(ci.mesurer(titre, profil, votants, tous, affiche, ordre))
    assert "5b. negociation, tous engages" in capsys.readouterr().out


def test_amendements_borne_par_max_tours() -> None:
    # Un cycle est detecte bien avant le plafond sur P1 ; le plafond reste un garde-fou.
    am = ci.bras_amendements(op.P1, V3, max_tours=2)
    assert am.tours == 2 and not am.cycle
