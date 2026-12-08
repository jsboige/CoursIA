# -*- coding: utf-8 -*-
"""Tests du rejeu symbolique du nombre de Godel -- volet F de #19333.

Le module `ict.godel_demonstration` rejoue la numerotation **symbolique** de
l'article *The Godel Number of a Non-Trivial Sentence* (Sheydvasser,
04/07/2026) sur la formule stricte de Tarski : la table de codage, son
inverse, la reconstruction de la formule, le nombre de Godel exact, et la
position du seuil annonce par l'article (10^212077) selon la convention de
parenthesage de la conjonction.

Trois conventions sont rejouees :

- ``"plat"`` et ``"binaire"`` : la reconstruction a partir du fragment
  textuel de l'article ; les deux couvrent le parametre libre qui subsiste,
  l'imbrication des parentheses de la conjonction ;
- ``"article"`` : la **figure finale** de l'article -- son parenthesage et
  l'ordre de ses blocs. C'est la convention dont le nombre reproduit les
  993 facteurs affiches par l'article.

Les valeurs attendues sont des **mesures** du rejeu (relevees le 2026-12-06) :
elles ne sont pas recopiees de l'article, qui ne publie que le seuil. Toute
derive du module doit faire echouer le test correspondant.
"""

from __future__ import annotations

import math

from ict.godel_demonstration import (
    CONGRUENCE,
    EGALITE,
    ENTRE,
    MESURE_REFERENCE,
    NEGATION,
    SEUIL_ARTICLE,
    chiffres_extremes,
    code_symbole,
    decode_nombre,
    decode_symbole,
    depasse_seuil_article,
    log10_nombre_godel,
    nombre_chiffres,
    nombre_godel_symbolique,
    pythagore_tarski_symboles,
    symboles_depuis_texte,
    texte_formule,
)

# Fragment de la formule donne par l'article (version finale, image) :
# "(forall x_1)...(forall x_5)(((neg A_3^2(x_1,x_2)". Le rejeu produit la
# meme typographie, ce qui permet de comparer caractere par caractere.
FRAGMENT_ARTICLE = "(∀x_1)(∀x_2)(∀x_3)(∀x_4)(∀x_5)(((¬A_3^2(x_1,x_2"

# La **figure finale** de l'article, transcrite depuis l'image de l'archive
# (G:/Mon Drive/MyIA/IA/Bibliographie IA/Pedagogie-Proves/Sheydvasser-Surviving-Proofs/
# 2026-07-04_the-godel-number-of-a-non-trivial.html). La typographie est celle
# de la figure (x1, A^2_3) ; `symboles_depuis_texte` la lit et la compare au
# rejeu symbole par symbole.
FORMULE_FIGURE = (
    "(∀x1)(∀x2)(∀x3)(∀x4)(∀x5)(((¬A^2_3(x1,x2))∧(¬A^2_3(x3,x5))∧(¬A^2_3(x4,x5))∧((∃x6)(A^3_1("
    "x6,x5,x4)∧A^4_2(x3,x4,x3,x6)∧A^4_2(x5,x4,x5,x6))))⇒(∃x7)(∃x8)(∃x9)(∃x10)(∃x11)(∃x12)(∃x1"
    "3)(∃x14)(∃x15)(∃x16)(∃x17)(∃x18)(∃x19)(∃x20)(∃x21)(∃x22)(∃x23)(∃x24)(∃x25)(∃x26)(∃x27)(∃"
    "x28)(∃x29)(∃x30)(∃x31)(∃x32)(∃x33)(∃x34)(∃x35)(∃x36)(∃x37)(∃x38)(∃x39)(∃x40)(∃x41)(∃x42)"
    "(∃x43)((¬A^2_3(x7,x10))∧(¬A^2_3(x23,x10))∧(¬A^2_3(x5,x3))∧(¬A^2_3(x25,x3))∧(¬A^2_3(x10,x"
    "23))∧(¬A^2_3(x7,x23))∧(¬A^2_3(x3,x25))∧(¬A^2_3(x5,x25))∧(¬A^2_3(x12,x15))∧(¬A^2_3(x27,x1"
    "5))∧(¬A^2_3(x4,x5))∧(¬A^2_3(x29,x5))∧(¬A^2_3(x15,x27))∧(¬A^2_3(x12,x27))∧(¬A^2_3(x5,x29)"
    ")∧(¬A^2_3(x4,x29))∧(¬A^2_3(x17,x20))∧(¬A^2_3(x31,x20))∧(¬A^2_3(x3,x4))∧(¬A^2_3(x4,x33))∧"
    "(¬A^2_3(x20,x31))∧(¬A^2_3(x17,x31))∧(¬A^2_3(x4,x33))∧(¬A^2_3(x3,x33))∧A^3_1(x17,x22,x20)"
    "∧A^4_2(x7,x10,x17,x22)∧A^4_2(x12,x15,x22,x20)∧A^4_2(x5,x3,x23,x10)∧A^4_2(x1,x2,x25,x3)∧A"
    "^3_1(x8,x7,x10)∧A^3_1(x24,x23,x10)∧A^3_1(x41,x5,x3)∧A^3_1(x26,x25,x3)∧A^4_2(x8,x10,x41,x"
    "3)∧A^4_2(x24,x10,x26,x3)∧A^4_2(x8,x24,x41,x26)∧A^3_1(x11,x10,x23)∧A^3_1(x9,x7,x23)∧A^3_1"
    "(x35,x3,x25)∧A^3_1(x42,x5,x25)∧A^4_2(x11,x23,x35,x25)∧A^4_2(x9,x23,x42,x25)∧A^4_2(x11,x9"
    ",x35,x42)∧A^4_2(x4,x5,x27,x15)∧A^4_2(x1,x2,x29,x5)∧A^3_1(x13,x12,x15)∧A^3_1(x28,x27,x15)"
    "∧A^3_1(x38,x4,x5)∧A^3_1(x30,x29,x5)∧A^4_2(x13,x15,x38,x5)∧A^4_2(x28,x15,x30,x5)∧A^4_2(x1"
    "3,x28,x38,x30)∧A^3_1(x16,x15,x27)∧A^3_1(x14,x12,x27)∧A^3_1(x43,x5,x29)∧A^3_1(x39,x4,x29)"
    "∧A^4_2(x16,x27,x43,x29)∧A^4_2(x14,x27,x39,x29)∧A^4_2(x16,x14,x43,x39)∧A^4_2(x3,x4,x31,x2"
    "0)∧A^4_2(x1,x2,x33,x4)∧A^3_1(x18,x17,x20)∧A^3_1(x32,x31,x20)∧A^3_1(x36,x3,x4)∧A^3_1(x34,"
    "x33,x4)∧A^4_2(x18,x20,x36,x4)∧A^4_2(x32,x20,x34,x4)∧A^4_2(x18,x32,x36,x34)∧A^3_1(x21,x20"
    ",x31)∧A^3_1(x19,x17,x31)∧A^3_1(x40,x4,x33)∧A^3_1(x37,x3,x33)∧A^4_2(x21,x31,x40,x33)∧A^4_"
    "2(x19,x31,x37,x33)∧A^4_2(x21,x19,x40,x37)))"
)

# Les 993 exposants affiches par l'article -- son nombre de Godel est donne
# comme un produit de puissances de nombres premiers, et l'exposant du
# r-ieme premier est le code du r-ieme symbole. La suite ci-dessous est donc
# la table de codage de l'article, lue sur l'image de l'archive.
EXPOSANTS_AFFICHES = (
    3, 15, 19, 5, 3, 15, 23, 5, 3, 15, 27, 5, 3, 15, 31, 5, 3, 15, 35, 5, 3, 3, 3, 9,
     433, 3, 19, 7, 23, 5, 5, 11, 3, 9, 433, 3, 27, 7, 35, 5, 5, 11, 3, 9, 433, 3, 31,
     7, 35, 5, 5, 11, 3, 3, 17, 39, 5, 3, 97, 3, 39, 7, 35, 7, 31, 5, 11, 577, 3, 27,
     7, 31, 7, 27, 7, 39, 5, 11, 577, 3, 35, 7, 31, 7, 35, 7, 39, 5, 5, 5, 5, 13, 3,
     17, 43, 5, 3, 17, 47, 5, 3, 17, 51, 5, 3, 17, 55, 5, 3, 17, 59, 5, 3, 17, 63, 5,
     3, 17, 67, 5, 3, 17, 71, 5, 3, 17, 75, 5, 3, 17, 79, 5, 3, 17, 83, 5, 3, 17, 87,
     5, 3, 17, 91, 5, 3, 17, 95, 5, 3, 17, 99, 5, 3, 17, 103, 5, 3, 17, 107, 5, 3, 17,
     111, 5, 3, 17, 115, 5, 3, 17, 119, 5, 3, 17, 123, 5, 3, 17, 127, 5, 3, 17, 131, 5,
     3, 17, 135, 5, 3, 17, 139, 5, 3, 17, 143, 5, 3, 17, 147, 5, 3, 17, 151, 5, 3, 17,
     155, 5, 3, 17, 159, 5, 3, 17, 163, 5, 3, 17, 167, 5, 3, 17, 171, 5, 3, 17, 175, 5,
     3, 17, 179, 5, 3, 17, 183, 5, 3, 17, 187, 5, 3, 3, 9, 433, 3, 43, 7, 55, 5, 5, 11,
     3, 9, 433, 3, 107, 7, 55, 5, 5, 11, 3, 9, 433, 3, 35, 7, 27, 5, 5, 11, 3, 9, 433,
     3, 115, 7, 27, 5, 5, 11, 3, 9, 433, 3, 55, 7, 107, 5, 5, 11, 3, 9, 433, 3, 43, 7,
     107, 5, 5, 11, 3, 9, 433, 3, 27, 7, 115, 5, 5, 11, 3, 9, 433, 3, 35, 7, 115, 5, 5,
     11, 3, 9, 433, 3, 63, 7, 75, 5, 5, 11, 3, 9, 433, 3, 123, 7, 75, 5, 5, 11, 3, 9,
     433, 3, 31, 7, 35, 5, 5, 11, 3, 9, 433, 3, 131, 7, 35, 5, 5, 11, 3, 9, 433, 3, 75,
     7, 123, 5, 5, 11, 3, 9, 433, 3, 63, 7, 123, 5, 5, 11, 3, 9, 433, 3, 35, 7, 131, 5,
     5, 11, 3, 9, 433, 3, 31, 7, 131, 5, 5, 11, 3, 9, 433, 3, 83, 7, 95, 5, 5, 11, 3,
     9, 433, 3, 139, 7, 95, 5, 5, 11, 3, 9, 433, 3, 27, 7, 31, 5, 5, 11, 3, 9, 433, 3,
     31, 7, 147, 5, 5, 11, 3, 9, 433, 3, 95, 7, 139, 5, 5, 11, 3, 9, 433, 3, 83, 7,
     139, 5, 5, 11, 3, 9, 433, 3, 31, 7, 147, 5, 5, 11, 3, 9, 433, 3, 27, 7, 147, 5, 5,
     11, 97, 3, 83, 7, 103, 7, 95, 5, 11, 577, 3, 43, 7, 55, 7, 83, 7, 103, 5, 11, 577,
     3, 63, 7, 75, 7, 103, 7, 95, 5, 11, 577, 3, 35, 7, 27, 7, 107, 7, 55, 5, 11, 577,
     3, 19, 7, 23, 7, 115, 7, 27, 5, 11, 97, 3, 47, 7, 43, 7, 55, 5, 11, 97, 3, 111, 7,
     107, 7, 55, 5, 11, 97, 3, 179, 7, 35, 7, 27, 5, 11, 97, 3, 119, 7, 115, 7, 27, 5,
     11, 577, 3, 47, 7, 55, 7, 179, 7, 27, 5, 11, 577, 3, 111, 7, 55, 7, 119, 7, 27, 5,
     11, 577, 3, 47, 7, 111, 7, 179, 7, 119, 5, 11, 97, 3, 59, 7, 55, 7, 107, 5, 11,
     97, 3, 51, 7, 43, 7, 107, 5, 11, 97, 3, 155, 7, 27, 7, 115, 5, 11, 97, 3, 183, 7,
     35, 7, 115, 5, 11, 577, 3, 59, 7, 107, 7, 155, 7, 115, 5, 11, 577, 3, 51, 7, 107,
     7, 183, 7, 115, 5, 11, 577, 3, 59, 7, 51, 7, 155, 7, 183, 5, 11, 577, 3, 31, 7,
     35, 7, 123, 7, 75, 5, 11, 577, 3, 19, 7, 23, 7, 131, 7, 35, 5, 11, 97, 3, 67, 7,
     63, 7, 75, 5, 11, 97, 3, 127, 7, 123, 7, 75, 5, 11, 97, 3, 167, 7, 31, 7, 35, 5,
     11, 97, 3, 135, 7, 131, 7, 35, 5, 11, 577, 3, 67, 7, 75, 7, 167, 7, 35, 5, 11,
     577, 3, 127, 7, 75, 7, 135, 7, 35, 5, 11, 577, 3, 67, 7, 127, 7, 167, 7, 135, 5,
     11, 97, 3, 79, 7, 75, 7, 123, 5, 11, 97, 3, 71, 7, 63, 7, 123, 5, 11, 97, 3, 187,
     7, 35, 7, 131, 5, 11, 97, 3, 171, 7, 31, 7, 131, 5, 11, 577, 3, 79, 7, 123, 7,
     187, 7, 131, 5, 11, 577, 3, 71, 7, 123, 7, 171, 7, 131, 5, 11, 577, 3, 79, 7, 71,
     7, 187, 7, 171, 5, 11, 577, 3, 27, 7, 31, 7, 139, 7, 95, 5, 11, 577, 3, 19, 7, 23,
     7, 147, 7, 31, 5, 11, 97, 3, 87, 7, 83, 7, 95, 5, 11, 97, 3, 143, 7, 139, 7, 95,
     5, 11, 97, 3, 159, 7, 27, 7, 31, 5, 11, 97, 3, 151, 7, 147, 7, 31, 5, 11, 577, 3,
     87, 7, 95, 7, 159, 7, 31, 5, 11, 577, 3, 143, 7, 95, 7, 151, 7, 31, 5, 11, 577, 3,
     87, 7, 143, 7, 159, 7, 151, 5, 11, 97, 3, 99, 7, 95, 7, 139, 5, 11, 97, 3, 91, 7,
     83, 7, 139, 5, 11, 97, 3, 175, 7, 31, 7, 147, 5, 11, 97, 3, 163, 7, 27, 7, 147, 5,
     11, 577, 3, 99, 7, 139, 7, 175, 7, 147, 5, 11, 577, 3, 91, 7, 139, 7, 163, 7, 147,
     5, 11, 577, 3, 99, 7, 91, 7, 175, 7, 163, 5, 5, 5,
)

_MESURES: dict = {}


def _plate() -> list:
    return pythagore_tarski_symboles("plat")


def _article() -> list:
    return pythagore_tarski_symboles("article")


def _mesure(convention: str):
    """(symboles, nombre) d'une convention -- calcule une seule fois."""
    if convention not in _MESURES:
        symboles = pythagore_tarski_symboles(convention)
        _MESURES[convention] = (symboles, nombre_godel_symbolique(symboles))
    return _MESURES[convention]


def test_table_de_codage_de_l_article():
    """Les codes de base sont ceux ecrits dans l'article."""
    assert code_symbole(("ponctuation", "(")) == 3
    assert code_symbole(("ponctuation", ")")) == 5
    assert code_symbole(("ponctuation", ",")) == 7
    assert code_symbole(NEGATION) == 9
    assert code_symbole(("connecteur", "∧")) == 11
    assert code_symbole(("connecteur", "⇒")) == 13
    assert code_symbole(("connecteur", "∀")) == 15
    assert code_symbole(("connecteur", "∃")) == 17
    # g(x_k) = 15 + 4k
    assert code_symbole(("variable", 1)) == 19
    assert code_symbole(("variable", 43)) == 15 + 4 * 43
    # g(A^n_k) = 1 + 4 * 2^n * 3^k ; les predicats standardises de
    # l'article sont B3 -> A^3_1, C4 -> A^4_2, = -> A^2_3.
    assert code_symbole(EGALITE) == 1 + 4 * 2 ** 2 * 3 ** 3
    assert code_symbole(ENTRE) == 1 + 4 * 2 ** 3 * 3 ** 1
    assert code_symbole(CONGRUENCE) == 1 + 4 * 2 ** 4 * 3 ** 2


def test_decodage_est_l_inverse_du_codage():
    """decode_symbole(decode(code)) rend le symbole, sur tous les symboles employes."""
    for symbole in set(_plate()) | set(_article()):
        code = code_symbole(symbole)
        assert decode_symbole(code) == symbole, symbole


def test_prefixe_conforme_a_l_article():
    """Le rejeu reproduce le fragment de la formule donne par l'article."""
    texte = texte_formule(_plate())
    assert texte.startswith(FRAGMENT_ARTICLE)
    # L'article renomme les variables x_1 ... x_43 "simplement dans l'ordre
    # ou elles apparaissent" : le rejeu n'introduit donc aucune variable
    # hors de ce rang.
    rangs = [symbole[1] for symbole in _plate() if symbole[0] == "variable"]
    assert min(rangs) == 1 and max(rangs) == 43
    assert len(set(rangs)) == 43


def test_injectivite_sur_les_symboles_employes():
    """Aucun code n'est partage par deux symboles employes par la formule."""
    for convention in ("plat", "article"):
        employes = set(pythagore_tarski_symboles(convention))
        codes = {code_symbole(symbole) for symbole in employes}
        assert len(codes) == len(employes), convention


def test_collision_hors_langage_de_l_article():
    """Temoin negatif : la table n'est pas injective sur tous les predicats.

    Le predicat A^1_0 a pour code 1 + 4 * 2 * 1 = 9, qui est aussi celui de la
    negation ; A^0_1 a pour code 13, celui de l'implication. Le langage de
    l'article n'emploie que A^2_3, A^3_1 et A^4_2 (codes 433, 97, 577), tous
    superieurs a 17 : la collision est hors du langage employe, mais elle
    est reelle et l'article annonce l'injectivite de son schema.
    """
    assert code_symbole(("predicat", 1, 0)) == 9 == code_symbole(NEGATION)
    assert code_symbole(("predicat", 0, 1)) == 13 == code_symbole(("connecteur", "⇒"))
    assert decode_symbole(9) == ("connecteur", "¬")


def test_nombres_de_reference():
    """Mesures de reference du rejeu (relevees le 2026-12-06)."""
    for convention, attendu in MESURE_REFERENCE.items():
        symboles, nombre = _mesure(convention)
        assert len(symboles) == attendu["symboles"], convention
        assert nombre_chiffres(nombre) == attendu["chiffres"], convention
        tete, queue = chiffres_extremes(nombre)
        assert tete == attendu["tete"], convention
        assert queue == attendu["queue"], convention


def test_compte_de_chiffres_par_deux_methodes():
    """Le compte exact (Decimal) et la somme des log10 concordent."""
    for convention in ("plat", "binaire", "article"):
        symboles, nombre = _mesure(convention)
        exact = nombre_chiffres(nombre)
        par_logs = math.floor(log10_nombre_godel(symboles)) + 1
        assert exact == par_logs, convention


def test_prefixe_par_le_log_et_par_le_decimal():
    """Les premiers chiffres sont lus par deux methodes independantes.

    La methode Decimal tronque a 12 chiffres significatifs ; la methode par
    les logs passe par la mantisse de 10^{log10(N)}. On compare les 9
    premiers chiffres, la marge de la methode par logs (erreur absolue de
    l'ordre de 1e-12 sur log10(N)) le permettant.
    """
    for convention in ("plat", "binaire", "article"):
        symboles, nombre = _mesure(convention)
        tete_decimal, _ = chiffres_extremes(nombre)
        log10_nombre = log10_nombre_godel(symboles)
        mantisse = 10 ** (log10_nombre - math.floor(log10_nombre))
        tete_logs = f"{int(mantisse * 10 ** 8):09d}"
        assert tete_decimal[:9] == tete_logs, convention


def test_aller_retour_par_factorisation():
    """La factorisation redonne la formule (prefixe de 300 symboles).

    Le rejeu complet (991 symboles) demande un decodage de l'ordre de la
    seconde ; le prefixe suffit a prouver l'inverse de la table sans
    ralentir la suite de tests.
    """
    symboles = _plate()[:300]
    nombre = nombre_godel_symbolique(symboles)
    assert decode_nombre(nombre) == symboles


def test_nombre_de_godel_pair_et_cible():
    """Un nombre de Godel d'expression est pair ; g(s_1) est au moins 3."""
    nombre = nombre_godel_symbolique(_plate()[:10])
    assert nombre % 2 == 0
    # g("(") = 3, donc le premier facteur est 2^3 = 8.
    assert nombre % 8 == 0


def test_petits_nombres_verifiables_a_la_main():
    """Trois cas que l'on peut recalculer sans machine."""
    # g("(") = 3, donc N = 2^3 = 8.
    assert nombre_godel_symbolique([("ponctuation", "(")]) == 8
    # g(x_1) = 15 + 4 = 19, donc N = 2^19.
    assert nombre_godel_symbolique([("variable", 1)]) == 2 ** 19
    # g(")") = 5 puis g(x_1) = 19, donc N = 2^5 * 3^19.
    assert (
        nombre_godel_symbolique([("ponctuation", ")"), ("variable", 1)])
        == 2 ** 5 * 3 ** 19
    )


def test_seuil_annonce_par_l_article():
    """Le seuil de l'article (10^212077) separe les conventions.

    La convention "plat" -- celle du fragment textuel de l'article -- ne
    l'atteint pas ; la convention "binaire" le depasse de 4218 chiffres. La
    figure de l'article l'atteint d'exactement un chiffre.
    """
    plate = _mesure("plat")[1]
    binaire = _mesure("binaire")[1]
    figure = _mesure("article")[1]
    assert depasse_seuil_article(plate) is False
    assert depasse_seuil_article(binaire) is True
    assert depasse_seuil_article(figure) is True
    assert nombre_chiffres(plate) <= SEUIL_ARTICLE < nombre_chiffres(binaire)
    assert nombre_chiffres(figure) == SEUIL_ARTICLE + 1


def test_figure_de_l_article_rejouee_symbole_par_symbole():
    """La convention "article" reproduit la figure finale de l'article.

    La figure est lue par `symboles_depuis_texte` -- qui accepte la
    typographie de la figure (x1, A^2_3) comme celle du rejeu (x_1, A_3^2) --
    puis comparee symbole par symbole a la reconstruction.
    """
    lus = symboles_depuis_texte(FORMULE_FIGURE)
    assert len(lus) == 993
    assert lus == _article()


def test_lecture_du_texte_par_le_rejeu():
    """Aller-retour : le texte du rejeu se relit comme la figure."""
    for convention in ("plat", "article"):
        symboles = pythagore_tarski_symboles(convention)
        relus = symboles_depuis_texte(texte_formule(symboles))
        assert relus == symboles, convention


def test_factorisation_affichee_par_l_article():
    """Le rejeu reproduit les 993 facteurs affiches par l'article.

    L'article donne son nombre de Godel comme un produit de puissances de
    nombres premiers : l'exposant du r-ieme premier est le code du r-ieme
    symbole. La suite des 993 exposants affiches -- lue sur l'image de
    l'archive -- est donc la table de codage de l'article appliquee a la
    formule finale, et le rejeu doit la reproduire exactement.
    """
    codes = [code_symbole(symbole) for symbole in _article()]
    assert len(codes) == len(EXPOSANTS_AFFICHES) == 993
    assert codes == list(EXPOSANTS_AFFICHES)
    # Les codes utilises par la formule : ponctuation, connecteurs,
    # variables (15 + 4k) et les trois predicats standardises.
    assert set(EXPOSANTS_AFFICHES) == set(
        {3, 5, 7, 9, 11, 13, 15, 17, 97, 433, 577}
        | {15 + 4 * k for k in range(1, 44)}
    )
