"""Tests des réparations sans appel : noms du code, guillemets, une traduction par texte."""
import os
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import cluster_numbers as cn  # noqa: E402
import cluster_repairs as cr  # noqa: E402
import translate_clusters as tc  # noqa: E402


def test_une_fonction_renommee_reprend_son_nom_francais():
    fr = "def exercice_1(r1, r2):\n    return f'{r1} écart {r2}'  # le débit\n\nexercice_1(1, 2)"
    en = "def exercise_1(r1, r2):\n    return f'{r1} gap {r2}'  # the rate\n\nexercise_1(1, 2)"
    assert cr.restore_names(fr, en) == en.replace("exercise_1", "exercice_1")
    for other in (en.replace("(1, 2)", "(1, 3)"), en.replace("return f", "return 1, f"), "def ("):
        assert cr.restore_names(fr, other) == other  # autre chose a changé : rien à réparer, tout à signaler


def test_les_guillemets_francais_deviennent_anglais_hors_du_code_cite():
    assert cr.english_quotes("« repeat \u00a0» and `« brut »`, «\u202fsix»") == "“repeat” and `« brut »`, “six”"
    assert cr.english_quotes("« alone") == "« alone"  # rien à réparer : le contrôle le signale


def rows(*codes: tuple[str, str], printed: str = "") -> list[tuple[str, dict]]:
    return [(fr, {"source": en, "expected_output": printed}) for fr, en in codes]


def test_un_texte_traduit_ici_l_est_partout():
    fr, en = "noms = ['la Terre', 'le Soleil']\nprint('la Terre')", "noms = ['la Terre', 'the Sun']\nprint('la Terre')"
    codes = rows(("x = ['la Terre']  # é", "x = ['the Earth']  # é"), (fr, en), printed="la Terre, la Terres")
    cr.harmonize(codes)
    # Rangé ou affiché, un même texte peut différer : l'affichage attend sa propre traduction.
    assert codes[1][1]["source"] == en.replace("['la Terre'", "['the Earth'")
    assert codes[1][1]["expected_output"] == "the Earth, la Terres"
    assert tc.code_problems(*(codes[1][0], codes[1][1]["source"]), {("la Terre", False): "the Earth"}) == []


def test_la_premiere_traduction_fait_foi():
    codes = rows(*(("x = ['la clé']", f"x = ['{en}']") for en in ("la clé", "the key", "the clue")))
    cr.harmonize(codes)
    assert {row["source"] for _, row in codes} == {"x = ['the key']"}


@pytest.mark.parametrize("fr, en", [
    ("x = ['la clé']\ny = f'la clé{x}'", "x = ['the key']\ny = f'la clé{x}'"),
    ("x = ['la clé']\ny = ['la clé']", "x = ['the key']\ny = ['la clé'] + x"),
    ("x = ['la clé']\ny = ['la clé']", "x = ['the key'\ny = ['la clé']")])
def test_ce_que_la_reparation_ne_touche_pas(fr, en):
    codes = rows((fr, en))
    cr.harmonize(codes)
    assert codes[0][1]["source"] == en


@pytest.mark.parametrize("fr, en, computed", [
    ("x = ['clé']\nprint('une clé')", "x = ['key']\nprint('a key')", set()),
    ("x = ['la clé']\nprint('une clé')", "x = ['the key']\nprint('a key')", {"la clé"}),
    ("x = ['SELECT a FROM b']\nprint('une clé')", "x = ['SELECT one FROM b']\nprint('a key')", set())])
def test_une_cle_ou_un_texte_calcule_reprend_son_francais(fr, en, computed):
    codes = rows((fr, en), printed="key, the key")
    cr.harmonize(codes, computed)
    assert codes[0][1]["source"] == fr.splitlines()[0] + "\nprint('a key')"


def test_un_morceau_de_phrase_suit_sa_phrase():
    assert tc.code_problems("print(f'{a} sur {b}')\nprint(f'{a} sur {c}')", "print(f'{a} of {b}')\nprint(f'{a} on {c}')", {}) == []
    assert tc.code_problems("print('le coût', 1)\nprint('le coût ')\nprint('le coût')",
                            "print('the cost', 1)\nprint('the cost')\nprint('the cost ')", {}) == []
    assert tc.code_problems("print(f'{a} le coût moyen')\nprint(f'{b} le coût moyen')",
                            "print(f'{a} the mean cost')\nprint(f'{b} the average cost')", {})


def test_une_unite_de_duree_s_ecrit_en_minuscules():
    assert tc.steady("8 S->T") == "8 S->T" and tc.steady("8 s, 3 ms, 2 secondes") == "<t>, <t>, <t>"


def test_un_chiffre_au_pluriel_ou_une_elision_n_est_pas_une_duree():
    for text in ("even number of 1s", "b*c/3 s'annule", "incomplete conversion: 3.192754"):
        assert tc.steady(text) == text
    assert tc.steady("1 s, 0.1s, 12s, version: 3.19") == "<t>, <t>, <t>, version<t>"


def test_un_debit_mesure_peut_bouger_pas_une_vitesse_calculee():
    assert tc.steady("17.61 Mo/s, 20 tokens/s, portes/s=2.6e+08") == "<t>, <t>, portes/s=<t>"
    for computed in ("3100 bits/s", "300 m/s", "v en km/s=12", "4 it"):
        assert tc.steady(computed) == computed


def test_le_remplacement_garde_un_code_valide():
    fr = "a = ['le « é » dit']\nb = [\"le « é » dit\", 'un mot'], ['le « é » dit', 'un mot']"
    en = "a = [\"it's é\"]\nb = [\"le « é » dit\", 'a word'], ['le « é » dit', 'un mot']"
    codes = rows((fr, en))
    cr.harmonize(codes)
    assert eval(codes[0][1]["source"].splitlines()[1][4:]) == (["it's é", "a word"], ["it's é", "a word"])


def test_la_ponctuation_seule_peut_varier():
    assert tc.code_problems("print('a b', ' : ', 1)\nprint(' : ')", "print('a b', ': ', 1)\nprint(' : ')", {}) == []
    assert tc.code_problems("x = ' 2 : '", "x = ' 3 : '", {})


@pytest.mark.parametrize("fr, en", [
    ("le bloc du 19/12", "the December 19 block"), ("mercredi 9h30", "Wednesday 9:30"),
    ("au XVIIe siècle, puis au XVIIIe", "in the 17th century, then the 18th"),
    ("un modèle à 1 seuil", "a single-threshold model"), ("page 2 et 4e de couverture", "page 2 and back cover")])
def test_une_date_se_dit_autrement(fr, en):
    assert cn.number_gaps(fr, en) == ([], [])


@pytest.mark.parametrize("fr, en", [
    ("le bloc du 19/12", "the November 19 block"), ("mercredi 9h30", "Wednesday 9:45"), ("le rapport 12", "the December report"),
    ("au XVIIe siècle, puis au XVIIIe", "in the 17th century, then the 19th")])
def test_une_autre_date_reste_un_ecart(fr, en):
    assert cn.number_gaps(fr, en) != ([], [])
