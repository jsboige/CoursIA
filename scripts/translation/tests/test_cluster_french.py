"""Tests du français resté dans un carnet traduit, et des mots isolés que le code laisse traduire."""
import contextlib
import copy
import io
import os
import sys
from collections import Counter

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import cluster_french as cf  # noqa: E402
import translate_clusters as tc  # noqa: E402


def printed(cells: list[dict]) -> list[dict]:
    """Les cellules, avec ce que leur code imprime."""
    cells = copy.deepcopy(cells)
    for cell in cells:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            exec(tc.text_of(cell), {})
        cell["outputs"] = [{"output_type": "stream", "name": "stdout", "text": out.getvalue()}]
    return cells


@pytest.mark.parametrize("text", [
    "ecart x/y = ", "|H| sans RBL", "14 x +0,4 % et 6 x -1,2 %", "OUI", "PROUVE sur main", "fenêtre", "Qualité du chemin",
    "GROTH-12 — Cohomologie des faisceaux"])
def test_un_mot_francais_dans_un_texte_court_est_vu(text):
    assert cf.french_words(text)


@pytest.mark.parametrize("text", [
    "threshold of Duer et al.", "the Matérn kernel", "de Rham, du Bois-Reymond, Le Cam", "ceiling $d_1 \\le 6$", "est. time",
    "<< Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python", "a naïve étale map", "the `écart` column", "stable"])
def test_un_texte_anglais_ne_porte_pas_de_mot_francais(text):
    assert cf.french_words(text) == set()


def test_le_francais_que_la_relecture_ne_voit_pas_est_signale_puis_laisse_au_traducteur():
    src = "print('ecart :', 1)\nseuils = 2\n# sweep over seuils"
    cells = [{"id": "c", "cell_type": "code", "source": src}]
    answer, known, refused = {"c": {"source": src}}, {}, Counter()
    for _ in range(tc.REFUSALS):
        found = tc.untranslated(cells, answer, known, lambda texts: {}, frozenset(), refused)
        assert [i for i in found["c"] if "these words are French: ['ecart']" in i] and "seuils" not in str(found)
    assert tc.untranslated(cells, answer, known, lambda texts: {}, frozenset(), refused) == {}
    clean = {"c": {"source": src.replace("ecart", "gap")}}
    assert tc.untranslated(cells, clean, {}, lambda texts: {}) == {}
    short = {"id": "c", "cell_type": "code", "source": "print('2 x +5 % et 2 x -4 %', 'a b')"}  # aucun mot de trois lettres
    assert tc.texts_of(short) == ["2 x +5 % et 2 x -4 %"]


FREE = "verdict = 'oui' if 3 > 2 else 'non'\nprint(verdict)"


def test_un_mot_isole_que_le_carnet_ne_fait_qu_afficher_se_traduit():
    cells = [{"id": "c", "cell_type": "code", "source": FREE}]
    free = tc.free_words(cells, "oui")
    assert free == {"oui", "non"}  # « non » n'est pas imprimé, mais un choix ne se traduit pas à moitié
    assert tc.free_words(cells, "rien") == set()
    after = FREE.replace("'oui'", "'yes'")
    assert tc.code_problems(FREE, after, {}, free=free) == []
    assert "must stay unchanged" in tc.code_problems(FREE, after, {})[0]
    assert tc.texts_of(cells[0], free) == ["oui", "non"] and tc.texts_of(cells[0]) == []
    assert "oui" in tc.frozen_words(cells) and "oui" not in tc.frozen_words(cells, free)


@pytest.mark.parametrize("use", [
    "assert verdict == 'oui'", "n = {'oui': 1}", "n = table['oui']", "f(mode='oui')", "oui = 3",
    "f(mode='oui' if 1 else 'non')", "n = table['oui' if 1 else 'non']", "x.oui", "f(x in ('oui', 'non'))"])
def test_un_mot_qui_sert_ailleurs_de_cle_ou_de_valeur_comparee_reste(use):
    cells = [{"id": i, "cell_type": "code", "source": s} for i, s in (("c", FREE), ("d", use))]
    assert tc.free_words(cells, "oui") == set()


def test_un_mot_isole_sur_lequel_le_code_calcule_revient_au_francais():
    fr = [{"id": "c", "cell_type": "code", "source": "mots = {'a': 'chat'}\nprint(mots['a'], len(mots['a']))"}]
    en = copy.deepcopy(fr)
    en[0]["source"] = en[0]["source"].replace("chat", "kitten")
    out = [printed(c) for c in (fr, en)]
    assert tc.computed_texts(*out, {"chat"}) == {"chat"}
    assert tc.computed_texts(*out) == set()  # sans la liberté, le contrôle du code l'aurait déjà refusé


def test_un_texte_affiche_autour_d_une_adresse_se_traduit_sans_toucher_l_adresse():
    fr = "print('Voir : https://oeis.org/A014603 (nombres de Heegner)')"
    to = fr.replace("Voir :", "See:").replace("nombres de Heegner", "Heegner numbers")
    assert tc.code_problems(fr, to, {}) == []
    assert "address must stay unchanged" in tc.code_problems(fr, to.replace("oeis.org", "oeis.com"), {})[0]
    kept = "u = 'base de https://a.fr/x'"
    assert "address must stay unchanged" in tc.code_problems(kept, kept.replace("base de", "base of"), {})[0]
