"""Tests de ``ict.humor_compression`` (ICT-35e, See #30657).

Quatre familles, toutes falsifiables :

* **controles exacts** : le cout du setup s'annule entre variantes d'une meme
  paire, et le temoin d'identite vaut exactement zero. Si l'un des deux cesse
  d'etre exact, l'instrument fabrique ses ecarts et le carnet ne vaut rien.
* **reconciliation avec l'organe** : ``fwd`` est le residu de
  ``ict.mdl.two_part_code`` a la frontiere du setup, et ``blank`` vaut
  ``log2(K)`` par transition **de la chute** -- pas par transition du texte
  entier. Ces deux egalites sont verifiees, pas supposees : c'est ce qui
  autorise le carnet a dire « organe consomme ».
* **pouvoir de discrimination** : sur une paire synthetique ou la chute est
  annoncee par le setup, le differentiel est franchement positif ; sur une paire
  ou les deux variantes sont identiques, il est exactement nul.
* **leave-one-out** : la retrodiction retire bien l'occurrence courante, et non
  une autre -- une fuite rendrait le cout artificiellement plus bas.
"""

import math
import os
import sys

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from ict import humor_compression as HC  # noqa: E402
from ict.humor_pairs import build_pairs, load_corpus_dur  # noqa: E402
from ict.mdl import two_part_code  # noqa: E402


@pytest.fixture(scope="module")
def pairs():
    return build_pairs(load_corpus_dur())


@pytest.fixture(scope="module")
def rows(pairs):
    return HC.measure_pairs(pairs, HC.tokenize_words)


# --------------------------------------------------------------------------- #
#  Controles exacts
# --------------------------------------------------------------------------- #


def test_setup_cost_cancels_exactly_between_variants(rows):
    """Le setup est identique : sa description doit etre identique, a zero pres."""
    assert HC.setup_annulation(rows) == 0.0


def test_identity_control_is_exactly_zero(pairs):
    index = HC.build_index(pairs, HC.tokenize_words)
    for pair in pairs[:5]:
        assert HC.identity_control(pair, HC.tokenize_words, index) == 0.0


def test_identical_variants_give_zero_differential(pairs):
    """Temoin negatif par construction : deux variantes identiques -> ecart nul."""
    index = HC.build_index(pairs, HC.tokenize_words)
    fake = dict(pairs[0])
    fake["unfun"] = fake["humour"]
    a = HC.ending_bits(fake, "unfun", HC.tokenize_words, index)["fwd"]
    b = HC.ending_bits(fake, "humour", HC.tokenize_words, index)["fwd"]
    assert a - b == 0.0


# --------------------------------------------------------------------------- #
#  Reconciliation avec l'organe ict.mdl
# --------------------------------------------------------------------------- #


def test_forward_is_the_two_part_residual_at_the_setup_boundary(pairs):
    index = HC.build_index(pairs, HC.tokenize_words)
    for pair in pairs:
        tokenize = HC.tokenize_words
        setup = tokenize(pair["setup"])
        full = tokenize(pair["humour"])
        split = (len(setup) - 1 + 0.5) / (len(full) - 1)
        organ = two_part_code(full, split=split, states_to_index=index)
        assert organ["n_train"] == len(setup) - 1
        assert organ["residual_bits"] == pytest.approx(
            HC.ending_bits(pair, "humour", tokenize, index)["fwd"], abs=1e-12)


def test_blank_covers_the_ending_only(pairs):
    """Regression : le modele vide doit coter la chute, pas le texte entier.

    ``two_part_code(..., split=0.0)`` tient tout le texte a l'ecart ; un
    ``blank`` calcule ainsi couvrait le setup et l'economie ``blank - fwd``
    comparait des nombres de transitions differents.
    """
    index = HC.build_index(pairs, HC.tokenize_chars)
    k = len(index)
    for pair in pairs:
        got = HC.ending_bits(pair, "humour", HC.tokenize_chars, index)
        n_full = len(HC.tokenize_chars(pair["humour"]))
        n_setup = len(HC.tokenize_chars(pair["setup"]))
        assert got["n_ending"] == n_full - n_setup
        assert got["blank"] == pytest.approx(math.log2(k) * got["n_ending"], abs=1e-9)


def test_saving_is_positive_for_a_real_text(pairs):
    """Un setup francais annonce toujours un peu sa chute : ``blank - fwd > 0``."""
    index = HC.build_index(pairs, HC.tokenize_chars)
    for pair in pairs:
        got = HC.ending_bits(pair, "humour", HC.tokenize_chars, index)
        assert got["blank"] - got["fwd"] > 0.0


# --------------------------------------------------------------------------- #
#  Pouvoir de discrimination
# --------------------------------------------------------------------------- #


def _synthetic(prefix, ending_a, ending_b):
    return {"id": "synthetic", "setup": prefix,
            "humour": prefix + ending_a, "unfun": prefix + ending_b,
            "ctrl_edit": prefix + ending_a}


def test_predictable_ending_is_cheaper_than_surprising_ending():
    """Controle positif : l'instrument doit voir une chute annoncee par son setup.

    Les deux chutes font le meme nombre de mots : la comparaison ne peut pas
    etre gagnee par la longueur.
    """
    prefix = "le chat dort sur le tapis et le chien dort sur le tapis"
    pair = _synthetic(prefix, " et le chat", " zzz qqq www")
    assert len(HC.tokenize_words(pair["humour"])) == len(HC.tokenize_words(pair["unfun"]))
    index = HC.build_index([pair], HC.tokenize_words)
    hum = HC.ending_bits(pair, "humour", HC.tokenize_words, index)["fwd"]
    unf = HC.ending_bits(pair, "unfun", HC.tokenize_words, index)["fwd"]
    assert unf - hum > 0.0, "la chute repetant le vocabulaire du setup doit couter moins"


def test_differential_sign_convention(rows):
    """``differential(rows, 'unfun')`` = E(unfun) - E(humour), jamais l'inverse."""
    values = HC.differential(rows, "unfun")
    direct = [r["variantes"]["unfun"]["fwd"] - r["variantes"]["humour"]["fwd"] for r in rows]
    assert values == direct


def test_hindsight_differential_follows_the_sealed_convention():
    """Le G du protocole est gain(humour) - gain(unfun) : negatif = la blague absorbe mieux.

    Une blague dont le texte entier rachete 5 bits a sa chute, une neutralisation
    ou il n'en rachete aucun : G doit etre negatif dans ce sens, et dans lui seul.
    """
    rows = [{"variantes": {"humour": {"fwd": 10.0, "retro": 5.0},
                           "unfun": {"fwd": 10.0, "retro": 10.0}}}]
    assert HC.hindsight_differential(rows, "humour", "unfun") == [-5.0]
    assert HC.hindsight_differential(rows, "unfun", "humour") == [5.0]


# --------------------------------------------------------------------------- #
#  Leave-one-out
# --------------------------------------------------------------------------- #


def test_leave_one_out_removes_the_current_occurrence_only():
    """Une transition repetee deux fois : le LOO la laisse une fois dans le modele."""
    seq = ["a", "b", "a", "b"]
    table = HC._counts(seq)  # a->b : 2, b->a : 1
    assert table["a"]["b"] == 2
    leaky = HC._bits(seq, table, 2, k=2, leave_one_out=False)
    loo = HC._bits(seq, table, 2, k=2, leave_one_out=True)
    # sous le modele complet, a->b est certain ; sous le LOO il reste une
    # occurrence sur une, donc la probabilite n'est pas 1 et le cout monte.
    assert loo > leaky


def test_leave_one_out_never_produces_negative_counts():
    seq = ["a", "b", "b", "a"]
    table = HC._counts(seq)
    bits = HC._bits(seq, table, 1, k=2, leave_one_out=True)
    assert math.isfinite(bits) and bits > 0.0


# --------------------------------------------------------------------------- #
#  Statistiques
# --------------------------------------------------------------------------- #


def test_permutation_test_is_deterministic_and_bounded(rows):
    a = HC.permutation_test(rows, "unfun", n_draws=200, seed=7)
    b = HC.permutation_test(rows, "unfun", n_draws=200, seed=7)
    assert a == b
    assert 0.0 < a["p_value"] <= 1.0
    assert a["p05"] <= a["p95"]


def test_summarise_counts_every_value():
    s = HC.summarise([-1.0, 0.0, 2.0, 2.0])
    assert s["n"] == 4
    assert (s["positive"], s["negative"], s["zero"]) == (2, 1, 1)


def test_cross_pairing_uses_the_next_row():
    rows = [{"variantes": {"humour": {"fwd": 0.0}, "unfun": {"fwd": float(i)}}}
            for i in range(3)]
    got = HC.cross_pairing(rows, "unfun")
    assert got == [1.0, 2.0, 0.0]


# --------------------------------------------------------------------------- #
#  Longueur contre cout par symbole
# --------------------------------------------------------------------------- #


def _row(humour, unfun):
    return {"variantes": {"humour": {"fwd": humour[0], "n_ending": humour[1]},
                          "unfun": {"fwd": unfun[0], "n_ending": unfun[1]}}}


def test_per_symbol_divides_cost_by_length():
    rows = [_row((20.0, 4), (30.0, 6)), _row((9.0, 3), (3.0, 1))]
    assert HC.per_symbol(rows, "humour") == [5.0, 3.0]
    assert HC.per_symbol(rows, "unfun") == [5.0, 3.0]
    # cout total different, cout par symbole identique : tout est longueur
    assert HC.differential(rows, "unfun") == [10.0, -6.0]
    assert HC.per_symbol_differential(rows, "unfun") == [0.0, 0.0]
    assert HC.length_differential(rows, "unfun") == [2, -2]


def test_pearson_matches_closed_form_and_refuses_constant_series():
    assert HC.pearson([1.0, 2.0, 3.0], [2.0, 4.0, 6.0]) == pytest.approx(1.0)
    assert HC.pearson([1.0, 2.0, 3.0], [6.0, 4.0, 2.0]) == pytest.approx(-1.0)
    with pytest.raises(ValueError):
        HC.pearson([1.0, 2.0, 3.0], [1.0, 1.0, 1.0])
    with pytest.raises(ValueError):
        HC.pearson([1.0, 2.0], [1.0])


def test_unseen_ending_makes_the_total_a_pure_length_effect(pairs):
    """Une chute dont chaque mot est inconnu de son contexte coute ``n * log2 K``.

    Pour une paire dont les deux chutes sont dans ce cas, l'ecart total ``D``
    vaut exactement la difference de longueur fois ``log2 K`` : la mesure ne
    dit alors rien de la chute, seulement de sa longueur.
    """
    index = HC.build_index(pairs, HC.tokenize_words)
    log2k = math.log2(len(index))
    rows = HC.measure_pairs(pairs, HC.tokenize_words)
    paires_toutes_inconnues = 0
    for row in rows:
        h, u = row["variantes"]["humour"], row["variantes"]["unfun"]
        if (abs(h["fwd"] / h["n_ending"] - log2k) < 1e-9
                and abs(u["fwd"] / u["n_ending"] - log2k) < 1e-9):
            paires_toutes_inconnues += 1
            assert u["fwd"] - h["fwd"] == pytest.approx((u["n_ending"] - h["n_ending"]) * log2k)
    assert paires_toutes_inconnues > 0, "le corpus doit contenir de telles paires"


def test_permutation_test_per_symbol_removes_a_pure_length_effect():
    """Deux paires ou seul le nombre de symboles change : par symbole, p = 1."""
    rows = [_row((2.0, 1), (6.0, 3)), _row((4.0, 2), (2.0, 1)), _row((6.0, 3), (4.0, 2)),
            _row((2.0, 1), (4.0, 2))]
    total = HC.permutation_test(rows, "unfun", n_draws=400, seed=1)
    par = HC.permutation_test(rows, "unfun", par_symbole=True, n_draws=400, seed=1)
    assert total["observed"] != par["observed"]
    assert par["observed"] == pytest.approx(0.0, abs=1e-12)
    assert par["p_value"] > 0.5
