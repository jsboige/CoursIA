# -*- coding: utf-8 -*-
"""La jambe compression de l'humour : ce qu'un code de surface peut dire de la chute.

Protocole scelle : ``docs/ict/ict35e-compression-humour-pre-enregistrement.md``
(issue #30657). Premier consommateur : ``ICT-35e-HumorCompression-Python``.

La these testee est celle de Schmidhuber (section 2.16, *Driven by Compression
Progress*, 2009) : une chute de blague est une description dont la longueur
conjointe est **plus courte** que la somme des longueurs des parties, grace a
une regularite partagee par le setup et la chute. Ce module rend la these
mesurable au niveau de **surface** : un code predicitif KT d'ordre 1 appris sur
le setup, evalue sur la chute.

Trois quantites par variante (``humour``, ``unfun``, ``ctrl_edit``) :

- ``fwd``  : cout de la chute sous le modele appris sur le **setup seul** ;
             c'est le residu du code en deux parties de ``ict.mdl`` (organe
             consomme, pas reimplemente) ;
- ``blank``: cout de la chute sous un modele **vide** (uniforme ``1/K``), soit
             ``log2(K)`` par transition de la chute. Il porte sur les memes
             transitions que ``fwd`` : ``two_part_code(..., split=0.0)`` tient
             tout le texte a l'ecart, setup compris, et ne convient donc pas ;
- ``retro``: cout de la chute sous un modele appris sur le **texte entier**,
             chaque transition evaluee ayant ete **retiree** de son propre
             modele (leave-one-out). Ce dernier point n'existe pas dans
             ``two_part_code``, qui ne sait pas exclure une seule occurrence :
             c'est la seule partie du code qui soit locale a ce module, et la
             raison en est ecrite ici plutot que cachee.

L'economie ``blank - fwd`` est la « regularite partagee par les parties » telle
qu'un code de surface la voit. Elle est trivialement positive pour tout texte
francais : le protocole compare donc les variantes entre elles, jamais la
valeur absolue.

Sortie de ce module : des bits, des mediaines, des comptes de signes, un null
de permutation. Aucun verdict : le verdict vit dans le carnet et dans le
protocole scelle.
"""
from __future__ import annotations

import math
import random
import re
import statistics
from typing import Any, Callable, Dict, List, Sequence

from .mdl import ALPHA, two_part_code

# --------------------------------------------------------------------------- #
#  Tokenisations declarees (alphabet fixe sur le corpus entier)
# --------------------------------------------------------------------------- #

_TOKEN_RE = re.compile(r"[a-zàâçéèêëîïôûùüÿœæ0-9]+", re.IGNORECASE)


def tokenize_words(text: str) -> List[str]:
    """Mots en minuscules : suites de lettres accentuees et de chiffres."""
    return _TOKEN_RE.findall(text.lower())


def tokenize_chars(text: str) -> List[str]:
    """Caracteres en minuscules, un symbole par caractere."""
    return list(text.lower())


UNITS: Dict[str, Callable[[str], List[str]]] = {
    "mots": tokenize_words,
    "caracteres": tokenize_chars,
}


def build_index(pairs: Sequence[dict], tokenize: Callable[[str], List[str]]) -> Dict[str, int]:
    """Alphabet declare sur le **corpus entier**, jamais sur une variante.

    L'ordre est trie pour rendre la mesure reproductible : l'ensemble des
    symboles est ce qui compte (il fixe ``K`` dans le code KT), pas leur ordre.
    """
    symbols = sorted({s for p in pairs for v in ("humour", "unfun", "ctrl_edit")
                      for s in tokenize(p[v])})
    return {s: i for i, s in enumerate(symbols)}


# --------------------------------------------------------------------------- #
#  Code predictif KT d'ordre 1, avec ou sans retrait d'une occurrence
# --------------------------------------------------------------------------- #

# La constante du prior KT est celle de l'organe (``ict.mdl.ALPHA``), jamais une
# seconde valeur : le cout ``fwd`` est son residu, et ``retro`` doit utiliser la
# meme predictive. Le carnet l'affiche dans ses sorties, pour que la valeur citee
# dans son intro provienne de l'organe et non d'une prose que rien ne releverait.
KT_ALPHA = ALPHA


def _counts(seq: Sequence[str]) -> Dict[str, Dict[str, int]]:
    """Table des transitions ``a -> b`` d'une sequence."""
    table: Dict[str, Dict[str, int]] = {}
    for a, b in zip(seq[:-1], seq[1:]):
        row = table.setdefault(a, {})
        row[b] = row.get(b, 0) + 1
    return table


def _bits(seq: Sequence[str], table: Dict[str, Dict[str, int]], start: int,
          k: int, leave_one_out: bool) -> float:
    """Bits pour coder ``seq[start:]`` sous ``table`` (KT, alpha = ``KT_ALPHA``).

    ``leave_one_out`` retire l'occurrence courante du modele avant de la coder :
    c'est la retrodiction, et non une fuite. Un compteur tombe a zero est
    supprime de la ligne, pour que la somme des effectifs reste exacte.
    """
    total = 0.0
    for i in range(max(start, 1), len(seq)):
        a, b = seq[i - 1], seq[i]
        row = table.get(a, {})
        if leave_one_out and row.get(b, 0) > 0:
            row = dict(row)
            row[b] -= 1
            if row[b] == 0:
                del row[b]
        n = sum(row.values())
        total += -math.log2((row.get(b, 0) + KT_ALPHA) / (n + KT_ALPHA * k))
    return total


# --------------------------------------------------------------------------- #
#  Mesure d'une paire, d'une variante
# --------------------------------------------------------------------------- #


def ending_bits(pair: dict, variant: str,
                tokenize: Callable[[str], List[str]],
                index: Dict[str, int]) -> Dict[str, float]:
    """Les trois couts de la **chute** de ``pair[variant]``, en bits.

    Le setup est identique dans les trois variantes et le modele ``fwd`` n'est
    appris que sur lui : le cout du setup s'annule dans toute comparaison entre
    variantes d'une meme paire. ``measure_pairs`` le verifie au lieu de le
    supposer (champ ``setup_bits``).
    """
    setup = tokenize(pair["setup"])
    full = tokenize(pair[variant])
    n_setup = len(setup)
    if n_setup >= len(full):
        raise ValueError(f"{pair['id']}/{variant}: setup non strictement plus court")
    n = len(full)
    # La demi-transition ajoutee protege la frontiere du code du biais
    # d'arrondi : floor(split * (n - 1)) vaut alors exactement n_setup - 1.
    split = (n_setup - 1 + 0.5) / (n - 1)
    fwd = two_part_code(full, split=split, states_to_index=index)
    if fwd["n_train"] != n_setup - 1:
        raise ValueError(
            f"{pair['id']}/{variant}: la frontiere du code ne tombe pas sur la "
            f"frontiere du setup ({fwd['n_train']} != {n_setup - 1})")
    retro = _bits(full, _counts(full), n_setup, len(index), leave_one_out=True)
    # Modele vide : la predictive KT d'une ligne jamais observee est l'uniforme
    # 1/K. Le cout se calcule sur les memes transitions que ``fwd`` (celles de
    # la chute), pas sur tout le texte -- ``two_part_code(..., split=0.0)`` tient
    # tout le texte a l'ecart et mesurerait donc le setup aussi.
    blank = math.log2(len(index)) * fwd["n_heldout"]
    return {
        "fwd": fwd["residual_bits"],
        "blank": blank,
        "retro": retro,
        "model": fwd["model_bits"],
        "setup_bits": fwd["model_bits"],
        "n_ending": fwd["n_heldout"],
    }


def measure_pair(pair: dict, tokenize: Callable[[str], List[str]],
                 index: Dict[str, int]) -> Dict[str, Dict[str, float]]:
    """Les trois variantes d'une paire, avec le cout du setup pour temoin."""
    return {v: ending_bits(pair, v, tokenize, index)
            for v in ("humour", "unfun", "ctrl_edit")}


def measure_pairs(pairs: Sequence[dict],
                  tokenize: Callable[[str], List[str]]) -> List[Dict[str, Any]]:
    """Mesure les 30 paires ; rend une ligne par paire, variantes indexees."""
    index = build_index(pairs, tokenize)
    rows: List[Dict[str, Any]] = []
    for p in pairs:
        row: Dict[str, Any] = {"id": p["id"], "variantes": measure_pair(p, tokenize, index)}
        rows.append(row)
    return rows


# --------------------------------------------------------------------------- #
#  Statistiques pre-enregistrees
# --------------------------------------------------------------------------- #


def differential(rows: Sequence[dict], other: str, reference: str = "humour",
                 key: str = "fwd") -> List[float]:
    """``E(other) - E(reference)`` par paire.

    Convention du protocole : ``differential(rows, "unfun")`` positif signifie
    que la chute de la blague coute **plus** que sa neutralisation, donc qu'elle
    est moins annoncee par le setup.
    """
    return [r["variantes"][other][key] - r["variantes"][reference][key] for r in rows]


def summarise(values: Sequence[float]) -> Dict[str, float]:
    """Mediane, moyenne, ecart-type de population, et comptes de signes."""
    positives = sum(1 for x in values if x > 0)
    negatives = sum(1 for x in values if x < 0)
    zeros = sum(1 for x in values if x == 0)
    return {
        "n": len(values),
        "median": statistics.median(values),
        "mean": statistics.mean(values),
        "sd": statistics.pstdev(values),
        "positive": positives,
        "negative": negatives,
        "zero": zeros,
    }


def per_symbol(rows: Sequence[dict], variant: str, key: str = "fwd") -> List[float]:
    """Cout par transition de chute : ``E / n_ending``, en bits par symbole.

    Le cout total d'une chute melange deux choses -- sa **longueur** et son
    cout **par symbole**. Ramener au symbole isole la seconde.
    """
    return [r["variantes"][variant][key] / r["variantes"][variant]["n_ending"]
            for r in rows]


def per_symbol_differential(rows: Sequence[dict], other: str,
                            reference: str = "humour", key: str = "fwd") -> List[float]:
    """``E(other)/n(other) - E(reference)/n(reference)`` par paire."""
    return [b - a for a, b in zip(per_symbol(rows, reference, key),
                                  per_symbol(rows, other, key))]


def length_differential(rows: Sequence[dict], other: str,
                        reference: str = "humour") -> List[int]:
    """``n_ending(other) - n_ending(reference)`` : difference de longueur des chutes."""
    return [r["variantes"][other]["n_ending"] - r["variantes"][reference]["n_ending"]
            for r in rows]


def pearson(x: Sequence[float], y: Sequence[float]) -> float:
    """Correlation lineaire de Pearson, sans numpy.

    Leve ``ValueError`` si l'une des deux series est constante : une
    correlation indefinie ne se remplace pas par un zero silencieux.
    """
    if len(x) != len(y):
        raise ValueError("series de longueurs differentes")
    mean_x, mean_y = statistics.mean(x), statistics.mean(y)
    var_x = sum((a - mean_x) ** 2 for a in x)
    var_y = sum((b - mean_y) ** 2 for b in y)
    if var_x == 0 or var_y == 0:
        raise ValueError("correlation indefinie : variance nulle")
    return sum((a - mean_x) * (b - mean_y) for a, b in zip(x, y)) / math.sqrt(var_x * var_y)


def permutation_test(rows: Sequence[dict], other: str, reference: str = "humour",
                     key: str = "fwd", par_symbole: bool = False,
                     n_draws: int = 4000, seed: int = 42) -> Dict[str, float]:
    """Test apparié par echange des deux etiquettes dans chaque paire.

    Sous l'hypothese nulle, l'etiquette « humour » / « autre » est arbitraire a
    l'interieur d'une paire : on echange au hasard, on recalcule la moyenne, et
    on compte la proportion de tirages aussi extreme que l'observation. Le test
    est unilateral dans le sens de l'observation (``p_value`` = masse du cote de
    l'effet observe). ``par_symbole=True`` applique le meme test au cout **par
    symbole** de chute, donc apres retrait de la longueur.
    """
    if par_symbole:
        values_reference = per_symbol(rows, reference, key)
        values_other = per_symbol(rows, other, key)
        observed = statistics.mean(b - a for a, b in zip(values_reference, values_other))
    else:
        values_reference = [r["variantes"][reference][key] for r in rows]
        values_other = [r["variantes"][other][key] for r in rows]
        observed = statistics.mean(differential(rows, other, reference, key))
    rng = random.Random(seed)
    extreme = 0
    means: List[float] = []
    for _ in range(n_draws):
        total = 0.0
        for a, b in zip(values_reference, values_other):
            if rng.random() < 0.5:
                a, b = b, a
            total += a - b
        means.append(total / len(rows))
    if observed >= 0:
        extreme = sum(1 for m in means if m >= observed)
    else:
        extreme = sum(1 for m in means if m <= observed)
    means.sort()
    return {
        "observed": observed,
        "p_value": (extreme + 1) / (n_draws + 1),
        "p05": means[int(0.05 * n_draws)],
        "p95": means[int(0.95 * n_draws) - 1],
        "n_draws": n_draws,
        "seed": seed,
    }


def median_bootstrap_ci(values: Sequence[float], n_draws: int = 10000,
                        seed: int = 7) -> Dict[str, float]:
    """Intervalle de bootstrap (2,5 % - 97,5 %) de la **mediane**.

    La distribution des ecarts est a queue lourde (quelques paires portent des
    dizaines de bits) : la mediane est la statistique robuste du protocole, et
    son intervalle se reechantillonne par paire, avec remise.
    """
    rng = random.Random(seed)
    n = len(values)
    medians = []
    for _ in range(n_draws):
        medians.append(statistics.median(values[rng.randrange(n)] for _ in range(n)))
    medians.sort()
    return {
        "median": statistics.median(values),
        "low": medians[int(0.025 * n_draws)],
        "high": medians[int(0.975 * n_draws) - 1],
        "n_draws": n_draws,
        "seed": seed,
    }


def sign_test_p(values: Sequence[float], side: str = "negative") -> Dict[str, Any]:
    """Test exact des signes, unilateral, sur les ecarts non nuls.

    ``side`` indique le sens attendu sous l'hypothese : ``"negative"`` compte
    la probabilite d'obtenir **au moins** autant d'ecarts negatifs qu'observe.
    Les ecarts exactement nuls sont exclus (ils ne portent aucun signe).
    """
    negatives = sum(1 for x in values if x < 0)
    positives = sum(1 for x in values if x > 0)
    n = negatives + positives
    if n == 0:
        return {"n_signed": 0, "negative": 0, "positive": 0, "p_value": 1.0}
    if side == "negative":
        k, p = negatives, sum(math.comb(n, i) for i in range(negatives, n + 1)) / 2 ** n
    else:
        k, p = positives, sum(math.comb(n, i) for i in range(positives, n + 1)) / 2 ** n
    return {"n_signed": n, "negative": negatives, "positive": positives,
            "counted": k, "p_value": p}


def cross_pairing(rows: Sequence[dict], other: str, reference: str = "humour",
                  key: str = "fwd") -> List[float]:
    """Appariement **croise** : ``humour_i`` contre ``other_{i+1}`` (cyclique).

    Deux textes sans rapport : le controle sert a montrer que la comparaison ne
    rend pas le meme signe pour n'importe quel couple de textes.
    """
    n = len(rows)
    return [rows[(i + 1) % n]["variantes"][other][key] - rows[i]["variantes"][reference][key]
            for i in range(n)]


def identity_control(pair: dict, tokenize: Callable[[str], List[str]],
                     index: Dict[str, int]) -> float:
    """Temoin negatif exact : la meme variante contre elle-meme.

    Doit valoir exactement ``0.0`` : c'est ce qui prouve que le zero est
    atteignable par l'instrument, donc qu'un ecart non nul est mesure et non
    fabrique par l'arrondi ou par l'etat d'adaptation du code.
    """
    a = ending_bits(pair, "humour", tokenize, index)["fwd"]
    b = ending_bits(pair, "humour", tokenize, index)["fwd"]
    return a - b


def hindsight_gain(rows: Sequence[dict], variant: str) -> List[float]:
    """``retro - fwd`` par paire : ce que le texte entier rachete a la chute."""
    return [r["variantes"][variant]["retro"] - r["variantes"][variant]["fwd"]
            for r in rows]


def hindsight_differential(rows: Sequence[dict], other: str,
                           reference: str = "humour") -> List[float]:
    """Gain de retrodiction de ``other`` moins celui de ``reference``, par paire.

    Le ``G`` du protocole est ``hindsight_differential(rows, "humour", "unfun")``
    -- gain de la blague moins celui de sa neutralisation. Il est **negatif**
    quand la blague absorbe mieux sa chute ; l'appel inverse (``"unfun"`` en
    premier) mesurerait le contraire, et le test ``G <= -1`` lirait alors la
    negation de l'hypothese.
    """
    g_other = hindsight_gain(rows, other)
    g_ref = hindsight_gain(rows, reference)
    return [a - b for a, b in zip(g_other, g_ref)]


def setup_annulation(rows: Sequence[dict]) -> float:
    """Ecart maximal du cout de modele (setup) entre variantes d'une meme paire.

    Doit valoir ``0.0`` : le setup est identique, le modele ``fwd`` n'est appris
    que sur lui, donc sa description est la meme pour les trois variantes.
    """
    worst = 0.0
    for r in rows:
        values = [v["model"] for v in r["variantes"].values()]
        worst = max(worst, max(values) - min(values))
    return worst
