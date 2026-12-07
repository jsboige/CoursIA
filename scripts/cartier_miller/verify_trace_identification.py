#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""
Verifie l'identification de la trace de Frobenius de la courbe d'invariant
j = 1728 avec les quantites binomiales du manuscrit Cartier-Miller (pin
d'amont ``37a9b72``), sur les 43 premiers ``= 1 (mod 4)`` du ground truth P1+.

Ce que ce script mesure, et ce qu'il ne mesure pas
--------------------------------------------------
Le manuscrit (§7 du PDF archive) etablit une application « point de quart »
sur la courbe d'invariant ``j = 1728``, dont l'identite centrale est :

- (37) congruence de Gauss, avec ``p = u^2 + q^2`` et la coordonnee impaire
  normalisee par ``u = 1 (mod 4)`` :
  ``C(2n,n) = 2u (mod p)`` et ``a_n = 2u 8^-n (mod p)``, pour
  ``n = (p-1)/4`` ;
- une phrase de prose qui en tire la description operationnelle :
  « The trace is the unique even integer in the Hasse interval with residue
  a_n », avec la recette explicite « si le residu minimal ``a_n`` est pair,
  la trace vaut ``a_n``, sinon elle vaut ``a_n - p`` ».

Ce script confronte ces deux enonces a une **execution** :

- la trace de Frobenius ``tau_p`` de ``E : y^2 = x^3 + x`` sur ``F_p`` est
  calculee par **comptage de points** (methode independante de toute
  preparation de Cornacchia), et recoupee par la **somme de caracteres**
  ``tau_p = -sum_x chi(x^3 + x)`` ;
- la coordonnee de Gauss ``u`` est recalculee par sommation de deux
  carres, avec la normalisation ``u = 1 (mod 4)`` (signe porte par ``u``) ;
- ``C(2n,n)`` et ``a_n = C(2n,n) 8^-n`` sont recalcules par ``math.comb`` ;
- ``a_n`` est recoupe avec la recurrence vendoriee de la brique P3
  (``generate_p1_plus_truth.prefix_values``), pour que les deux briques ne
  puissent pas diverger silencieusement.

Ce que ce script mesure : si les congruences (37) tiennent a l'execution, si
la trace est bien l'entier ``2u``, et si la phrase de prose du manuscrit
(decrite comme un enonce) est exacte. Ce qu'il ne mesure pas : une preuve.
La brique formelle reste un livrable Lean, pour laquelle ce fichier ne peut
servir que d'**oracle numerique independant** (garde permanente du P2 §3).

Portee honnete sur le resultat
------------------------------
La phrase de prose **n'est pas exacte** sur la classe testee. Le script ne
la valide pas, il la **refute** en exposant les premiers qui la contredisent
et en exhibant l'enonce corrige qui, lui, tient partout.

La refutation n'est pas une impression : elle a une forme. Comme la trace
vaut ``2u`` exactement et que (37) donne ``a_n = 2u 8^-n (mod p)``, on a

    tau = a_n 8^n  (mod p),

donc ``a_n`` a le meme residu que la trace **si et seulement si**
``8^n = 1 (mod p)``. La phrase du manuscrit est donc vraie exactement sur
les premiers ou ``8^n = 1 (mod p)``, et fausse partout ailleurs. Le script
verifie cette equivalence par le **comptage** (les deux populations sont
egales), et ne la postule pas.

L'enonce corrige, lui, tient partout : la trace est l'unique entier **pair**
de l'intervalle de Hasse de residu ``C(2n,n)`` — la premiere moitie de (37) —
comme l'annonce le manuscrit pour toute courbe de ``j = 1728`` a 2-torsion
rationnelle non nulle. La qualite « pair » n'est pas decorative : l'intervalle
de Hasse peut contenir **deux** representants d'une meme classe (``p = 13`` :
``-6`` et ``7`` pour la classe de ``7``), dont un seul est pair ; et il en
contient **moins** que le nombre de classes a partir de ``p = 29`` (``p = 29`` :
21 entiers pour 29 classes, soit 8 classes absentes de l'intervalle), si bien
qu'une classe donnee peut ne pas le rencontrer du tout.

Le statut du manuscrit (preprint non refere, assiste IA) reste ce qu'il est :
cette brique ne change pas sa nature, elle mesure une phrase.

Controles
---------
Un instrument qui ne peut pas echouer ne mesure rien. Quatre controles
negatifs doivent diverger au moins une fois, sinon le script sort en code 2 :

- ``NC1`` — traiter ``y^2 = x^3 - x`` comme le modele canonique ;
- ``NC2`` — inverser le signe de l'exposant : ``a_n = tau 8^{+n}`` ;
- ``NC3`` — evaluer la regle corrigee contre la trace de la **mauvaise
  courbe** ;
- ``NC4`` — evaluer la regle corrigee avec le representant **minimal non
  negatif** au lieu du representant de l'intervalle de Hasse.

S'y ajoutent un controle positif (le cas chiffre du manuscrit, ``p = 97``)
et un controle de coherence inter-briques (``a_n`` contre la recurrence P3).

Usage::

    python scripts/cartier_miller/verify_trace_identification.py
    python scripts/cartier_miller/verify_trace_identification.py --json-out /tmp/x.json
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timezone
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from generate_p1_plus_truth import list_92, prefix_values  # noqa: E402

# Cas chiffre du manuscrit (§7, PDF archive, pin 37a9b72) : lu, non recalcule.
PAPER_EXAMPLE = {"p": 97, "n": 24, "a_n": 79, "B_n": 33, "U_p_n": 43}

# La trace mesuree de y^2 = x^3 + x a p = 97 vaut 18 (compte de points) ;
# C(48,24) = 18 (mod 97) par (37), et la recette de prose du manuscrit
# rend -18 : c'est le contre-exemple le plus visible, au premier meme du
# manuscrit.
PAPER_EXAMPLE_TRACE = 18

DEFAULT_JSON_OUT = (
    Path(__file__).resolve().parent / "example_results" / "p4_trace_identification.json"
)


def _fail(failures: list, identity: str, p: int, detail: str) -> None:
    """Consigne un echec ; n'en garde que les premiers pour le rapport."""
    if len(failures) < 50:
        failures.append({"identity": identity, "p": p, "detail": detail})


def quadratic_residues(p: int) -> set:
    """Les residus quadratiques de F_p (0 exclu)."""
    return {t * t % p for t in range(1, p)}


def frobenius_trace_by_counting(p: int, a: int = 1) -> int:
    """Trace de Frobenius de ``y^2 = x^3 + a x`` par comptage de points.

    ``#E(F_p) = 1 + sum_x #{y : y^2 = x^3 + a x}`` (le point a l'infini
    compte pour 1), et ``tau_p = p + 1 - #E(F_p)``.
    """
    squares = quadratic_residues(p)
    affine = 0
    for x in range(p):
        rhs = (x**3 + a * x) % p
        if rhs == 0:
            affine += 1
        elif rhs in squares:
            affine += 2
    return p + 1 - (affine + 1)


def frobenius_trace_by_character_sum(p: int, a: int = 1) -> int:
    """Trace de Frobenius par la somme de caracteres : ``tau = -sum_x chi(x^3+a x)``."""
    total = 0
    for x in range(p):
        value = (x**3 + a * x) % p
        if value == 0:
            continue
        total += 1 if pow(value, (p - 1) // 2, p) == 1 else -1
    return -total


def gauss_coordinate(p: int) -> tuple:
    """``(u, q)`` tels que ``p = u^2 + q^2``, ``q`` pair, ``u`` impair, ``u = 1 (mod 4)``.

    Le signe de ``u`` porte la normalisation du manuscrit ; ``u`` peut donc
    etre negatif.
    """
    for q in range(2, isqrt(p) + 1, 2):
        rest = p - q * q
        if rest < 0:
            break
        u = isqrt(rest)
        if u * u != rest or u % 2 == 0:
            continue
        for candidate in (u, -u):
            if candidate % 4 == 1:
                return candidate, q
    raise ValueError(f"pas de representation p = u^2 + q^2 pour p = {p}")


def hasse_representative(residue: int, p: int) -> int:
    """Le representant du residu de plus petite valeur absolue dans l'intervalle de Hasse.

    L'intervalle de Hasse est ``[-2 sqrt(p), 2 sqrt(p)]`` ; ses entiers sont
    exactement ``[-isqrt(4p), +isqrt(4p)]``, car ``isqrt(4p) = floor(2 sqrt(p))``
    — un calcul entier, sans flottant.

    Une classe de residu peut avoir **deux** representants dans cet intervalle
    (``p = 13`` : la classe de ``7`` contient ``-6`` et ``7``), ou **aucun**
    (``p = 29`` : l'intervalle ne contient que 21 entiers pour 29 classes).
    Le representant de l'intervalle de Hasse est celui de **plus petite valeur
    absolue** ; s'il n'y en a pas, la classe ne rencontre pas l'intervalle et
    la fonction le dit.

    La fonction ne filtre pas la parite — c'est l'appelant qui la verifie.
    """
    limit = isqrt(4 * p)
    best = None
    for k in range(-limit, limit + 1):
        if k % p == residue % p and (best is None or abs(k) < abs(best)):
            best = k
    if best is None:
        raise ValueError(f"pas de representant dans l'intervalle de Hasse pour p = {p}")
    return best


def minimal_nonnegative_representative(residue: int, p: int) -> int:
    """Le representant minimal non negatif d'une classe de residu.

    Variante employee par le controle negatif ``NC4``, qui evalue l'enonce
    corrige avec ce representant au lieu de celui de l'intervalle de Hasse.
    """
    return residue % p


def manuscript_recipe(residue: int, p: int) -> int:
    """La recette de prose du manuscrit, appliquee telle quelle.

    « If ``a_n`` in {0,...,p-1} is its least nonnegative residue, it is
    ``a_n`` when that residue is even, and ``a_n - p`` otherwise. »
    """
    least = residue % p
    return least if least % 2 == 0 else least - p


def check_prime(p: int) -> dict:
    """Teste (37), la phrase de prose et l'enonce corrige sur un premier."""
    n = (p - 1) // 4
    u, q = gauss_coordinate(p)
    trace = frobenius_trace_by_counting(p, 1)
    trace_sum = frobenius_trace_by_character_sum(p, 1)
    trace_minus = frobenius_trace_by_counting(p, -1)

    inv8 = pow(8, p - 2, p)
    choose = comb(2 * n, n) % p
    a_n = choose * pow(inv8, n, p) % p
    eight_to_n = pow(8, n, p)

    counters = {
        "cross_sum": 0,
        "hasse_even": 0,
        "cm_trace": 0,
        "eq37_choose": 0,
        "eq37_an": 0,
        "a_n_matches_p3": 0,
        "corrected_rule": 0,
        "manuscript_recipe": 0,
        "eight_to_n_is_one": 0,
        "ms_object_exists": 0,
        "nc1": 0,
        "nc2": 0,
        "nc3": 0,
        "nc4": 0,
        "paper_example": 0,
    }
    failures: list = []

    # Recoupement des deux methodes de trace : compte de points vs somme de caracteres.
    if trace == trace_sum:
        counters["cross_sum"] += 1
    else:
        _fail(failures, "cross_sum", p, f"compte={trace} caracteres={trace_sum}")

    # Hasse : |tau| <= 2 sqrt(p), et trace paire (2-torsion rationnelle non nulle).
    if trace * trace <= 4 * p and trace % 2 == 0:
        counters["hasse_even"] += 1
    else:
        _fail(failures, "hasse_even", p, f"tau={trace}")

    # La trace est-elle exactement la coordonnee de Gauss 2u ? (convention u = 1 mod 4)
    if trace == 2 * u:
        counters["cm_trace"] += 1
    else:
        _fail(failures, "cm_trace", p, f"tau={trace} 2u={2 * u}")

    # (37) premiere moitie : C(2n,n) = 2u (mod p).
    if choose % p == (2 * u) % p:
        counters["eq37_choose"] += 1
    else:
        _fail(failures, "eq37_choose", p, f"C={choose} 2u={2 * u}")

    # (37) seconde moitie : a_n = 2u 8^-n (mod p).
    if a_n % p == (2 * u) * pow(inv8, n, p) % p:
        counters["eq37_an"] += 1
    else:
        _fail(failures, "eq37_an", p, f"a_n={a_n}")

    # Coherence inter-briques : a_n recalculee == a_n de la recurrence P3.
    p3_a = prefix_values(p)[n]["a"]
    if a_n == p3_a:
        counters["a_n_matches_p3"] += 1
    else:
        _fail(failures, "a_n_matches_p3", p, f"a_n={a_n} p3={p3_a}")

    # Enonce CORRIGE : la trace est l'unique entier de l'intervalle de Hasse
    # de residu C(2n,n), et cet entier est pair.
    corrected_candidate = hasse_representative(choose, p)
    if trace == corrected_candidate and corrected_candidate % 2 == 0:
        counters["corrected_rule"] += 1
    else:
        _fail(
            failures,
            "corrected_rule",
            p,
            f"tau={trace} candidat={corrected_candidate}",
        )

    # Phrase de prose du manuscrit : l'objet « entier pair de l'intervalle de
    # Hasse de residu a_n » existe-il ? Et la recette donne-t-elle la trace ?
    ms_object = hasse_representative(a_n, p)
    ms_candidate = manuscript_recipe(a_n, p)
    if ms_object % 2 == 0:
        counters["ms_object_exists"] += 1
    if trace == ms_candidate:
        counters["manuscript_recipe"] += 1

    # 8^n = 1 (mod p) : la condition d'equivalence annoncee dans le docstring.
    if eight_to_n == 1:
        counters["eight_to_n_is_one"] += 1

    # Controles negatifs : chacun doit diverger au moins une fois.
    if trace_minus == 2 * u:
        counters["nc1"] += 1
    if (2 * u) * pow(inv8, n, p) % p == 2 * u * pow(pow(inv8, p - 2, p), n, p) % p:
        counters["nc2"] += 1
    if trace_minus == corrected_candidate:
        counters["nc3"] += 1
    if trace == minimal_nonnegative_representative(choose, p):
        counters["nc4"] += 1

    # Controle positif : le cas chiffre du manuscrit.
    if p == PAPER_EXAMPLE["p"]:
        if (
            a_n == PAPER_EXAMPLE["a_n"]
            and trace == PAPER_EXAMPLE_TRACE
            and choose == PAPER_EXAMPLE_TRACE
        ):
            counters["paper_example"] += 1
        else:
            _fail(failures, "paper_example", p, f"a_n={a_n} trace={trace} C={choose}")

    return {
        "p": p,
        "n": n,
        "u": u,
        "q": q,
        "trace": trace,
        "trace_other_model": trace_minus,
        "choose": choose,
        "a_n": a_n,
        "eight_to_n": eight_to_n,
        "manuscript_candidate": ms_candidate,
        "manuscript_hasse_object": ms_object,
        "corrected_candidate": corrected_candidate,
        "counters": counters,
        "failures": failures,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[1] if __doc__ else ""
    )
    parser.add_argument("--json-out", type=Path, default=DEFAULT_JSON_OUT)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args()

    primes = [p for p in list_92() if p % 4 == 1 and p >= 13]
    rows = []
    failures: list = []
    totals: dict = {}
    for p in primes:
        row = check_prime(p)
        rows.append(row)
        failures.extend(row["failures"])
        for key, value in row["counters"].items():
            totals[key] = totals.get(key, 0) + value

    total = len(primes)

    # L'instrument doit discriminer : chaque controle negatif doit diverger.
    discriminates = all(totals[name] < total for name in ("nc1", "nc2", "nc3", "nc4"))

    # L'equivalence annoncee (phrase vraie ssi 8^n = 1) doit etre verifiee par
    # le comptage, pas postulee.
    equivalence_holds = totals["manuscript_recipe"] == totals["eight_to_n_is_one"]

    # La refutation n'est pas vacante : la phrase doit echouer quelque part.
    refutation_non_vacante = totals["manuscript_recipe"] < total

    status = (
        "passed"
        if not failures and discriminates and equivalence_holds and refutation_non_vacante
        else "failed"
    )
    report = {
        "pin": "37a9b727dfd5034af0b8aa8185246d58008b9e5c",
        "generated_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "primes_tested": total,
        "primes": primes,
        "totals": totals,
        "manuscript_recipe_holds": totals["manuscript_recipe"],
        "manuscript_recipe_fails": total - totals["manuscript_recipe"],
        "eight_to_n_is_one": totals["eight_to_n_is_one"],
        "equivalence_measured": equivalence_holds,
        "corrected_rule_holds": totals["corrected_rule"],
        "failures": failures,
        "instrument_discriminates": discriminates,
        "refutation_non_vacante": refutation_non_vacante,
        "rows": rows,
        "status": status,
        "scope": (
            "Verifie que l'execution exhibe (37) et refute la phrase de prose "
            "du manuscrit sur les 43 premiers 1 (mod 4) du ground truth P1+. "
            "Ne prouve rien : la brique formelle reste un livrable Lean. "
            "Oracle numerique independant, jamais preuve."
        ),
    }

    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(
        json.dumps(report, indent=2, ensure_ascii=True) + "\n", encoding="utf-8"
    )

    if not args.quiet:
        print(f"# primes testes : {total}")
        print(f"# (37) C(2n,n) = 2u       : {totals['eq37_choose']}/{total}")
        print(f"# (37) a_n = 2u 8^-n      : {totals['eq37_an']}/{total}")
        print(f"# trace = 2u (CM)        : {totals['cm_trace']}/{total}")
        print(f"# trace paire, Hasse     : {totals['hasse_even']}/{total}")
        print(f"# a_n coherent avec P3   : {totals['a_n_matches_p3']}/{total}")
        print(f"# enonce CORRIGE (C)     : {totals['corrected_rule']}/{total}")
        print(f"# recette du manuscrit   : {totals['manuscript_recipe']}/{total}")
        print(f"# 8^n = 1 (mod p)        : {totals['eight_to_n_is_one']}/{total}")
        print(f"# objet pair existe      : {totals['ms_object_exists']}/{total}")
        print(f"# controles negatifs    : nc1={totals['nc1']} nc2={totals['nc2']} "
              f"nc3={totals['nc3']} nc4={totals['nc4']}")
        print(f"# echecs                 : {len(failures)}")
        print(f"# status: {status}")

    if status != "passed":
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
