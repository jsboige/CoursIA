#!/usr/bin/env python3
"""Replique Python de la langue de moves etendue `_any` de knot_lean.

Issue #22359, tranche 2 : la recherche bornee du temoin 11n102 (<= 13
croisements, excursions <= +2) passe par cette replique — precedent #20017
(`knot_r2connected_validation.py`). Chaque verificateur ci-dessous MIRROIR
exactement sa definition Lean dans `Knots/ReidemeisterAny.lean` (canon,
verifyKinkDownAny, verifyBigonDownAny) et `Knots/ReidemeisterMoves.lean`
(verifyR3Fwd) ; les temoins kernel du module servent de vecteurs de test
(`test_knot_anymoves_search.py`).

Sorties :
  - `python knot_anymoves_search.py --selftest` : temoins kernel + refus ;
  - `python knot_anymoves_search.py --search`   : BFS bidirectionnel sur le
    corpus 11n102 (67 departs = plis de 0, 1 ou 2 changements de croisement)
    vers le diagramme trivial, bornes du grain ; rend un temoin (chaine de
    moves `_any` verifiee par la replique) ou le certificat negatif borne
    (comptes d'etats, profondeurs atteintes).
"""


from __future__ import annotations

import argparse
import json
import os
import sys
from collections import deque
from typing import Dict

# #26364 (tranche T7) : la COUCHE DE RECHERCHE sort dans
# `scripts/lean/knot_anymoves_search_core.py`, un module NEUF et PUR.
# L'organe garde les effets (arguments, ecriture du temoin JSON, selftest CLI,
# journalisation, code de sortie) et l'orchestration longue ; le module decide
# (validite, canon, verificateurs, voisins, plis, BFS/A*/DFS, poussee).
# Les noms extraits restent exposes dans l'espace de noms de l'organe : rien
# ne change pour les scripts et les tests qui l'importent.
from knot_anymoves_search_core import (
    EMPTY0,
    MOVE_KINDS,
    UNKNOT,
    Crossing,
    Diagram,
    _bigon_up_candidates,
    _kink_up_candidates,
    _ordered_neighbors,
    _r3_candidates,
    _rebuild,
    astar,
    bidirectional_bfs,
    canon,
    change_crossing,
    descent_dfs,
    edges,
    folds,
    neighbors,
    normalize,
    num_edges_of,
    push_chain,
    set_at,
    sub_label,
    sub_label2,
    verify_any_move,
    verify_any_moves,
    verify_bigon_down_any,
    verify_kink_down_any,
    verify_r3,
    verify_r3_fwd,
    wf,
)


# ---------------------------------------------------------------------------
# Noeud 11n102 (Knots/Lidman.lean, paragraphe 1) et diagramme trivial.
# ---------------------------------------------------------------------------

KNOT_11N102: Diagram = (
    (
        (4, 2, 5, 1),
        (7, 12, 8, 13),
        (10, 3, 11, 4),
        (2, 11, 3, 12),
        (5, 14, 6, 15),
        (13, 6, 14, 7),
        (17, 20, 18, 21),
        (9, 19, 10, 18),
        (19, 9, 20, 8),
        (15, 22, 16, 1),
        (21, 16, 22, 17),
    ),
    22,
)


# ---------------------------------------------------------------------------
# Selftests : temoins kernel de ReidemeisterAny.lean
# ---------------------------------------------------------------------------

W_NONFRESH_BIG: Diagram = (((4, 1, 4, 2), (1, 2, 3, 3)), 4)
W_NONFRESH_SMALL: Diagram = (((2, 1, 2, 1),), 2)
W_KINK_EMPTY: Diagram = (((1, 1, 2, 2),), 2)
W_BIGON_PAIR: Diagram = (((1, 2, 2, 4), (1, 3, 3, 4)), 4)
W_R1_SRC: Diagram = (((1, 2, 3, 4), (1, 2, 3, 4)), 4)
W_R1_TGT: Diagram = (((1, 2, 3, 4), (5, 2, 3, 4), (1, 5, 6, 6)), 6)


def selftest() -> int:
    failures = []

    def check(name: str, cond: bool) -> None:
        if not cond:
            failures.append(name)

    check("wf 11n102", wf(KNOT_11N102))
    check("wf unknot", wf(UNKNOT))
    check("wf nonFresh big", wf(W_NONFRESH_BIG))
    check("canon nil", canon(()) == ())
    check("canon renomme", canon(((4, 1, 4, 2), (1, 2, 3, 3)))
          == canon(((9, 1, 9, 2), (1, 2, 7, 7))))
    # temoins kernel (ReidemeisterAny.lean paragraphe 5)
    check("kinkDownAny nonFresh", verify_kink_down_any(W_NONFRESH_BIG, W_NONFRESH_SMALL))
    check("bigonDownAny empty", verify_bigon_down_any(W_BIGON_PAIR, EMPTY0))
    check("kinkDownAny degenerate", verify_kink_down_any(W_KINK_EMPTY, EMPTY0))
    check("r1Any chain nonFresh",
          verify_any_moves([("r1Any", W_NONFRESH_BIG, W_NONFRESH_SMALL)],
                           W_NONFRESH_BIG, W_NONFRESH_SMALL))
    check("r2Any witness passes",
          verify_any_move("r2Any", W_BIGON_PAIR, EMPTY0))
    check("r1 historic passes any",
          verify_any_move("r1Any", W_R1_SRC, W_R1_TGT))
    # refus attendus
    check("kinkDownAny refuse silhouette", not verify_kink_down_any(
        (((1, 2, 3, 4),), 4), EMPTY0))
    check("bigonDownAny refuse longueur", not verify_bigon_down_any(
        (((1, 2, 2, 4),), 4), EMPTY0))
    check("wf refuse parite", not wf((((1, 2, 3, 4),), 4)))
    # une descente authentique depuis le kink temoin
    check("voisins du kink degeneres contiennent le vide",
          any(cand == EMPTY0 for _, cand in neighbors(W_KINK_EMPTY, 13)))
    check("voisins de la paire contiennent le vide",
          any(cand == EMPTY0 for _, cand in neighbors(W_BIGON_PAIR, 13)))

    if failures:
        print("SELFTEST FAIL: " + ", ".join(failures))
        return 1
    print("SELFTEST OK: 15/15 (temoins kernel + refus + generation)")
    return 0


# ---------------------------------------------------------------------------
# Recherche du temoin 11n102
# ---------------------------------------------------------------------------

def search(max_crossings: int = 13, node_budget: int = 2_000_000,
           max_changes: int = 2) -> int:
    starts = folds(KNOT_11N102, max_changes)
    targets = [UNKNOT, EMPTY0]
    stats: Dict[str, int] = {}
    print(f"[search] departs={len(starts)} (plis <= {max_changes} changements), "
          f"cibles=trivial, borne={max_crossings} croisements, budget={node_budget}")
    result = bidirectional_bfs(starts, targets, max_crossings, node_budget,
                               stats=stats)
    if result is None:
        kind = "espace EPUISE" if stats.get("exhausted") else "budget epuise (non exhaustif)"
        print(f"[search] AUCUN temoin dans la borne — {kind}")
        print(f"[search] etats: cote noeud {stats['fwd_states']}, cote vide "
              f"{stats['bwd_states']}, budget restant {stats['remaining_budget']}")
        return 2
    chain, d1, d2 = result
    ok = verify_any_moves(chain, d1, d2)
    max_len = max(len(x[1][0]) for x in chain)
    start_len = len(d1[0])
    excursion = max_len - start_len
    report = {
        "witness_found": True,
        "verified_by_replica": ok,
        "start": {"crossings": [list(c) for c in d1[0]], "numEdges": d1[1]},
        "end": {"crossings": [list(c) for c in d2[0]], "numEdges": d2[1]},
        "chain_length": len(chain),
        "max_crossings_along": max_len,
        "excursion": excursion,
        "kinds": [k for k, _, _ in chain],
        "chain": [
            {"kind": k,
             "source": {"crossings": [list(c) for c in s[0]], "numEdges": s[1]},
             "target": {"crossings": [list(c) for c in t[0]], "numEdges": t[1]}}
            for k, s, t in chain
        ],
    }
    print(f"[search] TEMOIN: {len(chain)} maillons, excursion max {excursion:+d}, "
          f"verifie par la replique: {ok}")
    print(json.dumps(report["kinds"]))
    with open("knot_anymoves_witness.json", "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)
    print("[search] ecrit knot_anymoves_witness.json")
    return 0 if ok else 3


def push_test(depth: int = 8, budget: int = 200_000,
              max_crossings: int = 13) -> int:
    """Valide la capacite de profondeur : remontee seedee du vide, puis \
    recherche du chemin descendant (qui existe par construction). La borne \
    prend max(13, taille du sommet) : `push_chain` pousse a borne 64, un \
    sommet a 14+ croisements voyait son PREMIER move descendant filtre par \
    `neighbors(d, 13)` — cause structurelle de l'echec A* du checkpoint, \
    independante du tri f."""
    failures = 0
    for seed in range(3):
        d = push_chain(depth, seed)
        mc = max(max_crossings, len(d[0]))
        chain = descent_dfs(d, [UNKNOT, EMPTY0], mc, budget)
        strategy = "descente-d'abord"
        if chain is None:
            chain = astar(d, [UNKNOT, EMPTY0], mc, budget, epsilon=3.0)
            strategy = "A* pondere eps=3"
        if chain is None:
            print(f"[push-test] seed {seed}: ECHEC ({len(d[0])} croisements)")
            failures += 1
            continue
        ok = verify_any_moves(chain, d, chain[-1][2] if chain else d)
        print(f"[push-test] seed {seed}: {len(d[0])} croisements -> "
              f"{len(chain)} maillons ({strategy}), verifie {ok}")
        failures += 0 if ok else 1
    return 1 if failures else 0


WITNESS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "knot_anymoves_witness.json")


def _write_report(report: Dict) -> None:
    """Ecrit le rapport a cote du script, jamais dans le cwd : un `open` \
    relatif deposait le certificat a la racine du depot appelant (mesure du \
    27/10 : le run 2 M a ecrit `D:\\dev\\CoursIA\\knot_anymoves_witness.json` \
    au lieu du worktree, laissant croire que la jambe n'avait pas tourne)."""
    with open(WITNESS_PATH, "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)


def astar_all_folds(max_crossings: int = 13, node_budget: int = 200_000,
                    max_changes: int = 2, per_fold_time_hint: int = 120
                    ) -> int:
    """Recherche par pli sur le corpus 11n102 : DFS descente-d'abord (montees \
    bornees 2), puis A* pondere eps=2, puis eps=3. Rend le premier temoin \
    trouve (JSON) ou le certificat negatif.

    Le certificat distingue deux portees, mesurees et non supposees :
    `exhaustive-canonical-bounded` si, sur CHAQUE pli, les deux A* se sont \
    termines par epuisement du tas (graphe d'etats fini : labels renormalises \
    par `canon`, croisements bornes) — l'absence de chemin est alors PROUVEE \
    dans cet espace ; `budget-bounded` sinon. La DFS a `max_up_steps=2` \
    n'entre jamais dans cette preuve : son elagage retire des branches."""
    import time
    fs = folds(KNOT_11N102, max_changes)
    report: Dict = {"folds": [], "max_crossings": max_crossings,
                    "per_fold_search": []}
    all_astar_exhausted = True
    for idx, fold in enumerate(fs):
        t0 = time.monotonic()
        dfs_stats: Dict[str, object] = {}
        chain = descent_dfs(fold, [UNKNOT, EMPTY0], max_crossings,
                            node_budget, max_up_steps=2, stats=dfs_stats)
        strategy = "descente-d'abord (montees<=2)"
        a2_stats: Dict[str, object] = {}
        a3_stats: Dict[str, object] = {}
        if chain is None:
            chain = astar(fold, [UNKNOT, EMPTY0], max_crossings, node_budget,
                          epsilon=2.0, stats=a2_stats)
            strategy = "A* pondere eps=2"
        if chain is None:
            chain = astar(fold, [UNKNOT, EMPTY0], max_crossings, node_budget,
                          epsilon=3.0, stats=a3_stats)
            strategy = "A* pondere eps=3"
        dt = time.monotonic() - t0
        if chain is None:
            # Les deux A* ont-ils epuise (et non atteint la borne) ?
            if not (a2_stats.get("exhausted") and a3_stats.get("exhausted")):
                all_astar_exhausted = False
            report["per_fold_search"].append({
                "fold": idx,
                "dfs": {"exhausted_restricted": dfs_stats.get("exhausted"),
                        "expanded": dfs_stats.get("expanded")},
                "astar_eps2": {"exhausted": a2_stats.get("exhausted"),
                               "expanded": a2_stats.get("expanded")},
                "astar_eps3": {"exhausted": a3_stats.get("exhausted"),
                               "expanded": a3_stats.get("expanded")},
            })
        if chain is not None:
            ok = verify_any_moves(chain, fold, chain[-1][2] if chain else fold)
            max_len = max(len(x[1][0]) for x in chain) if chain else len(fold[0])
            print(f"[astar] pli #{idx}: TEMOIN {len(chain)} maillons en "
                  f"{dt:.1f}s ({strategy}), excursion {max_len - len(fold[0]):+d}, "
                  f"verifie {ok}")
            report["witness"] = {
                "fold_index": idx,
                "strategy": strategy,
                "fold": {"crossings": [list(c) for c in fold[0]], "numEdges": fold[1]},
                "chain_length": len(chain),
                "verified_by_replica": ok,
                "chain": [
                    {"kind": k,
                     "source": {"crossings": [list(c) for c in s[0]], "numEdges": s[1]},
                     "target": {"crossings": [list(c) for c in t[0]], "numEdges": t[1]}}
                    for k, s, t in chain
                ],
            }
            _write_report(report)
            print(f"[astar] ecrit {WITNESS_PATH}")
            return 0
        print(f"[astar] pli #{idx}: aucun temoin (budget {node_budget} x 3 "
              f"strategies, {dt:.1f}s)")
        report["folds"].append(idx)
    component_control = None
    if all_astar_exhausted:
        # Controle independant de l'epuisement : sur des plis sondes, on
        # parcourt la composante entiere en largeur et on verifie (a) sa
        # taille, (b) qu'elle ne contient aucune cible, (c) que les
        # composantes sont deux a deux disjointes — sans quoi epuiser un pli
        # ne dirait rien des autres (mesure du 27/10 : 3 plis sondes a 2157
        # etats, 0 intersection ; `expanded` vaut 2156 ou 2205 selon le pli,
        # identique sur les 3 strategies).
        sample = sorted({0, len(fs) // 2, len(fs) - 1})
        comps = []
        for i in sample:
            seen = {normalize(fs[i])}
            queue = deque([fs[i]])
            while queue:
                d = queue.popleft()
                for _, cand in neighbors(d, max_crossings):
                    nc = normalize(cand)
                    if nc not in seen:
                        seen.add(nc)
                        queue.append(cand)
            comps.append(seen)
        target_norms = {normalize(t) for t in (UNKNOT, EMPTY0)}
        component_control = {
            "sampled_folds": sample,
            "sizes": [len(c) for c in comps],
            "pairwise_disjoint": all(
                not (comps[a] & comps[b])
                for a in range(len(comps)) for b in range(a + 1, len(comps))),
            "contains_target": [bool(c & target_norms) for c in comps],
        }
    report["component_control"] = component_control
    if all_astar_exhausted:
        kind = "exhaustive-canonical-bounded"
        note = ("les deux A* ponderes ont EPUISE leur tas sur les 67 plis : "
                "dans l'espace des diagrammes canoniques a <= "
                f"{max_crossings} croisements, aucun pli (<= {max_changes} "
                "changements de croisement) n'atteint le trivial ni le vide. "
                "Epuisement d'A* sur un graphe fini = preuve d'absence (A* "
                "pondere est complet bien que sous-optimal) ; la DFS a "
                "montees<=2 n'entre pas dans cette preuve (elagage).")
    else:
        kind = "budget-bounded"
        note = ("au moins un pli a atteint la borne de budget sans epuiser "
                "son graphe : le certificat ne porte que sur la partie "
                "exploree, budget-borne")
    report["negative_certificate"] = {
        "kind": kind,
        "per_fold_budget": node_budget,
        "strategies_per_fold": [
            "descent_dfs (max_up_steps=2) — restricted, no proof value",
            "astar weighted eps=2 — complete on the finite state graph",
            "astar weighted eps=3 — complete on the finite state graph",
        ],
        "folds_explored": len(fs),
        "note": note,
    }
    _write_report(report)
    print(f"[astar] certificat negatif ecrit ({kind}) -> {WITNESS_PATH}")
    return 2


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--push-test", action="store_true")
    parser.add_argument("--astar", action="store_true")
    parser.add_argument("--max-crossings", type=int, default=13)
    parser.add_argument("--node-budget", type=int, default=2_000_000)
    parser.add_argument("--max-changes", type=int, default=2)
    parser.add_argument("--depth", type=int, default=8,
                        help="profondeur du push-test")
    args = parser.parse_args()
    if args.selftest:
        return selftest()
    if args.search:
        return search(args.max_crossings, args.node_budget, args.max_changes)
    if args.push_test:
        return push_test(depth=args.depth,
                         max_crossings=args.max_crossings)
    if args.astar:
        return astar_all_folds(args.max_crossings, args.node_budget, args.max_changes)
    parser.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
