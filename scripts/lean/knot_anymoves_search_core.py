#!/usr/bin/env python3
"""Couche de RECHERCHE de mouvements sur les diagrammes de noeuds (#26364, tranche T7).

\`scripts/lean/knot_anymoves_search.py\` (l'organe) lit la ligne de commande,
ecrit le temoin JSON et rend un code de sortie. Ce module ne fait rien de
tout cela : il recoit des structures DEJA lues et rend des structures.
Aucune lecture de fichier, aucun appel reseau, aucune ecriture, aucune
lecture de l'horloge, aucune journalisation, aucun \`print\`, aucun code de
sortie.

Ce que ce module decide
-----------------------
* la validite d'un diagramme (\`wf\`, \`edges\`, \`num_edges_of\`) et sa forme
  canonique (\`canon\`, \`normalize\`, \`set_at\`, \`sub_label\`, \`sub_label2\`) ;
* les verificateurs direction-neutres (\`verify_kink_down_any\`,
  \`verify_bigon_down_any\`, \`verify_r3_fwd\`, \`verify_r3\`,
  \`verify_any_move\`, \`verify_any_moves\`), miroirs de
  \`Knots/ReidemeisterAny.lean\` et \`Knots/ReidemeisterMoves.lean\` ;
* la generation des voisins (\`_kink_up_candidates\`,
  \`_bigon_up_candidates\`, \`_r3_candidates\`, \`neighbors\`,
  \`_ordered_neighbors\`) ;
* le corpus des plis (\`change_crossing\`, \`folds\`) ;
* les trois recherches bornees : BFS bidirectionnel (\`bidirectional_bfs\`,
  \`_rebuild\`), A* pondere (\`astar\`), DFS descente-d'abord
  (\`descent_dfs\`) ;
* la construction d'un diagramme par poussees seedees (\`push_chain\`).

Ce qui reste dans l'organe
--------------------------
Les effets : analyse des arguments, ecriture du temoin JSON, selftest CLI,
journalisation, code de sortie, et l'orchestration longue (\`search\`,
\`astar_all_folds\`, \`push_test\`, \`selftest\`, \`main\`). La fleche est a sens
unique : l'organe importe ce module, ce module n'importe jamais l'organe.
Les noms extraits restent exposes dans l'espace de noms de l'organe
(import explicite) : rien ne change pour les scripts et les tests qui
l'importent.
"""
from __future__ import annotations

import heapq
import itertools
import random
from collections import Counter, deque
from typing import Dict, List, Optional, Tuple

Crossing = Tuple[int, int, int, int]
Diagram = Tuple[Tuple[Crossing, ...], int]  # (crossings, numEdges)

# Diagrammes de base : unknotDiagram et diagramme sans croisement ni arrete.
UNKNOT: Diagram = ((), 1)
EMPTY0: Diagram = ((), 0)


# ---------------------------------------------------------------------------
# Basic.lean : edges, wf
# ---------------------------------------------------------------------------


def edges(crossings: Tuple[Crossing, ...]) -> List[int]:
    out: List[int] = []
    for c in crossings:
        out.extend(c)
    return out

def wf(diagram: Diagram) -> bool:
    crossings, num_edges = diagram
    if not crossings:
        return num_edges <= 1
    es = edges(crossings)
    if len(es) != 4 * len(crossings):
        return False
    counts = Counter(es)
    for label, count in counts.items():
        if count != 2 or not (1 <= label <= num_edges):
            return False
    return len(counts) == num_edges

def normalize(diagram: Diagram) -> Diagram:
    """Classe canonique : les verificateurs `_any` comparent des `canon`, \
    donc l'etat de connectivite est la classe de renommage."""
    c = canon(diagram[0])
    return (c, len(c) * 2)

def num_edges_of(crossings: Tuple[Crossing, ...]) -> int:
    """Dans un diagramme wf, numEdges = max des etiquettes (parite forcee)."""
    return max(edges(crossings), default=0)


# ---------------------------------------------------------------------------
# ReidemeisterAny.lean : canon, subLabel, subLabel2
# ---------------------------------------------------------------------------


def canon(crossings: Tuple[Crossing, ...]) -> Tuple[Tuple[int, int, int, int], ...]:
    """Renumérotation par ordre de premiere apparition (miroir de `canon`)."""
    seen: Dict[int, int] = {}
    out: List[Tuple[int, int, int, int]] = []
    for c in crossings:
        slots: List[int] = []
        for v in c:
            if v not in seen:
                seen[v] = len(seen) + 1
            slots.append(seen[v])
        out.append((slots[0], slots[1], slots[2], slots[3]))
    return tuple(out)

def sub_label(c: Crossing, x: int, y: int) -> Crossing:
    """Remplace toute etiquette x par y dans les quatre slots (`subLabel`)."""
    return tuple(y if v == x else v for v in c)  # type: ignore[return-value]

def sub_label2(c: Crossing, x1: int, y1: int, x2: int, y2: int) -> Crossing:
    """Remplacement double en une passe (`subLabel2`, x1 prioritaire)."""
    out = []
    for v in c:
        if v == x1:
            out.append(y1)
        elif v == x2:
            out.append(y2)
        else:
            out.append(v)
    return tuple(out)  # type: ignore[return-value]

def set_at(lst: Tuple[Crossing, ...], i: int, y: Crossing) -> Tuple[Crossing, ...]:
    """Miroir de `List.set` : remplace l'indice i (inchange si hors borne... \
    non : List.set allonge la liste ; ici i est toujours dans les bornes car \
    enumere par List.range)."""
    return lst[:i] + (y,) + lst[i + 1:]


# ---------------------------------------------------------------------------
# ReidemeisterAny.lean : verifyKinkDownAny, verifyBigonDownAny
# ---------------------------------------------------------------------------


def verify_kink_down_any(D: Diagram, d: Diagram) -> bool:
    """Miroir exact de `verifyKinkDownAny` (D = grand, d = petit)."""
    if not (wf(D) and wf(d)):
        return False
    Dc = D[0]
    if not Dc:
        return False
    K = Dc[-1]
    dc = d[0]
    if not (K[2] == K[3] and len(dc) + 1 == len(Dc)):
        return False
    rest = Dc[:-1]
    if not rest:
        return canon(rest) == canon(dc)
    for i in range(len(rest)):
        M = set_at(rest, i, sub_label(rest[i], K[1], K[0]))
        if canon(M) == canon(dc):
            return True
    return False

def verify_bigon_down_any(D: Diagram, d: Diagram) -> bool:
    """Miroir exact de `verifyBigonDownAny` (D = grand, d = petit)."""
    if not (wf(D) and wf(d)):
        return False
    Dc = D[0]
    if len(Dc) < 2:
        return False
    K2, K1 = Dc[-1], Dc[-2]
    dc = d[0]
    if not (K2[1] == K2[2] and K1[1] == K1[2] and K1[0] == K2[0]
            and len(dc) + 2 == len(Dc)):
        return False
    rest = Dc[:-2]
    a = K2[0]
    if not rest:
        return canon(rest) == canon(dc)
    for i in range(len(rest)):
        M = set_at(rest, i, sub_label2(rest[i], K1[3], a, K2[3], a))
        if canon(M) == canon(dc):
            return True
    return False


# ---------------------------------------------------------------------------
# ReidemeisterMoves.lean : verifyR3Fwd / verifyR3
# ---------------------------------------------------------------------------


def verify_r3_fwd(d: Diagram, d2: Diagram) -> bool:
    """Miroir exact de `verifyR3Fwd` : triple consecutif i, i+1, i+2."""
    if not (wf(d) and wf(d2)):
        return False
    dc, d2c = d[0], d2[0]
    n = len(dc)
    if not (n == len(d2c) and d[1] == d2[1]):
        return False
    for i in range(n):
        if i + 2 >= n:
            continue
        x, y, z = dc[i], dc[i + 1], dc[i + 2]
        if not (y[1] == x[2] and z[0] == y[2] and z[1] == x[3]):
            continue
        nine = [x[0], x[1], y[0], y[3], z[2], z[3], x[2], x[3], y[2]]
        if len(set(nine)) != len(nine):
            continue
        expected = list(dc)
        expected[i] = (y[0], y[3], y[2], x[2])
        expected[i + 1] = (y[2], x[1], z[2], x[3])
        expected[i + 2] = (x[2], x[3], x[0], z[3])
        if tuple(expected) == d2c:
            return True
    return False

def verify_r3(d: Diagram, d2: Diagram) -> bool:
    return verify_r3_fwd(d, d2) or verify_r3_fwd(d2, d)


# ---------------------------------------------------------------------------
# La langue etendue : AnyMove, verifyAnyMove(s)
# ---------------------------------------------------------------------------


MOVE_KINDS = ("r1Any", "r2Any", "r3Any")


def verify_any_move(kind: str, s: Diagram, t: Diagram) -> bool:
    """Miroir exact de `verifyAnyMove` (direction-neutral)."""
    if kind == "r1Any":
        return verify_kink_down_any(t, s) or verify_kink_down_any(s, t)
    if kind == "r2Any":
        return verify_bigon_down_any(t, s) or verify_bigon_down_any(s, t)
    if kind == "r3Any":
        return verify_r3(s, t)
    raise ValueError(kind)

def verify_any_moves(chain: List[Tuple[str, Diagram, Diagram]],
                     start: Diagram, end: Diagram) -> bool:
    """Miroir exact de `verifyAnyMoves` : chaine continue, liens verifies."""
    if not chain:
        return start == end
    (kind, s, t), rest = chain[0], chain[1:]
    return (s == start and verify_any_move(kind, s, t)
            and verify_any_moves(rest, t, end))


# ---------------------------------------------------------------------------
# Generation des voisins (chirurgie montante) + filtre par les verificateurs
# ---------------------------------------------------------------------------


def _kink_up_candidates(d: Diagram):
    """D = d avec un slot a -> b, plus kink terminal <a,b,c,c> ; \
    {b,c} = {n+1,n+2}."""
    dc, n = d[0], d[1]
    for (b, c) in ((n + 1, n + 2), (n + 2, n + 1)):
        K = None  # type: ignore[assignment]
        for i in range(len(dc)):
            base = dc[i]
            for p in range(4):
                a = base[p]
                newc = list(dc)
                mutated = list(base)
                mutated[p] = b
                newc[i] = tuple(mutated)  # type: ignore[arg-type]
                K = (a, b, c, c)
                yield (tuple(newc) + (K,), n + 2)
        if not dc:  # depart vide : kink <p,p,r,r> (labels apparies)
            yield (((1, 1, 2, 2),), 2)
            yield (((2, 2, 1, 1),), 2)

def _bigon_up_candidates(d: Diagram):
    """Bigon montant, derive du verificateur : choisir un croisement i et une \
    etiquette alpha y apparaissant DEUX fois (les deux occurrences dans i) ; \
    scinder les deux occurrences en o1/o2 (frais, ou un cote rattache a \
    alpha) ; appendicer <beta,x,x,o1>,<beta,y,y,o2> avec beta,x,y frais. \
    Depart vide : paire <s,t,t,v>,<s,u,u,v> a etiquettes deux a deux \
    distinctes (o1 = o2 = v force par wf)."""
    dc, n = d[0], d[1]
    if not dc:
        for perm in itertools.permutations((1, 2, 3, 4)):
            s, t, u, v = perm
            yield (((s, t, t, v), (s, u, u, v)), 4)
        return
    beta, x, y, f = n + 1, n + 2, n + 3, n + 4
    for i, base in enumerate(dc):
        for alpha in sorted(set(base)):
            if base.count(alpha) != 2:
                continue
            p, q = [s for s, v in enumerate(base) if v == alpha]
            # o1/o2 ne peuvent etre que {f, alpha} (beta,x,y deja satures a 2
            # dans les demi-bigons ; le meme label deux fois donnerait 4).
            for slot_fresh in (p, q):
                mutated = list(base)
                mutated[slot_fresh] = f
                newc = list(dc)
                newc[i] = tuple(mutated)  # type: ignore[arg-type]
                # K1 porte l'un des {f, alpha}, K2 l'autre (2 affectations)
                yield (tuple(newc) + ((beta, x, x, f), (beta, y, y, alpha)), n + 4)
                yield (tuple(newc) + ((beta, x, x, alpha), (beta, y, y, f)), n + 4)

def _r3_candidates(d: Diagram):
    dc = d[0]
    n = len(dc)
    for i in range(n):
        if i + 2 >= n:
            continue
        x, y, z = dc[i], dc[i + 1], dc[i + 2]
        if not (y[1] == x[2] and z[0] == y[2] and z[1] == x[3]):
            continue
        nine = [x[0], x[1], y[0], y[3], z[2], z[3], x[2], x[3], y[2]]
        if len(set(nine)) != len(nine):
            continue
        out = list(dc)
        out[i] = (y[0], y[3], y[2], x[2])
        out[i + 1] = (y[2], x[1], z[2], x[3])
        out[i + 2] = (x[2], x[3], x[0], z[3])
        yield (tuple(out), d[1])

def neighbors(d: Diagram, max_crossings: int) -> List[Tuple[str, Diagram]]:
    """Tous les voisins `_any` de d (sens UNIQUE de generation) valides au \
    verificateur et dans la borne de croisements. La generation couvre les \
    moves descendants via la symetrie direction-neutral du verificateur."""
    out: List[Tuple[str, Diagram]] = []
    seen: set = set()

    def push(kind: str, cand: Diagram) -> None:
        if cand[0] is not None and len(cand[0]) > max_crossings:
            return
        norm = normalize(cand)
        if norm in seen:
            return
        if verify_any_move(kind, d, cand):
            seen.add(norm)
            out.append((kind, cand))

    # descendants directs : tester kink/bigon down explicites (le verificateur
    # est direction-neutral, la generation montante couvre aussi les montees ;
    # les descentes exigent leur propre enumeration car la source est D).
    Dc = d[0]
    if Dc:
        K = Dc[-1]
        if K[2] == K[3]:
            rest = Dc[:-1]
            if not rest:
                for ne in (0, 1):
                    push("r1Any", ((), ne))
            else:
                for i in range(len(rest)):
                    M = set_at(rest, i, sub_label(rest[i], K[1], K[0]))
                    # cf. bigon-down : le label K[1] disparait avec le kink ;
                    # s'il n'est pas maximal, (M, max) garde un trou et wf
                    # echoue — aucune descente n'etait alors generable depuis
                    # une forme CANONIQUE (cas du DFS/A* : les etats quittent
                    # le literal des la premiere move). Forme wf = canon.
                    c = canon(M)
                    push("r1Any", (c, 2 * len(c)))
        if len(Dc) >= 2:
            K2, K1 = Dc[-1], Dc[-2]
            if (K2[1] == K2[2] and K1[1] == K1[2] and K1[0] == K2[0]):
                rest = Dc[:-2]
                if not rest:
                    for ne in (0, 1):
                        push("r2Any", ((), ne))
                else:
                    a = K2[0]
                    for i in range(len(rest)):
                        M = set_at(rest, i, sub_label2(rest[i], K1[3], a, K2[3], a))
                        # Le split montant porte des labels frais (beta = n+1) :
                        # M perd alpha et gagne beta, donc wf((M, max)) est TOUJOURS
                        # faux et la candidate crue etait jetee au filtre wf —
                        # aucun bigon-down n'etait genere depuis un enfant pousse
                        # (cause racine de l'echec push-test du checkpoint). Le
                        # verificateur compare via canon, la forme aceptee est la
                        # renumerotation canonique ; dans tout diagramme wf,
                        # numEdges = 2 * nb croisements.
                        c = canon(M)
                        push("r2Any", (c, 2 * len(c)))
    for cand in _kink_up_candidates(d):
        push("r1Any", cand)
    for cand in _bigon_up_candidates(d):
        push("r2Any", cand)
    for cand in _r3_candidates(d):
        push("r3Any", cand)
    return out


# ---------------------------------------------------------------------------
# Corpus 11n102 : plis de changements de croisement (0, 1 ou 2)
# ---------------------------------------------------------------------------


def change_crossing(c: Crossing) -> Crossing:
    """Miroir de `changeCrossing` : e2 <-> e4."""
    return (c[0], c[3], c[2], c[1])

def folds(diagram: Diagram, max_changes: int) -> List[Diagram]:
    out = []
    n = len(diagram[0])
    for k in range(max_changes + 1):
        for combo in itertools.combinations(range(n), k):
            cs = list(diagram[0])
            for i in combo:
                cs[i] = change_crossing(cs[i])
            out.append((tuple(cs), diagram[1]))
    return out


# ---------------------------------------------------------------------------
# BFS bidirectionnel
# ---------------------------------------------------------------------------


def bidirectional_bfs(starts: List[Diagram], targets: List[Diagram],
                      max_crossings: int, node_budget: int,
                      stats: Optional[Dict[str, int]] = None
                      ) -> Optional[Tuple[List[Tuple[str, Diagram, Diagram]], Diagram, Diagram]]:
    """Cherche une chaine `_any` d'un start a un target. Rend la chaine \
    (kind, source, target) dans l'ordre start -> target, ou None si epuise \
    (budget ou fermeture complete) sans rencontre. `stats` recupere les \
    comptes d'etats pour le certificat negatif borne."""
    # parent maps : node -> (kind, from_node)
    fwd_parent: Dict[Diagram, Optional[Tuple[str, Diagram]]] = {}
    bwd_parent: Dict[Diagram, Optional[Tuple[str, Diagram]]] = {}
    fwd_frontier: List[Diagram] = []
    bwd_frontier: List[Diagram] = []
    for s in starts:
        if s not in fwd_parent:
            fwd_parent[s] = None
            fwd_frontier.append(s)
    for t in targets:
        if t not in bwd_parent:
            bwd_parent[t] = None
            bwd_frontier.append(t)
    budget = node_budget

    def expand(frontier: List[Diagram], parent: Dict[Diagram, Optional[Tuple[str, Diagram]]],
               other: Dict[Diagram, Optional[Tuple[str, Diagram]]]
               ) -> Optional[Diagram]:
        nonlocal budget, fwd_frontier, bwd_frontier
        new_frontier: List[Diagram] = []
        for node in frontier:
            for kind, cand in neighbors(node, max_crossings):
                if cand in parent:
                    continue
                parent[cand] = (kind, node)
                budget -= 1
                if cand in other:
                    return cand
                if budget <= 0:
                    return None  # signal budget (distingue par budget <= 0)
                new_frontier.append(cand)
        if frontier is fwd_frontier:
            fwd_frontier = new_frontier
        else:
            bwd_frontier = new_frontier
        return None

    exhausted_fwd = not fwd_frontier
    exhausted_bwd = not bwd_frontier

    def _fill_stats() -> None:
        if stats is not None:
            stats["fwd_states"] = len(fwd_parent)
            stats["bwd_states"] = len(bwd_parent)
            stats["remaining_budget"] = max(0, budget)
            stats["exhausted"] = int(exhausted_fwd and exhausted_bwd)

    while (fwd_frontier or bwd_frontier) and budget > 0:
        # etendre la frontiere la plus petite
        if len(fwd_frontier) <= len(bwd_frontier) and fwd_frontier:
            meet = expand(fwd_frontier, fwd_parent, bwd_parent)
            exhausted_fwd = not fwd_frontier
            if meet is not None or budget <= 0:
                _fill_stats()
                return _rebuild(meet, fwd_parent, bwd_parent, budget)
        elif bwd_frontier:
            meet = expand(bwd_frontier, bwd_parent, fwd_parent)
            exhausted_bwd = not bwd_frontier
            if meet is not None or budget <= 0:
                _fill_stats()
                return _rebuild(meet, fwd_parent, bwd_parent, budget)
        else:
            break
        if exhausted_fwd and exhausted_bwd:
            break
    _fill_stats()
    return None

def _rebuild(meet: Optional[Diagram],
             fwd_parent: Dict[Diagram, Optional[Tuple[str, Diagram]]],
             bwd_parent: Dict[Diagram, Optional[Tuple[str, Diagram]]],
             budget: int):
    if meet is None:
        return None
    # moitie avant : start -> meet
    chain: List[Tuple[str, Diagram, Diagram]] = []
    node = meet
    while fwd_parent[node] is not None:
        kind, prev = fwd_parent[node]  # type: ignore[misc]
        chain.append((kind, prev, node))
        node = prev
    chain.reverse()
    # moitie arriere : meet -> target (les aretes sont direction-neutral)
    node = meet
    while bwd_parent[node] is not None:
        kind, prev = bwd_parent[node]  # type: ignore[misc]
        chain.append((kind, node, prev))
        node = prev
    return chain, chain[0][1], chain[-1][2]


# ---------------------------------------------------------------------------
# A* par pli : la langue est une pile (kink/bigon ne touchent que le dernier
# croisement, R3 preserve l'ordre), donc chaque pli se traite separement et
# l'heuristique ceil(n/2) est admissible (une move retire au plus 2 croisements).
# ---------------------------------------------------------------------------


def astar(start: Diagram, targets: List[Diagram], max_crossings: int,
          node_budget: int, epsilon: float = 1.0,
          stats: Optional[Dict[str, object]] = None
          ) -> Optional[List[Tuple[str, Diagram, Diagram]]]:
    """A* du `start` literal vers un des `targets`. Rend la chaine verifyee \
    (chaque lien l'a ete a l'insertion) ou None a budget epuise. \
    `epsilon` > 1 : A* pondere (f = cost + eps*h) — le temoin rendu est \
    sous-optimal mais verifie ; c'est le repli quand le ball f de l'arbre \
    montant etouffe la descente (mesure checkpoint : profondeur 9-10 non \
    retrouvee a eps=1 malgre un chemin descendant par construction).

    `stats` recoit `exhausted` et `expanded`. `exhausted=True` signifie que \
    le tas s'est vide : sur un graphe d'etats FINI (labels renormalises par \
    `canon`, croisements bornes par `max_crossings`) c'est une preuve \
    d'absence de chemin, pas un budget atteint — A* pondere reste complet \
    bien que sous-optimal. `exhausted=False` = borne de budget, aucun \
    certificat d'absence."""
    target_norms = {normalize(t) for t in targets}
    start_norm = normalize(start)
    if start_norm in target_norms:
        return []
    INF = 1 << 60
    best: Dict[tuple, int] = {start_norm: 0}
    parent: Dict[tuple, Optional[Tuple[str, Diagram, Diagram]]] = {start_norm: None}
    heap: List[Tuple[float, int, int, Diagram]] = [
        (epsilon * (len(start[0]) // 2), 0, 0, start)]
    counter = 0
    while heap:
        _, cost, _, d = heapq.heappop(heap)
        nd = normalize(d)
        if cost > best.get(nd, INF):
            continue
        if nd in target_norms:
            chain: List[Tuple[str, Diagram, Diagram]] = []
            node = nd
            while parent[node] is not None:
                kind, s, t = parent[node]  # type: ignore[misc]
                chain.append((kind, s, t))
                node = normalize(s)
            chain.reverse()
            return chain
        if counter >= node_budget:
            if stats is not None:
                stats["exhausted"] = False
                stats["expanded"] = counter
            return None
        for kind, cand in neighbors(d, max_crossings):
            nc = normalize(cand)
            ncost = cost + 1
            if ncost < best.get(nc, INF):
                best[nc] = ncost
                parent[nc] = (kind, d, cand)
                counter += 1
                heapq.heappush(
                    heap, (ncost + epsilon * (len(cand[0]) // 2),
                           ncost, counter, cand))
    if stats is not None:
        stats["exhausted"] = True
        stats["expanded"] = counter
    return None

def _ordered_neighbors(d: Diagram, max_crossings: int
                       ) -> List[Tuple[str, Diagram]]:
    """Voisins tries descente d'abord : retrait de croisements, puis compte \
    preserve (R3), puis montee."""
    n = len(d[0])
    return sorted(neighbors(d, max_crossings),
                  key=lambda kc: len(kc[1][0]) - n)

def descent_dfs(start: Diagram, targets: List[Diagram], max_crossings: int,
                node_budget: int, max_up_steps: int = 0,
                stats: Optional[Dict[str, object]] = None
                ) -> Optional[List[Tuple[str, Diagram, Diagram]]]:
    """DFS descente-d'abord. Les pousses n'appendent qu'en fin de liste, donc \
    l'inverse d'une chaine de pousses est entierement dans l'enumeration des \
    voisins descendants : cette strategie le retrouve en lineaire (la ou le \
    ball f de l'arbre montant etouffait A*). `max_up_steps` borne le nombre \
    CONSECUTIF de montees (R3 compte preserve non compte). Rend la chaine \
    verifiee ou None a budget epuise.

    `stats["exhausted"]` ici porte une portee RESTREINTE : l'elagage \
    `new_ups > max_up_steps` retire des branches du graphe, donc l'epuisement \
    prouve l'absence de chemin SOUS CETTE RESTRICTION, jamais dans le graphe \
    complet. Seul l'epuisement d'`astar` porte une preuve non restreinte."""
    target_norms = {normalize(t) for t in targets}
    start_norm = normalize(start)
    if start_norm in target_norms:
        return []
    parent: Dict[tuple, Optional[Tuple[str, Diagram, Diagram]]] = {
        start_norm: None}
    # cadres : (diagramme literal, montees consecutives, voisins ordonnes, idx)
    frames: List[Tuple[Diagram, int, List[Tuple[str, Diagram]], int]] = [
        (start, 0, _ordered_neighbors(start, max_crossings), 0)]
    expansions = 0
    while frames:
        d, ups, kids, idx = frames[-1]
        if idx >= len(kids):
            frames.pop()
            continue
        frames[-1] = (d, ups, kids, idx + 1)
        kind, cand = kids[idx]
        nc = normalize(cand)
        if nc in parent:
            continue
        parent[nc] = (kind, d, cand)
        if nc in target_norms:
            chain: List[Tuple[str, Diagram, Diagram]] = []
            node = nc
            while parent[node] is not None:
                pkind, s, t = parent[node]  # type: ignore[misc]
                chain.append((pkind, s, t))
                node = normalize(s)
            chain.reverse()
            return chain
        expansions += 1
        if expansions > node_budget:
            if stats is not None:
                stats["exhausted"] = False
                stats["expanded"] = expansions
            return None
        new_ups = ups + 1 if len(cand[0]) > len(d[0]) else 0
        if new_ups > max_up_steps:
            continue  # marque visite (elague), sans empiler
        frames.append((cand, new_ups,
                       _ordered_neighbors(cand, max_crossings), 0))
    if stats is not None:
        stats["exhausted"] = True
        stats["expanded"] = expansions
    return None

def push_chain(depth: int, seed: int) -> Diagram:
    """Construit un diagramme (likely noue) en remontant du vide par pushes \
    aleatoires seedes — chemin descendant garanti exister (l'inverse du \
    chemin montant)."""
    rng = random.Random(seed)
    d: Diagram = UNKNOT
    for _ in range(depth):
        ups = [(k, c) for k, c in neighbors(d, 64) if len(c[0]) > len(d[0])]
        if not ups:
            break
        _, d = rng.choice(ups)
    return d
