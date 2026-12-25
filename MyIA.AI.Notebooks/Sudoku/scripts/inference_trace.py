"""inference_trace -- trace verifiable des regles d'inference Sudoku (#26242 volet 3).

Ce module instrumente les techniques humaines du carnet
``Sudoku-08-HumanStrategies-Python.ipynb`` pour produire une **trace
verifiable** : chaque etape (placement ou elimination de candidats) est
controlee independamment contre l'oracle exact ``dlx_certificates``.

Frontiere « sans gomme » (inference pure vs recherche encapsulee) :

    Une etape est de l'INFERENCE PURE si et seulement si sa justification est
    une regle logique locale (naked/hidden single, naked pair, pointing pair,
    X-Wing) dont la conclusion se verifie SANS essai ni retour arriere. Le
    ``_backtrack`` du solveur du carnet 08 -- une recherche par essai/erreur --
    est DESACTIVE ici : la couverture mesuree est celle de l'inference pure
    seule, et les grilles non resolues sont conservees comme temoins de la
    frontiere (la ou l'inference pure s'arrete).

Copie pedagogique declaree (regle organ-first) : les cinq techniques du volet 3
sont reprises du carnet 08 et instrumentees ; l'organe natif de verification est
``dlx_certificates.solve_certificate`` (oracle exact, deja certifie #22375),
invoque tel quel -- aucune reimplementation du moteur DLX.

Lot 2 (#27533, onboarding par lots) : six regles supplementaires --
``naked_triple``, ``naked_quad``, ``hidden_pair``, ``hidden_triple``,
``hidden_quad``, ``locked_claiming`` -- implementees depuis leur definition
mathematique (taxonomie HoDoKu/sudokuwiki ; cf. la carte technique x depots de
l'issue #27533), sans copie de code des depots sources. Les noms ``Step.rule``
sont geles ici : le volet 4 (Lean) prouvera la correction de ces regles nommees.

Lot 3 (#27533) : fish d'ordre 3 et 4 -- ``swordfish`` et ``jellyfish``,
generalisation du X-Wing en base lignes OU colonnes (le ``x_wing`` du volet 3
reste base lignes uniquement, non modifie ; noms geles). Meme discipline :
definition mathematique, aucune copie de code des depots sources.

Lot 4 (#27533) : wings -- ``xy_wing`` (portage de la cellule 52 du carnet 08,
meme semantique : pivot bi-valeur, chaque pince bi-valeur partage exactement
une valeur distincte du pivot, elimination sur l'intersection des visees des
deux pinces) et ``xyz_wing`` (pivot tri-valeur, elimination sur l'intersection
des visees des trois cases). Meme discipline : definition mathematique,
aucune copie de code des depots sources, noms geles.

Lot 5 (#27533) : ``xy_chain`` -- chaine de cases bi-valeur dont les deux bouts
partagent une valeur z ; dans chaque cas possible pour la premiere case, z
sort de l'une des extremites. C'est une preuve par cas bornee (deux cas), sans
essai ni retour arriere, de meme nature que ``xy_wing`` dont elle est la
generalisation. Puis les trois rectangles, sur un meme lemme : quatre coins
d'un rectangle a cheval sur exactement deux blocs qui ne prendraient que deux
valeurs forment un motif echangeable (l'echange laisse lignes, colonnes et
blocs valides), donc une seconde solution : interdit des que la grille en a
une seule. Les trois sont des techniques d'unicite : elles supposent la grille
a solution unique (hypothese du corpus, que ``verify_trace`` controlle). Un
rectangle a cheval sur quatre blocs n'est pas mortel : dans toute solution
chaque valeur figure deja ailleurs dans le bloc d'un coin, l'echange est
invalide ; un rectangle d'un seul bloc n'a aucun remplissage.
``unique_rectangle`` et ``hidden_rectangle`` lisent des coins vides ;
``avoidable_rectangle`` lit des coins deja resolus par inference -- un indice
ne s'echange pas, donc aucun coin n'en est un. Meme discipline : definition
mathematique, aucune copie de code des depots sources, noms geles.

Lot 6 (#27533) : deux chaines d'inference, sans hypothese d'unicite.
``remote_pairs`` -- chaine de cases bi-valeur portant toutes la meme paire
{a, b}, deux cases consecutives visibles : les extremites d'une chaine de
longueur impaire portent des valeurs opposees, donc une case voyant les deux
n'est ni a ni b. ``x_chain`` -- chaine d'une seule valeur alternant liens
forts (les deux seules positions de la valeur dans une unite : si l'une est
fausse, l'autre est vraie) et liens faibles (deux cases visibles), par liens
forts a ses deux bouts : l'une des extremites porte la valeur, donc une case
voyant les deux ne la porte pas. Ni l'une ni l'autre ne suppose la solution
unique : ``RULE_ORDER`` les joue avant les trois rectangles, qui restent en
dernier. Chaque regle est un parcours en largeur qui retient un temoin par
etat logique ; la portee exacte de ce choix est mesuree et ecrite dans la
regle. Meme discipline : definition mathematique, aucune copie de code des
depots sources, noms geles.

Lot 7 (#27533) : ``simple_coloring`` -- sur le graphe des liens forts d'une
valeur, chaque composante bipartite se colore en deux couleurs dont l'une vaut
la valeur partout ; deux cases d'une meme couleur qui se voient rendent cette
couleur fausse (conflit), et une case voyant une case de chaque couleur ne
porte pas la valeur (double visibilite). ``w_wing`` -- deux ailes bi-valeur de
meme paire qui ne se voient pas, reliees par un lien fort sur l'autre valeur
entre deux cases vues chacune d'une aile : dans tous les cas une aile porte
l'autre valeur, qui sort donc des cases voyant les deux ailes. Ni l'une ni
l'autre ne suppose la solution unique ; les deux sont jouees avant les trois
rectangles. Meme discipline : definition mathematique, aucune copie de code
des depots sources, noms geles.

Lot 8 (#27533) : ``skyscraper`` -- deux lignes (ou deux colonnes) a deux
positions pour une valeur, dont les deux bases se voient : au moins un des deux
toits porte la valeur, qui sort des cases voyant les deux toits.
``two_string_kite`` -- un lien fort de ligne et un de colonne dont deux cases
tombent dans un meme bloc : au moins une des deux pinces porte la valeur, qui
sort des cases voyant les deux pinces ; une charniere (case commune aux deux
liens) n'est pas un kite et ne conclut rien. Ni l'une ni l'autre ne suppose la
solution unique ; les deux sont jouees apres les poissons et avant les ailes.
Meme discipline : definition mathematique, aucune copie de code des depots
sources, noms geles.

Lot 10 (#27533) : les fish avec ailerons, ``finned_x_wing`` (n=2) et
``finned_swordfish`` (n=3). Un fish a ailerons est un fish a n unites de base
et n unites de couverture dont les positions candidates d'une valeur debordent
en un ou plusieurs AILERONS, tous dans UN meme bloc et au plus trois : si
aucun aileron n'est vrai, le motif redevient un fish ordinaire et la valeur
sort des cases de couverture hors bases ; si l'un d'eux est vrai, la valeur
sort des autres cases de son bloc. Les deux cas tuent les memes cases --
l'intersection des unites de couverture et du bloc de l'aileron --, qui est
donc eliminee sans supposer la solution unique. Les deux regles se jouent
apres les trois poissons ordinaires et avant les motifs a liens forts.
Portee declaree : chaque unite de base porte au moins deux positions,
ailerons compris ; la variante sashimi (une seule position dans les
couvertures, les autres en ailerons) est donc jouee. Une base a une seule
position au total est un singleton cache. Meme discipline : definition
mathematique, aucune copie de code des depots sources, noms geles.

Lot 11 (#27533) : ``empty_rectangle`` -- dans un bloc, les places d'une valeur
(de 2 a 4) tiennent dans une seule ligne et une seule colonne dont le coin ne
porte pas la valeur ; un lien fort de la valeur, dont le pivot est sur cette
ligne (resp. colonne) et dont les deux extremites sont hors du bloc, force
alors l'elimination a la case qui partage la ligne (resp. colonne) de l'autre
extremite et la colonne (resp. ligne) du rectangle vide. Preuve par un cas
borne : la cible vraie rend l'autre extremite fausse, donc le pivot vrai, qui
vide la ligne, et la cible vide la colonne -- le bloc n'a plus de place. Aucune
hypothese d'unicite, aucun essai ; ``RULE_ORDER`` la joue apres
``two_string_kite``, avant les ailes et les chaines. Meme discipline :
definition mathematique, aucune copie de code des depots sources, noms geles.

Verifiabilite : le corpus #26426 livre des grilles a solution UNIQUE (statut
``exhausted``, ``solutions_found == 1``). Une elimination ``(cell, value)`` est
donc valide si et seulement si la solution unique ne place PAS ``value`` en
``cell`` ; un placement ``(cell, value)`` est valide ssi la solution unique y
place ``value``. Chaque etape de la trace est ainsi rejetee ou acceptee par
l'oracle, independamment des autres etapes.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from dlx_certificates import solve_certificate, StopStatus

# ---------------------------------------------------------------------------
# Etat d'une grille : valeurs placees + candidats par case
# ---------------------------------------------------------------------------

Grid = List[List[int]]           # 9x9, 0 = vide
Cands = List[List[Set[int]]]     # 9x9 ensembles de candidats
Cell = Tuple[int, int]           # (ligne, colonne), 0-based
# (A, B, C, D) : cf. _deadly_rectangles ; diagonales A-D et B-C
Rect = Tuple[Cell, Cell, Cell, Cell]


def _peers(row: int, col: int) -> List[Tuple[int, int]]:
    """Cases de la meme ligne, colonne et bloc (hors la case elle-meme)."""
    out = {(row, c) for c in range(9)} | {(r, col) for r in range(9)}
    br, bc = 3 * (row // 3), 3 * (col // 3)
    out |= {(r, c) for r in range(br, br + 3) for c in range(bc, bc + 3)}
    out.discard((row, col))
    return sorted(out)


def _same_line(p: Cell, q: Cell) -> bool:
    """Meme ligne ou meme colonne."""
    return p[0] == q[0] or p[1] == q[1]


def _same_block(p: Cell, q: Cell) -> bool:
    return p[0] // 3 == q[0] // 3 and p[1] // 3 == q[1] // 3


def _fmt(cells: Iterable[Cell]) -> str:
    """Cases au format (ligne,colonne) attendu par ``path_profile.support``."""
    return " ".join(f"({r},{c})" for (r, c) in cells)


def _deadly_rectangles() -> Tuple[Rect, ...]:
    """Rectangles mortels (A, B, C, D) : A = (r1, c1), B = (r2, c1),
    C = (r1, c2), D = (r2, c2), r1 < r2 et c1 < c2, a cheval sur exactement
    deux blocs (meme bande et piles distincts, ou l'inverse). A et C
    partagent une ligne, A et B une colonne, A et D une diagonale.

    Lemme : si les quatre coins prennent deux valeurs a et b, en diagonale
    (a en A et D, b en B et C), et si AUCUN n'est un indice, l'echange
    a <-> b laisse chaque ligne, chaque colonne et chaque bloc avec les
    memes valeurs (les deux coins d'un meme bloc portent a et b), et
    l'enonce est inchange : seconde solution. Une grille a solution unique
    ne contient donc aucun tel motif sans coin indice. Avec un coin indice,
    l'echange changerait l'enonce : le motif se rencontre alors dans la
    solution (mesure sur le pilote : ``test_inference_trace.py``,
    ``test_deadly_pattern_never_without_a_given_corner``).

    Pourquoi pas les autres rectangles : dans un seul bloc, quatre cases
    n'ont que deux valeurs -- aucun remplissage ; sur quatre blocs, dans
    toute solution b figure deja ailleurs dans le bloc de A (ni A ni C ne
    le portent), l'echange donnerait deux b dans ce bloc -- il n'est pas
    mortel, et la solution d'une grille a solution unique en contient.
    """
    return tuple(
        ((r1, c1), (r2, c1), (r1, c2), (r2, c2))
        for r1 in range(9) for r2 in range(r1 + 1, 9)
        for c1 in range(9) for c2 in range(c1 + 1, 9)
        if (r1 // 3 == r2 // 3) != (c1 // 3 == c2 // 3))


_RECTANGLES = _deadly_rectangles()

# avoidable_rectangle type 2 : ((i1, i2), (j1, j2)) = paire de coins resolus
# alignes et paire de coins vide en face
_AR_PAIRS = (((0, 1), (2, 3)), ((2, 3), (0, 1)),
             ((0, 2), (1, 3)), ((1, 3), (0, 2)))


def parse_grid(puzzle: str) -> Grid:
    s = puzzle.replace(".", "0").replace(" ", "").replace("\n", "")
    if len(s) != 81:
        raise ValueError(f"81 caracteres attendus, recu {len(s)}")
    return [[int(s[r * 9 + c]) for c in range(9)] for r in range(9)]


def grid_to_string(grid: Grid) -> str:
    return "".join(str(grid[r][c]) for r in range(9) for c in range(9))


def init_candidates(grid: Grid) -> Cands:
    """Candidats initiaux : valeurs non presentes dans les pairs deja places."""
    cands: Cands = [[set() for _ in range(9)] for _ in range(9)]
    for r in range(9):
        for c in range(9):
            if grid[r][c] == 0:
                used = {grid[pr][pc] for pr, pc in _peers(r, c)}
                cands[r][c] = set(range(1, 10)) - used
    return cands


# ---------------------------------------------------------------------------
# Trace : une etape verifiable
# ---------------------------------------------------------------------------


@dataclass
class Step:
    """Une etape d'inference pure, verifiable independamment.

    Attributes:
        index: rang de l'etape dans la trace (0-based)
        rule: nom precis de la regle (cf. ``InferenceSolver.RULE_ORDER`` :
            singles, tuples nus et caches d'ordre 2 a 4, candidats verrouilles,
            X-Wing, Swordfish, Jellyfish, Skyscraper, Two-string kite) -- le
            volet 4 (Lean) prouvera la correction de ces regles nommees
        premises: justification lisible (cases/valeurs qui fondent la regle)
        placements: [(row, col, value)] valeurs placees par cette etape
        eliminations: [(row, col, value)] candidats elimines par cette etape
        grid_after: grille 81 caracteres APRES l'etape (etat resultat)
    """

    index: int
    rule: str
    premises: str
    placements: List[Tuple[int, int, int]] = field(default_factory=list)
    eliminations: List[Tuple[int, int, int]] = field(default_factory=list)
    grid_after: str = ""

    def to_dict(self) -> Dict:
        return {
            "index": self.index,
            "rule": self.rule,
            "premises": self.premises,
            "placements": self.placements,
            "eliminations": self.eliminations,
            "grid_after": self.grid_after,
        }


@dataclass
class Trace:
    """Trace complete d'une resolution par inference pure."""

    puzzle: str
    steps: List[Step] = field(default_factory=list)
    solved: bool = False
    stalled: bool = False   # True si l'inference pure s'arrete sans resoudre

    def to_dict(self) -> Dict:
        return {
            "puzzle": self.puzzle,
            "solved": self.solved,
            "stalled": self.stalled,
            "n_steps": len(self.steps),
            "steps": [s.to_dict() for s in self.steps],
        }


# ---------------------------------------------------------------------------
# Solveur instrumente : regles du carnet 08 (volet 3) + lot 2 de #27533,
# SANS backtrack
# ---------------------------------------------------------------------------


class InferenceSolver:
    """Resolution par inference pure, tracee et verifiable (sans recherche)."""

    RULE_ORDER = ("naked_single", "hidden_single", "naked_pair", "naked_triple",
                  "naked_quad", "hidden_pair", "hidden_triple", "hidden_quad",
                  "pointing_pair", "locked_claiming", "x_wing", "swordfish",
                  "jellyfish", "finned_x_wing", "finned_swordfish",
                  "skyscraper", "two_string_kite",
                  "empty_rectangle", "xy_wing", "xyz_wing", "remote_pairs",
                  "xy_chain",
                  "x_chain", "simple_coloring", "w_wing",
                  "unique_rectangle", "hidden_rectangle", "avoidable_rectangle",
                  "bug_plus_one", "xor_coloring", "aic", "als_xz", "sue_de_coq")

    def __init__(self, puzzle: str):
        self.grid = parse_grid(puzzle)
        self.cands = init_candidates(self.grid)
        self.puzzle = grid_to_string(self.grid)

    # -- utilitaires --------------------------------------------------------

    def is_solved(self) -> bool:
        return all(self.grid[r][c] != 0 for r in range(9) for c in range(9))

    def _place(self, r: int, c: int, v: int) -> List[Tuple[int, int, int]]:
        """Place v en (r,c), retire le candidat des pairs ; rend les eliminations."""
        self.grid[r][c] = v
        self.cands[r][c] = set()
        elims: List[Tuple[int, int, int]] = []
        for pr, pc in _peers(r, c):
            if self.grid[pr][pc] == 0 and v in self.cands[pr][pc]:
                self.cands[pr][pc].discard(v)
                elims.append((pr, pc, v))
        return elims

    # -- regles (copie instrumentee du carnet 08) ---------------------------

    def _naked_single(self) -> Optional[Step]:
        for r in range(9):
            for c in range(9):
                if self.grid[r][c] == 0 and len(self.cands[r][c]) == 1:
                    v = next(iter(self.cands[r][c]))
                    elims = self._place(r, c, v)
                    return Step(0, "naked_single",
                                f"case ({r},{c}) n'a qu'un candidat : {v}",
                                placements=[(r, c, v)], eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    def _hidden_single(self) -> Optional[Step]:
        units = (
            [[(r, c) for c in range(9)] for r in range(9)]                       # lignes
            + [[(r, c) for r in range(9)] for c in range(9)]                     # colonnes
            + [[(3 * br + i, 3 * bc + j) for i in range(3) for j in range(3)]
               for br in range(3) for bc in range(3)]                            # blocs
        )
        for unit in units:
            for v in range(1, 10):
                spots = [(r, c) for (r, c) in unit
                         if self.grid[r][c] == 0 and v in self.cands[r][c]]
                if len(spots) == 1:
                    r, c = spots[0]
                    elims = self._place(r, c, v)
                    return Step(0, "hidden_single",
                                f"valeur {v} n'apparait qu'en ({r},{c}) dans son unite",
                                placements=[(r, c, v)], eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    def _naked_pair(self) -> Optional[Step]:
        units = (
            [("row", r, [(r, c) for c in range(9)]) for r in range(9)]
            + [("col", c, [(r, c) for r in range(9)]) for c in range(9)]
            + [("block", (br, bc), [(3 * br + i, 3 * bc + j)
                for i in range(3) for j in range(3)])
               for br in range(3) for bc in range(3)]
        )
        for unit_type, _, cells in units:
            pairs = [(r, c) for (r, c) in cells
                     if self.grid[r][c] == 0 and len(self.cands[r][c]) == 2]
            for i in range(len(pairs)):
                for j in range(i + 1, len(pairs)):
                    (r1, c1), (r2, c2) = pairs[i], pairs[j]
                    if self.cands[r1][c1] == self.cands[r2][c2]:
                        vals = self.cands[r1][c1]
                        elims: List[Tuple[int, int, int]] = []
                        for (r, c) in cells:
                            if (r, c) in (pairs[i], pairs[j]) or self.grid[r][c] != 0:
                                continue
                            for v in list(vals):
                                if v in self.cands[r][c]:
                                    self.cands[r][c].discard(v)
                                    elims.append((r, c, v))
                        if elims:
                            return Step(0, "naked_pair",
                                        f"({r1},{c1}) et ({r2},{c2}) partagent "
                                        f"exactement {sorted(vals)} ({unit_type})",
                                        eliminations=elims,
                                        grid_after=grid_to_string(self.grid))
        return None

    def _pointing_pair(self) -> Optional[Step]:
        for br in range(3):
            for bc in range(3):
                for v in range(1, 10):
                    spots = [(3 * br + i, 3 * bc + j) for i in range(3) for j in range(3)
                             if self.grid[3 * br + i][3 * bc + j] == 0
                             and v in self.cands[3 * br + i][3 * bc + j]]
                    if len(spots) < 2:
                        continue
                    rows = {s[0] for s in spots}
                    cols = {s[1] for s in spots}
                    elims: List[Tuple[int, int, int]] = []
                    if len(rows) == 1:
                        r = spots[0][0]
                        for c in range(9):
                            if c // 3 != bc and self.grid[r][c] == 0 and v in self.cands[r][c]:
                                self.cands[r][c].discard(v)
                                elims.append((r, c, v))
                    elif len(cols) == 1:
                        c = spots[0][1]
                        for r in range(9):
                            if r // 3 != br and self.grid[r][c] == 0 and v in self.cands[r][c]:
                                self.cands[r][c].discard(v)
                                elims.append((r, c, v))
                    if elims:
                        return Step(0, "pointing_pair",
                                    f"valeur {v} alignee dans le bloc ({br},{bc})",
                                    eliminations=elims,
                                    grid_after=grid_to_string(self.grid))
        return None

    def _x_wing_base(self, base: str) -> Optional[Step]:
        """X-Wing sur une orientation de base : deux unites de base portant la
        valeur ``v`` aux MEMES deux positions de couverture ; la valeur est
        alors eliminee du reste des deux unites de couverture.

        ``base`` vaut ``"ligne"`` (deux lignes partagent deux colonnes) ou
        ``"colonne"`` (deux colonnes partagent deux lignes). Le motif est le
        meme, transpose : la correction de #30443 a mesure que la base
        colonnes atteint des grilles que la base lignes n'atteint pas.

        Couplage d'ordre : la base lignes est jouee en premier, avec
        l'iteration de la version precedente (valeur, puis paires d'unites) et
        le meme texte ; une trace enregistree qui portait deja une etape
        X-Wing garde donc exactement la meme etape a cet etat, et la base
        colonnes ne peut ajouter une etape qu'a un etat ou la base lignes n'en
        produit aucune.
        """
        base_is_row = base != "colonne"
        for v in range(1, 10):
            units_two: List[Tuple[int, List[int]]] = []
            for idx in range(9):
                spots = [other for other in range(9)
                         if self.grid[idx][other] == 0
                         and v in self.cands[idx][other]] if base_is_row else \
                        [other for other in range(9)
                         if self.grid[other][idx] == 0
                         and v in self.cands[other][idx]]
                if len(spots) == 2:
                    units_two.append((idx, spots))
            for i in range(len(units_two)):
                for j in range(i + 1, len(units_two)):
                    b1, spots1 = units_two[i]
                    b2, spots2 = units_two[j]
                    if spots1 == spots2:
                        elims: List[Tuple[int, int, int]] = []
                        for k in spots1:
                            for other in range(9):
                                if other in (b1, b2):
                                    continue
                                r, c = (other, k) if base_is_row else (k, other)
                                if self.grid[r][c] == 0 and v in self.cands[r][c]:
                                    self.cands[r][c].discard(v)
                                    elims.append((r, c, v))
                        if elims:
                            return Step(0, "x_wing",
                                        f"valeur {v} : {base}s {b1},{b2} partagent "
                                        f"{'colonnes' if base_is_row else 'lignes'} "
                                        f"{spots1}",
                                        eliminations=elims,
                                        grid_after=grid_to_string(self.grid))
        return None

    def _x_wing(self) -> Optional[Step]:
        step = self._x_wing_base("ligne")
        if step is not None:
            return step
        return self._x_wing_base("colonne")

    # -- lot 2 (#27533) : tuples nus/caches et candidats verrouilles --------

    def _all_units(self) -> List[Tuple[str, List[Tuple[int, int]]]]:
        """Les 27 unites (9 lignes, 9 colonnes, 9 blocs) avec leurs cases."""
        units: List[Tuple[str, List[Tuple[int, int]]]] = []
        units += [("ligne", [(r, c) for c in range(9)]) for r in range(9)]
        units += [("colonne", [(r, c) for r in range(9)]) for c in range(9)]
        units += [("bloc", [(3 * br + i, 3 * bc + j)
                            for i in range(3) for j in range(3)])
                  for br in range(3) for bc in range(3)]
        return units

    def _naked_tuple(self, n: int, rule_name: str) -> Optional[Step]:
        """Tuple nu d'ordre n : n cases vides d'une unite dont l'union des
        candidats compte exactement n valeurs -- ces valeurs occupent ces n
        cases, donc elles sont eliminees des AUTRES cases de l'unite.

        Couplage d'ordre (invariant) : dans la boucle de resolution, aucune
        case a candidat unique n'existe au moment de ce scan, car
        ``naked_single`` precede les tuples dans ``RULE_ORDER`` et chaque pas
        reprend au sommet (une elimination peut reduire une case a un seul
        candidat, aussitot consomme au tour suivant). Cet ordre n'est PAS une
        condition de correction : le filtre ``2 <= len(cands) <= n`` exclut
        structurellement les cases a candidat unique des combos, donc la
        regle reste correcte meme appelee hors ordre (test negatif
        ``test_naked_tuple_ignores_single_candidate_cells``).
        """
        for unit_type, cells in self._all_units():
            empty = [(r, c) for (r, c) in cells if self.grid[r][c] == 0]
            eligible = [(r, c) for (r, c) in empty
                        if 2 <= len(self.cands[r][c]) <= n]
            for combo in itertools.combinations(eligible, n):
                vals: Set[int] = set()
                for (r, c) in combo:
                    vals |= self.cands[r][c]
                if len(vals) != n:
                    continue
                elims: List[Tuple[int, int, int]] = []
                for (r, c) in empty:
                    if (r, c) in combo:
                        continue
                    for v in sorted(vals):
                        if v in self.cands[r][c]:
                            self.cands[r][c].discard(v)
                            elims.append((r, c, v))
                if elims:
                    cells_txt = ", ".join(f"({r},{c})" for (r, c) in combo)
                    return Step(0, rule_name,
                                f"{cells_txt} ne portent que {sorted(vals)} "
                                f"({unit_type}, tuple nu d'ordre {n})",
                                eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    def _naked_triple(self) -> Optional[Step]:
        return self._naked_tuple(3, "naked_triple")

    def _naked_quad(self) -> Optional[Step]:
        return self._naked_tuple(4, "naked_quad")

    def _hidden_tuple(self, n: int, rule_name: str) -> Optional[Step]:
        """Tuple cache d'ordre n : n valeurs d'une unite dont les positions
        candidates (cases vides) sont confinees a n cases exactement -- ces n
        valeurs occupent ces n cases, donc tout AUTRE candidat de ces cases
        est elimine.
        """
        for unit_type, cells in self._all_units():
            empty = [(r, c) for (r, c) in cells if self.grid[r][c] == 0]
            digit_cells: Dict[int, List[Tuple[int, int]]] = {}
            for v in range(1, 10):
                spots_v = [(r, c) for (r, c) in empty if v in self.cands[r][c]]
                if spots_v:
                    digit_cells[v] = spots_v
            for digits in itertools.combinations(sorted(digit_cells), n):
                spots: Set[Tuple[int, int]] = set()
                confined = True
                for v in digits:
                    if len(digit_cells[v]) > n:
                        confined = False
                        break
                    spots.update(digit_cells[v])
                if not confined or len(spots) != n:
                    continue
                elims: List[Tuple[int, int, int]] = []
                for (r, c) in sorted(spots):
                    for v in sorted(self.cands[r][c]):
                        if v not in digits:
                            self.cands[r][c].discard(v)
                            elims.append((r, c, v))
                if elims:
                    cells_txt = ", ".join(f"({r},{c})" for (r, c) in sorted(spots))
                    return Step(0, rule_name,
                                f"valeurs {list(digits)} confinees a "
                                f"{cells_txt} ({unit_type}, tuple cache d'ordre {n})",
                                eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    def _hidden_pair(self) -> Optional[Step]:
        return self._hidden_tuple(2, "hidden_pair")

    def _hidden_triple(self) -> Optional[Step]:
        return self._hidden_tuple(3, "hidden_triple")

    def _hidden_quad(self) -> Optional[Step]:
        return self._hidden_tuple(4, "hidden_quad")

    def _locked_claiming(self) -> Optional[Step]:
        """Candidats verrouilles (claiming, miroir de pointing_pair) : toutes
        les positions candidates d'une valeur dans une ligne (resp. colonne)
        sont confinees a un seul bloc -- la valeur est eliminee du reste de
        ce bloc.
        """
        for unit_type in ("ligne", "colonne"):
            for idx in range(9):
                for v in range(1, 10):
                    spots: List[Tuple[int, int]] = []
                    for other in range(9):
                        r, c = (idx, other) if unit_type == "ligne" else (other, idx)
                        if self.grid[r][c] == 0 and v in self.cands[r][c]:
                            spots.append((r, c))
                    if len(spots) < 2:
                        continue
                    blocks = {(r // 3, c // 3) for (r, c) in spots}
                    if len(blocks) != 1:
                        continue
                    br, bc = blocks.pop()
                    elims: List[Tuple[int, int, int]] = []
                    for i in range(3):
                        for j in range(3):
                            r, c = 3 * br + i, 3 * bc + j
                            if (r, c) in spots or self.grid[r][c] != 0:
                                continue
                            if v in self.cands[r][c]:
                                self.cands[r][c].discard(v)
                                elims.append((r, c, v))
                    if elims:
                        return Step(0, "locked_claiming",
                                    f"valeur {v} de la {unit_type} {idx} "
                                    f"confinee au bloc ({br},{bc})",
                                    eliminations=elims,
                                    grid_after=grid_to_string(self.grid))
        return None

    # -- lot 3 (#27533) : fish d'ordre 3 et 4 (swordfish, jellyfish) -------

    def _unit_cells(self, unit_type: str, idx: int) -> List[Tuple[int, int]]:
        """Les 9 cases de l'unite ``unit_type`` (ligne/colonne) d'indice ``idx``."""
        if unit_type == "ligne":
            return [(idx, c) for c in range(9)]
        return [(r, idx) for r in range(9)]

    def _fish(self, n: int, rule_name: str) -> Optional[Step]:
        """Fish d'ordre n (Swordfish n=3, Jellyfish n=4) : n unites de BASE
        (lignes ou colonnes) dont les positions candidates d'une valeur
        vivent dans exactement n unites de COUVERTURE de l'autre orientation
        -- la valeur est eliminee du reste des unites de couverture.

        Le X-Wing du volet 3 couvre le fish n=2 sur les DEUX orientations de
        base depuis #30443 ; cette generalisation couvre les deux orientations
        pour n=3 et n=4.

        Couplage d'ordre (invariant) : ``naked_single``/``hidden_single``
        precedent dans ``RULE_ORDER`` et chaque pas reprend au sommet, donc
        dans la boucle une unite a position unique est consommee avant ce
        scan ; le filtre ``2 <= len(spots) <= n`` exclut en outre
        structurellement les unites a 0 ou 1 position des bases, et la
        regle reste correcte appelee hors ordre (test negatif
        ``test_fish_ignores_units_with_single_position``).
        """
        for base_type in ("ligne", "colonne"):
            cover_is_row = base_type == "colonne"
            for v in range(1, 10):
                bases: List[Tuple[int, List[Tuple[int, int]]]] = []
                for idx in range(9):
                    spots = [(r, c) for (r, c) in self._unit_cells(base_type, idx)
                             if self.grid[r][c] == 0 and v in self.cands[r][c]]
                    if 2 <= len(spots) <= n:
                        bases.append((idx, spots))
                for combo in itertools.combinations(bases, n):
                    positions = [p for (_, spots) in combo for p in spots]
                    covers = {(p[0] if cover_is_row else p[1]) for p in positions}
                    if len(covers) != n:
                        continue
                    base_idxs = tuple(sorted(idx for (idx, _) in combo))
                    elims: List[Tuple[int, int, int]] = []
                    for k in covers:
                        for (r, c) in self._unit_cells("ligne" if cover_is_row
                                                       else "colonne", k):
                            if (r, c) in positions or self.grid[r][c] != 0:
                                continue
                            if v in self.cands[r][c]:
                                self.cands[r][c].discard(v)
                                elims.append((r, c, v))
                    if elims:
                        return Step(0, rule_name,
                                    f"valeur {v} : {base_type}s {base_idxs} "
                                    f"couvrent les "
                                    f"{'lignes' if cover_is_row else 'colonnes'} "
                                    f"{sorted(covers)}",
                                    eliminations=elims,
                                    grid_after=grid_to_string(self.grid))
        return None

    def _swordfish(self) -> Optional[Step]:
        return self._fish(3, "swordfish")

    def _jellyfish(self) -> Optional[Step]:
        return self._fish(4, "jellyfish")

    # -- lot 10 (#27533) : fish avec ailerons --------------------------------

    def _finned_fish(self, n: int, rule_name: str) -> Optional[Step]:
        """Fish a ailerons d'ordre n (finned X-Wing n=2, finned Swordfish n=3).

        n unites de BASE (lignes ou colonnes) portent une valeur ``v`` ; on
        retient n unites de COUVERTURE de l'autre orientation, et les positions
        candidates hors de ces n unites sont les AILERONS. Le motif est un fish
        a ailerons quand les ailerons tiennent dans un seul bloc et sont au plus
        trois ; la valeur est alors eliminee des cases des unites de couverture
        qui se trouvent dans ce bloc (hors cases de base).

        Preuve, deux cas bornes. Si aucun aileron n'est vrai, toutes les
        positions de ``v`` des bases tombent dans les n couvertures ; chaque
        base doit porter ``v``, donc les n couvertures en portent exactement une
        chacune et aucune autre case de ces unites ne porte ``v``. Si un aileron
        est vrai, toute autre case de son bloc voit cet aileron et ne porte pas
        ``v``. Les deux cas tuent les memes cases : les unites de couverture
        dans le bloc de l'aileron.

        Portee declaree : chaque base porte au moins deux positions, ailerons
        compris, et les ailerons sont au plus trois cases d'un meme bloc ; la
        variante sashimi (une base a une seule position dans les couvertures)
        est donc jouee. Les deux orientations de base sont explorees, lignes
        d'abord ; un motif sans aileron reste aux poissons ordinaires
        (``x_wing``, ``swordfish``), joues avant celui-ci.
        """
        for base_type in ("ligne", "colonne"):
            for v in range(1, 10):
                bases: List[Tuple[int, List[Cell]]] = []
                for idx in range(9):
                    spots = [(r, c) for (r, c) in self._unit_cells(base_type, idx)
                             if self.grid[r][c] == 0 and v in self.cands[r][c]]
                    if 2 <= len(spots) <= n + 3:
                        bases.append((idx, spots))
                for combo in itertools.combinations(bases, n):
                    positions = [p for (_, spots) in combo for p in spots]
                    # Les couvertures sont de l'autre orientation que la base :
                    # base lignes -> couvertures colonnes, et inversement.
                    cover_of = ((lambda p: p[1]) if base_type == "ligne"
                                else (lambda p: p[0]))
                    by_box: Dict[Tuple[int, int], List[Cell]] = {}
                    for p in positions:
                        by_box.setdefault((p[0] // 3, p[1] // 3), []).append(p)
                    for (br, bc) in sorted(by_box):
                        box_cells = by_box[(br, bc)]
                        rest = [p for p in positions
                                if (p[0] // 3, p[1] // 3) != (br, bc)]
                        needed = {cover_of(p) for p in rest}
                        if len(needed) > n:
                            continue
                        pool = sorted({cover_of(p) for p in box_cells} - needed)
                        if len(pool) < n - len(needed):
                            continue
                        for extra in itertools.combinations(
                                pool, n - len(needed)):
                            covers = needed | set(extra)
                            fins = [p for p in box_cells
                                    if cover_of(p) not in covers]
                            if not 1 <= len(fins) <= 3:
                                continue        # aucun aileron, ou plus de trois
                            base_cells = set(positions)
                            targets: List[Cell] = []
                            for k in sorted(covers):
                                for other in range(9):
                                    r, c = ((other, k) if base_type == "ligne"
                                            else (k, other))
                                    if (r, c) in base_cells:
                                        continue
                                    if (r // 3, c // 3) != (br, bc):
                                        continue
                                    targets.append((r, c))
                            bases_txt = ",".join(str(i) for (i, _) in combo)
                            covers_txt = ",".join(str(k) for k in sorted(covers))
                            step = self._elim_step(
                                rule_name,
                                f"valeur {v} : {base_type}s {bases_txt} en "
                                f"couvertures {covers_txt}, aileron(s) dans le "
                                f"bloc ({br},{bc})",
                                targets, {v})
                            if step is not None:
                                return step
        return None

    def _finned_x_wing(self) -> Optional[Step]:
        return self._finned_fish(2, "finned_x_wing")

    def _finned_swordfish(self) -> Optional[Step]:
        return self._finned_fish(3, "finned_swordfish")

    # -- lot 8 (#27533) : motifs a liens forts hors poissons -----------------

    def _line_pairs(self, value: int) -> Tuple[List[Tuple[int, List[int]]],
                                               List[Tuple[int, List[int]]]]:
        """Positions de ``value`` en exactement deux exemplaires.

        Rend ``([(ligne, [colonnes])], [(colonne, [lignes])])`` : seules les
        unites qui portent la valeur dans deux cases exactement, celles dont
        les deux cases forment un lien fort.
        """
        rows_two: List[Tuple[int, List[int]]] = []
        cols_two: List[Tuple[int, List[int]]] = []
        for r in range(9):
            cols = [c for c in range(9)
                    if self.grid[r][c] == 0 and value in self.cands[r][c]]
            if len(cols) == 2:
                rows_two.append((r, cols))
        for c in range(9):
            rows = [r for r in range(9)
                    if self.grid[r][c] == 0 and value in self.cands[r][c]]
            if len(rows) == 2:
                cols_two.append((c, rows))
        return rows_two, cols_two

    def _skyscraper(self) -> Optional[Step]:
        """Skyscraper : deux unites paralleles a deux positions pour ``v``.

        Deux lignes (ou deux colonnes) ne portent ``v`` que dans deux cases
        chacune ; si l'une de ces cases est commune aux deux unites -- la
        base --, les deux bases se voient, donc au plus une est vraie. Le lien
        fort de chaque unite impose alors que l'un des deux autres bouts (les
        toits) soit vrai : ``v`` sort des cases qui voient les deux toits.
        Le motif ne suppose pas la solution unique. Orientation lignes puis
        colonnes, cases et valeurs triees, un temoin par motif.
        """
        for v in range(1, 10):
            rows_two, _ = self._line_pairs(v)
            for i in range(len(rows_two)):
                r1, cols1 = rows_two[i]
                for j in range(i + 1, len(rows_two)):
                    r2, cols2 = rows_two[j]
                    shared = sorted(set(cols1) & set(cols2))
                    if len(shared) != 1:
                        continue
                    base = shared[0]
                    top1 = (r1, cols1[0] if cols1[1] == base else cols1[1])
                    top2 = (r2, cols2[0] if cols2[1] == base else cols2[1])
                    if top1[1] == top2[1]:
                        continue  # meme paire de colonnes : c'est un x_wing
                    targets = (set(_peers(*top1)) & set(_peers(*top2))) - {
                        top1, top2, (r1, base), (r2, base)}
                    step = self._elim_step(
                        "skyscraper",
                        f"valeur {v} : lignes {r1},{r2} ancrees en colonne "
                        f"{base}, toits ({top1[0]},{top1[1]}) et "
                        f"({top2[0]},{top2[1]})",
                        targets, [v])
                    if step is not None:
                        return step
            _, cols_two = self._line_pairs(v)
            for i in range(len(cols_two)):
                c1, rows1 = cols_two[i]
                for j in range(i + 1, len(cols_two)):
                    c2, rows2 = cols_two[j]
                    shared = sorted(set(rows1) & set(rows2))
                    if len(shared) != 1:
                        continue
                    base = shared[0]
                    top1 = (rows1[0] if rows1[1] == base else rows1[1], c1)
                    top2 = (rows2[0] if rows2[1] == base else rows2[1], c2)
                    if top1[0] == top2[0]:
                        continue
                    targets = (set(_peers(*top1)) & set(_peers(*top2))) - {
                        top1, top2, (base, c1), (base, c2)}
                    step = self._elim_step(
                        "skyscraper",
                        f"valeur {v} : colonnes {c1},{c2} ancrees en ligne "
                        f"{base}, toits ({top1[0]},{top1[1]}) et "
                        f"({top2[0]},{top2[1]})",
                        targets, [v])
                    if step is not None:
                        return step
        return None

    def _two_string_kite(self) -> Optional[Step]:
        """Two-string kite : un lien fort de ligne et un de colonne.

        Une ligne ne porte ``v`` que dans deux cases, une colonne aussi ; si
        une case de la ligne et une case de la colonne tombent dans le meme
        bloc sans etre la meme case, les deux autres bouts -- les pinces --
        ne peuvent pas etre faux tous les deux : les deux cases du bloc
        seraient alors vraies ensemble, ce que le bloc interdit. ``v`` sort
        donc des cases qui voient les deux pinces. Une case commune aux deux
        liens est une charniere et non un kite : vraie, elle rend les deux
        pinces fausses, le motif ne conclut rien ; elle est ecartee. Balayage
        deterministe, un temoin par motif, sans hypothese d'unicite.
        """
        for v in range(1, 10):
            rows_two, cols_two = self._line_pairs(v)
            for (r, cols) in rows_two:
                row_cells = [(r, c) for c in cols]
                for (c, rows) in cols_two:
                    col_cells = [(rr, c) for rr in rows]
                    for a in row_cells:
                        for b in col_cells:
                            if a == b or not _same_block(a, b):
                                continue
                            free_a = (row_cells[1] if a == row_cells[0]
                                      else row_cells[0])
                            free_b = (col_cells[1] if b == col_cells[0]
                                      else col_cells[0])
                            targets = (set(_peers(*free_a))
                                       & set(_peers(*free_b))) - {
                                a, b, free_a, free_b}
                            step = self._elim_step(
                                "two_string_kite",
                                f"valeur {v} : ligne {r} et colonne {c} relient "
                                f"({a[0]},{a[1]}) ({free_a[0]},{free_a[1]}) "
                                f"et ({b[0]},{b[1]}) ({free_b[0]},{free_b[1]})",
                                targets, [v])
                            if step is not None:
                                return step
        return None

    # -- lot 4 (#27533) : wings ----------------------------------------------

    def _xy_wing(self) -> Optional[Step]:
        """XY-Wing : pivot bi-valeur {x, y} dont deux pinces bi-valeur
        {x, z} et {y, z} lui sont visibles (meme ligne, colonne ou bloc).
        Dans chaque cas possible pour le pivot, l'une des pinces vaut z,
        donc z est elimine de toute case vide visible des DEUX pinces
        (hors les trois cases de l'aile).

        Portage de la cellule 52 du carnet 08 (meme semantique) : chaque
        pince partage EXACTEMENT une valeur avec le pivot, et les deux
        ancres sont distinctes (sinon ce n'est pas une aile).

        Couplage d'ordre (invariant) : ``naked_single`` precede dans
        ``RULE_ORDER`` et chaque pas reprend au sommet, donc une case a
        candidat unique est placee avant ce scan ; les filtres
        ``len == 2`` excluent en outre structurellement les cases
        mono-valeur des pivots et pinces, et la regle reste correcte
        appelee hors ordre.
        """
        bivalue = [(r, c) for r in range(9) for c in range(9)
                   if self.grid[r][c] == 0 and len(self.cands[r][c]) == 2]
        for (pr, pc) in bivalue:
            pivot_cands = self.cands[pr][pc]
            wings = [(r, c) for (r, c) in bivalue
                     if (r, c) in _peers(pr, pc)]
            for (r1, c1), (r2, c2) in itertools.combinations(wings, 2):
                w1, w2 = self.cands[r1][c1], self.cands[r2][c2]
                anchor1 = w1 & pivot_cands
                anchor2 = w2 & pivot_cands
                if (len(anchor1) != 1 or len(anchor2) != 1
                        or anchor1 == anchor2):
                    continue
                z = next(iter(w1 - anchor1))
                if w2 - anchor2 != {z}:
                    continue
                seen = set(_peers(r1, c1)) & set(_peers(r2, c2))
                elims: List[Tuple[int, int, int]] = []
                for (r, c) in sorted(seen - {(pr, pc), (r1, c1), (r2, c2)}):
                    if self.grid[r][c] == 0 and z in self.cands[r][c]:
                        self.cands[r][c].discard(z)
                        elims.append((r, c, z))
                if elims:
                    return Step(0, "xy_wing",
                                f"pivot ({pr},{pc}) {sorted(pivot_cands)}, "
                                f"pinces ({r1},{c1}) {sorted(w1)} et "
                                f"({r2},{c2}) {sorted(w2)} : {z} elimine "
                                f"des cases visibles des deux pinces",
                                eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    def _xyz_wing(self) -> Optional[Step]:
        """XYZ-Wing : pivot tri-valeur {x, y, z} avec deux pinces
        bi-valeur {x, z} et {y, z} visibles du pivot -- quel que soit le
        cas possible pour le pivot, z sort (pivot = z, ou pince = z),
        donc z est elimine des cases vides visibles des TROIS cases
        (pivot et pinces).

        Couplage d'ordre (invariant) : comme ``_xy_wing`` -- les filtres
        ``len == 3`` (pivot) et ``len == 2`` (pinces) excluent
        structurellement les cases mono-valeur, la regle reste correcte
        appelee hors ordre.
        """
        trivalue = [(r, c) for r in range(9) for c in range(9)
                    if self.grid[r][c] == 0 and len(self.cands[r][c]) == 3]
        bivalue = [(r, c) for r in range(9) for c in range(9)
                   if self.grid[r][c] == 0 and len(self.cands[r][c]) == 2]
        for (pr, pc) in trivalue:
            xyz = self.cands[pr][pc]
            wings = [(r, c) for (r, c) in bivalue
                     if (r, c) in _peers(pr, pc) and self.cands[r][c] < xyz]
            for (r1, c1), (r2, c2) in itertools.combinations(wings, 2):
                w1, w2 = self.cands[r1][c1], self.cands[r2][c2]
                if w1 | w2 != xyz or len(w1 & w2) != 1:
                    continue
                z = next(iter(w1 & w2))
                seen = (set(_peers(pr, pc)) & set(_peers(r1, c1))
                        & set(_peers(r2, c2)))
                elims: List[Tuple[int, int, int]] = []
                for (r, c) in sorted(seen - {(pr, pc), (r1, c1), (r2, c2)}):
                    if self.grid[r][c] == 0 and z in self.cands[r][c]:
                        self.cands[r][c].discard(z)
                        elims.append((r, c, z))
                if elims:
                    return Step(0, "xyz_wing",
                                f"pivot ({pr},{pc}) {sorted(xyz)}, pinces "
                                f"({r1},{c1}) {sorted(w1)} et ({r2},{c2}) "
                                f"{sorted(w2)} : {z} elimine des cases "
                                f"visibles des trois cases",
                                eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    # -- lot 5 (#27533) : chaine XY et rectangles ----------------------------

    def _is_given(self, r: int, c: int) -> bool:
        """Vrai si (r, c) etait un indice de la grille d'origine."""
        return self.puzzle[r * 9 + c] not in "0."

    def _elim_step(self, rule: str, premises: str, targets: Iterable[Cell],
                   values: Iterable[int]) -> Optional[Step]:
        """Retire ``values`` des cases vides de ``targets`` ; rend le pas s'il y
        a eu au moins une elimination, ``None`` sans rien touche sinon."""
        elims: List[Tuple[int, int, int]] = []
        for (r, c) in sorted(set(targets)):
            if self.grid[r][c] != 0:
                continue
            for v in sorted(values):
                if v in self.cands[r][c]:
                    self.cands[r][c].discard(v)
                    elims.append((r, c, v))
        if not elims:
            return None
        return Step(0, rule, premises, eliminations=elims,
                    grid_after=grid_to_string(self.grid))

    def _value_only_in(self, cells: List[Cell], allowed: Set[Cell],
                       v: int) -> bool:
        """Vrai si, parmi ``cells``, le candidat v ne figure que dans ``allowed``."""
        return all(x in allowed for x in cells
                   if self.grid[x[0]][x[1]] == 0 and v in self.cands[x[0]][x[1]])

    def _remote_pairs(self) -> Optional[Step]:
        """Paires distantes : chaine de cases bi-valeur de meme paire.

        Deux cases consecutives se voient et portent des valeurs opposees ;
        deux extremites a distance impaire aussi, donc une case voyant les
        deux ne peut etre ni l'une ni l'autre. Deux cases qui se voient sont
        une paire nue (``naked_pair``, jouee plus tot) : la chaine compte au
        moins trois liens.

        Parcours en largeur par (case, parite), un temoin par etat. Portee
        mesuree (motifs de meme paire, graine fixee) : sur un etat satisfaisable
        le graphe d'une paire est bipartite -- un cycle impair forcerait une
        case a porter les deux valeurs -- donc chaque case n'a qu'une parite,
        tout chemin du parcours est simple, et la regle tire chaque fois
        qu'une chaine a une cible. Un etat dont le graphe n'est pas bipartite
        n'a pas de solution : l'exploration y est au mieux.
        """
        groups: Dict[Tuple[int, ...], List[Cell]] = {}
        for r in range(9):
            for c in range(9):
                if self.grid[r][c] == 0 and len(self.cands[r][c]) == 2:
                    groups.setdefault(tuple(sorted(self.cands[r][c])), []).append((r, c))
        for values, cells in sorted(groups.items()):
            members = set(cells)
            links = {x: sorted(set(_peers(*x)) & members) for x in cells}
            for start in cells:
                queue = [(start, 0)]
                parent: Dict[Tuple[Cell, int], Optional[Tuple[Cell, int]]] = {
                    (start, 0): None}
                for cur, parity in queue:
                    if parity == 1 and cur != start:
                        path = []
                        node: Optional[Tuple[Cell, int]] = (cur, parity)
                        while node is not None:
                            path.append(node[0])
                            node = parent[node]
                        path.reverse()
                        if len(path) >= 4 and len(set(path)) == len(path):
                            targets = set(_peers(*start)) & set(_peers(*cur)) - set(path)
                            step = self._elim_step(
                                "remote_pairs", f"chaine {_fmt(path)} valeurs {list(values)}",
                                targets, values)
                            if step is not None:
                                return step
                    for nxt in links[cur]:
                        state = (nxt, 1 - parity)
                        if state not in parent:
                            parent[state] = (cur, parity)
                            queue.append(state)
        return None

    def _x_chain(self) -> Optional[Step]:
        """Chaine X : une seule valeur, liens forts et faibles alternes.

        Un lien fort relie les deux seules positions d'une valeur dans une
        unite ; un lien faible relie deux cases visibles. La chaine compte au
        moins trois liens et finit comme elle commence, par un lien fort : si
        sa premiere extremite est fausse, l'autre est vraie. Les cases voyant
        les deux ne portent donc pas la valeur.

        Parcours en largeur par (case, prochain lien fort), un temoin par
        etat. Portee mesuree (motifs denses d'une valeur, graine fixee) :
        sur les motifs testes, quand l'hypothese « depart different de la
        valeur » n'aboutit a aucune contradiction, les extremites joignables
        par une chaine simple d'au plus neuf liens sont examinees -- sauf
        celles que relie au depart un lien fort : leur temoin
        est ce lien de deux cases, trop court, et leur elimination est celle
        des candidats verrouilles (``pointing_pair``, ``locked_claiming``,
        joues plus tot). Un depart qui aboutit a une contradiction n'offre
        aucune garantie de completude ; la chaine qu'il retient justifie
        toujours son elimination.
        """
        units = [cells for _, cells in self._all_units()]
        for value in range(1, 10):
            cells = [(r, c) for r in range(9) for c in range(9)
                     if self.grid[r][c] == 0 and value in self.cands[r][c]]
            members = set(cells)
            weak = {x: sorted(set(_peers(*x)) & members) for x in cells}
            strong: Dict[Cell, Set[Cell]] = {x: set() for x in cells}
            for unit in units:
                positions = [x for x in unit if x in members]
                if len(positions) == 2:
                    a, b = positions
                    strong[a].add(b)
                    strong[b].add(a)
            for start in cells:
                ends = self._alternating_ends(start, weak, strong)
                for end, path in ends.items():
                    targets = (set(_peers(*start)) & set(_peers(*end))
                               - set(path))
                    step = self._elim_step(
                        "x_chain", f"chaine {_fmt(path)} valeur {value}",
                        targets, {value})
                    if step is not None:
                        return step
        return None

    def _alternating_ends(self, start: Cell, weak: Dict[Cell, List[Cell]],
                         strong: Dict[Cell, Set[Cell]]) -> Dict[Cell, List[Cell]]:
        """Extremites des chaines X partant de ``start``, et leur temoin.

        Le parcours en largeur va de lien fort en lien faible par etat
        (case, prochain lien fort) : un etat atteint n'est pas repris. Une
        extremite est une case atteinte par un lien fort ; son temoin est le
        chemin du parcours, retenu s'il est simple et compte au moins trois
        liens. Le parcours d'un depart qui aboutit a une contradiction est
        explore au mieux.
        """
        ends: Dict[Cell, List[Cell]] = {}
        queue = [(start, True)]
        parent: Dict[Tuple[Cell, bool], Optional[Tuple[Cell, bool]]] = {
            (start, True): None}
        for cur, want_strong in queue:
            for nxt in sorted(strong[cur] if want_strong else weak[cur]):
                state = (nxt, not want_strong)
                if state in parent:
                    continue
                parent[state] = (cur, want_strong)
                if want_strong and nxt != start:
                    path: List[Cell] = []
                    node: Optional[Tuple[Cell, bool]] = state
                    while node is not None:
                        path.append(node[0])
                        node = parent[node]
                    path.reverse()
                    if len(path) >= 4 and len(set(path)) == len(path):
                        ends[nxt] = path
                queue.append(state)
        return ends

    def _xy_chain(self) -> Optional[Step]:
        """XY-Chain : chaine de cases bi-valeur C1, ..., Ck (k >= 3), deux cases
        consecutives visibles, C1 = {z, x1}, Ci = {x(i-1), xi} et
        Ck = {x(k-1), z}. Si C1 vaut x1, alors C2 vaut x2, ..., Ck vaut z ;
        sinon C1 vaut z. Dans les deux cas z sort de C1 ou de Ck : z est elimine
        de toute case vide visible des DEUX extremites, hors la chaine.

        Nature : preuve par cas bornee (deux cas pour la premiere case), sans
        essai ni retour arriere -- de meme nature que ``xy_wing``, dont elle
        est la generalisation a plus de trois cases. Chemins simples ; la
        premiere chaine qui elimine, dans l'ordre de lecture, est retenue.

        Couplage d'ordre (invariant) : comme ``_xy_wing`` -- le filtre
        ``len == 2`` exclut les cases mono-valeur, la regle reste correcte
        appelee hors ordre.
        """
        bivalue: List[Cell] = [
            (r, c) for r in range(9) for c in range(9)
            if self.grid[r][c] == 0 and len(self.cands[r][c]) == 2]
        is_bi = set(bivalue)
        links: Dict[Cell, List[Cell]] = {
            cell: [p for p in _peers(*cell) if p in is_bi] for cell in bivalue}
        for start in bivalue:
            for z in sorted(self.cands[start[0]][start[1]]):
                step = self._xy_chain_from(start, z, bivalue, is_bi, links)
                if step is not None:
                    return step
        return None

    def _xy_chain_from(self, start: Cell, z: int, bivalue: List[Cell],
                       is_bi: Set[Cell],
                       links: Dict[Cell, List[Cell]]) -> Optional[Step]:
        """Chaine XY d'origine ``start`` dont l'une des valeurs est z."""
        sr, sc = start
        # cibles : cases vides visibles de l'origine qui portent z
        targets = [p for p in _peers(sr, sc)
                   if self.grid[p[0]][p[1]] == 0 and z in self.cands[p[0]][p[1]]]
        if not targets:
            return None
        # extremites : cases bi-valeur portant z et visibles d'une cible
        ends = {(r, c) for t in targets for (r, c) in _peers(*t)
                if (r, c) in is_bi and (r, c) != start
                and z in self.cands[r][c]}
        if not ends:
            return None
        # etats (case, valeur affirmee) d'ou une extremite est encore
        # atteignable ; seuls ces etats sont explores (sur-approximation
        # legitime : elle ne retire que des branches sans extremite)
        good: Set[Tuple[Cell, int]] = {(e, z) for e in ends}
        changed = True
        while changed:
            changed = False
            for cur in bivalue:
                for asserted in self.cands[cur[0]][cur[1]]:
                    if (cur, asserted) in good:
                        continue
                    for nxt in links[cur]:
                        cs = self.cands[nxt[0]][nxt[1]]
                        if asserted in cs and (nxt, next(iter(cs - {asserted}))) in good:
                            good.add((cur, asserted))
                            changed = True
                            break
        other_start = next(iter(self.cands[sr][sc] - {z}))
        if (start, other_start) not in good:
            return None
        path = [start]
        on_path = {start}
        found: Optional[Tuple[List[Cell], List[Tuple[int, int, int]]]] = None

        def walk(cur: Cell, link: int) -> bool:
            """Prolonge la chaine sous l'hypothese « ``cur`` vaut ``link`` » :
            la case bi-valeur visible suivante, si elle porte ``link``, ne
            peut le prendre et vaut son autre candidat."""
            nonlocal found
            for nxt in links[cur]:
                if nxt in on_path:
                    continue
                cs = self.cands[nxt[0]][nxt[1]]
                if link not in cs:
                    continue
                other = next(iter(cs - {link}))
                if (nxt, other) not in good:
                    continue
                if other == z and nxt in ends and len(path) >= 2:
                    elims: List[Tuple[int, int, int]] = []
                    seen = set(_peers(sr, sc)) & set(_peers(*nxt))
                    for (r, c) in sorted(seen - on_path - {nxt}):
                        if self.grid[r][c] == 0 and z in self.cands[r][c]:
                            elims.append((r, c, z))
                    if elims:
                        found = (path + [nxt], elims)
                        return True
                path.append(nxt)
                on_path.add(nxt)
                if walk(nxt, other):
                    return True
                path.pop()
                on_path.discard(nxt)
            return False

        if not walk(start, other_start) or found is None:
            return None
        chain, elims = found
        for (r, c, v) in elims:
            self.cands[r][c].discard(v)
        return Step(0, "xy_chain",
                    "chaine " + " -> ".join(
                        f"({r},{c}) {sorted(self.cands[r][c])}" for (r, c) in chain)
                    + f" : {z} elimine des cases visibles des deux extremites",
                    eliminations=elims,
                    grid_after=grid_to_string(self.grid))

    def _unique_rectangle(self) -> Optional[Step]:
        """Unique Rectangle, six types sur un meme lemme.

        Lemme (cf. ``_deadly_rectangles``) : si les quatre coins d'un
        rectangle a cheval sur exactement deux blocs ne prennent que deux
        valeurs a et b, et qu'aucun n'est un indice, l'echange a <-> b donne
        une seconde solution. Une grille a solution unique n'en contient donc
        aucun sans coin indice : au moins un coin sort de {a, b}. Ici les
        quatre coins sont vides -- donc non indices -- et portent tous a et
        b ; un coin « serre » a exactement {a, b} pour candidats, un coin
        « lache » en porte d'autres.

        - type 1 : trois coins serres ; le quatrieme quitte a et b.
        - types 2 et 5 : deux (resp. trois) coins laches ont les memes
          candidats {a, b, c} ; l'un d'eux vaut c, retire des cases vides qui
          les voient tous.
        - type 3 : deux coins laches alignes, d'extras E (m valeurs), et sur
          leur ligne m - 1 cases dont les candidats sont dans E. Les deux
          laches ne prennent pas tous deux un extra (il resterait m - 2
          valeurs pour m - 1 cases d'une meme ligne) ; s'ils prennent a et b,
          les deux serres prennent l'un a, l'autre b, chacun dans la ligne
          d'un lache : motif mortel. Donc l'un vaut a ou b, l'autre un extra,
          et les m + 1 cases valent exactement E plus l'une de a, b : E sort
          de leurs visibles communs.
        - type 4 : deux coins laches alignes, et une unite qui les contient
          (leur ligne, ou leur bloc) ne porte v (l'une de a, b) qu'en eux. Si
          un lache vaut l'autre valeur w, son serre vaut v, le second lache
          vaut v aussi, et son serre w : motif mortel. Donc aucun des deux ne
          vaut w. L'unite doit en outre porter la valeur : au moins une case
          vide de l'unite peut la prendre (sinon le filtre qui retient les
          cases vides porteuses de v est vide et la regle se declenche a
          vide), et aucune case fixee de l'unite ne la porte (la valeur y
          serait deja placee, l'echange a <-> b ne donnerait plus une seconde
          solution, et l'elimination de w serait fausse).
        - type 6 : deux coins serres en diagonale, et v n'a d'autre place
          dans les deux lignes et les deux colonnes qu'en des coins. Un serre
          qui vaut l'autre valeur force les deux laches a v, et le second
          serre a l'autre valeur : motif complet. Donc les serres valent v.

        Nature : technique d'unicite -- la regle suppose la grille a solution
        unique (hypothese du corpus, que ``verify_trace`` controlle ; elle est
        fausse sur une grille a plusieurs solutions). Un coin indice casserait
        l'argument de l'echange ; les coins traites sont vides, donc non
        indices.

        Couplage d'ordre (invariant) : ``naked_single`` precede et chaque pas
        reprend au sommet ; une case resolue n'a plus de candidats et sort
        structurellement des motifs.
        """
        for rect in _RECTANGLES:
            cs = [self.cands[x[0]][x[1]] for x in rect]
            for a, b in itertools.combinations(
                    sorted(cs[0] & cs[1] & cs[2] & cs[3]), 2):
                tight = [i for i in range(4) if cs[i] == {a, b}]
                loose = [i for i in range(4) if i not in tight]
                step = self._ur_step(rect, cs, tight, loose, a, b)
                if step is not None:
                    return step
        return None

    def _ur_step(self, rect: Rect, cs: List[Set[int]], tight: List[int],
                 loose: List[int], a: int, b: int) -> Optional[Step]:
        """Pas d'Unique Rectangle (types 1 a 6) sur ``rect`` pour le couple
        {a, b} ; ``None`` si aucun type n'elimine."""
        head = f"rectangle {_fmt(rect)} valeurs [{a}, {b}], "
        # -- type 1 : trois coins serres
        if len(tight) == 3:
            x = rect[loose[0]]
            return self._elim_step(
                "unique_rectangle",
                head + f"type 1 : trois coins reduits a [{a}, {b}], {_fmt([x])} "
                       f"ne peut etre ni {a} ni {b}",
                [x], {a, b})
        # -- types 2 et 5 : tous les laches ont memes candidats {a, b, c}
        loose_sets = [cs[i] for i in loose]
        if (loose and all(s == loose_sets[0] for s in loose_sets)
                and len(loose_sets[0]) == 3):
            (c,) = loose_sets[0] - {a, b}
            cells = [rect[i] for i in loose]
            seen = set(_peers(*cells[0]))
            for x in cells[1:]:
                seen &= set(_peers(*x))
            step = self._elim_step(
                "unique_rectangle",
                head + f"{'type 2' if len(cells) == 2 else 'type 5'} : "
                       f"{_fmt(cells)} portent tous [{a}, {b}, {c}] et l'un "
                       f"vaut {c}",
                seen - set(rect), {c})
            if step is not None:
                return step
        # -- types 3 et 4 : deux coins laches alignes
        if len(loose) == 2 and _same_line(rect[loose[0]], rect[loose[1]]):
            p1, p2 = rect[loose[0]], rect[loose[1]]
            line = ([(p1[0], cc) for cc in range(9)] if p1[0] == p2[0]
                    else [(rr, p1[1]) for rr in range(9)])
            extras = (cs[loose[0]] | cs[loose[1]]) - {a, b}
            # type 3
            if len(extras) >= 2:
                extra_cells = [
                    x for x in line
                    if x not in (p1, p2) and self.grid[x[0]][x[1]] == 0
                    and self.cands[x[0]][x[1]]
                    and self.cands[x[0]][x[1]] <= extras]
                if len(extra_cells) == len(extras) - 1:
                    seen = set(_peers(*p1)) & set(_peers(*p2))
                    for x in extra_cells:
                        seen &= set(_peers(*x))
                    step = self._elim_step(
                        "unique_rectangle",
                        head + f"type 3 : {_fmt([p1, p2])} portent [{a}, {b}] et "
                               f"{sorted(extras)}, avec {_fmt(extra_cells)} : "
                               f"{sorted(extras)} elimines de leurs visibles communs",
                        seen - {p1, p2} - set(extra_cells), extras)
                    if step is not None:
                        return step
            # type 4
            units: List[List[Cell]] = [line]
            if _same_block(p1, p2):
                br, bc = 3 * (p1[0] // 3), 3 * (p1[1] // 3)
                units.append([(r, c) for r in range(br, br + 3)
                              for c in range(bc, bc + 3)])
            # Les deux conditions de l'unite : la valeur v n'a d'autre place
            # qu'en les deux coins laches, et elle n'y est pas deja placee.
            # La premiere est enoncee sans filtre : le filtre "case vide qui
            # porte v" ne doit pas retenir de case, sinon la regle se
            # declenche sans que la valeur soit placee dans l'unite. La
            # seconde exclut une case fixee qui porte v : la valeur y serait
            # deja placee, l'argument d'echange ne vaudrait plus, et
            # l'elimination de l'autre valeur serait fausse.
            for v, w in ((a, b), (b, a)):
                for unit in units:
                    porteurs = [x for x in unit
                                if self.grid[x[0]][x[1]] == 0
                                and v in self.cands[x[0]][x[1]]]
                    fixees = [x for x in unit if self.grid[x[0]][x[1]] == v]
                    if (porteurs
                            and all(x in (p1, p2) for x in porteurs)
                            and not fixees):
                        step = self._elim_step(
                            "unique_rectangle",
                            head + f"type 4 : {v} n'a d'autre place, dans une "
                                   f"unite contenant {_fmt([p1, p2])}, qu'en "
                                   f"l'une des deux",
                            [p1, p2], {w})
                        if step is not None:
                            return step
        # -- type 6 : deux coins serres en diagonale
        if len(tight) == 2 and not _same_line(rect[tight[0]], rect[tight[1]]):
            t1, t2 = rect[tight[0]], rect[tight[1]]
            lines = [[(t1[0], c) for c in range(9)], [(t2[0], c) for c in range(9)],
                     [(r, t1[1]) for r in range(9)], [(r, t2[1]) for r in range(9)]]
            corners = set(rect)
            for v, w in ((a, b), (b, a)):
                if all(x in corners for ln in lines for x in ln
                       if self.grid[x[0]][x[1]] == 0
                       and v in self.cands[x[0]][x[1]]):
                    step = self._elim_step(
                        "unique_rectangle",
                        head + f"type 6 : {v} n'a d'autre place, dans les deux "
                               f"lignes et les deux colonnes du rectangle, "
                               f"qu'en ses coins ; {_fmt([t1, t2])} valent {v}",
                        [t1, t2], {w})
                    if step is not None:
                        return step
        return None

    def _hidden_rectangle(self) -> Optional[Step]:
        """Hidden Rectangle : un coin serre {a, b} et son diagonal D, qui
        porte aussi {a, b}. Si a n'a pas d'autre place, dans la ligne de D ni
        dans la colonne de D, que D et le coin adjacent, alors D ne vaut pas
        b : D = b forcerait les deux coins adjacents a valoir a, et le coin
        serre, qui les voit tous deux, vaudrait b : motif mortel. Meme
        conclusion en echangeant a et b.

        Nature : technique d'unicite (comme ``_unique_rectangle``) ; les
        coins sont vides, donc non indices.
        """
        for rect in _RECTANGLES:
            cs = [self.cands[x[0]][x[1]] for x in rect]
            for a, b in itertools.combinations(
                    sorted(cs[0] & cs[1] & cs[2] & cs[3]), 2):
                for i in range(4):
                    if cs[i] != {a, b}:
                        continue
                    d = rect[3 - i]
                    row_mate = next(x for x in rect if x != d and x[0] == d[0])
                    col_mate = next(x for x in rect if x != d and x[1] == d[1])
                    for v, w in ((a, b), (b, a)):
                        if (self._value_only_in([(d[0], c) for c in range(9)],
                                                {d, row_mate}, v)
                                and self._value_only_in([(r, d[1]) for r in range(9)],
                                                        {d, col_mate}, v)):
                            step = self._elim_step(
                                "hidden_rectangle",
                                f"rectangle {_fmt(rect)} valeurs [{a}, {b}], "
                                f"{_fmt([rect[i]])} bi-valeur : {v} n'a d'autre "
                                f"place, dans la ligne et la colonne de "
                                f"{_fmt([d])}, qu'en {_fmt([d])} ou un coin "
                                f"adjacent ; {w} elimine de {_fmt([d])}",
                                [d], {w})
                            if step is not None:
                                return step
        return None

    def _avoidable_rectangle(self) -> Optional[Step]:
        """Avoidable Rectangle (types 1 et 2) : le motif mortel de
        ``_unique_rectangle``, lu sur des coins deja resolus. Un indice ne
        s'echange pas et casserait l'argument : aucun des quatre coins n'en
        est un. C'est une technique d'unicite, comme les deux autres
        rectangles (l'echange donnerait une seconde solution).

        - type 1 : trois coins resolus -- deux diagonaux valent p, le
          troisieme vaut q -- et le quatrieme est vide : il ne vaut pas q.
        - type 2 : deux coins resolus alignes valent a et b ; chacun des deux
          coins vides en face ne voit pas l'un des deux (il est sur sa ligne
          ou sa colonne) et vaudrait la valeur de l'autre dans le motif. Si
          tous deux n'ont que cette valeur et une meme valeur c en candidats,
          le motif complet est evite par l'un d'eux : l'un vaut c, retire des
          cases vides qui les voient tous deux.

        Couplage d'ordre (invariant) : ``naked_single`` precede et chaque pas
        reprend au sommet ; une case resolue est placee avant ce scan.
        """
        for rect in _RECTANGLES:
            if any(self._is_given(*x) for x in rect):
                continue
            values = [self.grid[x[0]][x[1]] for x in rect]
            # -- type 1
            for e in range(4):
                q_i = 3 - e
                p_idx = [i for i in range(4) if i not in (e, q_i)]
                if values[e] != 0 or any(values[i] == 0
                                         for i in range(4) if i != e):
                    continue
                if values[p_idx[0]] != values[p_idx[1]]:
                    continue
                p, q = values[p_idx[0]], values[q_i]
                if p == q:
                    continue
                step = self._elim_step(
                    "avoidable_rectangle",
                    f"rectangle {_fmt(rect)} type 1 : "
                    f"{_fmt([rect[p_idx[0]], rect[p_idx[1]]])} valent {p}, "
                    f"{_fmt([rect[q_i]])} vaut {q}, aucun n'est un indice ; "
                    f"{q} elimine de {_fmt([rect[e]])}",
                    [rect[e]], {q})
                if step is not None:
                    return step
            # -- type 2
            for (i1, i2), (j1, j2) in _AR_PAIRS:
                a, b = values[i1], values[i2]
                if 0 in (a, b) or a == b:
                    continue
                if values[j1] != 0 or values[j2] != 0:
                    continue
                u1, u2 = rect[j1], rect[j2]
                cu1 = self.cands[u1[0]][u1[1]]
                cu2 = self.cands[u2[0]][u2[1]]
                # valeur du motif attendue en un coin vide : celle du coin
                # resolu qu'il ne voit pas (celui qu'il voit est sur sa ligne
                # ou sa colonne, sa valeur en est deja sortie)
                want1 = a if _same_line(u1, rect[i2]) else b
                want2 = b if _same_line(u2, rect[i1]) else a
                if want1 not in cu1 or want2 not in cu2:
                    continue        # motif complet deja impossible
                extra1, extra2 = cu1 - {want1}, cu2 - {want2}
                if len(extra1) != 1 or extra1 != extra2:
                    continue
                (c,) = extra1
                seen = set(_peers(*u1)) & set(_peers(*u2))
                step = self._elim_step(
                    "avoidable_rectangle",
                    f"rectangle {_fmt(rect)} type 2 : "
                    f"{_fmt([rect[i1], rect[i2]])} valent {a} et {b}, aucun "
                    f"indice ; {_fmt([u1])} porte {sorted(cu1)} et {_fmt([u2])} "
                    f"{sorted(cu2)}, et le motif complet est evite : l'un "
                    f"vaut {c}",
                    seen - set(rect), {c})
                if step is not None:
                    return step
        return None

    # -- lot 7 (#27533) : coloriage simple et W-Wing --------------------------

    def _strong_links(self, value: int) -> Tuple[List[Cell], Dict[Cell, List[Cell]]]:
        """Graphe des liens forts d'une valeur.

        Deux cases portant ``value`` sont reliees si une unite ne contient
        qu'elles pour cette valeur : si l'une est fausse, l'autre est vraie.
        Rend les cases triees et leurs voisins, tries eux aussi.
        """
        cells = [(r, c) for r in range(9) for c in range(9)
                 if self.grid[r][c] == 0 and value in self.cands[r][c]]
        members = set(cells)
        links: Dict[Cell, List[Cell]] = {x: [] for x in cells}
        for _, unit in self._all_units():
            positions = [x for x in unit if x in members]
            if len(positions) == 2:
                a, b = positions
                links[a].append(b)
                links[b].append(a)
        return cells, {x: sorted(set(v)) for x, v in links.items()}

    def _simple_coloring(self) -> Optional[Step]:
        """Coloriage simple : les deux couleurs d'une chaine de liens forts.

        Pour une valeur v, les liens forts forment un graphe ; une composante
        sans arete se traversant est bipartite, donc ses cases se repartissent
        en deux couleurs et **l'une des deux vaut v partout** (deux cases
        consecutives ont des couleurs opposees, et une unite a deux seules
        positions impose que l'une d'elles vaille v).

        Deux consequences, dans les deux cas sans essai ni retour arriere :

        * **conflit** -- deux cases d'une meme couleur se voient : elles
          partagent une unite, donc ne peuvent valoir v toutes les deux. Cette
          couleur est fausse partout : v sort de toutes ses cases (et y reste
          dans l'autre couleur).
        * **double visibilite** -- une case hors de la composante voit une case
          de chaque couleur : elle voit la case qui vaut v, quelle que soit la
          couleur retenue, donc elle ne porte pas v.

        Une composante de deux cases (un seul lien fort) ne peut rien
        eliminer : ses deux cases sont de couleurs opposees, donc sans
        conflit, et toute case qui en verrait une de chaque serait une
        troisieme position dans leur unite commune. Elle est ignoree. Une
        composante non bipartite (cycle impair) est sans solution et n'est
        pas coloree : le coloriage « v / non v » d'un etat qui en a une rend
        toujours le graphe bipartite. Parcours deterministe : valeurs, cases,
        composantes et voisins sont tries, un temoin par composante.

        Portee mesuree (motifs d'une valeur, graine fixee) : le parcours
        colore chaque composante entierement avant d'eliminer, donc toute
        paire en conflit et toute case voyant les deux couleurs est trouvee
        des qu'elle existe dans une composante bipartite d'au moins trois
        cases. Sur les six corpus du pilote (187 grilles), la regle ne tire
        aucun pas a cette place : une case qui voit deux couleurs opposees
        voit les deux bouts d'un chemin de liens forts de longueur impaire,
        dont ``x_chain`` (jouee plus tot) retire deja la valeur. Jouee avant
        les chaines, elle y tire 37 pas (31 double visibilite, 6 conflits) et
        resout les memes grilles. Le conflit de couleur est la seule
        elimination qui lui soit propre ; aucun des six corpus n'en porte a
        cette place.
        """
        for value in range(1, 10):
            cells, links = self._strong_links(value)
            color: Dict[Cell, int] = {}
            for start in cells:
                if start in color:
                    continue
                color[start] = 0
                queue = [start]
                component: List[Cell] = []
                bipartite = True
                for cur in queue:
                    component.append(cur)
                    for nxt in links[cur]:
                        if nxt not in color:
                            color[nxt] = 1 - color[cur]
                            queue.append(nxt)
                        elif color[nxt] == color[cur]:
                            bipartite = False
                if len(component) < 3 or not bipartite:
                    continue
                members = set(component)
                by_color = {k: sorted(x for x in component if color[x] == k)
                            for k in (0, 1)}
                chain = _fmt(component)
                # conflit : une unite porte deux cases d'une meme couleur
                conflict = False
                for k in (0, 1):
                    group = by_color[k]
                    for i, a in enumerate(group):
                        seen = set(_peers(*a)) & set(group[i + 1:])
                        if seen:
                            step = self._elim_step(
                                "simple_coloring",
                                f"valeur {value}, chaine {chain} : couleur "
                                f"{k} en conflit ({_fmt([a])} et {_fmt(sorted(seen))} "
                                f"se voient) ; {value} elimine de toute la couleur",
                                group, {value})
                            if step is not None:
                                return step
                            conflict = True
                            break
                    if conflict:
                        break
                # double visibilite : une case voyant une case de chaque couleur
                seen_by = {
                    k: {x for cell in by_color[k] for x in _peers(*cell)}
                    for k in (0, 1)}
                targets = sorted((seen_by[0] & seen_by[1]) - members)
                step = self._elim_step(
                    "simple_coloring",
                    f"valeur {value}, chaine {chain} : cases visibles des deux "
                    f"couleurs {_fmt(by_color[0])} / {_fmt(by_color[1])}",
                    targets, {value})
                if step is not None:
                    return step
        return None

    def _w_wing(self) -> Optional[Step]:
        """W-Wing : deux ailes bi-valeur reliees par un lien fort.

        Deux ailes W1 et W2 portent la meme paire {x, y} et **ne se voient
        pas**. Une unite n'a que deux positions P et Q pour x, hors des ailes,
        avec W1 qui voit P et W2 qui voit Q : l'un de P, Q vaut x, donc l'aile
        qui le voit ne vaut pas x et vaut y. **Dans tous les cas au moins une
        aile vaut y** ; y sort donc de toute case voyant les deux ailes.

        Deux ailes qui se verraient formeraient une paire nue (``naked_pair``,
        jouee plus tot) : elles sont exclues. Aucune hypothese d'unicite,
        aucune recherche : deux cas pour x dans l'unite du lien fort.

        Portee mesuree (motifs sculptes) : toutes les paires d'ailes de meme
        paire et toutes les unites a deux positions sont examinees dans
        l'ordre de lecture ; le premier motif qui elimine est retenu.
        """
        units = [cells for _, cells in self._all_units()]
        for r1 in range(9):
            for c1 in range(9):
                if self.grid[r1][c1] != 0 or len(self.cands[r1][c1]) != 2:
                    continue
                w1 = (r1, c1)
                pair = self.cands[r1][c1]
                x, y = sorted(pair)
                for r2 in range(9):
                    for c2 in range(9):
                        w2 = (r2, c2)
                        if w2 <= w1 or self.cands[r2][c2] != pair:
                            continue
                        if w2 in _peers(r1, c1) or self.grid[r2][c2] != 0:
                            continue
                        for link_value in (x, y):
                            other = y if link_value == x else x
                            for unit in units:
                                positions = [
                                    p for p in unit
                                    if self.grid[p[0]][p[1]] == 0
                                    and link_value in self.cands[p[0]][p[1]]]
                                if len(positions) != 2:
                                    continue
                                p, q = positions
                                if p in (w1, w2) or q in (w1, w2):
                                    continue
                                for a, b in ((p, q), (q, p)):
                                    if (a not in _peers(*w1)
                                            or b not in _peers(*w2)):
                                        continue
                                    targets = sorted(
                                        set(_peers(*w1)) & set(_peers(*w2)))
                                    step = self._elim_step(
                                        "w_wing",
                                        f"ailes {_fmt([w1, w2])} portent "
                                        f"{sorted(pair)} ; lien fort sur "
                                        f"{link_value} entre {_fmt([a])} "
                                        f"(vu de la premiere aile) et "
                                        f"{_fmt([b])} (vu de la seconde) : "
                                        f"{other} elimine des cases visibles "
                                        f"des deux ailes",
                                        targets, {other})
                                    if step is not None:
                                        return step
        return None

    # -- lot 11 (#27533) : rectangle vide -------------------------------------

    def _empty_rectangle(self) -> Optional[Step]:
        """Rectangle vide : les places d'une valeur confinees en L dans un bloc.

        Dans un bloc, les places d'une valeur v -- de 2 a 4 cases vides -- sont
        toutes sur une meme ligne ``er_row`` ou une meme colonne ``er_col``, et
        le coin ``(er_row, er_col)`` ne porte pas v. Soit un lien fort de v dans
        une colonne (resp. une ligne) : une extremite, le pivot, est sur
        ``er_row`` (resp. ``er_col``) et les deux extremites sont hors du bloc.
        Alors v sort de la case qui partage la ligne (resp. la colonne) de
        l'autre extremite et la colonne ``er_col`` (resp. la ligne ``er_row``)
        du rectangle vide -- a condition que cette cible soit hors du bloc.

        Preuve (cas colonne) : supposons la cible vraie. L'autre extremite du
        lien fort la voit, donc est fausse ; le pivot est alors vrai. Un pivot
        vrai elimine toutes les places de v de sa ligne, une cible vraie
        elimine celles de sa colonne : toutes les places du bloc tombent,
        contradiction. Le cas ligne est le transpose. Une cible dans le bloc
        rompt la preuve : vraie, elle est elle-meme la place de v du bloc et
        rien ne se contredit -- temoin negatif couvert par test. Aucune
        hypothese d'unicite, aucun essai ; balayage deterministe, un temoin
        par motif.
        """
        for br in range(3):
            for bc in range(3):
                block = [(3 * br + i, 3 * bc + j)
                         for i in range(3) for j in range(3)]
                in_block = set(block)
                for v in range(1, 10):
                    spots = [(r, c) for (r, c) in block
                             if self.grid[r][c] == 0 and v in self.cands[r][c]]
                    if not 2 <= len(spots) <= 4:
                        continue
                    rows = sorted({r for r, _ in spots})
                    cols = sorted({c for _, c in spots})
                    if len(rows) < 2 or len(cols) < 2:
                        continue
                    for er_row in rows:
                        for er_col in cols:
                            if not all(r == er_row or c == er_col
                                       for r, c in spots):
                                continue
                            if (self.grid[er_row][er_col] == 0
                                    and v in self.cands[er_row][er_col]):
                                continue
                            for orientation in ("colonne", "ligne"):
                                step = self._er_conjugate(
                                    v, er_row, er_col, in_block, orientation)
                                if step is not None:
                                    return step
        return None

    def _er_conjugate(self, v: int, er_row: int, er_col: int,
                      in_block: Set[Cell], orientation: str) -> Optional[Step]:
        """Lien fort qui conclut le rectangle vide (cf. ``_empty_rectangle``)."""
        for idx in range(9):
            spots = [(r, c) for (r, c) in self._unit_cells(orientation, idx)
                     if self.grid[r][c] == 0 and v in self.cands[r][c]]
            if len(spots) != 2:
                continue
            a, b = spots
            for pivot, strong in ((a, b), (b, a)):
                if orientation == "colonne":
                    if pivot[0] != er_row:
                        continue
                    target = (strong[0], er_col)
                else:
                    if pivot[1] != er_col:
                        continue
                    target = (er_row, strong[1])
                if pivot in in_block or strong in in_block:
                    continue
                # Une cible dans le bloc est elle-meme une place de v : vraie,
                # elle fournit la place du bloc et la contradiction s'evanouit.
                if target in in_block or target in (pivot, strong):
                    continue
                if self.grid[target[0]][target[1]] != 0:
                    continue
                if v not in self.cands[target[0]][target[1]]:
                    continue
                step = self._elim_step(
                    "empty_rectangle",
                    f"rectangle vide de coin ({er_row},{er_col}) et lien fort "
                    f"de {orientation} {idx} entre ({pivot[0]},{pivot[1]}) et "
                    f"({strong[0]},{strong[1]}) : {v} elimine en "
                    f"({target[0]},{target[1]})",
                    [target], [v])
                if step is not None:
                    return step
        return None

    def _bug_plus_one(self) -> Optional[Step]:
        """Une technique d'unicite : un candidat evite une seconde completion.

        En retirant le candidat surnumeraire, chaque case vide est bivalente
        et chaque chiffre manquant a exactement deux positions par unite.
        Toute completion evitant ce candidat admet alors une completion
        distincte obtenue en echangeant les deux candidats de chaque case.
        La deduction suppose donc que la grille possede une solution unique.
        """
        empty = [(r, c) for r in range(9) for c in range(9)
                 if not self.grid[r][c]]
        triples = [(r, c) for r, c in empty if len(self.cands[r][c]) == 3]
        if len(triples) != 1 or any(len(self.cands[r][c]) != 2
                                    for r, c in empty if (r, c) != triples[0]):
            return None
        row, col = triples[0]
        for extra in sorted(self.cands[row][col]):
            valid = True
            for _, unit in self._all_units():
                present = {self.grid[r][c] for r, c in unit if self.grid[r][c]}
                for digit in range(1, 10):
                    count = sum(digit in self.cands[r][c]
                                and not ((r, c) == (row, col) and digit == extra)
                                for r, c in unit if not self.grid[r][c])
                    if count != (0 if digit in present else 2):
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                elims = self._place(row, col, extra)
                return Step(0, "bug_plus_one",
                            f"unicite BUG+1 : case ({row},{col}), candidat {extra}",
                            placements=[(row, col, extra)], eliminations=elims,
                            grid_after=grid_to_string(self.grid))
        return None

    def _xor_coloring(self) -> Optional[Step]:
        """Colorie les liens exclusifs entre candidats, sans hypothese d'unicite.

        Les deux candidats d'une case bivalente et les deux places d'un chiffre
        dans une unite sont des paires XOR. Dans une composante connexe
        bipartie, une couleur entiere est vraie et l'autre fausse. Un candidat
        incompatible avec au moins un membre de chaque couleur est donc faux.
        Les composantes impaires sont ignorees : elles ne certifient pas un etat
        valide. Le graphe est construit avant toute elimination.
        """
        Node = Tuple[int, int, int]
        links: Dict[Node, Set[Node]] = {}

        def connect(a: Node, b: Node) -> None:
            links.setdefault(a, set()).add(b)
            links.setdefault(b, set()).add(a)

        for r in range(9):
            for c in range(9):
                values = sorted(self.cands[r][c]) if self.grid[r][c] == 0 else []
                if len(values) == 2:
                    connect((r, c, values[0]), (r, c, values[1]))
        units = (
            [[(r, c) for c in range(9)] for r in range(9)]
            + [[(r, c) for r in range(9)] for c in range(9)]
            + [[(3 * br + i, 3 * bc + j) for i in range(3) for j in range(3)]
               for br in range(3) for bc in range(3)]
        )
        for unit in units:
            for value in range(1, 10):
                spots = [(r, c, value) for r, c in unit
                         if self.grid[r][c] == 0 and value in self.cands[r][c]]
                if len(spots) == 2:
                    connect(*spots)

        def conflicts(a: Node, b: Node) -> bool:
            return (a[:2] == b[:2] and a[2] != b[2]) or (
                a[2] == b[2] and a[:2] != b[:2]
                and b[:2] in _peers(*a[:2]))

        colors: Dict[Node, int] = {}
        for start in sorted(links):
            if start in colors:
                continue
            colors[start] = 0
            component = [start]
            bipartite = True
            for node in component:
                for neighbor in sorted(links[node]):
                    if neighbor not in colors:
                        colors[neighbor] = 1 - colors[node]
                        component.append(neighbor)
                    elif colors[neighbor] == colors[node]:
                        bipartite = False
            if not bipartite:
                continue
            groups = [[n for n in component if colors[n] == color]
                      for color in (0, 1)]
            for r in range(9):
                for c in range(9):
                    if self.grid[r][c] != 0:
                        continue
                    for value in sorted(self.cands[r][c]):
                        target = (r, c, value)
                        if all(any(conflicts(target, n) for n in group)
                               for group in groups):
                            self.cands[r][c].remove(value)
                            return Step(0, "xor_coloring",
                                        f"candidat ({r},{c})={value} incompatible "
                                        f"avec les couleurs XOR {sorted(groups[0])} "
                                        f"et {sorted(groups[1])}",
                                        eliminations=[target],
                                        grid_after=grid_to_string(self.grid))
        return None

    def _aic(self) -> Optional[Step]:
        """Chaine alternant liens forts et faibles entre candidats individuels.

        Les extremites d'une chaine commencant et finissant par un lien fort
        ne peuvent etre toutes deux fausses. Un candidat incompatible avec les
        deux est donc eliminable. Le parcours borne a neuf liens conserve au
        plus un chemin par etat : il est correct mais ne promet pas d'exhaustivite.
        """
        Node = Tuple[int, int, int]
        nodes: Set[Node] = {(r, c, v) for r in range(9) for c in range(9)
                            if not self.grid[r][c] for v in self.cands[r][c]}
        strong: Dict[Node, Set[Node]] = {node: set() for node in nodes}
        weak: Dict[Node, Set[Node]] = {node: set() for node in nodes}

        def connect(graph: Dict[Node, Set[Node]], a: Node, b: Node) -> None:
            graph[a].add(b)
            graph[b].add(a)

        def incompatible(a: Node, b: Node) -> bool:
            return (a[:2] == b[:2] and a[2] != b[2]) or (
                a[2] == b[2] and a[:2] != b[:2]
                and b[:2] in _peers(*a[:2]))

        for node in nodes:
            r, c, value = node
            weak[node].update((r, c, v) for v in self.cands[r][c] if v != value)
            weak[node].update((pr, pc, value) for pr, pc in _peers(r, c)
                              if (pr, pc, value) in nodes)
        for r in range(9):
            for c in range(9):
                values = sorted(self.cands[r][c]) if not self.grid[r][c] else []
                if len(values) == 2:
                    connect(strong, (r, c, values[0]), (r, c, values[1]))
        for _, unit in self._all_units():
            for value in range(1, 10):
                positions = [(r, c, value) for r, c in unit
                             if (r, c, value) in nodes]
                if len(positions) == 2:
                    connect(strong, positions[0], positions[1])

        for start in sorted(nodes):
            queue = [(start, True, [start])]
            visited = {(start, True)}
            for current, want_strong, path in queue:
                if len(path) > 9:
                    continue
                for neighbor in sorted(strong[current] if want_strong else weak[current]):
                    state = (neighbor, not want_strong)
                    if neighbor in path or state in visited:
                        continue
                    new_path = path + [neighbor]
                    visited.add(state)
                    if want_strong and len(new_path) >= 4:
                        for target in sorted(nodes - set(new_path)):
                            if incompatible(target, start) and incompatible(target, neighbor):
                                r, c, value = target
                                self.cands[r][c].remove(value)
                                return Step(0, "aic", f"chaine {new_path}",
                                            eliminations=[target],
                                            grid_after=grid_to_string(self.grid))
                    queue.append((neighbor, not want_strong, new_path))
        return None

    def _als_xz(self) -> Optional[Step]:
        """Deux ensembles presque verrouilles lies par un candidat restreint.

        Un ensemble presque verrouille (ALS) est un groupe de k cases d'une
        meme unite dont l'union des candidats compte k+1 valeurs ; une case
        bivalente en est un. Soient A et B deux ALS sans case commune et X un
        candidat commun dont toutes les places dans A voient toutes ses places
        dans B : X ne peut pas figurer a la fois dans A et dans B. Soit Z un
        autre candidat commun et t une case hors de A et B qui voit toutes les
        places de Z dans A et dans B. Si t valait Z, A et B perdraient Z : k
        cases pour k valeurs, donc chacun contiendrait X, ce que la restriction
        interdit. Z est donc elimine de t.

        Les ALS qui se chevauchent et la forme a deux candidats restreints ne
        sont pas traites : la regle est correcte, pas exhaustive.
        """
        def bit(cell: Cell) -> int:
            return 1 << (9 * cell[0] + cell[1])

        peers: Dict[Cell, int] = {
            (r, c): sum(bit(p) for p in _peers(r, c))
            for r in range(9) for c in range(9) if self.grid[r][c] == 0}
        places = {v: sum(bit((r, c)) for r, c in peers if v in self.cands[r][c])
                  for v in range(1, 10)}

        # Les combinaisons d'une unite sont triees : un groupe aligne dans un
        # bloc, vu par deux unites, n'est retenu qu'une fois.
        found: Dict[Tuple[Cell, ...], Set[int]] = {}
        for _, unit in self._all_units():
            empty = [cell for cell in unit if cell in peers]
            for size in range(1, len(empty)):
                for cells in itertools.combinations(empty, size):
                    values = set().union(*(self.cands[r][c] for r, c in cells))
                    if len(values) == size + 1:
                        found[cells] = values

        # Par ALS : ses cases, et par valeur les places et les cases qui les
        # voient toutes (masques de 81 bits).
        sets = []
        for cells in sorted(found, key=lambda group: (len(group), group)):
            where: Dict[int, int] = {}
            seen_by: Dict[int, int] = {}
            for v in found[cells]:
                holders = [(r, c) for r, c in cells if v in self.cands[r][c]]
                where[v] = sum(bit(cell) for cell in holders)
                seen_by[v] = -1
                for cell in holders:
                    seen_by[v] &= peers[cell]
            sets.append((cells, sum(bit(cell) for cell in cells), where, seen_by))

        for (a, a_cells, a_where, a_seen), (b, b_cells, b_where, b_seen) in (
                itertools.combinations(sets, 2)):
            common = sorted(a_where.keys() & b_where.keys())
            if a_cells & b_cells or len(common) < 2:
                continue
            for x in common:
                if b_where[x] & ~a_seen[x]:
                    continue
                for z in common:
                    targets = (a_seen[z] & b_seen[z] & places[z]
                               & ~(a_cells | b_cells))
                    if z == x or not targets:
                        continue
                    return self._elim_step(
                        "als_xz",
                        f"ALS {_fmt(a)} = {sorted(found[a])} et ALS {_fmt(b)} "
                        f"= {sorted(found[b])}, candidat restreint {x} : "
                        f"{z} elimine",
                        [divmod(k, 9) for k in range(81) if targets >> k & 1],
                        [z])
        return None

    def _sue_de_coq(self) -> Optional[Step]:
        """Sue de Coq : deux sous-ensembles disjoints sur une ligne et un bloc.

        Soit C deux ou trois cases vides de l'intersection d'une ligne (ou
        colonne) et d'un bloc, portant au moins |C| + 2 candidats, D des cases
        vides de la ligne hors du bloc et E des cases vides du bloc hors de la
        ligne. D et E n'ont aucun candidat commun, chacun en partage avec C, et
        C, D, E comptent ensemble autant de candidats que de cases.

        Chaque valeur figure alors au plus une fois parmi ces cases : celles de
        D ne sont que dans C et D (une ligne), celles de E que dans C et E (un
        bloc), les autres que dans C (les deux). N cases pour N valeurs : chaque
        valeur y figure exactement une fois. La ligne perd donc, hors de C et D,
        les candidats de C et D absents de E ; le bloc perd, hors de C et E, les
        candidats de C et E absents de D.

        D et E sont bornes a trois cases : la regle est correcte, pas
        exhaustive.
        """
        masks: Dict[Cell, int] = {
            (r, c): sum(1 << v for v in self.cands[r][c])
            for r in range(9) for c in range(9) if self.grid[r][c] == 0}

        def groups(cells: List[Cell],
                   sizes: range) -> List[Tuple[Tuple[Cell, ...], int]]:
            out = []
            for size in sizes:
                for group in itertools.combinations(cells, size):
                    union = 0
                    for cell in group:
                        union |= masks[cell]
                    out.append((group, union))
            return out

        def values(mask: int) -> List[int]:
            return [v for v in range(1, 10) if mask >> v & 1]

        units = self._all_units()
        for kind, line in units[:18]:
            for _, block in units[18:]:
                cross = [x for x in line if x in block and x in masks]
                if len(cross) < 2:
                    continue
                sides_d = groups([x for x in line
                                  if x not in block and x in masks], range(1, 4))
                sides_e = groups([x for x in block
                                  if x not in line and x in masks], range(1, 4))
                for core, core_mask in groups(cross, range(2, 4)):
                    if len(values(core_mask)) < len(core) + 2:
                        continue
                    for d, d_mask in sides_d:
                        if not d_mask & core_mask:
                            continue
                        for e, e_mask in sides_e:
                            if e_mask & d_mask or not e_mask & core_mask:
                                continue
                            union = core_mask | d_mask | e_mask
                            if len(values(union)) != len(core) + len(d) + len(e):
                                continue
                            drop: Dict[Cell, int] = {}
                            for unit, used, gone in (
                                    (line, core + d,
                                     (core_mask | d_mask) & ~e_mask),
                                    (block, core + e,
                                     (core_mask | e_mask) & ~d_mask)):
                                for x in unit:
                                    if x in masks and x not in used:
                                        drop[x] = drop.get(x, 0) | (masks[x] & gone)
                            elims = [(r, c, v)
                                     for (r, c), mask in sorted(drop.items())
                                     for v in values(mask)]
                            if not elims:
                                continue
                            for r, c, v in elims:
                                self.cands[r][c].discard(v)
                            return Step(
                                0, "sue_de_coq",
                                f"intersection {_fmt(core)} = {values(core_mask)}, "
                                f"{kind} {_fmt(d)} = {values(d_mask)}, "
                                f"bloc {_fmt(e)} = {values(e_mask)}",
                                eliminations=elims,
                                grid_after=grid_to_string(self.grid))
        return None

    # -- boucle de resolution ----------------------------------------------

    def solve(self, max_steps: int = 10000,
              rules: Optional[Sequence[str]] = None) -> Trace:
        """Resout par inference pure ; s'arrete (stalled) sans JAMAIS rechercher.

        ``rules`` fixe les regles jouees et leur ordre de balayage ; absent,
        ``RULE_ORDER`` fait foi. Une garde d'un lot precedent y passe l'ordre
        de ce lot : une regle ajoutee devant une regle ancienne peut prendre
        le pas sur elle, sans que la regle ancienne ait change.
        """
        trace = Trace(puzzle=self.puzzle)
        dispatch = {
            "naked_single": self._naked_single,
            "hidden_single": self._hidden_single,
            "naked_pair": self._naked_pair,
            "naked_triple": self._naked_triple,
            "naked_quad": self._naked_quad,
            "hidden_pair": self._hidden_pair,
            "hidden_triple": self._hidden_triple,
            "hidden_quad": self._hidden_quad,
            "pointing_pair": self._pointing_pair,
            "locked_claiming": self._locked_claiming,
            "x_wing": self._x_wing,
            "swordfish": self._swordfish,
            "jellyfish": self._jellyfish,
            "finned_x_wing": self._finned_x_wing,
            "finned_swordfish": self._finned_swordfish,
            "skyscraper": self._skyscraper,
            "two_string_kite": self._two_string_kite,
            "empty_rectangle": self._empty_rectangle,
            "xy_wing": self._xy_wing,
            "xyz_wing": self._xyz_wing,
            "remote_pairs": self._remote_pairs,
            "xy_chain": self._xy_chain,
            "x_chain": self._x_chain,
            "simple_coloring": self._simple_coloring,
            "w_wing": self._w_wing,
            "unique_rectangle": self._unique_rectangle,
            "hidden_rectangle": self._hidden_rectangle,
            "avoidable_rectangle": self._avoidable_rectangle,
            "bug_plus_one": self._bug_plus_one,
            "xor_coloring": self._xor_coloring,
            "aic": self._aic,
            "als_xz": self._als_xz,
            "sue_de_coq": self._sue_de_coq,
        }
        order = self.RULE_ORDER if rules is None else rules
        unknown = [rule for rule in order if rule not in dispatch]
        if unknown:
            raise ValueError(f"regles inconnues : {sorted(set(unknown))}")
        while not self.is_solved() and len(trace.steps) < max_steps:
            progress = False
            for rule in order:
                step = dispatch[rule]()
                if step is not None:
                    step.index = len(trace.steps)
                    trace.steps.append(step)
                    progress = True
                    break   # re-evaluer depuis la regle la plus simple
            if not progress:
                trace.stalled = True
                break
        trace.solved = self.is_solved()
        return trace


# ---------------------------------------------------------------------------
# Verification independante : chaque etape contre l'oracle exact
# ---------------------------------------------------------------------------


@dataclass
class StepVerdict:
    index: int
    rule: str
    ok: bool
    reason: str = ""


@dataclass
class TraceVerdict:
    puzzle: str
    accepted: bool
    n_steps: int
    step_verdicts: List[StepVerdict] = field(default_factory=list)
    oracle_status: str = ""
    reason: str = ""

    @property
    def n_bad(self) -> int:
        return sum(1 for v in self.step_verdicts if not v.ok)


def verify_trace(trace: Trace) -> TraceVerdict:
    """Verifie chaque etape de la trace contre la solution unique (oracle dlx).

    Toute etape dont un placement ou une elimination contredit la solution
    unique est rejetee et nommee. Le témoin negatif (regle organ-first) : une
    regle qui elimine un candidat present dans la solution est rejetee ici.
    """
    cert = solve_certificate(trace.puzzle, find_all=True, limit=2)
    if cert is None or cert.solutions_found == 0:
        return TraceVerdict(trace.puzzle, False, len(trace.steps),
                            oracle_status=StopStatus.EXHAUSTED,
                            reason="aucune solution (puzzle insatisfiable)")
    if cert.solutions_found > 1:
        return TraceVerdict(trace.puzzle, False, len(trace.steps),
                            oracle_status=cert.status,
                            reason="solution non unique : la verification par "
                                   "solution unique ne s'applique pas")
    sol = [0] * 81
    for ci, v in cert.placements:
        sol[ci] = v + 1

    verdicts: List[StepVerdict] = []
    for step in trace.steps:
        ok, reason = True, ""
        for (r, c, v) in step.placements:
            if sol[r * 9 + c] != v:
                ok, reason = False, f"placement ({r},{c})={v} contredit la solution"
                break
        if ok:
            for (r, c, v) in step.eliminations:
                if sol[r * 9 + c] == v:
                    ok = False
                    reason = (f"elimination du candidat {v} en ({r},{c}) alors "
                              f"que la solution l'y place")
                    break
        verdicts.append(StepVerdict(step.index, step.rule, ok, reason))

    accepted = all(v.ok for v in verdicts)
    return TraceVerdict(trace.puzzle, accepted, len(trace.steps),
                        step_verdicts=verdicts, oracle_status=cert.status,
                        reason="" if accepted else "etapes invalides detectees")


# ---------------------------------------------------------------------------
# Mesure de couverture sur un corpus, recherche desactivee
# ---------------------------------------------------------------------------


@dataclass
class CoverageRow:
    puzzle: str
    solved_by_inference: bool
    n_steps: int
    trace_accepted: bool
    rules_used: Dict[str, int]


def measure_coverage(puzzles: List[str],
                     rules: Optional[Sequence[str]] = None) -> List[CoverageRow]:
    """Pour chaque grille : resolution par inference pure seule + verification.

    Aucune recherche / essai / retour arriere : les grilles resolues ET non
    resolues sont conservees (temoins de la frontiere de l'inference pure).
    ``rules`` : regles jouees et ordre de balayage, transmises a ``solve`` ;
    absent, ``RULE_ORDER`` fait foi.
    """
    rows: List[CoverageRow] = []
    for p in puzzles:
        solver = InferenceSolver(p)
        trace = solver.solve(rules=rules)
        verdict = verify_trace(trace)
        used: Dict[str, int] = {}
        for s in trace.steps:
            used[s.rule] = used.get(s.rule, 0) + 1
        rows.append(CoverageRow(
            puzzle=trace.puzzle,
            solved_by_inference=trace.solved,
            n_steps=len(trace.steps),
            trace_accepted=verdict.accepted,
            rules_used=used,
        ))
    return rows
