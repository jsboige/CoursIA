"""Noyau executable du langage de recettes (#30417, tranche 1).

Le langage descriptif de #26242 etape 1 (``Sudoku/scripts/recipe_language.py``,
PR #30423) nomme et coute les recettes des regles d'inference du Sudoku ; il ne
les **execute** pas. Ce module donne une semantique executable a un
sous-ensemble declare de ce vocabulaire, pour qu'une recherche de programmes
(type FunSearch, AlphaEvolve) ait quelque chose a evaluer : une recette prend
un etat de grille et rend des eliminations ou un placement.

Trois principes.

1. **Cout identique a #26242, fige avant toute mesure** : un terminal coute 1,
   il n'y a pas de cout de composition, un parametre fait partie du terminal
   (``CARD[2,3]``, ``SPOTS=2``, ``XS(2)`` coutent 1), et le score vaut
   ``len(motif) + 1`` parce que la conclusion est elle aussi un terminal.
   ``Recipe.score`` l'implemente ; les recettes transcrites ci-dessous portent
   les scores publies au fil de #26242 (3, 4, 5, 6, 6).
2. **Sous-ensemble declare, pas devine** : ``EXECUTABLE_VOCABULARY`` enumere ce
   qui a une semantique ici. Un symbole absent est refuse a la construction
   (``RecipeError``), jamais interprete par voisinage.
3. **Le noyau ne juge pas la correction d'une recette, il l'execute.** La
   correction se mesure ailleurs : contre la solution unique d'une grille
   (``audit_recipe``) ou contre l'organe ``inference_trace.InferenceSolver``
   de la meme serie, que les tests croisent sans le modifier.

Ce que le module ne fait pas (declare, et verifie par les tests)
---------------------------------------------------------------
- Il n'execute pas tout le langage descriptif de #26242. La mesure historique
  sur la tete ``e94c4d66be`` comptait 35 symboles ; la version 3 ajoute deux
  predicats BUG+1. Les symboles sans semantique ici sont nommes un par un dans
  ``NON_EXECUTABLE`` : ce sont des primitives des cas bornes, des chaines et de
  l'unicite. Un test
  verifie que les deux ensembles partitionnent ``VOCABULARY`` quand le module
  descriptif est disponible.
- Il ne fait aucune recherche, aucun retour arriere : ``solve`` n'applique que
  des inferences, une etape a la fois, et rapporte ``stalled`` quand plus rien
  ne progresse.
- ``EQ_ALIGNED`` n'est pas un symbole descriptif : c'est le nom executable de
  l'alignement que l'``EQ`` de l'X-Wing porte implicitement -- deux lignes de
  meme orientation dont les places de la valeur partagent leur autre
  coordonnee. Le predicat vaut pour les lignes comme pour les colonnes ; la
  transcription de l'X-Wing, elle, est celle du descriptif (deux lignes).

Conventions de representation
-----------------------------
- Une case est un entier ``0..80`` (``9 * ligne + colonne``).
- Une unite est un entier ``0..26`` : ``0..8`` les lignes, ``9..17`` les
  colonnes, ``18..26`` les blocs. ``UNITS`` en donne les neuf cases.
- Un candidat est un masque de bits : le bit ``d - 1`` represente le chiffre
  ``d``. Une case resolue porte le masque ``0`` dans ``State.cands``.
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass, field
from typing import Iterable, Iterator, Mapping, Sequence

__all__ = [
    "ALL_DIGITS",
    "Atom",
    "AuditVerdict",
    "Binder",
    "Binding",
    "Conclusion",
    "EXECUTABLE_VOCABULARY",
    "FIVE_RULES",
    "FORM_WORDS",
    "Inference",
    "NON_EXECUTABLE",
    "PEERS",
    "Recipe",
    "RecipeError",
    "RecipeSet",
    "SolveResult",
    "State",
    "TRANSCRIPTIONS",
    "UNITS",
    "apply_recipe",
    "audit_recipe",
    "digits_of",
    "mask_of",
    "match",
    "solve",
    "unit_cells",
]


# --------------------------------------------------------------------------- #
# 1. Geometrie : cases, unites, pairs
# --------------------------------------------------------------------------- #

def unit_cells(unit: int) -> tuple[int, ...]:
    """Les neuf cases de l'unite (ligne, colonne ou bloc) d'indice ``unit``."""
    if not 0 <= unit < 27:
        raise ValueError(f"unite hors de 0..26 : {unit}")
    if unit < 9:                                   # ligne
        row = unit
        return tuple(9 * row + col for col in range(9))
    if unit < 18:                                  # colonne
        col = unit - 9
        return tuple(9 * row + col for row in range(9))
    block = unit - 18                              # bloc
    br, bc = divmod(block, 3)
    return tuple(9 * (3 * br + i) + (3 * bc + j) for i in range(3) for j in range(3))


UNITS: tuple[tuple[int, ...], ...] = tuple(unit_cells(u) for u in range(27))

_ROWS: tuple[tuple[int, ...], ...] = UNITS[0:9]
_COLS: tuple[tuple[int, ...], ...] = UNITS[9:18]
_BLOCKS: tuple[tuple[int, ...], ...] = UNITS[18:27]


def _peers_of(cell: int) -> frozenset[int]:
    row, col = divmod(cell, 9)
    block = 18 + 3 * (row // 3) + (col // 3)
    seen = set(UNITS[row]) | set(UNITS[9 + col]) | set(UNITS[block])
    seen.discard(cell)
    return frozenset(seen)


PEERS: tuple[frozenset[int], ...] = tuple(_peers_of(c) for c in range(81))

ALL_DIGITS: tuple[int, ...] = tuple(range(1, 10))
_FULL_MASK = 0x1FF


def digits_of(mask: int) -> tuple[int, ...]:
    """Les chiffres d'un masque, en ordre croissant."""
    return tuple(d for d in ALL_DIGITS if mask & (1 << (d - 1)))


def mask_of(digits: Iterable[int]) -> int:
    """Le masque d'un ensemble de chiffres."""
    mask = 0
    for d in digits:
        mask |= 1 << (d - 1)
    return mask


# --------------------------------------------------------------------------- #
# 2. Etat d'une grille
# --------------------------------------------------------------------------- #

@dataclass
class State:
    """Valeurs placees et candidats par case.

    La construction et le placement suivent l'organe
    (``Sudoku/scripts/inference_trace.py``) : les candidats initiaux excluent
    les valeurs deja placees dans les pairs, et un placement retire sa valeur
    des pairs non resolus. Aucune autre propagation n'est faite -- une
    elimination ne declenche rien.
    """

    values: tuple[int, ...]
    cands: tuple[int, ...]

    @classmethod
    def from_puzzle(cls, puzzle: str) -> "State":
        """Etat initial d'une grille de 81 caracteres (``0`` ou ``.`` = vide)."""
        text = puzzle.replace(".", "0").replace(" ", "").replace("\n", "")
        if len(text) != 81:
            raise ValueError(f"81 caracteres attendus, recu {len(text)}")
        values = list(int(ch) for ch in text)
        cands = [0] * 81
        for cell, value in enumerate(values):
            if value:
                continue
            used = 0
            for peer in PEERS[cell]:
                if values[peer]:
                    used |= 1 << (values[peer] - 1)
            cands[cell] = _FULL_MASK & ~used
        return cls(tuple(values), tuple(cands))

    def is_solved(self) -> bool:
        return all(value != 0 for value in self.values)

    def solved_cells(self) -> int:
        return sum(1 for value in self.values if value)

    def copy(self) -> "State":
        return State(self.values, self.cands)

    def place(self, cell: int, value: int) -> list[tuple[int, int]]:
        """Place ``value`` en ``cell`` ; rend les eliminations faites chez les pairs."""
        if self.values[cell] != 0:
            raise ValueError(f"case {cell} deja resolue")
        values = list(self.values)
        cands = list(self.cands)
        values[cell] = value
        cands[cell] = 0
        eliminated: list[tuple[int, int]] = []
        bit = 1 << (value - 1)
        for peer in PEERS[cell]:
            if values[peer] == 0 and cands[peer] & bit:
                cands[peer] &= ~bit
                eliminated.append((peer, value))
        self.values = tuple(values)
        self.cands = tuple(cands)
        return eliminated

    def eliminate(self, cell: int, value: int) -> bool:
        """Retire ``value`` des candidats de ``cell`` ; vrai s'il y etait."""
        bit = 1 << (value - 1)
        if self.values[cell] != 0 or not (self.cands[cell] & bit):
            return False
        self.cands = self.cands[:cell] + (self.cands[cell] & ~bit,) + self.cands[cell + 1:]
        return True


# --------------------------------------------------------------------------- #
# 3. Terminaux : liants, predicats, conclusions
# --------------------------------------------------------------------------- #

#: Vocabulaire executable, avec sa semantique en une ligne. Un symbole hors de
#: ce tableau n'a pas de semantique dans ce noyau.
EXECUTABLE_VOCABULARY: Mapping[str, str] = {
    # Liants : chaque liant introduit des variables et coute 1 terminal.
    "U": "introduit une unite quelconque des 27",
    "L": "introduit une ligne",
    "C": "introduit une colonne",
    "B": "introduit un bloc",
    "X": "introduit une case non resolue",
    "V": "introduit une valeur 1..9",
    "XS": "introduit n cases non resolues d'une unite deja nommee (n est un parametre)",
    "VS": "introduit n valeurs (n est un parametre)",
    # Predicats : chacun coute 1 terminal, ses bornes sont un parametre.
    "CARD": "la case a entre lo et hi candidats",
    "SPOTS": "la valeur a entre lo et hi places dans l'unite",
    "ONLY": "la valeur n'a qu'une place dans l'unite",
    "SEES": "les deux cases se voient",
    "NOSEES": "les deux cases ne se voient pas",
    "IN": "toutes les places de la valeur dans la premiere unite sont dans la seconde",
    "EQ": "deux cases ont le meme ensemble de candidats",
    "EQ_ALIGNED": "dans deux lignes (ou colonnes), les places de la valeur partagent "
                  "leur autre coordonnee -- l'alignement de l'X-Wing",
    # Conclusions : 1 terminal chacune, comme dans le langage descriptif.
    "PLACE": "placer la valeur dans la case",
    "ELIM": "eliminer la valeur de la case",
    "ELIM_U": "eliminer la ou les valeurs de l'unite, sauf les cases exclues",
}

#: Symboles du vocabulaire descriptif de #26242 (PR #30423) qui n'ont **pas** de
#: semantique ici, nommes un par un : le sous-ensemble executable est declare
#: par difference, jamais par oubli. ``UNKNOWN`` est le marqueur que le langage
#: descriptif rend pour un symbole hors de ses tables, pas un terminal.
NON_EXECUTABLE: frozenset[str] = frozenset({
    "P", "K", "SHARE", "RECT", "DIAG", "EMPTY", "SOLVED",
    "S", "W", "ALT", "PATH", "COLOR", "CONFLICT", "OUT",
    "NEQ", "HYP_UNIQUE", "BUG_BIVALUES", "BUG_TWICE", "UNKNOWN",
    "XOR_CANDIDATES", "OPPOSITE_CONFLICTS", "AIC_PATH", "ENDPOINT_CONFLICTS",
    "ALS", "RESTRICTED_COMMON",
    "CORE", "SECTOR", "DISJOINT", "COUNT_LOCKED",
})


class RecipeError(ValueError):
    """Recette refusee : hors vocabulaire, variable non liee, conclusion vide."""


#: Mots de forme d'une conclusion : ils nomment une forme, jamais une variable.
#: Un nom de variable pris parmi ces mots-la est refuse a la validation.
FORM_WORDS: frozenset[str] = frozenset(
    {"cell", "unit", "value", "sole", "spot", "cands", "aligned", "none"}
)


@dataclass(frozen=True)
class Binder:
    """Terminal qui introduit des variables.

    Attributes
    ----------
    symbol:
        ``U``, ``L``, ``C``, ``B``, ``X``, ``V``, ``XS`` ou ``VS``.
    names:
        Noms des variables introduites, dans l'ordre de lecture.
    unit:
        Pour ``XS`` : la variable d'unite qui contient les cases. ``None``
        ailleurs.
    """

    symbol: str
    names: tuple[str, ...]
    unit: str | None = None

    def kinds(self) -> tuple[str, ...]:
        if self.symbol in {"U", "L", "C", "B"}:
            return ("unit",) * len(self.names)
        if self.symbol == "X" or self.symbol == "XS":
            return ("cell",) * len(self.names)
        if self.symbol == "V" or self.symbol == "VS":
            return ("value",) * len(self.names)
        raise RecipeError(f"liant hors du noyau : {self.symbol!r}")


@dataclass(frozen=True)
class Atom:
    """Predicat applique a des variables deja liees.

    Attributes
    ----------
    pred:
        Nom du predicat executable.
    args:
        Variables, dans l'ordre de lecture du predicat.
    lo, hi:
        Bornes incluses du parametre, quand le predicat en prend un
        (``CARD``, ``SPOTS``). ``None`` pour les predicats sans parametre.
    """

    pred: str
    args: tuple[str, ...]
    lo: int | None = None
    hi: int | None = None

    def __post_init__(self) -> None:
        if self.pred not in EXECUTABLE_VOCABULARY:
            raise RecipeError(f"predicat hors du noyau : {self.pred!r}")
        if self.pred in {"CARD", "SPOTS"}:
            if self.lo is None or self.hi is None:
                raise RecipeError(f"{self.pred} exige ses bornes")
        elif self.lo is not None or self.hi is not None:
            raise RecipeError(f"{self.pred} ne prend pas de bornes")


@dataclass(frozen=True)
class Conclusion:
    """Conclusion d'une recette, en forme executable.

    Formes acceptees :

    - ``PLACE(("cell", x), ("value", v))`` : placer la valeur ``v`` en ``x`` ;
    - ``PLACE(("sole", x), ...)`` : placer l'unique candidat de ``x`` ;
    - ``PLACE(("spot", u, v), ...)`` : placer ``v`` sur sa seule place dans ``u`` ;
    - ``ELIM(("cell", x), ("value", v))`` : eliminer ``v`` de ``x`` ;
    - ``ELIM_U(("unit", u), ("value", v) | ("cands", x), exclude=...)`` :
      eliminer la valeur (ou toutes les valeurs des candidats de ``x``) de
      l'unite ``u``, sauf les cases exclues (``("cells", ...)``,
      ``("unit", u2)`` ou ``("none",)``) ;
    - ``ELIM_U(("aligned", u1, u2), ("value", v))`` : l'X-Wing, ou la valeur
      sort des deux lignes nommees et de leurs colonnes communes -- c'est
      l'``ELIM_U`` descriptif, dont la cible est portee implicitement par le
      motif ``EQ``.
    """

    kind: str
    target: tuple[str, ...]
    value: tuple[str, ...] = ()
    exclude: tuple[str, ...] = ("none",)

    def __post_init__(self) -> None:
        if self.kind not in {"PLACE", "ELIM", "ELIM_U"}:
            raise RecipeError(f"conclusion hors du noyau : {self.kind!r}")
        if not self.target:
            raise RecipeError("conclusion sans cible")


@dataclass(frozen=True)
class Recipe:
    """Une recette : un motif (liants et predicats) et une conclusion."""

    name: str
    motif: tuple[Binder | Atom, ...]
    conclusion: Conclusion
    source: str = ""

    @property
    def score(self) -> int:
        """Longueur de description, regle de #26242 : un terminal par element."""
        return len(self.motif) + 1

    def describe(self) -> str:
        parts: list[str] = []
        for term in self.motif:
            if isinstance(term, Binder):
                unit = f"<{term.unit}>" if term.unit else ""
                names = f"({','.join(term.names)})" if term.names else ""
                parts.append(f"{term.symbol}{unit}{names}")
            else:
                bounds = f"[{term.lo},{term.hi}]" if term.lo is not None else ""
                parts.append(f"{term.pred}{bounds}({','.join(term.args)})")
        parts.append(self.conclusion.kind)
        return " ".join(parts)

    def validate(self) -> None:
        """Refuse une recette mal formee, avant toute application.

        Trois familles de refus : variable utilisee ou nommee avant d'etre
        liee, variable liee deux fois (la seconde liaison ecraserait la
        premiere et fausserait le filtrage), conclusion dont la forme ne
        correspond pas a son type. Ce dernier controle evite qu'une recette
        bien typee mais mal remplie ne echoue qu'a l'application, par une
        exception -- la ou l'audit doit accumuler des verdicts.
        """
        bound: set[str] = set()
        for term in self.motif:
            if isinstance(term, Binder):
                if term.unit is not None and term.unit not in bound:
                    raise RecipeError(f"{self.name}: unite non liee {term.unit!r}")
                for name in term.names:
                    if name in bound:
                        raise RecipeError(f"{self.name}: variable liee deux fois {name!r}")
                    if name in FORM_WORDS:
                        raise RecipeError(f"{self.name}: nom de forme comme variable {name!r}")
                bound.update(term.names)
            else:
                for arg in term.args:
                    if arg not in bound:
                        raise RecipeError(f"{self.name}: variable non liee {arg!r}")
        for arg in self.conclusion.target + self.conclusion.value:
            if arg in bound or arg in FORM_WORDS:
                continue
            raise RecipeError(f"{self.name}: variable de conclusion non liee {arg!r}")
        self._validate_conclusion(bound)

    def _validate_conclusion(self, bound: set[str]) -> None:
        conclusion = self.conclusion
        target, form = conclusion.target, conclusion.target[0]
        if conclusion.kind == "PLACE":
            if form not in {"cell", "sole", "spot"}:
                raise RecipeError(f"{self.name}: cible de PLACE inconnue {form!r}")
            if form == "cell" and conclusion.value[:1] != ("value",):
                raise RecipeError(f"{self.name}: PLACE sur une case exige une valeur")
            if form == "spot" and (len(target) != 3 or conclusion.value):
                raise RecipeError(f"{self.name}: PLACE sur une place prend (unite, valeur)")
            if form == "sole" and (len(target) != 2 or conclusion.value):
                raise RecipeError(f"{self.name}: PLACE sur un candidat unique sans valeur")
            return
        value = conclusion.value
        if value[:1] not in {("value",), ("cands",)} or len(value) != 2:
            raise RecipeError(f"{self.name}: {conclusion.kind} exige (value, x) ou (cands, x)")
        if conclusion.kind == "ELIM":
            if form != "cell" or len(target) != 2:
                raise RecipeError(f"{self.name}: ELIM exige une case")
            return
        if form == "unit":
            if len(target) != 2:
                raise RecipeError(f"{self.name}: ELIM_U sur unite mal remplie")
        elif form == "aligned":
            if len(target) != 3 or value[0] != "value":
                raise RecipeError(
                    f"{self.name}: ELIM_U alignee exige deux lignes et une valeur")
            if conclusion.exclude != ("none",):
                raise RecipeError(f"{self.name}: ELIM_U alignee n'exclut rien")
        else:
            raise RecipeError(f"{self.name}: cible de ELIM_U inconnue {form!r}")
        exclude = conclusion.exclude
        if exclude[0] == "none":
            if len(exclude) != 1:
                raise RecipeError(f"{self.name}: exclusion 'none' avec des cases")
            return
        if exclude[0] not in {"cells", "unit"}:
            raise RecipeError(f"{self.name}: exclusion inconnue {exclude[0]!r}")
        if len(exclude) < 2:
            raise RecipeError(f"{self.name}: exclusion vide")
        for arg in exclude[1:]:
            if arg not in bound and arg not in FORM_WORDS:
                raise RecipeError(f"{self.name}: variable d'exclusion non liee {arg!r}")


# --------------------------------------------------------------------------- #
# 4. Filtrage : etat + liaison partielle -> predicat vrai ou faux
# --------------------------------------------------------------------------- #

def _spots(state: State, unit: int, value: int) -> tuple[int, ...]:
    bit = 1 << (value - 1)
    return tuple(cell for cell in UNITS[unit] if state.cands[cell] & bit)


def _line_axis(unit: int) -> int | None:
    """Axe d'une unite-ligne : ``0`` ligne, ``1`` colonne, ``None`` sinon."""
    if unit < 9:
        return 0
    if unit < 18:
        return 1
    return None


def _crosses(state: State, unit: int, value: int, axis: int) -> frozenset[int]:
    """Lignes croisees des places de ``value`` : colonnes si l'axe est 0."""
    if axis == 0:
        return frozenset(cell % 9 for cell in _spots(state, unit, value))
    return frozenset(cell // 9 for cell in _spots(state, unit, value))


def _holds(atom: Atom, binding: Mapping[str, int], state: State) -> bool:
    if atom.pred == "CARD":
        # Un terminal quantifie sur plusieurs cases, comme `CARD[2,3]` du
        # naked_triple descriptif : il coute 1 et porte sur chacune d'elles.
        return all(
            atom.lo <= len(digits_of(state.cands[binding[name]])) <= atom.hi  # type: ignore[operator]
            for name in atom.args
        )
    if atom.pred == "SPOTS":
        # Meme convention : `SPOTS=2` porte sur chacune des unites nommees
        # (`SPOTS[2,3]` du swordfish couvre trois unites pour un terminal).
        value = binding[atom.args[-1]]
        return all(
            atom.lo <= len(_spots(state, binding[name], value)) <= atom.hi  # type: ignore[operator]
            for name in atom.args[:-1]
        )
    if atom.pred == "ONLY":
        unit, value = binding[atom.args[0]], binding[atom.args[1]]
        return len(_spots(state, unit, value)) == 1
    if atom.pred == "SEES":
        x, y = binding[atom.args[0]], binding[atom.args[1]]
        return y in PEERS[x]
    if atom.pred == "NOSEES":
        x, y = binding[atom.args[0]], binding[atom.args[1]]
        return y not in PEERS[x]
    if atom.pred == "IN":
        unit, value, inner = (binding[name] for name in atom.args)
        cells = set(UNITS[inner])
        return all(spot in cells for spot in _spots(state, unit, value))
    if atom.pred == "EQ":
        x, y = binding[atom.args[0]], binding[atom.args[1]]
        return state.cands[x] == state.cands[y]
    if atom.pred == "EQ_ALIGNED":
        first, second, value = (binding[name] for name in atom.args)
        axis = _line_axis(first)
        if axis is None or axis != _line_axis(second) or first == second:
            return False            # l'alignement exige deux lignes de meme axe
        left = _crosses(state, first, value, axis)
        right = _crosses(state, second, value, axis)
        return bool(left) and left == right
    raise RecipeError(f"predicat sans evaluateur : {atom.pred!r}")


# --------------------------------------------------------------------------- #
# 5. Appariement
# --------------------------------------------------------------------------- #

Binding = dict[str, int]


def _domain(binder: Binder, binding: Mapping[str, int], state: State) -> Iterator[tuple[int, ...]]:
    """Domaines des variables d'un liant, en ordre deterministe."""
    if binder.symbol == "U":
        yield from ((unit,) for unit in range(27))
    elif binder.symbol == "L":
        yield from ((unit,) for unit in range(9))
    elif binder.symbol == "C":
        yield from ((unit,) for unit in range(9, 18))
    elif binder.symbol == "B":
        yield from ((unit,) for unit in range(18, 27))
    elif binder.symbol == "X":
        yield from ((cell,) for cell in range(81) if state.values[cell] == 0)
    elif binder.symbol == "V":
        yield from ((value,) for value in ALL_DIGITS)
    elif binder.symbol == "XS":
        if binder.unit is None:
            raise RecipeError("XS sans unite")
        cells = [cell for cell in UNITS[binding[binder.unit]] if state.values[cell] == 0]
        yield from itertools.combinations(cells, len(binder.names))
    elif binder.symbol == "VS":
        yield from itertools.combinations(ALL_DIGITS, len(binder.names))
    else:
        raise RecipeError(f"liant sans domaine : {binder.symbol!r}")


def match(recipe: Recipe, state: State) -> Iterator[Binding]:
    """Toutes les liaisons qui rendent le motif vrai, en ordre deterministe."""
    recipe.validate()
    binding: Binding = {}

    def walk(index: int) -> Iterator[Binding]:
        if index == len(recipe.motif):
            yield dict(binding)
            return
        term = recipe.motif[index]
        if isinstance(term, Binder):
            for values in _domain(term, binding, state):
                for name, value in zip(term.names, values):
                    binding[name] = value
                yield from walk(index + 1)
            for name in term.names:
                binding.pop(name, None)
        else:
            if _holds(term, binding, state):
                yield from walk(index + 1)

    yield from walk(0)


# --------------------------------------------------------------------------- #
# 6. Application d'une recette
# --------------------------------------------------------------------------- #

@dataclass
class Inference:
    """Ce qu'une recette a fait sur un etat : placements et eliminations."""

    recipe: str
    placements: list[tuple[int, int]] = field(default_factory=list)
    eliminations: list[tuple[int, int]] = field(default_factory=list)

    @property
    def changed(self) -> bool:
        return bool(self.placements or self.eliminations)


def _conclusion_values(
    conclusion: Conclusion, binding: Mapping[str, int], state: State,
) -> tuple[int, ...]:
    form, name = conclusion.value
    if form == "value":
        return (binding[name],)
    if form == "cands":
        return digits_of(state.cands[binding[name]])
    raise RecipeError(f"forme de valeur inconnue : {form!r}")


def apply_recipe(recipe: Recipe, state: State, binding: Mapping[str, int]) -> Inference:
    """Applique une conclusion a une liaison ; ne modifie pas ``state`` en echec.

    Le placement propage comme dans l'organe (retrait chez les pairs). Une
    elimination qui ne retire rien compte pour rien : ``Inference.changed``
    reste faux et l'appelant passe a la liaison suivante.

    Une liaison qui ne donne pas sa prise a la conclusion -- candidat unique
    absent, place unique absente, deux unites qui ne sont pas deux lignes de
    meme axe -- rend de meme une inference vide. C'est une liaison sans effet,
    pas une recette malformee : la forme de la recette est verifiee a sa
    construction, la liaison est verifiee ici sans lever.
    """
    conclusion = recipe.conclusion
    result = Inference(recipe.name)
    if conclusion.kind == "PLACE":
        form = conclusion.target[0]
        if form == "cell":
            cell, value = binding[conclusion.target[1]], binding[conclusion.value[1]]
        elif form == "sole":
            cell = binding[conclusion.target[1]]
            digits = digits_of(state.cands[cell])
            if len(digits) != 1:
                return result
            value = digits[0]
        elif form == "spot":
            unit, value = binding[conclusion.target[1]], binding[conclusion.target[2]]
            spots = _spots(state, unit, value)
            if len(spots) != 1:
                return result
            cell = spots[0]
        else:
            raise RecipeError(f"cible de PLACE inconnue : {form!r}")
        if state.values[cell] != 0:
            return result
        eliminated = state.place(cell, value)
        result.placements.append((cell, value))
        result.eliminations.extend(eliminated)
        return result

    values = _conclusion_values(conclusion, binding, state)
    if conclusion.kind == "ELIM":
        cell = binding[conclusion.target[1]]
        for value in values:
            if state.eliminate(cell, value):
                result.eliminations.append((cell, value))
        return result

    # ELIM_U
    if conclusion.target[0] == "aligned":
        first = binding[conclusion.target[1]]
        second = binding[conclusion.target[2]]
        axis = _line_axis(first)
        if axis is None or axis != _line_axis(second):
            # Une liaison dont les deux unites ne sont pas deux lignes de meme
            # axe ne satisfait pas la premisse : liaison sans effet, pas
            # recette malformee. Meme convention que ``EQ_ALIGNED`` (qui la
            # declare fausse) et que les cibles ``sole``/``spot`` ci-dessus.
            return result
        value = binding[conclusion.value[1]]
        crosses = _crosses(state, first, value, axis) | _crosses(state, second, value, axis)
        inside = set(UNITS[first]) | set(UNITS[second])
        for cross in sorted(crosses):
            across = UNITS[9 + cross] if axis == 0 else UNITS[cross]
            for cell in across:
                if cell in inside or state.values[cell] != 0:
                    continue
                if state.eliminate(cell, value):
                    result.eliminations.append((cell, value))
        return result

    unit = binding[conclusion.target[1]]
    excluded: set[int] = set()
    form = conclusion.exclude[0]
    if form == "cells":
        excluded = {binding[name] for name in conclusion.exclude[1:]}
    elif form == "unit":
        excluded = set(UNITS[binding[conclusion.exclude[1]]])
    elif form != "none":
        raise RecipeError(f"exclusion inconnue : {form!r}")
    for cell in UNITS[unit]:
        if cell in excluded or state.values[cell] != 0:
            continue
        for value in values:
            if state.eliminate(cell, value):
                result.eliminations.append((cell, value))
    return result


# --------------------------------------------------------------------------- #
# 7. Boucle de resolution et audit
# --------------------------------------------------------------------------- #

@dataclass
class SolveResult:
    solved: bool
    stalled: bool
    steps: list[Inference]
    state: State

    @property
    def placements(self) -> int:
        return sum(len(step.placements) for step in self.steps)


def solve(state: State, recipes: Sequence[Recipe], max_steps: int = 200) -> SolveResult:
    """Applique les recettes dans l'ordre, a la premiere qui progresse.

    Aucune recherche : quand aucune recette ne progresse, le resultat porte
    ``stalled=True`` et l'etat courant -- c'est un resultat, pas une erreur.
    """
    steps: list[Inference] = []
    while not state.is_solved() and len(steps) < max_steps:
        for recipe in recipes:
            progressed = False
            for binding in match(recipe, state):
                inference = apply_recipe(recipe, state, binding)
                if inference.changed:
                    steps.append(inference)
                    progressed = True
                    break
            if progressed:
                break
        else:
            return SolveResult(False, True, steps, state)
    return SolveResult(state.is_solved(), not state.is_solved(), steps, state)


@dataclass
class AuditVerdict:
    """Verdict d'une recette sur une grille, contre sa solution unique."""

    recipe: str
    grid: str
    status: str          # SOUND, UNSOUND ou NO_MATCH
    steps: int
    eliminations: int
    placements: int
    detail: str = ""


def audit_recipe(
    recipe: Recipe,
    puzzles: Iterable[str],
    solutions: Mapping[str, Sequence[int]],
    max_steps: int = 200,
) -> list[AuditVerdict]:
    """Execute une recette seule et confronte chaque etape a la solution unique.

    Une elimination ``(case, valeur)`` est saine si la solution ne place pas
    cette valeur dans cette case ; un placement est sain s'il y place cette
    valeur. Premier ecart = ``UNSOUND``, et l'audit s'arrete pour cette grille.
    Aucune exception n'est levee par un desaccord : c'est un verdict.
    """
    verdicts: list[AuditVerdict] = []
    for puzzle in puzzles:
        solution = solutions[puzzle]
        state = State.from_puzzle(puzzle)
        steps = 0
        eliminations = 0
        placements = 0
        status = "NO_MATCH"
        detail = ""
        while steps < max_steps:
            applied = None
            for binding in match(recipe, state):
                inference = apply_recipe(recipe, state, binding)
                if inference.changed:
                    applied = inference
                    break
            if applied is None:
                break
            steps += 1
            faulty = [
                (cell, value) for cell, value in applied.eliminations
                if solution[cell] == value
            ] + [
                (cell, value) for cell, value in applied.placements
                if solution[cell] != value
            ]
            eliminations += len(applied.eliminations)
            placements += len(applied.placements)
            status = "SOUND"
            if faulty:
                status = "UNSOUND"
                detail = f"etape {steps}: {faulty[:3]}"
                break
        verdicts.append(AuditVerdict(
            recipe=recipe.name, grid=puzzle, status=status, steps=steps,
            eliminations=eliminations, placements=placements, detail=detail,
        ))
    return verdicts


# --------------------------------------------------------------------------- #
# 8. Transcriptions executables des recettes de #26242
# --------------------------------------------------------------------------- #

def _X(name: str) -> Binder:
    return Binder("X", (name,))


def _U(name: str, symbol: str = "U") -> Binder:
    return Binder(symbol, (name,))

def _V(name: str) -> Binder:
    return Binder("V", (name,))


#: Recettes transcrites du langage descriptif, avec leur score publie dans
#: #26242 (commentaire du 2026-12-04 16:35Z). La transcription est fidele au
#: motif descriptif ; la ou l'execution demande une precision que le
#: descriptif porte implicitement, la ligne `source` la nomme.
TRANSCRIPTIONS: tuple[Recipe, ...] = (
    Recipe(
        "naked_single",
        (_X("x"), Atom("CARD", ("x",), 1, 1)),
        Conclusion("PLACE", ("sole", "x")),
        source="recipe_language: ('X', 'CARD=1') ; score publie 3",
    ),
    Recipe(
        "hidden_single",
        (_U("u"), _V("v"), Atom("SPOTS", ("u", "v"), 1, 1)),
        Conclusion("PLACE", ("spot", "u", "v")),
        source="recipe_language: ('U', 'V', 'SPOTS=1') ; score publie 4",
    ),
    Recipe(
        "naked_pair",
        (Binder("U", ("u",)), Binder("XS", ("a", "b"), unit="u"),
         Atom("CARD", ("a", "b"), 2, 2), Atom("EQ", ("a", "b"))),
        Conclusion("ELIM_U", ("unit", "u"), ("cands", "a"), ("cells", "a", "b")),
        source="recipe_language: ('U', 'XS(2)', 'CARD=2', 'EQ') ; score publie 5",
    ),
    Recipe(
        "pointing_pair",
        (Binder("B", ("b",)), _V("v"), Atom("SPOTS", ("b", "v"), 2, 9),
         Binder("L", ("l",)), Atom("IN", ("b", "v", "l"))),
        Conclusion("ELIM_U", ("unit", "l"), ("value", "v"), ("unit", "b")),
        source="recipe_language: ('B', 'V', 'SPOTS>=2', 'L', 'IN(spots,L)') ; "
               "score publie 6 ; orientation bloc vers ligne",
    ),
    Recipe(
        "pointing_pair",
        (Binder("B", ("b",)), _V("v"), Atom("SPOTS", ("b", "v"), 2, 9),
         Binder("C", ("c",)), Atom("IN", ("b", "v", "c"))),
        Conclusion("ELIM_U", ("unit", "c"), ("value", "v"), ("unit", "b")),
        source="meme recette descriptive, orientation bloc vers colonne -- "
               "l'organe traite les deux orientations sous un seul nom de regle",
    ),
    Recipe(
        "x_wing",
        (_V("v"), Binder("L", ("r1",)), Binder("L", ("r2",)),
         Atom("SPOTS", ("r1", "r2", "v"), 2, 2),
         Atom("EQ_ALIGNED", ("r1", "r2", "v"))),
        Conclusion("ELIM_U", ("aligned", "r1", "r2"), ("value", "v")),
        source="recipe_language: ('V', 'L', 'L', 'SPOTS=2', 'EQ') ; score publie 6 ; "
               "SPOTS=2 est un terminal quantifie sur les deux lignes, EQ_ALIGNED "
               "nomme l'egalite implicite des colonnes, et la conclusion sort la "
               "valeur des deux colonnes hors des deux lignes",
    ),
)


class RecipeSet:
    """Un jeu ordonne de recettes, avec son compte de terminaux."""

    def __init__(self, recipes: Sequence[Recipe]) -> None:
        self.recipes: tuple[Recipe, ...] = tuple(recipes)
        for recipe in self.recipes:
            recipe.validate()

    def __len__(self) -> int:
        return len(self.recipes)

    def __iter__(self) -> Iterator[Recipe]:
        return iter(self.recipes)

    def names(self) -> tuple[str, ...]:
        return tuple(recipe.name for recipe in self.recipes)


#: Le jeu des cinq transcriptions, dans l'ordre de l'organe.
FIVE_RULES = RecipeSet(TRANSCRIPTIONS)
