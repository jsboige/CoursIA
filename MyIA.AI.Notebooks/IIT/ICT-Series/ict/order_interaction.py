"""Ce que l'ordre d'entrée change aux gains : la différence seconde d'un jeu coopératif.

Les joueurs entrent un par un et chacun reçoit sa contribution marginale. La
« loi V » du chantier 1 (#12204) dit que cette allocation dépend de l'ordre et
que le second arrivé est réduit. Ce sont **deux** énoncés, et un seul nombre les
sépare :

    Delta_ij v(S) = v(S + i + j) - v(S + i) - v(S + j) + v(S)

Lemme d'échange (une ligne d'algèbre, vérifiée par les tests) : si ``i`` et
``j`` entrent l'un après l'autre à partir de la même coalition ``S``, entrer
second plutôt que premier change le gain de ``i`` d'exactement
``Delta_ij v(S)``, et celui de ``j`` de la même quantité. D'où :

- ``Delta != 0`` : les gains ne commutent pas ;
- ``Delta < 0``  : le second est réduit (il touche moins qu'en premier) ;
- ``Delta > 0``  : le second y gagne (il touche plus qu'en premier).

« Promotion » et « rétrogradation » sont évitées ici : dans le chantier 1, ces
mots désignent le sort d'une entrée de la table, pas celui d'un joueur.

Toutes les différences sont nulles si et seulement si le jeu est additif, donc
si et seulement si ses coefficients de Möbius d'ordre deux et plus sont nuls :
``Delta_ij v(S)`` est la somme des ``m(T + i + j)`` pour ``T`` inclus dans ``S``.

Le jeu, sa convexité et son cœur ne sont pas recodés ici : ils viennent de
``GameTheory/cooperative_games``. Cet organe-là publie la *moyenne* pondérée des
différences secondes (``GroupValueTable.complementarity``) ; la question de
l'ordre demande leur *signe*, contexte par contexte.
"""

from __future__ import annotations

import importlib.util
import sys
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from itertools import combinations, permutations
from pathlib import Path
from types import ModuleType

TOLERANCE = 1e-9

Coalition = frozenset[int]
Context = tuple[int, int, Coalition]


def cooperative_games_path() -> Path:
    """Dossier du package natif, résolu depuis ce module (insensible au cwd)."""
    return Path(__file__).resolve().parents[3] / "GameTheory" / "cooperative_games"


def _load_cooperative_games() -> ModuleType:
    """Charge ``GameTheory/cooperative_games`` sans modifier ``sys.path``.

    Le package est enregistré sous son nom d'origine : après l'import de ce
    module, ``from cooperative_games.french_politics import ...`` fonctionne et
    rend la même classe ``CoalitionGame``.
    """
    name = "cooperative_games"
    if name in sys.modules:
        return sys.modules[name]
    folder = cooperative_games_path()
    spec = importlib.util.spec_from_file_location(
        name, folder / "__init__.py", submodule_search_locations=[str(folder)]
    )
    if spec is None or spec.loader is None:
        raise ImportError(f"package natif introuvable : {folder}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        del sys.modules[name]
        raise
    return module


_native = _load_cooperative_games()
CoalitionGame = _native.CoalitionGame
bondareva_shapley_condition = _native.bondareva_shapley_condition
is_in_core = _native.is_in_core
shapley_value_exact = _native.shapley_value_exact


def game_from_values(
    n_players: int,
    values: Mapping[Iterable[int], float],
    player_names: Sequence[str] | None = None,
) -> CoalitionGame:
    """Construit un jeu depuis la table de ses valeurs.

    Toute coalition non vide doit être renseignée : une valeur oubliée lève
    ``ValueError`` au lieu d'être lue comme un zéro.
    """
    table = {frozenset(key): float(value) for key, value in values.items()}
    expected = {
        frozenset(combo)
        for size in range(1, n_players + 1)
        for combo in combinations(range(n_players), size)
    }
    given = set(table) - {frozenset()}
    if given != expected:
        missing = sorted(sorted(c) for c in expected - given)
        unknown = sorted(sorted(c) for c in given - expected)
        raise ValueError(f"coalitions manquantes : {missing} ; inconnues : {unknown}")
    table.setdefault(frozenset(), 0.0)
    names = list(player_names) if player_names is not None else None
    return CoalitionGame(n_players, lambda s: table[frozenset(s)], names)


def pair_interaction(
    game: CoalitionGame, i: int, j: int, coalition: Iterable[int] = ()
) -> float:
    """``Delta_ij v(S)`` : ce que ``i`` gagne en plus (ou en moins) à entrer après ``j``."""
    base = frozenset(coalition)
    if i == j:
        raise ValueError("Les deux joueurs doivent être distincts.")
    if i in base or j in base:
        raise ValueError("La coalition de départ ne doit contenir ni i ni j.")
    return float(
        game.value(base | {i, j})
        - game.value(base | {i})
        - game.value(base | {j})
        + game.value(base)
    )


def pair_interactions(game: CoalitionGame) -> dict[Context, float]:
    """Toutes les différences secondes, indexées par ``(i, j, S)`` avec ``i < j``."""
    players = range(game.n_players)
    table: dict[Context, float] = {}
    for i, j in combinations(players, 2):
        others = [k for k in players if k not in (i, j)]
        for size in range(len(others) + 1):
            for combo in combinations(others, size):
                base = frozenset(combo)
                table[(i, j, base)] = pair_interaction(game, i, j, base)
    return table


def mobius_coefficients(game: CoalitionGame) -> dict[Coalition, float]:
    """Coefficient de Möbius ``m(T)`` de chaque coalition non vide.

    Même récursion que ``ChoixSocial-06b`` (cellule « Code 1.1 ») :
    ``m(T) = v(T)`` moins la somme des ``m(R)`` pour ``R`` strictement inclus
    dans ``T``.
    """
    coefficients: dict[Coalition, float] = {}
    for coalition in game.all_coalitions():
        if coalition:
            below = sum(m for r, m in coefficients.items() if r < coalition)
            coefficients[coalition] = float(game.value(coalition) - below)
    return coefficients


def sequential_allocation(game: CoalitionGame, order: Sequence[int]) -> tuple[float, ...]:
    """Gain de chaque joueur (indexé par joueur) quand ils entrent dans cet ordre."""
    if sorted(order) != list(range(game.n_players)):
        raise ValueError(f"L'ordre doit être une permutation des joueurs : {list(order)}")
    gains = [0.0] * game.n_players
    inside: set[int] = set()
    for player in order:
        gains[player] = float(game.marginal_contribution(player, inside))
        inside = inside | {player}
    return tuple(gains)


def marginal_vectors(game: CoalitionGame) -> dict[tuple[int, ...], tuple[float, ...]]:
    """L'allocation séquentielle des ``n!`` ordres d'entrée."""
    return {
        order: sequential_allocation(game, order)
        for order in permutations(range(game.n_players))
    }


@dataclass(frozen=True)
class OrderVerdict:
    """Ce que l'ordre fait aux gains d'un jeu, et si un partage stable existe."""

    contexts: int
    second_loses: tuple[tuple[Context, float], ...]
    second_wins: tuple[tuple[Context, float], ...]
    core_nonempty: bool
    core_gap: float

    @property
    def gains_commute(self) -> bool:
        """Vrai si l'allocation finale est la même dans tous les ordres."""
        return not self.second_loses and not self.second_wins

    @property
    def regime(self) -> str:
        """``additif``, ``second gagnant``, ``second perdant`` ou ``mixte``."""
        if self.gains_commute:
            return "additif"
        if not self.second_loses:
            return "second gagnant"
        if not self.second_wins:
            return "second perdant"
        return "mixte"


def order_verdict(game: CoalitionGame, tolerance: float = TOLERANCE) -> OrderVerdict:
    """Rend le verdict de la loi V sur un jeu, en séparant ses deux énoncés.

    Le cœur est rendu à côté du régime, jamais déduit de lui : les deux ne se
    confondent que pour deux joueurs.
    """
    table = pair_interactions(game)
    nonempty, gap = bondareva_shapley_condition(game)
    return OrderVerdict(
        contexts=len(table),
        second_loses=tuple((key, d) for key, d in table.items() if d < -tolerance),
        second_wins=tuple((key, d) for key, d in table.items() if d > tolerance),
        core_nonempty=bool(nonempty),
        core_gap=float(gap),
    )
