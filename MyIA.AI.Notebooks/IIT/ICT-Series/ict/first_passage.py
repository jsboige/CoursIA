"""Mesures de retour sur un ensemble de trajectoires déjà observées."""

from dataclasses import dataclass

import numpy as np
from numpy.typing import ArrayLike, NDArray


@dataclass(frozen=True)
class ReturnMeasurements:
    """Fractions empiriques et premier instant d'entrée de chaque trajectoire.

    Les tableaux de fractions sont indexés par le temps, de 0 à l'horizon.
    Une valeur -1 dans ``first_hit`` signifie qu'aucune entrée n'a été observée.

    Trois mesures à ne pas confondre, à l'instant h :

    - ``first_passage[h]`` : fraction déjà entrée au moins une fois (croissante) ;
    - ``occupancy[h]`` : fraction dans la boule **à cet instant** (occupation,
      qui peut redescendre après un passage suivi d'une sortie) ;
    - ``maintained[h]`` : fraction entrée et jamais ressortie depuis, jusqu'à h.
      Une sortie après la première entrée retire définitivement la trajectoire,
      même si elle revient ensuite.
    """

    first_hit: NDArray[np.int64]
    first_passage: NDArray[np.float64]
    occupancy: NDArray[np.float64]
    maintained: NDArray[np.float64]


def measure_returns(
    trajectories: ArrayLike,
    anchor: ArrayLike,
    radius: float,
    *,
    include_initial: bool = True,
) -> ReturnMeasurements:
    """Comparer premier passage, occupation et maintien dans une boule fermée.

    ``trajectories`` a la forme (nombre de trajectoires, instants, dimensions),
    avec l'état initial à l'indice 0. La boule euclidienne inclut sa frontière.
    Par défaut, une trajectoire initialement dans la boule est entrée à t=0 ;
    sinon les entrées ne sont comptées qu'à partir de t=1. L'occupation reste
    mesurée à chaque instant, y compris t=0, indépendamment de cette option.
    Tous les états doivent être observés et finis : aucune donnée manquante
    n'est imputée. Les fractions portent toujours sur les mêmes trajectoires.
    """
    states = np.asarray(trajectories, dtype=float)
    center = np.asarray(anchor, dtype=float)
    if states.ndim != 3 or any(size == 0 for size in states.shape):
        raise ValueError("trajectories doit avoir une forme (n, temps, dimensions) non vide")
    if center.shape != (states.shape[2],):
        raise ValueError("anchor doit avoir une coordonnée par dimension")
    if not np.isfinite(states).all() or not np.isfinite(center).all():
        raise ValueError("les états et l'ancre doivent être finis")
    radius = float(radius)
    if not np.isfinite(radius) or radius < 0:
        raise ValueError("radius doit être fini et positif ou nul")
    if not isinstance(include_initial, bool):
        raise TypeError("include_initial doit être un booléen")

    inside = np.linalg.norm(states - center, axis=2) <= radius
    eligible = inside.copy()
    if not include_initial:
        eligible[:, 0] = False
    ever = np.maximum.accumulate(eligible, axis=1)
    first_hit = np.where(ever[:, -1], eligible.argmax(axis=1), -1)
    exited = np.maximum.accumulate(ever & ~inside, axis=1)
    return ReturnMeasurements(
        first_hit=first_hit,
        first_passage=ever.mean(axis=0),
        occupancy=inside.mean(axis=0),
        maintained=(ever & ~exited).mean(axis=0),
    )
