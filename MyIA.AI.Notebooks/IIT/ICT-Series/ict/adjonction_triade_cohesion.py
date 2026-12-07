"""Bras **Cohésion** de la triade de substrats (strate 2, réaction-diffusion).

Le prototype ``docs/ict/strates-as-adjunctions-prototype.md`` (§ 2.1) formule le
passage S1 -> S2 comme une adjonction candidate ``Free ⊣ Forgetful`` dont la
capacité nouvelle serait la *localité*. Le § 5(c) demande une triade de substrats
pour discriminer « adjonction » de « simple augmentation de capacité » ; la PR
sœur #29214 exécute le premier bras (Élasticité), ce module exécute le
**deuxième** (Cohésion), et la Solidité reste libre.

Le protocole est scellé, avant toute mesure, dans
``docs/ict/adjonction-triade-cohesion-pre-enregistrement.md`` : quatre bras qui ne
diffèrent que par l'opérateur de couplage ``C`` (même arité, même coefficient
d'ancrage, même somme nulle), un certificat d'extinction prouvé, trois
observables géométriques, un balayage de taille avec contrôle en sur-critique,
huit portes et trois niveaux de verdict disjoints. Ce module n'exécute que le
scellé : aucun seuil n'est ajusté après mesure.

Substrat : ``ict.reaction_diffusion`` (Gray-Scott, ICT-9), **invoqué par import et
non modifié**. Le bras ``local`` emploie ``laplacian`` telle quelle ; les trois
autres remplacent cette seule application. Les observables de structure sont
celles de l'organe ``ict.agency`` (``structure`` et
``spatial_autocorrelation``), recalculées ici avec des sommes exactement
arrondies (``math.fsum``) pour que l'artefact soit indépendant de l'ordre de
sommation.

Déterminisme. Les bras ``local``, ``rewired`` et ``s1_uncoupled`` n'emploient que
des opérations élément par élément (sommes de quatre termes écrites, indexation,
``roll``, ``clip``) ; le seul bras à réduction est ``mean_field``, dont la
moyenne est exactement arrondie.

Écart nommé, écrit ici avant la première mesure. Le scellé (§ 3.2) illustre la
somme du bras ``rewired`` par ``((a+b) + (c+d))`` et exige, dans le même
tableau, que ``rewired`` coïncide **bit-à-bit** avec ``laplacian`` quand les
sources tombent sur les quatre voisins. Les deux clauses ne peuvent pas être
vraies ensemble : ``laplacian`` additionne de gauche à droite. Ce module écrit
donc ``(((a + b) + c) + d)`` — somme explicite, aucun ``sum(axis=...)``, ordre
entièrement spécifié, ce que le scellé demande pour fond — et c'est le
contrôle bit-à-bit qui est tenu. L'écart est rapporté dans le document de
résultats ; le scellé n'est pas modifié.

Exécution : depuis le dossier ``ICT-Series/``,
``python -m ict.adjonction_triade_cohesion`` écrit l'artefact
``ict/results/adjonction_triade_cohesion_results.json``.
"""

from __future__ import annotations

import argparse
import functools
import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Optional, Tuple

import numpy as np
from scipy import ndimage

from ict import reaction_diffusion as rd

__all__ = [
    "ARMS",
    "GATE_NAMES",
    "CohesionConfig",
    "classify",
    "count_spots",
    "derive_verdicts",
    "evaluate_seed",
    "exact_mean",
    "exact_spatial_autocorrelation",
    "exact_variance",
    "neighbour_sources",
    "organ_pins",
    "rewired_coupling",
    "run_arm",
    "run_preregistered_study",
    "run_sweep",
]

DEFAULT_SEEDS = (0, 1, 7, 42, 99)
ARMS = ("local", "rewired", "mean_field", "s1_uncoupled")
GATE_NAMES = ("G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8")
STATES = ("EXTINCT", "RESIDUAL", "SUSTAINED")

#: Entropie du flux de recâblage, fixée par le scellé : ``default_rng([seed, 8182])``.
REWIRING_ISSUE = 8182

#: Structure 4-connexe passée à ``scipy.ndimage.label``.
FOUR_CONNECTIVITY = np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], dtype=np.int8)

RESULTS = (
    Path(__file__).resolve().parent
    / "results"
    / "adjonction_triade_cohesion_results.json"
)


@dataclass(frozen=True)
class CohesionConfig:
    """Paramètres scellés du banc (CPU-only, numpy + scipy).

    Les valeurs par défaut sont celles du pré-enregistrement ; ``asdict`` suffit
    à publier le protocole dans l'artefact.
    """

    n: int = 96
    block: int = 12
    horizon: int = 6000
    F: float = 0.0367
    k: float = 0.0649
    Du: float = 0.16
    Dv: float = 0.08
    dt: float = 1.0
    noise: float = 0.02
    sustain_mean: float = 5e-3
    cv_min: float = 0.5
    rho1_min: float = 0.8
    spots_min: int = 2
    spots_max: int = 256
    spot_min_area: int = 4
    pin_steps: int = 200
    sweep_sizes: Tuple[int, ...] = (4, 12, 32, 64, 80, 96)
    sweep_seeds: Tuple[int, ...] = (0, 42)
    mean_field_sizes: Tuple[int, ...] = (12, 80, 96)
    supercritical_sizes: Tuple[int, ...] = (80, 96)

    def __post_init__(self) -> None:
        if not 4 <= self.n <= 512:
            raise ValueError("n doit rester dans [4, 512]")
        if not 0 < self.block <= self.n:
            raise ValueError("block doit être dans ]0, n]")
        if self.horizon <= 0 or self.pin_steps <= 0:
            raise ValueError("horizon et pin_steps doivent être > 0")
        if self.dt <= 0.0:
            raise ValueError("dt doit être > 0")
        if min(self.F, self.k, self.Du, self.Dv) < 0.0:
            raise ValueError("F, k, Du et Dv doivent être >= 0")
        if not 0.0 <= self.noise < 0.5:
            raise ValueError("noise doit être dans [0, 0.5[")
        if not 0.0 < self.sustain_mean < 1.0:
            raise ValueError("sustain_mean doit être dans ]0, 1[")
        if not 0.0 < self.cv_min < 10.0:
            raise ValueError("cv_min doit être dans ]0, 10[")
        if not 0.0 <= self.rho1_min <= 1.0:
            raise ValueError("rho1_min doit être dans [0, 1]")
        if not 0 <= self.spots_min <= self.spots_max:
            raise ValueError("spots_min doit être <= spots_max")
        if self.spot_min_area < 1:
            raise ValueError("spot_min_area doit être >= 1")
        if not self.sweep_sizes or not self.sweep_seeds:
            raise ValueError("le balayage ne peut pas être vide")
        if not set(self.supercritical_sizes) <= set(self.sweep_sizes):
            raise ValueError("les tailles sur-critiques doivent être balayées")
        if not set(self.mean_field_sizes) <= set(self.sweep_sizes):
            raise ValueError("les tailles du champ moyen doivent être balayées")

    @property
    def v_c(self) -> float:
        """Seuil d'extinction ``F + k`` (scellé § 4)."""
        return self.F + self.k


# --------------------------------------------------------------------------- #
# Couplages : quatre opérateurs, même arité, même ancrage, même somme nulle
# --------------------------------------------------------------------------- #


def neighbour_sources(n: int) -> np.ndarray:
    """Indices plats des quatre voisins, dans l'ordre d'addition de ``laplacian``.

    ``laplacian`` évalue ``roll(f, +1, axe 0) + roll(f, -1, axe 0) +
    roll(f, +1, axe 1) + roll(f, -1, axe 1) - 4 f``, c'est-à-dire, pour la
    cellule ``(i, j)``, les voisins haut, bas, gauche puis droite. Ce tableau
    reprend cet ordre : c'est lui qui rend le contrôle « recâblage sur les
    quatre voisins = opérateur local » exact au bit près.
    """
    rows = np.arange(n, dtype=np.int64)[:, None]
    columns = np.arange(n, dtype=np.int64)[None, :]
    sources = np.empty((n, n, 4), dtype=np.int64)
    sources[:, :, 0] = ((rows - 1) % n) * n + columns
    sources[:, :, 1] = ((rows + 1) % n) * n + columns
    sources[:, :, 2] = rows * n + ((columns - 1) % n)
    sources[:, :, 3] = rows * n + ((columns + 1) % n)
    return sources


def rewired_coupling(field: np.ndarray, sources: np.ndarray) -> np.ndarray:
    """Couplage recâblé : quatre sources arbitraires, somme nulle, ancrage 4.

    La somme des quatre termes est écrite ``(((a + b) + c) + d)`` : aucun
    ``sum(axis=...)``, donc l'ordre d'addition est entièrement spécifié. Avec
    ``neighbour_sources(n)``, ce couplage reproduit ``laplacian`` au bit près.
    """
    n = field.shape[0]
    flat = field.reshape(n * n)
    a = flat[sources[:, :, 0]]
    b = flat[sources[:, :, 1]]
    c = flat[sources[:, :, 2]]
    d = flat[sources[:, :, 3]]
    return (((a + b) + c) + d) - 4.0 * field


def _rewiring_sources(n: int, seed: int) -> np.ndarray:
    """Tirage scellé : un flux dédié, indépendant de celui de l'état initial."""
    rng = np.random.default_rng([int(seed), REWIRING_ISSUE])
    return rng.integers(0, n * n, size=(n, n, 4), dtype=np.int64)


def mean_field_coupling(field: np.ndarray) -> np.ndarray:
    """Couplage à champ moyen : ``4·⟨x⟩ − 4·x``, moyenne exactement arrondie."""
    return 4.0 * exact_mean(field) - 4.0 * field


def _no_coupling(field: np.ndarray) -> np.ndarray:
    """Lecture S1 markovienne : chaque cellule évolue seule, ``C ≡ 0``."""
    return np.zeros_like(field)


# --------------------------------------------------------------------------- #
# Observables : sommes exactement arrondies, mêmes définitions que l'organe
# --------------------------------------------------------------------------- #


def exact_mean(field: np.ndarray) -> float:
    """Moyenne du champ : ``math.fsum`` des ``n²`` valeurs, divisée par ``n²``."""
    values = np.asarray(field, dtype=float).ravel().tolist()
    return math.fsum(values) / len(values)


def exact_variance(field: np.ndarray) -> float:
    """Variance de population, deux passes, somme exactement arrondie.

    Même définition que ``ict.agency.structure`` (``np.var``) ; seul l'arrondi
    de la somme diffère, et le test compare les deux à ``rel = 1e-12``.
    """
    values = np.asarray(field, dtype=float).ravel().tolist()
    mean = math.fsum(values) / len(values)
    return math.fsum((value - mean) ** 2 for value in values) / len(values)


def exact_spatial_autocorrelation(field: np.ndarray) -> float:
    """Autocorrélation spatiale de décalage un, moyenne des deux axes.

    Même définition que ``ict.agency.spatial_autocorrelation`` (bords
    périodiques, champ centré), sommes exactement arrondies. Un champ de
    variance quasi nulle rend ``0.0``, comme l'organe.
    """
    values = np.asarray(field, dtype=float)
    total = values.size
    mean = math.fsum(values.ravel().tolist()) / total
    centered = values - mean
    variance = math.fsum((centered * centered).ravel().tolist()) / total
    if variance < 1e-12:
        return 0.0
    ac_y = math.fsum((centered * np.roll(centered, 1, axis=0)).ravel().tolist())
    ac_x = math.fsum((centered * np.roll(centered, 1, axis=1)).ravel().tolist())
    return 0.5 * (ac_y / total + ac_x / total) / variance


def count_spots(field: np.ndarray, config: CohesionConfig) -> int:
    """Composantes 4-connexes de ``V > v_c/2`` sur le tore, aire >= 4 cellules.

    Étiquetage de la fenêtre par ``scipy.ndimage.label``, puis fusion des
    étiquettes qui se touchent à travers les quatre coutures du tore (cellules
    ``(0, j)`` et ``(n-1, j)``, ``(i, 0)`` et ``(i, n-1)``, toutes deux dans le
    masque). L'aire est celle de la composante **fusionnée**.
    """
    mask = np.asarray(field, dtype=float) > 0.5 * config.v_c
    if not mask.any():
        return 0
    labels, count = ndimage.label(mask, structure=FOUR_CONNECTIVITY)
    parent = list(range(count + 1))

    def find(index: int) -> int:
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    def union(first: int, second: int) -> None:
        root_first = find(first)
        root_second = find(second)
        if root_first != root_second:
            parent[root_second] = root_first

    n = mask.shape[0]
    for column in range(n):
        if mask[0, column] and mask[n - 1, column]:
            union(int(labels[0, column]), int(labels[n - 1, column]))
    for row in range(n):
        if mask[row, 0] and mask[row, n - 1]:
            union(int(labels[row, 0]), int(labels[row, n - 1]))

    areas: Dict[int, int] = {}
    for label in labels.ravel().tolist():
        if label:
            root = find(int(label))
            areas[root] = areas.get(root, 0) + 1
    return sum(1 for area in areas.values() if area >= config.spot_min_area)


# --------------------------------------------------------------------------- #
# Pas d'intégration et classification
# --------------------------------------------------------------------------- #


def _advance(
    U: np.ndarray,
    V: np.ndarray,
    coupling: Callable[[np.ndarray], np.ndarray],
    config: CohesionConfig,
) -> Tuple[np.ndarray, np.ndarray]:
    """Un pas d'Euler explicite, dans l'ordre d'opérations de l'organe.

    Même arbre d'expression que ``GrayScott.step`` ; seule change
    l'application ``coupling`` à la place de ``laplacian``. C'est cet ordre
    strict qui rend les portes G1 et G8 (égalité bit-à-bit avec l'organe)
    vérifiables.
    """
    reaction = U * V * V
    U_new = U + config.dt * (config.Du * coupling(U) - reaction + config.F * (1.0 - U))
    V_new = V + config.dt * (
        config.Dv * coupling(V) + reaction - (config.F + config.k) * V
    )
    np.clip(U_new, 0.0, 1.0, out=U_new)
    np.clip(V_new, 0.0, 1.0, out=V_new)
    return U_new, V_new


def classify(V: np.ndarray, config: CohesionConfig) -> Dict[str, object]:
    """État, structure et signature de l'état atteint (vocabulaire scellé § 5).

    ``EXTINCT`` dès que ``max(V) <= v_c`` (certificat du § 4, irréversible) ;
    ``SUSTAINED`` si la moyenne atteint ``sustain_mean`` ; ``RESIDUAL`` sinon.
    ``STRUCTURED`` requiert les trois critères (``cv``, ``rho1``, ``n_spots``) ;
    ``SIGNATURE = SUSTAINED ∧ STRUCTURED``. Les trois diagnostics de structure
    restent nuls sur un état éteint.
    """
    max_v = float(np.asarray(V).max())
    mean_v = exact_mean(V)
    if max_v <= config.v_c:
        state = "EXTINCT"
    elif mean_v >= config.sustain_mean:
        state = "SUSTAINED"
    else:
        state = "RESIDUAL"

    if state == "EXTINCT":
        structured = False
        diagnostics: Dict[str, Optional[float]] = {
            "max_v": max_v,
            "mean_v": mean_v,
            "cv": None,
            "rho1": None,
            "n_spots": None,
        }
    else:
        variance = exact_variance(V)
        coefficient = math.sqrt(variance) / mean_v
        rho1 = exact_spatial_autocorrelation(V)
        spots = count_spots(V, config)
        structured = bool(
            coefficient >= config.cv_min
            and rho1 >= config.rho1_min
            and config.spots_min <= spots <= config.spots_max
        )
        diagnostics = {
            "max_v": max_v,
            "mean_v": mean_v,
            "cv": coefficient,
            "rho1": rho1,
            "n_spots": spots,
        }
    return {
        "state": state,
        "structured": structured,
        "signature": bool(state == "SUSTAINED" and structured),
        "diagnostics": diagnostics,
    }


def _coupling_of(arm: str, seed: int, config: CohesionConfig) -> Callable[..., np.ndarray]:
    if arm == "local":
        return rd.laplacian
    if arm == "rewired":
        return functools.partial(
            rewired_coupling, sources=_rewiring_sources(config.n, int(seed))
        )
    if arm == "mean_field":
        return mean_field_coupling
    if arm == "s1_uncoupled":
        return _no_coupling
    raise ValueError("bras inconnu : {0}".format(arm))


def run_arm(
    arm: str,
    seed: int,
    size: int,
    config: CohesionConfig = CohesionConfig(),
) -> Dict[str, object]:
    """Une exécution : un bras, une graine, une taille de germe.

    Une seule exécution, sans réglage intermédiaire. L'arrêt anticipé au premier
    pas certifié (``max(V) <= F + k``) est légitime par le scellé § 4.2 et ne
    peut modifier aucune classification.
    """
    organ = rd.GrayScott(F=config.F, k=config.k, Du=config.Du, Dv=config.Dv, dt=config.dt)
    U, V = organ.seed(
        n=config.n,
        block=int(size),
        noise=config.noise,
        rng=np.random.default_rng(int(seed)),
    )
    coupling = _coupling_of(arm, int(seed), config)

    steps_run = 0
    extinguished_at: Optional[int] = None
    for step_index in range(1, config.horizon + 1):
        U, V = _advance(U, V, coupling, config)
        steps_run = step_index
        if float(V.max()) <= config.v_c:
            extinguished_at = step_index
            break

    outcome = classify(V, config)
    return {
        "arm": arm,
        "seed": int(seed),
        "size": int(size),
        "steps_run": int(steps_run),
        "extinguished_at": extinguished_at,
        "state": outcome["state"],
        "structured": outcome["structured"],
        "signature": outcome["signature"],
        "diagnostics": outcome["diagnostics"],
    }


def evaluate_seed(
    seed: int, config: CohesionConfig = CohesionConfig()
) -> List[Dict[str, object]]:
    """Les quatre bras d'une graine, à la taille de germe de l'étude principale."""
    return [run_arm(arm, seed, config.block, config) for arm in ARMS]


def run_sweep(config: CohesionConfig = CohesionConfig()) -> List[Dict[str, object]]:
    """Balayage de taille de germe : rapporté, seule la porte G7 y mord.

    ``local``, ``rewired`` et ``s1_uncoupled`` à toutes les tailles ;
    ``mean_field`` aux seules tailles ``mean_field_sizes``, celles où le
    réacteur mélangé allume réellement ``V`` (contrôle en sur-critique, § 6).
    """
    rows: List[Dict[str, object]] = []
    for size in config.sweep_sizes:
        for seed in config.sweep_seeds:
            for arm in ARMS:
                if arm == "mean_field" and size not in config.mean_field_sizes:
                    continue
                rows.append(run_arm(arm, int(seed), int(size), config))
    return rows


# --------------------------------------------------------------------------- #
# Portes et verdicts
# --------------------------------------------------------------------------- #


def organ_pins(config: CohesionConfig = CohesionConfig()) -> Dict[str, Dict[str, object]]:
    """G1 et G8 : le bras ``local`` est l'organe, au bit près.

    G1 compare 200 pas du pas générique au ``GrayScott.step`` de l'organe ; G8
    compare l'horizon complet à ``GrayScott.run`` (graine 0, germe de l'étude).
    Aucune exécution n'est arrêtée par le certificat : la porte mesure
    l'arithmétique, pas la classification.
    """

    def generic(
        U: np.ndarray, V: np.ndarray, steps: int
    ) -> Tuple[np.ndarray, np.ndarray]:
        for _ in range(steps):
            U, V = _advance(U, V, rd.laplacian, config)
        return U, V

    def fields_equal(steps: int) -> bool:
        organ = rd.GrayScott(
            F=config.F, k=config.k, Du=config.Du, Dv=config.Dv, dt=config.dt
        )
        U_a, V_a = organ.seed(
            n=config.n, block=config.block, noise=config.noise,
            rng=np.random.default_rng(0),
        )
        U_b, V_b = organ.seed(
            n=config.n, block=config.block, noise=config.noise,
            rng=np.random.default_rng(0),
        )
        U_generic, V_generic = generic(U_a, V_a, steps)
        U_organ, V_organ, _ = organ.run(U_b, V_b, steps)
        return bool(
            np.array_equal(U_generic, U_organ) and np.array_equal(V_generic, V_organ)
        )

    return {
        "G1": {"steps": int(config.pin_steps), "passed": fields_equal(config.pin_steps)},
        "G8": {"steps": int(config.horizon), "passed": fields_equal(config.horizon)},
    }


def derive_verdicts(gates: Dict[str, bool]) -> Dict[str, object]:
    """Les trois niveaux du scellé (§ 8), branches exhaustives et disjointes.

    Fonction pure : elle ne lit que les huit portes, ce qui permet de la tester
    sur des combinaisons de portes qui ne se produisent pas dans les mesures.
    """
    if not gates["G1"] or not gates["G8"]:
        operational = "ORGAN_PIN_FAILED"
    elif not gates["G2"]:
        operational = "NOT_REPRODUCED_WITHIN_HORIZON"
    elif not gates["G3"]:
        operational = "SIGNATURE_NOT_OBSERVED"
    elif not gates["G4"]:
        operational = "S1_READING_NOT_BLIND"
    elif gates["G5"] and gates["G6"] and gates["G7"]:
        operational = "CARRIED_BY_COHESION"
    else:
        operational = "REPRODUCED_BY_CAPACITY_ALONE"

    if not gates["G1"] or not gates["G8"]:
        specification = "NOT_MEASURED"
    elif gates["G3"] and gates["G4"]:
        specification = "SUPPORTED_SPECIFICATION"
    else:
        specification = "FALSIFIED_SPECIFICATION"

    return {
        "operational": operational,
        "specification": specification,
        # Niveau triade (§ 8.3) : constant, ne lit aucune mesure de ce bras.
        "triad": {
            "arms_executed": 2,
            "arms_total": 3,
            "status": "INCOMPLETE_2_OF_3_ARMS_EXECUTED",
            "categorical_adjunction": "NOT_ESTABLISHED",
            "elasticite_verdict": "NOT_READ_HERE_SEE_PR_29214",
            "solidite": "NOT_EXECUTED",
        },
    }


def _rows_for(rows: List[Dict[str, object]], arm: str) -> List[Dict[str, object]]:
    return [row for row in rows if row["arm"] == arm]


def _state_counts(rows: List[Dict[str, object]]) -> Dict[str, int]:
    counts = {state: 0 for state in STATES}
    for row in rows:
        counts[str(row["state"])] += 1
    return counts


def _median(values: Iterable[Optional[float]]) -> Optional[float]:
    kept = [float(value) for value in values if value is not None]
    if not kept:
        return None
    return float(np.median(kept))


def _extremes(values: Iterable[Optional[int]]) -> Dict[str, Optional[int]]:
    kept = sorted(int(value) for value in values if value is not None)
    if not kept:
        return {"min": None, "max": None}
    return {"min": kept[0], "max": kept[-1]}


def _summarise(rows: List[Dict[str, object]]) -> Dict[str, object]:
    return {
        "executions": len(rows),
        "states": _state_counts(rows),
        "signature": sum(1 for row in rows if row["signature"]),
        "median_mean_v": _median(row["diagnostics"]["mean_v"] for row in rows),
        "median_cv": _median(row["diagnostics"]["cv"] for row in rows),
        "median_rho1": _median(row["diagnostics"]["rho1"] for row in rows),
        "median_n_spots": _median(row["diagnostics"]["n_spots"] for row in rows),
        "extinguished_at": _extremes(row["extinguished_at"] for row in rows),
    }


def _aggregate(
    rows: List[Dict[str, object]], sweep: List[Dict[str, object]], config: CohesionConfig
) -> Dict[str, object]:
    grouped: Dict[Tuple[str, int], List[Dict[str, object]]] = {}
    for row in sweep:
        grouped.setdefault((str(row["arm"]), int(row["size"])), []).append(row)
    by_size: Dict[str, object] = {}
    for arm in ARMS:
        by_size[arm] = {
            str(int(size)): _summarise(grouped[(arm, int(size))])
            for size in config.sweep_sizes
            if (arm, int(size)) in grouped
        }
    return {
        "main": {arm: _summarise(_rows_for(rows, arm)) for arm in ARMS},
        "sweep": by_size,
    }


def run_preregistered_study(
    config: Optional[CohesionConfig] = None,
) -> Dict[str, object]:
    """Exécute le protocole scellé et retourne l'artefact complet.

    L'ordre est celui du scellé § 12 : étude principale (quatre bras × cinq
    graines à la taille publiée), balayage de taille, portes de l'organe, puis
    comptes, verdicts et agrégats. Aucun paramètre n'est ajusté après mesure.
    """
    if config is None:
        config = CohesionConfig()
    rows: List[Dict[str, object]] = []
    for seed in DEFAULT_SEEDS:
        rows.extend(evaluate_seed(seed, config))
    sweep = run_sweep(config)
    pins = organ_pins(config)

    local_rows = _rows_for(rows, "local")
    mean_rows = _rows_for(rows, "mean_field")
    rewired_rows = _rows_for(rows, "rewired")
    s1_rows = _rows_for(rows, "s1_uncoupled")
    supercritical = [
        row
        for row in sweep
        if str(row["arm"]) in ("mean_field", "rewired")
        and int(row["size"]) in config.supercritical_sizes
    ]
    n_seeds = len(DEFAULT_SEEDS)

    # Compte des exécutions qui *franchissent* la règle de la porte, publié
    # même quand la porte échoue : un 3/5 et un 0/5 ne disent pas la même chose.
    pass_counts = {
        "G2": {
            "passed": sum(1 for row in local_rows if row["state"] == "SUSTAINED"),
            "total": n_seeds,
        },
        "G3": {"passed": sum(1 for row in local_rows if row["signature"]), "total": n_seeds},
        "G4": {"passed": sum(1 for row in s1_rows if row["state"] == "EXTINCT"), "total": n_seeds},
        "G5": {"passed": sum(1 for row in mean_rows if not row["signature"]), "total": n_seeds},
        "G6": {"passed": sum(1 for row in rewired_rows if not row["signature"]), "total": n_seeds},
        "G7": {"passed": sum(1 for row in supercritical if not row["signature"]), "total": 8},
    }
    gates = {
        "G1": bool(pins["G1"]["passed"]),
        "G2": pass_counts["G2"]["passed"] >= 4,
        "G3": pass_counts["G3"]["passed"] >= 4,
        "G4": pass_counts["G4"]["passed"] == n_seeds,
        "G5": pass_counts["G5"]["passed"] == n_seeds,
        "G6": pass_counts["G6"]["passed"] == n_seeds,
        "G7": len(supercritical) == 8 and pass_counts["G7"]["passed"] == 8,
        "G8": bool(pins["G8"]["passed"]),
    }

    return {
        "reference": {
            "seal": "docs/ict/adjonction-triade-cohesion-pre-enregistrement.md",
            "prototype": "docs/ict/strates-as-adjunctions-prototype.md",
            "substrate": "ict.reaction_diffusion",
            "observables": "ict.agency.structure / ict.agency.spatial_autocorrelation",
            "source_issue": 8182,
            "artery_issue": 4588,
            "sister_pr": 29214,
        },
        "config": asdict(config),
        "seeds": list(DEFAULT_SEEDS),
        "rows": rows,
        "sweep": sweep,
        "pins": pins,
        "gates": gates,
        "pass_counts": pass_counts,
        "verdicts": derive_verdicts(gates),
        "aggregate": _aggregate(rows, sweep, config),
    }


def _json_default(value: object) -> object:
    if isinstance(value, np.integer):
        return int(value)
    if isinstance(value, np.floating):
        return float(value)
    if isinstance(value, np.ndarray):
        return value.tolist()
    raise TypeError("valeur non sérialisable : {0!r}".format(value))


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Bras Cohésion de la triade de substrats (#8182) : "
            "quatre couplages, un seul organe de réaction-diffusion"
        )
    )
    parser.add_argument("--out", default=str(RESULTS))
    args = parser.parse_args(argv)
    report = run_preregistered_study()
    path = Path(args.out)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = json.dumps(
        report, indent=2, sort_keys=True, ensure_ascii=False, default=_json_default
    ) + "\n"
    # Écrit en octets : les fins de ligne ne dépendent pas de la plateforme, et
    # une ré-exécution laisse l'arbre de travail propre.
    path.write_bytes(payload.encode("utf-8"))
    print("ecrit : {0} ({1} octets)".format(path, len(payload)))
    for gate in GATE_NAMES:
        print("  {0} : {1}".format(gate, report["gates"][gate]))
    verdicts = report["verdicts"]
    print("operationnel  : {0}".format(verdicts["operational"]))
    print("specification : {0}".format(verdicts["specification"]))
    print("triade        : {0}".format(verdicts["triad"]["status"]))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
