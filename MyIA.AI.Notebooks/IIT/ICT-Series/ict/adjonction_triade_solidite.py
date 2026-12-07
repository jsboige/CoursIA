"""Bras **Solidité** de la triade de substrats (#8182) — l'obstruction au recollement.

Pourquoi ce module existe
--------------------------
Le prototype ``docs/ict/strates-as-adjunctions-prototype.md`` (§ 5(c)) demande
une **triade de substrats** pour discriminer « adjonction » de « simple
augmentation de capacité », et son § 7(e) nomme la dernière tranche : *« Exécuter
le **dernier** bras de la triade — **Solidité** (obstruction au recollement) — sur
un substrat qui porte sa porte (ICT-15d, obstruction de Čech). »*

Ce module exécute ce troisième bras. La **Solidité** de Schreiber est le
triplet ``⇉ ⊣ ⇝ ⊣ Rh`` : l'obstruction cohomologique — ce qui empêche le
recollement — est une porte que l'action ne franchit pas. La question posée ici
n'est donc pas « l'action améliore-t-elle le substrat ? » mais : **une action
locale, bien placée, annule-t-elle l'obstruction ?**

Substrat
--------
La porte est portée par l'organe ``ict.cech_obstruction`` (la mesure #7744) :
sur un jeu de sections de proxys, l'**obstruction** est le cocycle de Čech,
la partie du désaccord entre proxys qui n'est **pas** absorbée par les relations
affines par paires. Les sections sont celles d'**ICT-15d** : la trajectoire
Gray-Scott quantilée en 4 symboles, découpée en fenêtres, et trois proxys par
fenêtre (``spectral_gap``, ``sens_mean``, ``sens_max``). Les quatre substrats du
census ICT-15d ne sont pas interchangeables : ``axelrod`` porte une classe
**TRIVIALE** (cocycle 0) et sert ici de **témoin négatif**, tandis que
``gray_scott`` porte une classe NON_TRIVIALE stable sur les neuf graines ; c'est
lui qui est le substrat du bras.

Deux expériences, jamais confondues
------------------------------------
1. **La signature** mesure l'**opérateur de canal** : la même porte que la
   tranche ICT-12c (``ict.adjonction_saillance_pregnance.couple_engagement``,
   ``κ``, ``μ``, ``ν``), appliquée à une batterie de stimuli **synthétique**
   dont les deux attributs sont tirés indépendamment. Elle ne dépend ni du
   substrat ni de sa dynamique.
2. **L'effet** mesure le **substrat** : le cocycle réel, avant et après
   l'amendement.

Les deux ne sont jamais fusionnés en une seule corrélation : la signature ne
regarde pas le substrat, l'effet ne regarde pas la batterie. C'est la même
discipline que le bras Cohésion.

Les six bras
------------
Tous les bras font **la même action** — un déplacement local de norme L2
``dose`` dans l'espace des sections, orienté contre le défaut cyclique local —
et ne diffèrent que par le **choix de la fenêtre** touchée :

| Bras | Fenêtre touchée |
|---|---|
| ``substrate`` | aucune : le substrat intact (témoin) |
| ``coupled`` | argmax de ``κ·s̃ + μ·π̃ + ν·s̃·π̃`` (les deux canaux et leur interaction) |
| ``additive`` | argmax de ``κ·s̃ + μ·π̃`` (les deux canaux, sans interaction) |
| ``null_s`` | argmax de ``μ·π̃`` (canal ``s`` absent) |
| ``null_pi`` | argmax de ``κ·s̃`` (canal ``π`` absent) |
| ``const`` | une fenêtre tirée **au hasard** : la capacité seule, sans canal |

Les ``argmax`` sont départagés par ``select_window`` (voir plus bas).


Les canaux sont lus sur le substrat : ``s(w) = |h(w)|`` (défaut cyclique local,
l'amplitude de l'holonomie de la fenêtre) et ``π(w)`` (excès local de cobord,
moyenne des trois résidus de transport en valeur absolue). Les scores sont
standardisés avant d'être pondérés, afin que ``κ``, ``μ`` et ``ν`` aient le même
sens quel que soit le substrat.

Le bras ``const`` est le **contrôle advers** : il fait exactement la même
action, à la même dose, mais là où le hasard la place. Il répond à la seule
question qui décide de tout : *l'effet est-il imputable au canal, ou à la
quantité d'action faite ?* Les deux bras sont donc **appariés en dose** : le
canal ne coûte aucune action supplémentaire, il change seulement le
**placement**.

Le ``argmax`` est **départagé de façon déterministe** (``select_window``) : le
champ Gray-Scott se stabilise sur un petit nombre de régimes, et quatre à
cinq fenêtres partagent le score maximal à 1 ulp près. Sur ces ex aequo, le
premier indice retenu par ``np.argmax`` dépend de l'ordre de sommation de la
plateforme — le même protocole choisirait alors une fenêtre différente sur une
autre version de numpy. On retient donc le plus petit indice du groupe des
fenêtres à moins de ``PLACEMENT_TIE_TOLERANCE`` du maximum : le groupe est
identique sous ``numpy 1.26.4`` et ``numpy 2.x`` (mesuré sur les neuf
graines), donc le choix aussi.

Portes franchies (seuils figés avant exécution)
----------------------------------------------
- ``G1_coupled_responds_to_both_channels`` : ``|rho(dec, pi | s)| >= 0.40`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G2_null_s_excludes_pi`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G3_null_pi_excludes_s`` : ``|rho(dec, s | pi)| <= 0.20`` **et**
  ``|rho(dec, pi | s)| >= 0.40``.
- ``G4_const_carries_no_signature`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| <= 0.20``.
- ``G5_coupled_absorbs_local_defect`` : le cocycle du bras ``coupled`` baisse
  d'au moins ``denting_margin`` (0.01).
- ``G6_capacity_alone_absorbs_local_defect`` : même porte pour le bras
  ``const`` — si elle passe aussi, l'effet **n'est pas imputable** au canal.
- ``G7_coupled_trivializes_obstruction_class`` : après l'action, la classe
  d'obstruction passe à ``TRIVIAL`` (la porte de Čech se referme).
- ``G8_capacity_alone_trivializes_obstruction_class`` : même porte pour ``const``.
- ``G9_additive_carries_signature`` : le bras additif franchit ``G1``.
- ``G10_scalar_operation_ratio_at_most_two`` : le canal couplé coûte au plus
  deux fois le modèle additif (6 opérations contre 3).

Verdicts (trois niveaux, jamais de requalification)
---------------------------------------------------
- **signature opérationnelle** : ``SUPPORTED_OPERATIONAL_CHANNEL`` si G1..G4
  tiennent à la majorité des neuf graines ; sinon
  ``FALSIFIED_OPERATIONAL_CHANNEL``.
- **lecture d'absorption**, pour chacune des deux dettes (le défaut local, la
  classe) : ``ABSORBED_BY_THE_CHANNEL`` si le canal absorbe et que la capacité
  seule n'absorbe pas ; ``ABSORBED_BY_CAPACITY_ALONE`` si les deux absorbent ;
  ``NOT_ABSORBED`` sinon.
- **spécification de Solidité** : ``ABSORBED`` seulement si les deux lectures
  sont ``ABSORBED_BY_THE_CHANNEL`` ; sinon ``FALSIFIED_SPECIFICATION``.
- **adjonction catégorielle** : ``NOT_ESTABLISHED`` (discipline inchangée).

Ce que ce bras ne fait pas
--------------------------
Il n'établit pas d'adjonction catégorielle, et il ne prétend pas que l'obstruction
est un phénomène generalisable au-delà du substrat qui la porte. Il exécute le
**troisième et dernier** bras de la triade : avec lui, les trois protocoles
(Élasticité #29214, Cohésion #29263, Solidité ci-dessous) sont exécutés, ce
qui était la condition posée par le § 7(e) du prototype.

Exécution : depuis le dossier ``ICT-Series/``,
``python -m ict.adjonction_triade_solidite`` écrit l'artefact
``ict/results/adjonction_triade_solidite_results.json``.
"""

from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple

import numpy as np

from ict import cech_obstruction as CO
from ict import reaction_diffusion as RD
from ict import sensitivity as SE
from ict import spectral as SP
from ict import strategic_morphodynamics as SM
from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.salience_valence_dissociation import partial_spearman

__all__ = [
    "ARMS",
    "GATE_ARMS",
    "PLACEMENT_TIE_TOLERANCE",
    "SolidityConfig",
    "evaluate_seed",
    "gate_probability",
    "holonomy_series",
    "derive_signature_verdict",
    "derive_debt_reading",
    "run_preregistered_study",
    "select_window",
]

DEFAULT_SEEDS: Tuple[int, ...] = (0, 1, 7, 42, 99, 100, 200, 300, 400)

ARMS: Tuple[str, ...] = (
    "substrate",
    "coupled",
    "additive",
    "null_s",
    "null_pi",
    "const",
)

GATE_ARMS: Tuple[str, ...] = ("coupled", "additive", "null_s", "null_pi", "const")

SIGNATURE_GATES: Tuple[str, ...] = (
    "G1_coupled_responds_to_both_channels",
    "G2_null_s_excludes_pi",
    "G3_null_pi_excludes_s",
    "G4_const_carries_no_signature",
)

DEBT_GATES: Tuple[str, ...] = (
    "G5_coupled_absorbs_local_defect",
    "G6_capacity_alone_absorbs_local_defect",
    "G7_coupled_trivializes_obstruction_class",
    "G8_capacity_alone_trivializes_obstruction_class",
)

GATE_NAMES: Tuple[str, ...] = SIGNATURE_GATES + DEBT_GATES + (
    "G9_additive_carries_signature",
    "G10_scalar_operation_ratio_at_most_two",
)

RESULTS_PATH = (
    Path(__file__).parent / "results" / "adjonction_triade_solidite_results.json"
)

# Recette du substrat ICT-15d : Gray-Scott, 64x64, 800 pas, U quantilee en 4
# niveaux ; trois proxys par fenetre ; une fenetre par transition de 1/30 de la
# trajectoire.
GRAY_SCOTT_BASE_SEED = 20260720


@dataclass(frozen=True)
class SolidityConfig:
    """Parametres scelles du bras Solidite (CPU-only, NumPy)."""

    n_grid: int = 64
    F: float = 0.030
    k: float = 0.062
    Du: float = 0.16
    Dv: float = 0.08
    dt: float = 1.0
    n_steps: int = 800
    n_symbols: int = 4
    n_windows: int = 30
    dose: float = 0.20
    denting_margin: float = 0.01
    n_stimuli: int = 120
    n_trials: int = 40
    seeds: Tuple[int, ...] = DEFAULT_SEEDS
    coupling: CouplingConfig = CouplingConfig()

    def __post_init__(self) -> None:
        if self.n_grid < 16:
            raise ValueError("n_grid doit etre >= 16")
        if self.n_steps < 1:
            raise ValueError("n_steps doit etre >= 1")
        if self.n_symbols < 2:
            raise ValueError("n_symbols doit etre >= 2")
        if self.n_windows < 3:
            raise ValueError("n_windows doit etre >= 3 (deux proxys plus un cocycle)")
        if self.dose <= 0.0:
            raise ValueError("dose doit etre strictement positive")
        if self.denting_margin <= 0.0:
            raise ValueError("denting_margin doit etre strictement positive")
        if self.n_stimuli < 20:
            raise ValueError("n_stimuli doit etre >= 20 (l'estimateur par stimulus)")
        if self.n_trials < 5:
            raise ValueError("n_trials doit etre >= 5")


# --------------------------------------------------------------------------- #
#  Proxys et substrats (recette ICT-15d)                                       #
# --------------------------------------------------------------------------- #


def _spec_gap(states: Sequence[int], n_symbols: int) -> float:
    return float(SP.spectral_summary(states, n_symbols)["spectral_gap"])


def _sens_mean(states: Sequence[int], n_symbols: int) -> float:
    identity = lambda x: x  # noqa: E731
    return float(SE.sensitivity_distribution(states, n_symbols, identity)["mean"])


def _sens_max(states: Sequence[int], n_symbols: int) -> float:
    identity = lambda x: x  # noqa: E731
    return float(SE.sensitivity_distribution(states, n_symbols, identity)["max"])


PROXIES = {
    "spectral_gap": _spec_gap,
    "sens_mean": _sens_mean,
    "sens_max": _sens_max,
}


def gray_scott_states(seed: int, config: SolidityConfig = SolidityConfig()) -> List[int]:
    """Trajectoire Gray-Scott quantilee en ``n_symbols`` niveaux (recette ICT-15d)."""

    base = GRAY_SCOTT_BASE_SEED + int(seed)
    system = RD.GrayScott(
        F=config.F,
        k=config.k,
        Du=config.Du,
        Dv=config.Dv,
        dt=config.dt,
    )
    U, V = system.seed(n=config.n_grid, rng=np.random.default_rng(base))
    U_final, _V_final, _snapshots = system.run(U, V, steps=config.n_steps)
    cuts = np.quantile(
        U_final.flatten(), np.linspace(0.0, 1.0, config.n_symbols + 1)[1:-1]
    )
    return np.digitize(U_final.flatten(), cuts).tolist()


def axelrod_states(
    seed: int, config: SolidityConfig = SolidityConfig()
) -> Tuple[List[int], int]:
    """Trajectoire de replicateur (temoin : classe d'obstruction triviale)."""

    base = GRAY_SCOTT_BASE_SEED + int(seed)
    rng = np.random.default_rng(base)
    strategies = SM.make_strategies(rng)
    matrix = SM.payoff_matrix(strategies, n_rounds=200, n_reps=3, rng=rng)
    n_strategies = int(matrix.shape[0])
    x0 = rng.dirichlet(np.full(n_strategies, 50.0))
    trajectory = SM.replicator_trajectory(matrix, x0, n_steps=400)
    return np.argmax(trajectory, axis=1).tolist(), n_strategies


def sections_for(
    states: Sequence[int],
    n_symbols: int,
    config: SolidityConfig = SolidityConfig(),
) -> Dict[str, np.ndarray]:
    """Sections de proxys, fenetrees comme dans ICT-15d, puis normalisees."""

    window_size = max(2, len(states) // config.n_windows)
    raw = CO.proxy_sections(states, n_symbols, window_size, PROXIES)
    return CO.normalize_sections(raw)


# --------------------------------------------------------------------------- #
#  Geometrie de l'obstruction (convention de l'organe)                         #
# --------------------------------------------------------------------------- #


def _pair_residuals(
    sections: Dict[str, np.ndarray],
) -> Tuple[str, str, str, np.ndarray, np.ndarray, np.ndarray]:
    """Residus de transport des trois paires, dans l'ordre de l'organe.

    L'organe stocke les paires ``(a, b)`` avec ``a < b`` dans l'ordre
    d'insertion des proxys, et ferme le triplet par ``r(c, a) = -r(a, c)``.
    On reproduit exactement cette convention : c'est elle qui donne
    ``h = r_AB + r_BC - r_AC``.
    """

    names = list(sections.keys())
    if len(names) < 3:
        raise ValueError("il faut au moins trois proxys pour un cocycle triple")
    first, second, third = names[0], names[1], names[2]
    r_ab = CO.transport_residual(sections[first], sections[second])["residual"]
    r_bc = CO.transport_residual(sections[second], sections[third])["residual"]
    r_ac = CO.transport_residual(sections[first], sections[third])["residual"]
    return first, second, third, r_ab, r_bc, r_ac


def holonomy_series(sections: Dict[str, np.ndarray]) -> np.ndarray:
    """Holonomie signee, fenetre par fenetre : ``h = r_AB + r_BC - r_AC``.

    L'organe ``ict.cech_obstruction.holonomy`` ne renvoie que la RMS, le maximum
    et la coherence de signe ; la serie signee est reconstruite ici, dans la
    meme convention, et le test automatisé la confronte a l'organe.
    """

    _first, _second, _third, r_ab, r_bc, r_ac = _pair_residuals(sections)
    return r_ab + r_bc - r_ac


def holonomy_gradient(sections: Dict[str, np.ndarray]) -> np.ndarray:
    """Gradient de ``h`` par rapport a (A, B, C).

    Les residus de transport sont ``r_ij = s_i - (a_ij . s_j + b_ij)`` avec
    ``a_ij`` ajuste en moindres carres sur toutes les fenetres : le residu est
    lineaire en les sections, a ``a_ij`` fixe. D'ou
    ``d h / d A = 0``, ``d h / d B = 1 - a_AB`` et ``d h / d C = a_AC - a_BC``.
    """

    first, second, third = list(sections.keys())[:3]
    fit_ab = CO.transport_residual(sections[first], sections[second])
    fit_bc = CO.transport_residual(sections[second], sections[third])
    fit_ac = CO.transport_residual(sections[first], sections[third])
    return np.array(
        [0.0, 1.0 - fit_ab["a"], fit_ac["a"] - fit_bc["a"]], dtype=float
    )


def organ_holonomy_rms(sections: Dict[str, np.ndarray]) -> float:
    """RMS de l'holonomie, calculee par l'organe lui-meme."""

    first, second, third = list(sections.keys())[:3]
    reference = CO.holonomy(
        CO.transport_residual(sections[first], sections[second])["residual"],
        CO.transport_residual(sections[second], sections[third])["residual"],
        -CO.transport_residual(sections[first], sections[third])["residual"],
    )
    return float(reference["holonomy"])


def local_channels(
    sections: Dict[str, np.ndarray],
) -> Tuple[np.ndarray, np.ndarray]:
    """Les deux canaux lus sur le substrat : ``s`` (defaut cyclique), ``pi`` (cobord)."""

    _first, _second, _third, r_ab, r_bc, r_ac = _pair_residuals(sections)
    defect = np.abs(holonomy_series(sections))
    coboundary = (np.abs(r_ab) + np.abs(r_bc) + np.abs(r_ac)) / 3.0
    return defect, coboundary


def _zscore(values: np.ndarray) -> np.ndarray:
    values = np.asarray(values, dtype=float)
    deviation = float(values.std())
    if deviation < 1e-12:
        return np.zeros_like(values)
    return (values - values.mean()) / deviation


# Tolerance de departage des fenetres de score maximal. Mesuree sur les neuf
# graines : l'etendue du groupe ex aequo (fenetres de score maximal a 1 ulp
# pres) est au plus 8,9e-16, et l'ecart au groupe suivant vaut au moins
# 5,2e-03. Une tolerance de 1e-9 est donc a six ordres de grandeur du bruit
# qui la rend instable et a six ordres de l'ecart qui la rend trop large.
PLACEMENT_TIE_TOLERANCE = 1e-9


def select_window(scores: np.ndarray) -> int:
    """Fenetre de score maximal, departagee de facon deterministe.

    Le champ Gray-Scott se stabilise sur un petit nombre de regimes : sur
    les neuf graines, quatre a cinq fenetres partagent le score maximal a
    1 ulp pres. ``np.argmax`` renverrait la premiere d'entre elles, mais
    l'ordre des egalites au bit depend de l'arithmetique de la plateforme :
    le meme protocole choisit alors une fenetre differente sur une autre
    version de numpy, et le JSON commite ne reproduit plus l'execution
    fraiche. On retient donc la fenetre de plus petit indice parmi celles
    dont le score est a moins de ``PLACEMENT_TIE_TOLERANCE`` du maximum : le
    groupe est stable a travers les plateformes, et son plus petit indice
    aussi.
    """

    scores = np.asarray(scores, dtype=float)
    best = float(scores.max())
    tied = np.flatnonzero(scores >= best - PLACEMENT_TIE_TOLERANCE)
    return int(tied[0])


def placement_score(
    arm: str,
    defect: np.ndarray,
    coboundary: np.ndarray,
    config: SolidityConfig = SolidityConfig(),
) -> np.ndarray:
    """Score de placement d'un bras : la ou poser l'action locale.

    La forme est celle de l'organe d'ICT-12c, avec les memes constantes
    (``kappa``, ``mu``, ``nu``) : les canaux sont standardises pour que la
    ponderation ait le meme sens quel que soit le substrat.
    """

    coupling = config.coupling
    s = _zscore(defect)
    pi = _zscore(coboundary)
    if arm == "coupled":
        return coupling.kappa * s + coupling.mu * pi + coupling.nu * s * pi
    if arm == "additive":
        return coupling.kappa * s + coupling.mu * pi
    if arm == "null_s":
        return coupling.mu * pi
    if arm == "null_pi":
        return coupling.kappa * s
    raise ValueError(f"bras inconnu : {arm}")


def amend(
    sections: Dict[str, np.ndarray],
    window: int,
    dose: float,
) -> Tuple[Dict[str, np.ndarray], float]:
    """Amendement local : deplacement de norme L2 ``dose`` contre le defaut.

    Le deplacement est oriente contre ``grad h``, donc il reduit le defaut
    cyclique de la fenetre visee ; son amplitude est bornee par le defaut local
    (un deplacement plus grand que le defaut n'aurait aucun sens) et par la dose.
    La dose est exprimee dans l'espace des sections normalisees, ce qui la rend
    comparable d'un substrat a l'autre.
    """

    series = holonomy_series(sections)
    gradient = holonomy_gradient(sections)
    norm = float(np.linalg.norm(gradient))
    if norm < 1e-12:
        return {name: np.array(value, dtype=float) for name, value in sections.items()}, 0.0
    local = float(series[window])
    amplitude = min(float(dose), abs(local) / norm)
    delta = -np.sign(local) * amplitude * gradient / norm
    amended: Dict[str, np.ndarray] = {}
    for index, name in enumerate(sections.keys()):
        values = np.array(sections[name], dtype=float, copy=True)
        values[window] = values[window] + delta[index]
        amended[name] = values
    return amended, float(np.linalg.norm(delta))


# --------------------------------------------------------------------------- #
#  Porte de canal (operateur d'ICT-12c) et signature                             #
# --------------------------------------------------------------------------- #


def _sigmoid(values: np.ndarray) -> np.ndarray:
    values = np.asarray(values, dtype=float)
    return np.where(
        values >= 0.0,
        1.0 / (1.0 + np.exp(-values)),
        np.exp(values) / (1.0 + np.exp(values)),
    )


def gate_probability(
    arm: str,
    salience: float,
    pregnance: float,
    config: SolidityConfig = SolidityConfig(),
) -> float:
    """Probabilite d'agir pour un bras donne, canaux lus sur le champ.

    Les trois canaux ``coupled`` / ``null_s`` / ``null_pi`` sont delegues a
    :func:`ict.adjonction_saillance_pregnance.couple_engagement` -- l'organe de
    la tranche ICT-12c, dont on ne reecrit pas la forme. Le bras ``additive`` en
    est la variante sans terme d'interaction. Le bras ``const`` n'a aucun
    canal : il est traite a part.
    """

    coupling = config.coupling
    s = np.array([salience], dtype=float)
    pi = np.array([pregnance], dtype=float)
    if arm == "coupled":
        return float(couple_engagement(s, pi, mode="coupled", config=coupling)[0])
    if arm == "null_s":
        return float(couple_engagement(s, pi, mode="null_s", config=coupling)[0])
    if arm == "null_pi":
        return float(couple_engagement(s, pi, mode="null_pi", config=coupling)[0])
    if arm == "additive":
        logits = coupling.kappa * s + coupling.mu * pi
        return float(_sigmoid(logits)[0])
    if arm == "const":
        raise ValueError("le bras const n'a pas de canal : sa probabilite est constante")
    raise ValueError(f"bras inconnu : {arm}")


def _safe_partial(
    x: np.ndarray,
    y: np.ndarray,
    covariates: Sequence[np.ndarray],
) -> float:
    """Correlation partielle de Spearman, robuste a une serie constante."""

    x = np.asarray(x, dtype=float)
    y = np.asarray(y, dtype=float)
    if y.size < 3 or float(np.std(y)) < 1e-12:
        return 0.0
    value = partial_spearman(x, y, list(covariates))
    return 0.0 if not np.isfinite(value) else float(value)


def _stimulus_battery(
    n_stimuli: int,
    rng: np.random.Generator,
) -> Tuple[np.ndarray, np.ndarray]:
    """Batterie de stimuli a attributs **independants** (signature).

    ``s`` et ``pi`` sont tires uniformement sur ``[0, 1]`` independamment
    l'un de l'autre : ``corr(s, pi) ~ 0`` par construction, ce qui est le
    pre-requis de la dissociation. Cette experience ne depend ni du substrat
    ni de la dynamique.
    """

    s = rng.uniform(0.0, 1.0, size=int(n_stimuli))
    pi = rng.uniform(0.0, 1.0, size=int(n_stimuli))
    return s, pi


def _signature_partials(
    arm: str,
    seed: int,
    config: SolidityConfig,
) -> Dict[str, float]:
    """Signatures de l'agent sur la batterie synthetique (portes G1-G4, G9).

    Chaque stimulus est presente ``n_trials`` fois ; le taux de decision est
    agrege par stimulus et les correlations partielles de Spearman sont
    calculees sur ces taux, comme dans ICT-12c et dans les bras Elasticite et
    Cohesion.
    """

    rng = np.random.default_rng(int(seed) * 7000 + ARMS.index(arm) + 9000)
    s, pi = _stimulus_battery(config.n_stimuli, rng)
    if arm == "substrate":
        p = np.zeros(config.n_stimuli, dtype=float)
    elif arm == "const":
        p = np.full(config.n_stimuli, 0.5, dtype=float)
    else:
        p = np.array(
            [
                gate_probability(arm, float(s_value), float(pi_value), config)
                for s_value, pi_value in zip(s, pi)
            ],
            dtype=float,
        )
    fires = rng.random((config.n_trials, config.n_stimuli)) < p[None, :]
    rates = fires.mean(axis=0)
    return {
        "pi_given_s": _safe_partial(pi, rates, [s]),
        "s_given_pi": _safe_partial(s, rates, [pi]),
        "act_rate": float(rates.mean()),
    }


# --------------------------------------------------------------------------- #
#  Un bras sur le substrat                                                     #
# --------------------------------------------------------------------------- #


def _run_arm(
    arm: str,
    sections: Dict[str, np.ndarray],
    seed: int,
    config: SolidityConfig,
) -> Dict[str, object]:
    """Execute un bras sur les sections normalisees du substrat."""

    defect, coboundary = local_channels(sections)
    reference = CO.cech_obstruction_class(sections, normalize=False)
    reference_verdict = CO.cech_obstruction_verdict(reference)

    window: int | None = None
    applied = 0.0
    if arm == "substrate":
        amended = {name: np.array(value, dtype=float) for name, value in sections.items()}
    else:
        if arm == "const":
            rng = np.random.default_rng(int(seed) * 131 + 17)
            window = int(rng.integers(0, defect.size))
        else:
            window = select_window(placement_score(arm, defect, coboundary, config))
        amended, applied = amend(sections, window, config.dose)

    after_sections = CO.normalize_sections(amended)
    after = CO.cech_obstruction_class(after_sections, normalize=False)
    after_verdict = CO.cech_obstruction_verdict(after)
    delta_cocycle = float(reference["mean_cocycle"] - after["mean_cocycle"])

    return {
        "arm": arm,
        "window": window,
        "applied_displacement": applied,
        "mean_cocycle_before": float(reference["mean_cocycle"]),
        "mean_cocycle_after": float(after["mean_cocycle"]),
        "delta_cocycle": delta_cocycle,
        # Efficacite dose-controlee : effet par unite de deplacement applique.
        # Le deplacement applique est borne par le defaut local de la fenetre
        # touchee : un bras place au hasard agit souvent moins (il corrige un
        # defaut plus petit). Sans cette normalisation, la comparaison des
        # bras confondrait le placement et la quantite d'action -- ce que le
        # prototype refuse explicitement.
        "delta_cocycle_per_displacement": (
            delta_cocycle / applied if applied > 1e-12 else 0.0
        ),
        "mean_coboundary_before": float(reference["mean_coboundary"]),
        "mean_coboundary_after": float(after["mean_coboundary"]),
        "delta_coboundary": float(
            after["mean_coboundary"] - reference["mean_coboundary"]
        ),
        "obstruction_ratio_before": float(reference["obstruction_ratio"]),
        "obstruction_ratio_after": float(after["obstruction_ratio"]),
        "sign_consistency_before": float(reference["sign_consistency"]),
        "sign_consistency_after": float(after["sign_consistency"]),
        "verdict_before": reference_verdict,
        "verdict_after": after_verdict,
        "trivialises_class": bool(
            after_verdict == "TRIVIAL" and reference_verdict != "TRIVIAL"
        ),
        "partials": _signature_partials(arm, seed, config),
    }


def _signature_gates(
    rows: Dict[str, Dict[str, object]],
    config: SolidityConfig,
) -> Dict[str, bool]:
    """Portes de signature operationnelle, mesurees sur la batterie synthetique."""

    coupling = config.coupling
    floor = coupling.joint_partial_floor
    ceiling = coupling.absent_partial_ceiling

    def partials(arm: str) -> Dict[str, float]:
        return rows[arm]["partials"]  # type: ignore[index]

    coupled = partials("coupled")
    null_s = partials("null_s")
    null_pi = partials("null_pi")
    const = partials("const")

    return {
        "G1_coupled_responds_to_both_channels": (
            abs(coupled["pi_given_s"]) >= floor
            and abs(coupled["s_given_pi"]) >= floor
        ),
        "G2_null_s_excludes_pi": (
            abs(null_s["pi_given_s"]) <= ceiling
            and abs(null_s["s_given_pi"]) >= floor
        ),
        "G3_null_pi_excludes_s": (
            abs(null_pi["s_given_pi"]) <= ceiling
            and abs(null_pi["pi_given_s"]) >= floor
        ),
        "G4_const_carries_no_signature": (
            abs(const["pi_given_s"]) <= ceiling
            and abs(const["s_given_pi"]) <= ceiling
        ),
    }


def _debt_gates(
    rows: Dict[str, Dict[str, object]],
    config: SolidityConfig,
) -> Dict[str, bool]:
    """Portes de lecture de la dette (defaut local, classe d'obstruction)."""

    margin = config.denting_margin
    coupled = rows["coupled"]
    const = rows["const"]
    return {
        "G5_coupled_absorbs_local_defect": (
            float(coupled["delta_cocycle"]) >= margin
        ),
        "G6_capacity_alone_absorbs_local_defect": (
            float(const["delta_cocycle"]) >= margin
        ),
        "G7_coupled_trivializes_obstruction_class": bool(
            coupled["trivialises_class"]
        ),
        "G8_capacity_alone_trivializes_obstruction_class": bool(
            const["trivialises_class"]
        ),
    }


def evaluate_seed(
    seed: int,
    *,
    config: SolidityConfig = SolidityConfig(),
) -> Dict[str, object]:
    """Evalue une graine : les six bras sur le substrat, puis les portes."""

    states = gray_scott_states(seed, config)
    sections = sections_for(states, config.n_symbols, config)
    series = holonomy_series(sections)
    # Controle : la serie locale est celle de l'organe.
    organ_rms = organ_holonomy_rms(sections)
    local_rms = float(np.sqrt(np.mean(series ** 2)))

    rows: Dict[str, Dict[str, object]] = {}
    for arm in ARMS:
        rows[arm] = _run_arm(arm, sections, seed, config)

    gates = _signature_gates(rows, config)
    gates.update(_debt_gates(rows, config))
    additive = rows["additive"]
    coupling = config.coupling
    gates["G9_additive_carries_signature"] = (
        abs(additive["partials"]["pi_given_s"]) >= coupling.joint_partial_floor  # type: ignore[index]
        and abs(additive["partials"]["s_given_pi"]) >= coupling.joint_partial_floor  # type: ignore[index]
    )
    # Modele additif deux canaux : 2 multiplications + 1 addition = 3 operations.
    # Canal couple : + produit s*pi, multiplication par nu et addition = 6 operations.
    additive_ops = 3
    coupled_ops = 6
    operation_ratio = coupled_ops / additive_ops
    gates["G10_scalar_operation_ratio_at_most_two"] = operation_ratio <= 2.0
    if operation_ratio <= 2.0:
        complexity_verdict = "SUPPORTED"
    elif operation_ratio > 5.0:
        complexity_verdict = "FALSIFIED"
    else:
        complexity_verdict = "INCONCLUSIVE"

    defect, coboundary = local_channels(sections)
    # Le bras const est un placement au hasard : il peut tomber par chance sur
    # une fenetre de defaut maximal -- celle que le canal choisit. Ces
    # coincidences sont reportees, car ce sont elles qui expliquent les
    # graines ou la porte de capacite seule passe.
    const_window = rows["const"]["window"]
    coupled_window = rows["coupled"]["window"]
    coincidence = bool(
        const_window is not None and const_window == coupled_window
    )
    max_defect = float(np.max(defect))
    const_at_max_defect = bool(
        const_window is not None
        and float(defect[int(const_window)]) >= max_defect - 1e-12
    )
    if float(defect.std()) < 1e-12 or float(coboundary.std()) < 1e-12:
        correlation = 0.0
    else:
        correlation = float(np.corrcoef(defect, coboundary)[0, 1])
    return {
        "seed": int(seed),
        "rows": rows,
        "gates": gates,
        "organ_crosscheck": {
            "local_rms": local_rms,
            "organ_rms": organ_rms,
            "abs_difference": abs(local_rms - organ_rms),
            "matched": bool(abs(local_rms - organ_rms) <= 1e-9),
        },
        "const_window_matches_coupled": coincidence,
        "const_window_at_max_defect": const_at_max_defect,
        "channels": {
            "defect_max": float(np.max(defect)),
            "defect_median": float(np.median(defect)),
            "coboundary_max": float(np.max(coboundary)),
            "coboundary_median": float(np.median(coboundary)),
            "corr_defect_coboundary": correlation,
        },
        "complexity": {
            "additive_two_channel_scalar_ops": additive_ops,
            "coupled_scalar_ops": coupled_ops,
            "ratio": float(operation_ratio),
            "asymptotic_order": "O(n_windows)",
            "verdict": complexity_verdict,
        },
    }


def derive_signature_verdict(gates_per_seed: Iterable[Dict[str, bool]]) -> str:
    """Derive le verdict de signature operationnelle (quatre portes)."""

    rows = [dict(gates) for gates in gates_per_seed]
    if len(rows) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    majority = max(2, -(-2 * len(rows) // 3))
    counts = {gate: sum(bool(row[gate]) for row in rows) for gate in SIGNATURE_GATES}
    if all(counts[gate] >= majority for gate in SIGNATURE_GATES):
        return "SUPPORTED_OPERATIONAL_CHANNEL"
    return "FALSIFIED_OPERATIONAL_CHANNEL"


def derive_debt_reading(
    channel_absorbs: bool,
    capacity_absorbs: bool,
) -> str:
    """Traduit les deux portes d'absorption en lecture honnete.

    ``ABSORBED_BY_THE_CHANNEL`` : l'absorption est imputable au canal.
    ``ABSORBED_BY_CAPACITY_ALONE`` : la seule capacite d'agir suffit, donc
    l'absorption n'est pas imputable au canal.
    ``NOT_ABSORBED`` : la dette n'est pas absorbee.
    """

    if channel_absorbs and not capacity_absorbs:
        return "ABSORBED_BY_THE_CHANNEL"
    if channel_absorbs and capacity_absorbs:
        return "ABSORBED_BY_CAPACITY_ALONE"
    return "NOT_ABSORBED"


def trivial_witness(config: SolidityConfig = SolidityConfig()) -> Dict[str, object]:
    """Temoin : un substrat dont la classe d'obstruction est triviale.

    Le census ICT-15d mesure quatre substrats ; ``axelrod`` est celui dont la
    classe se trivialise (cocycle nul, proxys recollables). Il est le temoin
    negatif du bras : il montre que la mesure peut lire zero, et qu'une
    obstruction n'apparait pas par artefact de mesure.
    """

    states, n_symbols = axelrod_states(0, config)
    sections = sections_for(states, n_symbols, config)
    report = CO.cech_obstruction_class(sections, normalize=False)
    return {
        "substrate": "axelrod_replicator",
        "seed": 0,
        "n_symbols": int(n_symbols),
        "n_windows": int(report["n_windows"]),
        "mean_cocycle": float(report["mean_cocycle"]),
        "mean_coboundary": float(report["mean_coboundary"]),
        "obstruction_ratio": float(report["obstruction_ratio"]),
        "sign_consistency": float(report["sign_consistency"]),
        "verdict": CO.cech_obstruction_verdict(report),
    }


def run_preregistered_study(
    *,
    seeds: Iterable[int] = DEFAULT_SEEDS,
    config: SolidityConfig = SolidityConfig(),
) -> Dict[str, object]:
    """Execute les graines et conserve deux niveaux de verdict."""

    seed_values = tuple(int(seed) for seed in seeds)
    if len(seed_values) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    rows = [evaluate_seed(seed, config=config) for seed in seed_values]
    pass_counts = {
        gate: sum(bool(row["gates"][gate]) for row in rows) for gate in GATE_NAMES
    }

    majority = max(2, -(-2 * len(rows) // 3))
    denting = derive_debt_reading(
        pass_counts["G5_coupled_absorbs_local_defect"] >= majority,
        pass_counts["G6_capacity_alone_absorbs_local_defect"] >= majority,
    )
    trivialisation = derive_debt_reading(
        pass_counts["G7_coupled_trivializes_obstruction_class"] >= majority,
        pass_counts["G8_capacity_alone_trivializes_obstruction_class"] >= majority,
    )
    absorbed = (
        denting == "ABSORBED_BY_THE_CHANNEL"
        and trivialisation == "ABSORBED_BY_THE_CHANNEL"
    )

    def median_of(arm: str, key: str) -> float:
        return float(
            np.median([row["rows"][arm][key] for row in rows])  # type: ignore[index]
        )

    coupled_efficiency = median_of("coupled", "delta_cocycle_per_displacement")
    const_efficiency = median_of("const", "delta_cocycle_per_displacement")

    return {
        "reference": {
            "prototype": "docs/ict/strates-as-adjunctions-prototype.md",
            "prototype_section": "4.5-bras-solidite--troisieme-bras-de-la-triade",
            "substrate": "ict.cech_obstruction (sections ICT-15d, Gray-Scott)",
            "arm": "solidite",
            "source_issue": 8182,
        },
        "config": {
            "n_grid": config.n_grid,
            "F": config.F,
            "k": config.k,
            "Du": config.Du,
            "Dv": config.Dv,
            "dt": config.dt,
            "n_steps": config.n_steps,
            "n_symbols": config.n_symbols,
            "n_windows_target": config.n_windows,
            "dose": config.dose,
            "denting_margin": config.denting_margin,
            "n_stimuli": config.n_stimuli,
            "n_trials": config.n_trials,
            "proxies": sorted(PROXIES),
            "coupling": asdict(config.coupling),
        },
        "seeds": list(seed_values),
        "pass_counts": pass_counts,
        "verdicts": {
            "original_specification_triade": (
                "ABSORBED" if absorbed else "FALSIFIED_SPECIFICATION"
            ),
            "operational_channel": derive_signature_verdict(
                row["gates"] for row in rows
            ),
            "solidity_denting_reading": denting,
            "solidity_trivialisation_reading": trivialisation,
            "P3_cost": rows[0]["complexity"]["verdict"],
            "categorical_adjunction": "NOT_ESTABLISHED",
            "triad_signature_substrates": 4,
            "triad_status": "COMPLETE_3_OF_3_ARMS_EXECUTED",
            "triad_arms": {
                "elasticite": "delivered_29214",
                "cohesion": "delivered_29263",
                "solidite": "this_artefact",
            },
        },
        "aggregate": {
            "substrate_cocycle": median_of("substrate", "mean_cocycle_before"),
            "coupled_delta_cocycle": median_of("coupled", "delta_cocycle"),
            "additive_delta_cocycle": median_of("additive", "delta_cocycle"),
            "null_s_delta_cocycle": median_of("null_s", "delta_cocycle"),
            "null_pi_delta_cocycle": median_of("null_pi", "delta_cocycle"),
            "const_delta_cocycle": median_of("const", "delta_cocycle"),
            "coupled_delta_coboundary": median_of("coupled", "delta_coboundary"),
            "const_delta_coboundary": median_of("const", "delta_coboundary"),
            "coupled_applied_displacement": median_of(
                "coupled", "applied_displacement"
            ),
            "const_applied_displacement": median_of("const", "applied_displacement"),
            "coupled_efficiency_per_displacement": coupled_efficiency,
            "const_efficiency_per_displacement": const_efficiency,
            # Rapport d'efficacite dose-controlee : combien de fois l'effet du
            # bras canal vaut celui de la meme action placee au hasard.
            "efficiency_ratio_coupled_over_const": (
                coupled_efficiency / const_efficiency
                if abs(const_efficiency) > 1e-12
                else 0.0
            ),
        },
        "witness": {"trivial_substrate": trivial_witness(config)},
        "rows": rows,
    }


def main() -> None:
    """Ecrit le resultat de l'etude pre-enregistree dans ``ict/results/``."""

    study = run_preregistered_study()
    RESULTS_PATH.parent.mkdir(parents=True, exist_ok=True)
    RESULTS_PATH.write_text(
        json.dumps(study, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"ecrit : {RESULTS_PATH}")
    print(json.dumps(study["verdicts"], indent=2, ensure_ascii=False))


if __name__ == "__main__":  # pragma: no cover
    main()
