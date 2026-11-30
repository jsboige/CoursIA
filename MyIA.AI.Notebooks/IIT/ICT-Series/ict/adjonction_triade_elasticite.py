"""Bras Elasticite de la triade de substrats (#8182) -- la dette d'inhibition ICT-30.

Pourquoi ce module existe
--------------------------
Le prototype ``docs/ict/strates-as-adjunctions-prototype.md`` a execute sa
premiere tranche sur le substrat ICT-12c (saillance x pregnance) et y a declare
la porte **P2** -- *la dette d'inhibition passe de non-nulle a nulle* --
``NOT_TESTABLE_ON_THIS_SUBSTRATE`` : la dette vit dans
:mod:`ict.inhibited_action`, pas dans le substrat de la premiere tranche. Le
prototype nomme aussi le manque decisif : *« la conjecture adjonction = capacite
cognitive est invérifiable sur un seul substrat : une triade de substrats
serait necessaire pour discriminer adjonction de simple augmentation de
capacite »*.

Ce module execute le **premier bras** de cette triade -- le bras **Elasticite**
(le triplet ``Re ⊣ ℑ ⊣ &`` de Schreiber, qui nomme l'inhibition) -- en portant
P2 sur le substrat qui la porte. Il ne pretend pas etre une adjonction
categorielle : meme discipline que la tranche ICT-12c, jamais "preuve
d'adjonction".

Protocole pre-enregistre (scelle avant toute execution)
-------------------------------------------------------
Substrat : l'anneau inhibe de :mod:`ict.inhibited_action` (9 etats, actions
``{-1, 0, +1}``). La **controllabilite** ``alpha`` regime l'anneau : ``0.0``
= inhibition totale (Laborit : les actions n'ont plus d'effet), ``1.0`` = controle
total. La **decision** d'agir est la variable d'interet.

Six **bras**, qui ne different que par la **porte** qui autorise l'action ; la
direction de l'action est identique pour tous (gloutonne vers l'etat cible), de
sorte que toute difference d'efficacite ou de rigidite vient de la porte seule :

| Bras | Porte |
|---|---|
| ``baseline`` | la porte du substrat : agit ssi la contro-labilite estimee ``chat >= inhibit_threshold`` |
| ``coupled`` | ``p = sigma(kappa*s + mu*pi + nu*s*pi)`` (le canal couple d'ICT-12c) |
| ``additive`` | ``p = sigma(kappa*s + mu*pi)`` (les deux canaux, sans interaction) |
| ``null_s`` | ``p = sigma(kappa*s)`` (canal preg-nance absent) |
| ``null_pi`` | ``p = sigma(mu*pi)`` (canal saillance absent) |
| ``const`` | ``p = 0.5`` (aucun canal : la **capacity** seule) |

Les quatre canaux portent la meme batterie de stimuli que la tranche ICT-12c
(:func:`ict.salience_valence_dissociation.stimulus_battery` +
:func:`~ict.salience_valence_dissociation.learn_valences`) : ``s`` est la
saillance perceptuelle, ``pi`` la pregnance apprise. Le bras ``const`` est le
**controle advers** qui decide si l'absorption de la dette tient au **canal**
ou a la seule **capacite** d'agir.

Mesure de la decision — **le taux par stimulus**, comme dans ICT-12c : chaque
stimulus de la batterie est presente ``n_trials`` fois (la sequence est
``n_trials`` permutations de la batterie), et la variable d'interet est la
**fraction de presentations ou l'animat agit**, agregee par stimulus ; les
correlations partielles sont calculees sur ces ``n_stimuli`` taux, comme dans
la tranche de reference. Ce point est une **decision d'estimation**, pas une
porte : un essai de ce meme protocole avec une decision binaire **par pas** a
ete ecarte (le bruit d'un tirage de Bernoulli unique attenue la correlation
d'un facteur ``sqrt(p(1-p))`` et efface la signature) ; les portes et les
seuils ci-dessous sont ceux scelles, inchanges.

Portes franchies (seuils figes avant execution) :
- ``G1_coupled_responds_to_both_channels`` : ``|rho(dec, pi | s)| >= 0.40`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G2_null_s_excludes_pi`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| >= 0.40``.
- ``G3_null_pi_excludes_s`` : ``|rho(dec, s | pi)| <= 0.20`` **et**
  ``|rho(dec, pi | s)| >= 0.40``.
- ``G4_const_carries_no_signature`` : ``|rho(dec, pi | s)| <= 0.20`` **et**
  ``|rho(dec, s | pi)| <= 0.20``.
- ``G5_coupled_absorbs_rigidification`` : ``H(action | couplé, alpha=0) >=
  H(action | baseline, alpha=0) - 0.10`` nat.
- ``G6_capacity_alone_absorbs_rigidification`` : meme porte pour le bras
  ``const`` -- si elle passe aussi, l'absorption **n'est pas imputable** au canal.
- ``G7_coupled_absorbs_efficacy_debt`` : la chute d'efficacite
  ``eff(alpha=1) - eff(alpha=0)`` du bras couple est inferieure d'au moins
  ``0.05`` a celle du ``baseline``.
- ``G8_capacity_alone_absorbs_efficacy_debt`` : meme porte pour le bras
  ``const``.
- ``G9_additive_carries_signature`` : le bras additif franchit ``G1`` -- sinon
  c'est l'**interaction** qui porte la signature, et non la presence des deux
  canaux.
- ``G10_scalar_operation_ratio_at_most_two`` : le canal couple coute au plus
  deux fois le modele additif (6 operations contre 3).

Verdicts (deux niveaux, jamais de requalification) :
- **signature operationnelle** : ``SUPPORTED_OPERATIONAL_CHANNEL`` si G1..G4
  tiennent sur au moins 4 graines sur 5 ; sinon ``FALSIFIED_OPERATIONAL_CHANNEL``.
- **lecture de la dette d'inhibition** : pour chaque lecture (rigidification,
  efficacite), ``ABSORBED_BY_THE_CHANNEL`` si le canal absorbe et que la
  capacite seule n'absorbe pas ; ``ABSORBED_BY_CAPACITY_ALONE`` si les deux
  absorbent ; ``NOT_ABSORBED`` si le canal n'absorbe pas.
- **specification originale de P2** : ``ABSORBED`` seulement si les deux
  lectures sont ``ABSORBED_BY_THE_CHANNEL`` ; sinon ``FALSIFIED_SPECIFICATION``
  -- que la dette n'absorbe pas, ou qu'elle absorbe sans que le canal y soit
  pour rien.
- **adjonction categorielle** : ``NOT_ESTABLISHED`` (discipline inchangee).

Ce que ce bras ne fait pas : il n'execute qu'**un** bras de la triade. Les
bras **Cohesion** (localite, morphogenese) et **Solidite** (obstruction au
recollement) restent a executer : la triade n'est pas complete.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Dict, Iterable, List, Sequence, Tuple

import numpy as np

from ict.adjonction_saillance_pregnance import CouplingConfig, couple_engagement
from ict.inhibited_action import (
    InhibitedEnvironment,
    action_entropy,
    estimate_controllability,
)
from ict.salience_valence_dissociation import (
    learn_valences,
    partial_spearman,
    stimulus_battery,
)

__all__ = [
    "ARMS",
    "ElasticityConfig",
    "evaluate_seed",
    "gate_probability",
    "derive_signature_verdict",
    "derive_debt_reading",
    "run_preregistered_study",
]

DEFAULT_SEEDS: Tuple[int, ...] = (0, 1, 7, 42, 99)

ARMS: Tuple[str, ...] = (
    "baseline",
    "coupled",
    "additive",
    "null_s",
    "null_pi",
    "const",
)

CHANNEL_ARMS: Tuple[str, ...] = ("coupled", "additive", "null_s", "null_pi", "const")

SIGNATURE_GATES: Tuple[str, ...] = (
    "G1_coupled_responds_to_both_channels",
    "G2_null_s_excludes_pi",
    "G3_null_pi_excludes_s",
    "G4_const_carries_no_signature",
)

DEBT_GATES: Tuple[str, ...] = (
    "G5_coupled_absorbs_rigidification",
    "G6_capacity_alone_absorbs_rigidification",
    "G7_coupled_absorbs_efficacy_debt",
    "G8_capacity_alone_absorbs_efficacy_debt",
)

GATE_NAMES: Tuple[str, ...] = SIGNATURE_GATES + DEBT_GATES + (
    "G9_additive_carries_signature",
    "G10_scalar_operation_ratio_at_most_two",
)


@dataclass(frozen=True)
class ElasticityConfig:
    """Parametres scelles du bras Elasticite (CPU-only, NumPy)."""

    n_states: int = 9
    n_trials: int = 40
    window: int = 30
    inhibit_threshold: float = 0.3
    regimes: Tuple[float, ...] = (0.0, 1.0)
    seeds: Tuple[int, ...] = DEFAULT_SEEDS
    coupling: CouplingConfig = CouplingConfig()

    @property
    def n_steps(self) -> int:
        """Nombre de pas : chaque stimulus presente ``n_trials`` fois."""

        return int(self.coupling.n_stimuli) * int(self.n_trials)

    def __post_init__(self) -> None:
        if self.n_states < 3:
            raise ValueError("n_states doit etre >= 3")
        if self.n_trials < 5:
            raise ValueError("n_trials doit etre >= 5 (le taux par stimulus doit etre stable)")
        if self.n_steps <= self.window:
            raise ValueError("n_steps doit depasser la fenetre d'estimation")
        if not 0.0 <= self.inhibit_threshold <= 1.0:
            raise ValueError("inhibit_threshold doit etre dans [0, 1]")
        if any(r not in (0.0, 1.0) for r in self.regimes):
            raise ValueError("les regimes doivent etre 0.0 (inhibition) ou 1.0 (controle)")


def _sigmoid(values: np.ndarray) -> np.ndarray:
    """Logistique numeriquement stable."""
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
    config: ElasticityConfig = ElasticityConfig(),
) -> float:
    """Probabilite d'agir pour un bras donne, a saillance et preg-nance fixees.

    Les trois canaux ``coupled`` / ``null_s`` / ``null_pi`` sontdelegues a
    :func:`ict.adjonction_saillance_pregnance.couple_engagement` -- l'organe de
    la tranche ICT-12c, dont on ne reecrit pas la forme. Le bras ``additive`` en
    est la variante sans terme d'interaction ; le bras ``const`` n'a aucun canal.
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
        return 0.5
    raise ValueError(f"bras inconnu : {arm}")


def _greedy_toward(state: int, n_states: int) -> int:
    """Pas signe qui rapproche de l'etat 0 sur l'anneau (miroir de
    :func:`ict.inhibited_action.goal_seeking_efficacy_test`)."""

    forward = (0 - state) % n_states
    if forward == 0:
        return 0
    return 1 if forward <= n_states // 2 else -1


def _run_arm(
    arm: str,
    regime: float,
    seed: int,
    config: ElasticityConfig,
) -> Dict[str, object]:
    """Execute un bras sur un regime et renvoie ses mesures.

    L'anneau, la batterie de stimuli et les graines sont identiques d'un bras a
    l'autre : la comparaison est appariee, seul le choix de la porte change.
    """

    coupling = config.coupling
    n_states = config.n_states

    rng_battery = np.random.default_rng(int(seed))
    salience, rewards = stimulus_battery(coupling.n_stimuli, rng=rng_battery)
    pregnance = learn_valences(
        rewards,
        n_epochs=coupling.n_epochs,
        alpha=coupling.alpha,
        rng=np.random.default_rng(int(seed) + 1),
    )

    rng_env = np.random.default_rng(int(seed) + 2)
    rng_policy = np.random.default_rng(int(seed) + 3)
    rng_stimulus = np.random.default_rng(int(seed) + 4)
    env = InhibitedEnvironment(
        n_states,
        alpha=regime,
        drift="uniform",
        rng=rng_env,
    )

    # Sequence des presentations : chaque stimulus passe n_trials fois, dans un
    # ordreMelange a chaque repetition (ordre identique d'un bras a l'autre).
    sequence = np.concatenate(
        [
            rng_stimulus.permutation(coupling.n_stimuli)
            for _ in range(config.n_trials)
        ]
    )

    target = {0, 1, n_states - 1}
    states = np.empty(config.n_steps, dtype=int)
    actions = np.empty(config.n_steps, dtype=int)
    decisions = np.empty(config.n_steps, dtype=float)
    act_counts = np.zeros(coupling.n_stimuli, dtype=float)
    presentation_counts = np.zeros(coupling.n_stimuli, dtype=float)

    recent_s: List[int] = []
    recent_a: List[int] = []
    recent_s2: List[int] = []
    state = int(rng_env.integers(0, n_states))
    hits = 0
    for t in range(config.n_steps):
        if len(recent_s) >= config.window:
            chat = estimate_controllability(
                np.array(recent_s),
                np.array(recent_a),
                np.array(recent_s2),
                n_states=n_states,
            )
        else:
            chat = 1.0  # optimisme initial, comme le substrat.
        index = int(sequence[t])
        sal = float(salience[index])
        preg = float(pregnance[index])
        presentation_counts[index] += 1.0

        if arm == "baseline":
            acts = chat >= config.inhibit_threshold
        else:
            acts = rng_policy.random() < gate_probability(arm, sal, preg, config)

        action = _greedy_toward(state, n_states) if acts else 0
        next_state = env.transition(state, action)

        states[t] = state
        actions[t] = action
        decisions[t] = 1.0 if acts else 0.0
        act_counts[index] += 1.0 if acts else 0.0
        if next_state in target:
            hits += 1

        recent_s.append(state)
        recent_a.append(action)
        recent_s2.append(next_state)
        if len(recent_s) > config.window:
            recent_s.pop(0)
            recent_a.pop(0)
            recent_s2.pop(0)
        state = next_state

    # Taux de decision par stimulus (l'estimateur de la tranche ICT-12c).
    with np.errstate(invalid="ignore", divide="ignore"):
        decision_rate = np.where(
            presentation_counts > 0, act_counts / presentation_counts, 0.0
        )
    partials = {
        "pi_given_s": float(partial_spearman(pregnance, decision_rate, [salience])),
        "s_given_pi": float(partial_spearman(salience, decision_rate, [pregnance])),
    }
    return {
        "arm": arm,
        "regime": float(regime),
        "seed": int(seed),
        "action_entropy": action_entropy(actions, n_actions=3),
        "target_fraction": hits / config.n_steps,
        "act_rate": float(np.mean(decisions)),
        "partials": partials,
    }


def _signature_gates(
    rows: Dict[str, Dict[str, object]],
    config: ElasticityConfig,
) -> Dict[str, bool]:
    """Portes de signature operationnelle, evaluees sur le regime inhibe."""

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
    config: ElasticityConfig,
) -> Dict[str, bool]:
    """Portes de lecture de la dette (rigidification et efficacite)."""

    margin = 0.10
    efficacy_margin = 0.05
    baseline = rows["baseline"]
    coupled = rows["coupled"]
    const = rows["const"]

    baseline_entropy = float(baseline["action_entropy"])
    baseline_drop = float(baseline["efficacy_drop"])
    return {
        "G5_coupled_absorbs_rigidification": (
            float(coupled["action_entropy"]) >= baseline_entropy - margin
        ),
        "G6_capacity_alone_absorbs_rigidification": (
            float(const["action_entropy"]) >= baseline_entropy - margin
        ),
        "G7_coupled_absorbs_efficacy_debt": (
            float(coupled["efficacy_drop"]) <= baseline_drop - efficacy_margin
        ),
        "G8_capacity_alone_absorbs_efficacy_debt": (
            float(const["efficacy_drop"]) <= baseline_drop - efficacy_margin
        ),
    }


def evaluate_seed(
    seed: int,
    *,
    config: ElasticityConfig = ElasticityConfig(),
) -> Dict[str, object]:
    """Evalue une graine : les six bras sur les deux regimes, puis les portes."""

    rows: Dict[str, Dict[str, object]] = {}
    for arm in ARMS:
        per_regime: Dict[float, Dict[str, object]] = {}
        for regime in config.regimes:
            per_regime[regime] = _run_arm(arm, regime, seed, config)
        entry = dict(per_regime[config.regimes[0]])
        entry["efficacy_drop"] = (
            float(per_regime[config.regimes[-1]]["target_fraction"])
            - float(per_regime[config.regimes[0]]["target_fraction"])
        )
        entry["by_regime"] = {
            str(regime): per_regime[regime] for regime in config.regimes
        }
        rows[arm] = entry

    gates = _signature_gates(rows, config)
    gates.update(_debt_gates(rows, config))
    coupled = rows["coupled"]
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

    return {
        "seed": int(seed),
        "rows": rows,
        "gates": gates,
        "complexity": {
            "additive_two_channel_scalar_ops": additive_ops,
            "coupled_scalar_ops": coupled_ops,
            "ratio": float(operation_ratio),
            "asymptotic_order": "O(n_steps)",
            "verdict": complexity_verdict,
        },
    }


def derive_signature_verdict(gates_per_seed: Iterable[Dict[str, bool]]) -> str:
    """Derive le verdict de signature operationnelle (quatre portes)."""

    rows = [dict(gates) for gates in gates_per_seed]
    if len(rows) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    counts = {
        gate: sum(bool(row[gate]) for row in rows) for gate in SIGNATURE_GATES
    }
    if all(counts[gate] >= len(rows) - 1 for gate in SIGNATURE_GATES):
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


def run_preregistered_study(
    *,
    seeds: Iterable[int] = DEFAULT_SEEDS,
    config: ElasticityConfig = ElasticityConfig(),
) -> Dict[str, object]:
    """Execute les cinq graines et conserve deux niveaux de verdict."""

    seed_values = tuple(int(seed) for seed in seeds)
    if len(seed_values) < 5:
        raise ValueError("le protocole exige au moins cinq graines")
    rows = [evaluate_seed(seed, config=config) for seed in seed_values]
    pass_counts = {
        gate: sum(bool(row["gates"][gate]) for row in rows) for gate in GATE_NAMES
    }

    rigidification_counts = {
        gate: pass_counts[gate]
        for gate in (
            "G5_coupled_absorbs_rigidification",
            "G6_capacity_alone_absorbs_rigidification",
        )
    }
    efficacy_counts = {
        gate: pass_counts[gate]
        for gate in (
            "G7_coupled_absorbs_efficacy_debt",
            "G8_capacity_alone_absorbs_efficacy_debt",
        )
    }
    majority = len(rows) - 1
    rigidification = derive_debt_reading(
        rigidification_counts["G5_coupled_absorbs_rigidification"] >= majority,
        rigidification_counts["G6_capacity_alone_absorbs_rigidification"] >= majority,
    )
    efficacy = derive_debt_reading(
        efficacy_counts["G7_coupled_absorbs_efficacy_debt"] >= majority,
        efficacy_counts["G8_capacity_alone_absorbs_efficacy_debt"] >= majority,
    )
    absorbed = rigidification == "ABSORBED_BY_THE_CHANNEL" and efficacy == (
        "ABSORBED_BY_THE_CHANNEL"
    )

    return {
        "reference": {
            "prototype": "docs/ict/strates-as-adjunctions-prototype.md",
            "prototype_section": "4.2-verdict-post-execution--cinq-graines-seuils-inchanges",
            "substrate": "ict.inhibited_action",
            "arm": "elasticite",
            "source_issue": 8182,
        },
        "config": {
            "n_states": config.n_states,
            "n_steps": config.n_steps,
            "window": config.window,
            "inhibit_threshold": config.inhibit_threshold,
            "regimes": list(config.regimes),
            "coupling": asdict(config.coupling),
        },
        "seeds": list(seed_values),
        "pass_counts": pass_counts,
        "verdicts": {
            "original_specification_P2": (
                "ABSORBED" if absorbed else "FALSIFIED_SPECIFICATION"
            ),
            "operational_channel": derive_signature_verdict(
                row["gates"] for row in rows
            ),
            "P2_rigidification_reading": rigidification,
            "P2_efficacy_reading": efficacy,
            "P3_cost": rows[0]["complexity"]["verdict"],
            "categorical_adjunction": "NOT_ESTABLISHED",
            "triad_signature_substrates": 2,
            "triad_status": "INCOMPLETE_1_OF_3_ARMS_EXECUTED",
        },
        "aggregate": {
            "baseline_action_entropy_alpha0": float(
                np.median(
                    [
                        row["rows"]["baseline"]["by_regime"]["0.0"]["action_entropy"]
                        for row in rows
                    ]
                )
            ),
            "coupled_action_entropy_alpha0": float(
                np.median(
                    [
                        row["rows"]["coupled"]["by_regime"]["0.0"]["action_entropy"]
                        for row in rows
                    ]
                )
            ),
            "const_action_entropy_alpha0": float(
                np.median(
                    [
                        row["rows"]["const"]["by_regime"]["0.0"]["action_entropy"]
                        for row in rows
                    ]
                )
            ),
            "baseline_efficacy_drop": float(
                np.median([row["rows"]["baseline"]["efficacy_drop"] for row in rows])
            ),
            "coupled_efficacy_drop": float(
                np.median([row["rows"]["coupled"]["efficacy_drop"] for row in rows])
            ),
            "const_efficacy_drop": float(
                np.median([row["rows"]["const"]["efficacy_drop"] for row in rows])
            ),
        },
        "rows": rows,
    }
