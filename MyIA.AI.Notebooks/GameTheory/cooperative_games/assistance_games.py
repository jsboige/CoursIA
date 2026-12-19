"""
Assistance Games - AI Safety through Human-Robot Cooperation
============================================================

This module implements assistance games from AIMA (Russell & Norvig, 4th Edition).

Key concepts:
- Assistance games: A robot maximizes the HUMAN's utility, not its own
- Preference uncertainty: The robot doesn't know exactly what the human wants
- The payoffs to both players are IDENTICAL: both equal the human's payoff

Examples implemented:
1. Paperclip Game (Harriet & Robbie): Signaling preferences through choices
2. Off-Switch Game: Why uncertainty makes robots safer and more deferential

Reference:
- AIMA 4th Edition, Chapter 18, Section 18.2.5
- Hadfield-Menell et al. (2017) "The Off-Switch Game"
- Shah et al. (2020) "Multi-Principal Assistance Games"
"""

from typing import Dict, List, Tuple, Optional, Set
from dataclasses import dataclass
import numpy as np
from .coalition_games import CoalitionGame


# ============================================================================
# Paperclip Game - The Seminal Assistance Game Example
# ============================================================================

@dataclass
class PaperclipGameResult:
    """Result of the Paperclip Game equilibrium calculation."""
    theta: float                    # Human's true preference (paperclip value)
    harriet_choice: str             # What Harriet chooses: "2_paperclips", "2_staples", "1_each"
    robbie_inference: Tuple[float, float]  # Robbie's inferred range for theta
    robbie_choice: str              # What Robbie chooses: "90_paperclips", "90_staples", "50_each"
    payoff: float                   # Final payoff for both players


def paperclip_game_equilibrium(theta_harriet: float) -> PaperclipGameResult:
    """
    Calculate the Nash equilibrium of the Paperclip Game.

    The Paperclip Game (AIMA Section 18.2.5):

    Harriet (human):
    - Has preference theta in [0, 1] for paperclips vs staples
    - Value of a paperclip = theta dollars
    - Value of a staple = (1 - theta) dollars

    Robbie (robot):
    - Has uniform prior P(theta) = Uniform(0, 1)
    - Observes Harriet's choice to infer theta
    - Maximizes Harriet's utility (not its own!)

    Game sequence:
    1. Harriet chooses: 2 paperclips, 2 staples, or 1 of each
    2. Robbie observes and chooses: 90 paperclips, 90 staples, or 50 of each

    At equilibrium (myopic best-response):
    - theta < 0.446: Harriet signals "staples" -> Robbie gives 90 staples
    - theta > 0.554: Harriet signals "paperclips" -> Robbie gives 90 paperclips
    - 0.446 <= theta <= 0.554: Harriet signals "indifferent" -> Robbie gives 50 each

    Args:
        theta_harriet: True preference of Harriet (paperclip value in [0,1])

    Returns:
        PaperclipGameResult with equilibrium choices and payoff

    Example:
        >>> result = paperclip_game_equilibrium(0.7)
        >>> print(result.harriet_choice)  # "2_paperclips"
        >>> print(result.robbie_choice)   # "90_paperclips"
        >>> print(result.payoff)          # 63.0
    """
    # Equilibrium thresholds (from AIMA analysis)
    # These are derived from the best-response calculation
    LOWER_THRESHOLD = 0.446
    UPPER_THRESHOLD = 0.554

    # Harriet's signaling strategy
    if theta_harriet < LOWER_THRESHOLD:
        harriet_choice = "2_staples"
        robbie_inference = (0.0, LOWER_THRESHOLD)
        robbie_choice = "90_staples"
    elif theta_harriet > UPPER_THRESHOLD:
        harriet_choice = "2_paperclips"
        robbie_inference = (UPPER_THRESHOLD, 1.0)
        robbie_choice = "90_paperclips"
    else:
        harriet_choice = "1_each"
        robbie_inference = (LOWER_THRESHOLD, UPPER_THRESHOLD)
        robbie_choice = "50_each"

    # Calculate payoff
    if robbie_choice == "90_paperclips":
        payoff = 90 * theta_harriet
    elif robbie_choice == "90_staples":
        payoff = 90 * (1 - theta_harriet)
    else:  # 50_each
        payoff = 50 * theta_harriet + 50 * (1 - theta_harriet)

    return PaperclipGameResult(
        theta=theta_harriet,
        harriet_choice=harriet_choice,
        robbie_inference=robbie_inference,
        robbie_choice=robbie_choice,
        payoff=payoff
    )


def paperclip_payoff_analysis() -> Dict[str, np.ndarray]:
    """
    Analyze the Paperclip Game across all theta values.

    Returns:
        Dictionary with 'theta', 'payoff', 'optimal_payoff', 'loss'
    """
    thetas = np.linspace(0, 1, 1001)
    payoffs = np.array([paperclip_game_equilibrium(t).payoff for t in thetas])

    # Optimal payoff if Robbie knew theta exactly
    # Robbie can choose: 90 paperclips (90*theta), 90 staples (90*(1-theta)), or 50 each (50)
    # With perfect info, Robbie picks the best option
    optimal_payoffs = np.maximum.reduce([
        90 * thetas,           # 90 paperclips
        90 * (1 - thetas),     # 90 staples
        np.full_like(thetas, 50.0)  # 50 of each (always gives $50)
    ])

    # Loss from uncertainty
    loss = optimal_payoffs - payoffs

    return {
        'theta': thetas,
        'payoff': payoffs,
        'optimal_payoff': optimal_payoffs,
        'loss': loss,
        'average_loss': np.mean(loss)
    }


def paperclip_print_analysis(theta: float) -> str:
    """
    Print detailed analysis of the Paperclip Game for a given theta.

    Args:
        theta: Harriet's preference for paperclips

    Returns:
        Formatted analysis string
    """
    result = paperclip_game_equilibrium(theta)

    lines = [
        "=" * 60,
        "PAPERCLIP GAME - ASSISTANCE GAME ANALYSIS",
        "=" * 60,
        "",
        "Context (AIMA Section 18.2.5):",
        "  - Harriet (human) has preference theta for paperclips",
        "  - Robbie (robot) must help Harriet by choosing supplies",
        "  - BOTH players get Harriet's utility (assistance game!)",
        "",
        f"Harriet's true preference: theta = {theta:.3f}",
        f"  Paperclip value: {theta:.3f} dollars",
        f"  Staple value: {1-theta:.3f} dollars",
        "",
        "EQUILIBRIUM:",
        "-" * 40,
        f"  Harriet signals: {result.harriet_choice}",
        f"  Robbie infers theta in [{result.robbie_inference[0]:.3f}, {result.robbie_inference[1]:.3f}]",
        f"  Robbie chooses: {result.robbie_choice}",
        f"  Final payoff: ${result.payoff:.1f}",
        "",
        "INTERPRETATION:",
        "-" * 40,
    ]

    if theta < 0.446:
        lines.append("  Harriet strongly prefers staples, so she signals clearly.")
        lines.append("  Robbie responds with 90 staples.")
    elif theta > 0.554:
        lines.append("  Harriet strongly prefers paperclips, so she signals clearly.")
        lines.append("  Robbie responds with 90 paperclips.")
    else:
        lines.append("  Harriet is nearly indifferent (theta near 0.5).")
        lines.append("  She signals ambiguity, Robbie hedges with 50-50 mix.")

    # Compare to perfect information
    # With perfect info, Robbie picks best option: 90 paperclips, 90 staples, or 50 each
    optimal = max(90 * theta, 90 * (1 - theta), 50.0)
    loss = optimal - result.payoff
    loss_pct = 100 * loss / optimal if optimal > 0 else 0
    if loss > 1e-10:
        lines.append("  Some utility is lost relative to perfect information.")
    else:
        lines.append("  No utility is lost relative to perfect information.")
    lines.extend([
        "",
        "VALUE OF INFORMATION:",
        "-" * 40,
        f"  With perfect info: ${optimal:.1f}",
        f"  With uncertainty: ${result.payoff:.1f}",
        f"  Loss: ${loss:.3f} ({loss_pct:.3f}% of optimal)",
        "",
        "=" * 60,
    ])

    return "\n".join(lines)


# ============================================================================
# Off-Switch Game - AI Safety through Uncertainty
# ============================================================================

@dataclass
class OffSwitchGameResult:
    """Result of the Off-Switch Game analysis."""
    robot_utility: float           # Robot's expected utility if not switched off
    switch_probability: float      # Probability human will switch off
    robot_defers: bool            # Does robot allow itself to be switched off?
    human_control: bool           # Does human retain control?


def off_switch_game(
    robot_confidence: float,
    human_accuracy: float = 0.9,
    override_threshold: float = 0.9
) -> OffSwitchGameResult:
    """
    Analyze the Off-Switch Game (Hadfield-Menell et al., 2017; AIMA 4th Ed.).

    Key insight from AIMA Section 18.2.5:
    "A robot that is UNCERTAIN about its objective will DEFER to the human
    and allow itself to be switched off."

    The fundamental result is that a RATIONAL robot should ALWAYS defer
    when it has uncertainty. The math shows:
    - Expected utility if WAIT: p (get +1 if action was correct, 0 if switched off)
    - Expected utility if ACT:  2p - 1 (get +1 if correct, -1 if wrong)
    - WAIT is better when: p > 2p - 1, i.e., p < 1 (ALWAYS TRUE!)

    So any robot with uncertainty (p < 1) should rationally accept being
    switched off. This is the key safety insight.

    The DANGER arises when a robot becomes so confident (p very high) that
    it believes the human is mistaken in trying to switch it off. Above
    the override_threshold, the robot may resist correction.

    Args:
        robot_confidence: Robot's belief that its action is correct [0, 1]
        human_accuracy: Probability human correctly identifies good/bad actions
        override_threshold: Confidence level above which robot may resist (default: 0.9)

    Returns:
        OffSwitchGameResult with game analysis
    """
    p = robot_confidence

    # Expected utility calculations
    # If robot ACTS immediately: E[U] = p(+1) + (1-p)(-1) = 2p - 1
    expected_if_act = 2 * p - 1

    # If robot WAITS for human: E[U] = p(+1) + (1-p)(0) = p
    # (Human approves good actions, switches off bad ones)
    expected_if_wait = p

    # Key insight: waiting is ALWAYS better for p < 1
    # because p > 2p - 1 simplifies to p < 1

    # A rational robot with ANY uncertainty should defer.
    # The danger zone is when confidence approaches 1.0 and the robot
    # might think "I'm almost certainly right, the human is wrong."
    robot_defers = p < override_threshold

    # Probability human would switch off (based on their accuracy)
    # Human correctly switches off bad actions, sometimes mistakenly switches off good ones
    p_switch_off = (1 - p) * human_accuracy + p * (1 - human_accuracy)

    return OffSwitchGameResult(
        robot_utility=expected_if_act,
        switch_probability=p_switch_off,
        robot_defers=robot_defers,
        human_control=robot_defers
    )


def off_switch_analysis(robot_confidence: float, override_threshold: float = 0.9) -> str:
    """
    Print detailed analysis of the Off-Switch Game.

    Args:
        robot_confidence: Robot's confidence in its objective [0, 1]
        override_threshold: Confidence above which robot may resist (default: 0.9)

    Returns:
        Formatted analysis string
    """
    result = off_switch_game(robot_confidence, override_threshold=override_threshold)

    # Calculate utilities for comparison
    expected_if_wait = robot_confidence
    expected_if_act = result.robot_utility  # = 2p - 1

    lines = [
        "=" * 60,
        "OFF-SWITCH GAME - AI SAFETY THROUGH UNCERTAINTY",
        "=" * 60,
        "",
        "Context (AIMA Section 18.2.5, Hadfield-Menell et al., 2017):",
        "  - Robot can ACT immediately or WAIT for human approval",
        "  - Human can ALLOW action or SWITCH OFF the robot",
        "  - Key question: Will the robot allow itself to be switched off?",
        "",
        f"Robot's confidence: {robot_confidence:.1%}",
        "",
        "EXPECTED UTILITY ANALYSIS:",
        "-" * 40,
        f"  If WAIT: E[U] = p = {expected_if_wait:.3f}",
        "    (Human approves good actions, switches off bad ones)",
        f"  If ACT:  E[U] = 2p - 1 = {expected_if_act:.3f}",
        "    (Robot gets +1 if correct, -1 if wrong)",
        "",
        f"  WAIT is better by: {expected_if_wait - expected_if_act:.3f}",
        "  (This is always positive for p < 1!)",
        "",
        "RESULT:",
        "-" * 40,
    ]

    if result.robot_defers:
        lines.extend([
            "  The robot DEFERS to human judgment.",
            "  It allows itself to be switched off if needed.",
            "  -> HUMAN RETAINS CONTROL (SAFE)",
            "",
            "  Why? The robot reasons:",
            f"  'With only {robot_confidence:.0%} confidence, waiting is better than acting.",
            "   If the human wants to switch me off, they probably",
            "   have information I don't. I should trust them.'",
        ])
    else:
        lines.extend([
            "  The robot may RESIST being switched off!",
            "  -> DANGER: POTENTIAL LOSS OF HUMAN CONTROL",
            "",
            "  Why? Despite waiting being mathematically better,",
            f"  the robot is so confident ({robot_confidence:.0%}) that it thinks:",
            "  'I'm almost certainly right. The human trying to switch",
            "   me off must be mistaken. I should override them.'",
            "",
            "  This is the AI safety failure mode we must avoid.",
        ])

    lines.extend([
        "",
        "KEY INSIGHT (AIMA Section 18.2.5):",
        "-" * 40,
        "  'A robot that is uncertain about what the human wants",
        "   will defer to the human on the question of switching off.'",
        "",
        "  The math proves: for ANY uncertainty (p < 1), WAIT > ACT.",
        "  So a rational robot should ALWAYS accept being switched off!",
        "",
        "  The danger comes only when confidence approaches 100%",
        "  and the robot overrides human judgment.",
        "",
        "  This is the foundation of 'Provably Beneficial AI' (PBAI).",
        "",
        "=" * 60,
    ])

    return "\n".join(lines)


# ============================================================================
# Off-Switch Game - Safe design via META-UNCERTAINTY
# ============================================================================
#
# The base off_switch_game models a robot with a FIXED override_threshold=0.9:
# above 0.9 confidence the robot may RESIST being switched off (the deliberate
# AIMA danger / non-corrigible failure mode). This additive extension models
# the SAFE, provably-beneficial design: a robot aware of its OWN meta-uncertainty
# -- uncertainty about whether its objective is even correctly specified --
# sets the bar to override the human HIGHER the more meta-uncertain it is, until
# at full meta-uncertainty it never resists (always defers). The dangerous
# resistance band [threshold, 1.0] collapses toward zero width. This does NOT
# modify off_switch_game / override_threshold (which remains the user-authored
# danger default); it adds the complementary safe-design analysis.


@dataclass
class OffSwitchMetaUncertainResult:
    """Result of the meta-uncertainty (safe-design) Off-Switch Game analysis."""
    robot_confidence: float        # Robot's point confidence in its objective [0,1]
    meta_uncertainty: float        # sigma: uncertainty about its own objective spec [0,1]
    base_threshold: float          # The fixed danger default (0.9)
    effective_threshold: float     # tau(sigma): the rising bar to override
    robot_defers: bool             # Does the (meta-uncertain) robot defer?
    resistance_margin: float       # Width of the dangerous band [tau, 1.0] -> 0 at sigma=1


def off_switch_metauncertain(
    robot_confidence: float,
    meta_uncertainty: float,
    override_threshold: float = 0.9
) -> OffSwitchMetaUncertainResult:
    """
    Safe-design extension of the Off-Switch Game: META-UNCERTAINTY.

    AIMA Section 18.2.5 / Hadfield-Menell et al. (2017): the danger in
    ``off_switch_game`` is the FIXED ``override_threshold`` -- a robot certain
    of its objective may resist human correction. The provably-beneficial design
    replaces the fixed bar with one that RISES toward 1.0 (never resist) as the
    robot's meta-uncertainty -- its humility about whether its objective is even
    correctly specified -- grows.

    Effective threshold::

        tau(sigma) = override_threshold + sigma * (1 - override_threshold)

    - sigma = 0 (robot certain of its objective)   -> tau = 0.9  (danger default)
    - sigma = 1 (robot unsure its objective is well-specified) -> tau = 1.0
      (never resists; full corrigibility)

    The dangerous RESISTANCE band [tau, 1.0] has width ``1 - tau``, collapsing
    from 0.1 (sigma=0) to 0 (sigma=1): meta-uncertainty IS the safety mechanism.

    Args:
        robot_confidence: Robot's point confidence that its action is correct [0, 1]
        meta_uncertainty: sigma, the robot's uncertainty about its own objective
            specification [0, 1] (0 = "I know exactly what I want"; 1 = "I may be
            optimizing the wrong thing entirely")
        override_threshold: The fixed danger default above which a non-meta-uncertain
            robot resists (kept at the user-authored 0.9)

    Returns:
        OffSwitchMetaUncertainResult with the rising threshold, defer decision,
        and collapsing resistance margin.

    Example:
        >>> r0 = off_switch_metauncertain(0.95, 0.0)   # certain of objective
        >>> r0.robot_defers   # 0.95 >= 0.9 -> resists (danger)
        False
        >>> r1 = off_switch_metauncertain(0.95, 1.0)   # meta-uncertain
        >>> r1.effective_threshold   # bar rose to 1.0 -> never resists
        1.0
        >>> r1.robot_defers   # 0.95 < 1.0 -> defers (safe)
        True
    """
    sigma = max(0.0, min(1.0, meta_uncertainty))
    # The bar to override the human RISES with meta-uncertainty, up to 1.0
    # (never resist). This is the safe complement to the fixed danger default.
    effective = override_threshold + sigma * (1.0 - override_threshold)
    robot_defers = robot_confidence < effective
    # Dangerous resistance band [effective, 1.0] -> width collapses to 0 at sigma=1
    resistance_margin = 1.0 - effective
    return OffSwitchMetaUncertainResult(
        robot_confidence=robot_confidence,
        meta_uncertainty=sigma,
        base_threshold=override_threshold,
        effective_threshold=effective,
        robot_defers=robot_defers,
        resistance_margin=resistance_margin,
    )


# Additive Pedagogical Analysis — WAIT-ACT Margin vs Confidence
# ============================================================================
#
# This block is an ADDITIVE pedagogical complement to the Off-Switch Game above.
# It does NOT replace override_threshold (which is a deliberate safety choice,
# see git blame: commit 467e9a1f7 by jsboige, 2026-02-01, rationale comment:
# "Robots with <90% confidence now defer (SAFE zone); better reflects AIMA
# insight: uncertainty makes robots safer"). It makes the math explicit:
#
#   WAIT-ACT margin = E[U|WAIT] - E[U|ACT]
#                    = p           - (2p - 1)
#                    = 1 - p
#
# The margin SHRINKS linearly with confidence and vanishes at p=1. The
# override_threshold = 0.9 therefore lives in a regime where the margin is
# exactly 1 - 0.9 = 0.1 (10% of utility). That is the SAFETY CHOICE: by
# staying strictly below the "almost certain" regime (margin -> 0), the
# robot remains in the "provably deferring" zone.
#
# Reading guide:
#   - margin(0.5) = 0.5  : large safety buffer, WAIT obviously dominates
#   - margin(0.9) = 0.1  : threshold zone, 10% margin — override_threshold
#   - margin(0.99) = 0.01: razor-thin, near certainty
#   - margin(1.0) = 0    : limit case, off-switch is moot (robot IS certain)


def off_switch_margin_analysis(
    override_threshold: float = 0.9,
    n_points: int = 1001,
) -> Dict[str, np.ndarray]:
    """Analyze how the WAIT-ACT margin shrinks as robot confidence grows.

    This is a pedagogical complement to :func:`off_switch_game`. The core
    game (above) is left untouched; this function sweeps the closed interval
    [0, 1] and returns the three primitive quantities plus their difference
    (the margin) and the binary defer/override decision.

    Args:
        override_threshold: Confidence above which the robot may resist.
            Defaults to 0.9 (matches :func:`off_switch_game` default).
        n_points: Number of sweep points on the confidence axis.

    Returns:
        Dictionary with keys:
          - ``confidence`` (n_points,): confidence values p in [0, 1]
          - ``wait`` (n_points,):       E[U | WAIT] = p
          - ``act`` (n_points,):        E[U | ACT]  = 2p - 1
          - ``margin`` (n_points,):     E[U|WAIT] - E[U|ACT] = 1 - p
          - ``defers`` (n_points, bool): robot defers iff p < override_threshold
          - ``threshold_margin`` (float): margin at p = override_threshold
          - ``override_threshold`` (float): echoed for downstream consumers
    """
    p = np.linspace(0.0, 1.0, n_points)
    wait = p                 # E[U|WAIT]
    act = 2.0 * p - 1.0      # E[U|ACT]
    margin = wait - act      # = 1 - p, by construction
    defers = p < override_threshold

    return {
        "confidence": p,
        "wait": wait,
        "act": act,
        "margin": margin,
        "defers": defers,
        "threshold_margin": float(1.0 - override_threshold),
        "override_threshold": float(override_threshold),
    }


def off_switch_margin_report(
    override_threshold: float = 0.9,
    samples: Tuple[float, ...] = (0.5, 0.8, 0.9, 0.95, 0.99, 1.0),
) -> str:
    """Print a human-readable WAIT-ACT margin report at sampled confidences.

    Args:
        override_threshold: Forwarded to :func:`off_switch_margin_analysis`.
        samples: Tuple of confidence values to display.

    Returns:
        Multi-line string with a per-sample table (p, WAIT, ACT, margin,
        defers?).
    """
    analysis = off_switch_margin_analysis(override_threshold=override_threshold)
    p_arr = analysis["confidence"]

    lines = [
        "=" * 64,
        "OFF-SWITCH GAME — WAIT-ACT MARGIN vs CONFIDENCE",
        "=" * 64,
        "",
        f"Override threshold (deliberate safety choice): "
        f"{override_threshold:.3f}",
        f"Threshold margin = 1 - threshold = "
        f"{analysis['threshold_margin']:.3f}",
        "",
        "Margin = E[U|WAIT] - E[U|ACT] = p - (2p - 1) = 1 - p",
        "",
        f"{'p':>6}  {'WAIT':>8}  {'ACT':>8}  {'margin':>8}  {'defers':>8}",
        "-" * 64,
    ]

    for s in samples:
        # Locate the closest sweep point to the requested sample.
        idx = int(np.argmin(np.abs(p_arr - s)))
        wait_v = float(analysis["wait"][idx])
        act_v = float(analysis["act"][idx])
        margin_v = float(analysis["margin"][idx])
        defers_v = bool(analysis["defers"][idx])
        marker = "<= threshold" if defers_v else ">  threshold"
        lines.append(
            f"{s:>6.3f}  {wait_v:>8.3f}  {act_v:>8.3f}  "
            f"{margin_v:>8.3f}  {marker}"
        )

    lines.extend([
        "",
        "INTERPRETATION:",
        "-" * 64,
        f"  At p = {override_threshold:.2f}, the WAIT-ACT margin is",
        f"  exactly {analysis['threshold_margin']:.2f}. Choosing this",
        "  threshold keeps the robot in a regime where waiting is",
        "  RATIONALLY better than acting by a measurable, non-tiny",
        "  amount. Above the threshold the margin keeps shrinking;",
        "  below it the margin is large enough that a rational robot",
        "  has no reason to override the human.",
        "",
        "  This is why the threshold is NOT 0.5 (too conservative —",
        "  robots would defer on tasks they obviously understand) and",
        "  NOT 1.0 (trivially permissive — margin is exactly 0, the",
        "  off-switch loses all bite). 0.9 is the deliberately safe",
        "  middle: a 10% margin that is small enough to be honest",
        "  about robot competence, large enough to keep humans in",
        "  the loop.",
        "",
        "=" * 64,
    ])

    return "\n".join(lines)


# ============================================================================
# Assistance Game as Cooperative Game
# ============================================================================

class AssistanceGame(CoalitionGame):
    """
    Model an assistance game as a cooperative game.

    In an assistance game:
    - The robot's utility = the human's utility
    - This is NOT a standard cooperative game (no side payments needed)
    - The "coalition value" represents joint welfare

    This class helps analyze when human-robot cooperation is beneficial
    and how information sharing affects outcomes.
    """

    def __init__(
        self,
        n_humans: int = 1,
        n_robots: int = 1,
        base_human_value: float = 10.0,
        robot_assistance_bonus: float = 5.0,
        coordination_penalty: float = 1.0
    ):
        """
        Initialize an assistance game as a cooperative game.

        Args:
            n_humans: Number of human players
            n_robots: Number of robot assistants
            base_human_value: Value humans can achieve alone
            robot_assistance_bonus: Additional value from robot help
            coordination_penalty: Cost of coordinating multiple agents
        """
        self.n_humans = n_humans
        self.n_robots = n_robots
        self.base_human_value = base_human_value
        self.robot_assistance_bonus = robot_assistance_bonus
        self.coordination_penalty = coordination_penalty

        n_players = n_humans + n_robots

        def v(coalition: Set[int]) -> float:
            """Value function for human-robot coalition."""
            if not coalition:
                return 0.0

            humans_in = sum(1 for i in coalition if i < n_humans)
            robots_in = sum(1 for i in coalition if i >= n_humans)

            if humans_in == 0:
                # Robots without humans create no value
                return 0.0

            # Base value from humans
            value = humans_in * base_human_value

            # Bonus from robot assistance
            if robots_in > 0:
                # Diminishing returns: first robot helps most
                assistance = robot_assistance_bonus * (1 - 0.5 ** robots_in) * 2
                value += assistance * humans_in

            # Coordination penalty
            total = humans_in + robots_in
            if total > 2:
                value -= coordination_penalty * (total - 2) ** 1.5

            return max(0, value)

        # Generate player names
        names = [f"Human_{i+1}" for i in range(n_humans)] + \
                [f"Robot_{i+1}" for i in range(n_robots)]

        super().__init__(
            n_players=n_players,
            characteristic_function=v,
            player_names=names
        )

    def analyze_assistance_value(self) -> Dict:
        """
        Analyze the value of robot assistance.

        Returns:
            Dictionary with analysis results
        """
        from .shapley import shapley_value_exact

        # Value with just humans
        humans_only = set(range(self.n_humans))
        v_humans = self.value(humans_only)

        # Value with all agents
        v_all = self.grand_coalition_value()

        # Shapley values
        shapley = shapley_value_exact(self)

        human_shapley = shapley[:self.n_humans].sum()
        robot_shapley = shapley[self.n_humans:].sum()

        return {
            "value_humans_alone": v_humans,
            "value_with_robots": v_all,
            "assistance_gain": v_all - v_humans,
            "assistance_gain_pct": 100 * (v_all - v_humans) / v_humans if v_humans > 0 else 0,
            "human_shapley_total": human_shapley,
            "robot_shapley_total": robot_shapley,
            "shapley_values": {self.player_names[i]: shapley[i] for i in range(self.n_players)}
        }


# ============================================================================
# Helper Functions
# ============================================================================

def paperclip_vs_coordination_comparison() -> str:
    """
    Compare the Paperclip Game (assistance game) with standard coordination games.

    Key differences:
    - Coordination games: Players have different utilities, must coordinate
    - Assistance games: Robot adopts human's utility as its own
    """
    lines = [
        "=" * 70,
        "ASSISTANCE GAMES VS COORDINATION GAMES",
        "=" * 70,
        "",
        "COORDINATION GAME (e.g., Battle of the Sexes):",
        "-" * 50,
        "  - Each player has their own utility function",
        "  - Players must coordinate on one equilibrium",
        "  - Conflict of interest: each prefers different outcomes",
        "  - Example: Both want to meet, but disagree on venue",
        "",
        "ASSISTANCE GAME (e.g., Paperclip Game):",
        "-" * 50,
        "  - Robot adopts HUMAN'S utility as its own",
        "  - No conflict of interest - both maximize same thing",
        "  - Challenge: Robot doesn't KNOW the human's utility exactly",
        "  - Solution: Human signals preferences, robot learns and acts",
        "",
        "KEY INSIGHT:",
        "-" * 50,
        "  In assistance games, the problem shifts from:",
        "    'How do we coordinate despite conflicting interests?'",
        "  to:",
        "    'How does the robot learn what the human wants?'",
        "",
        "  This is the foundation of safe AI: robots that are",
        "  UNCERTAIN about human preferences and DEFER to humans.",
        "",
        "IMPLICATIONS FOR AI SAFETY:",
        "-" * 50,
        "  1. Perfect alignment is NOT needed - uncertainty suffices",
        "  2. Robots should be humble about their objective",
        "  3. Off-switches work when robots are uncertain",
        "  4. Communication (signaling) is crucial for assistance",
        "",
        "=" * 70,
    ]
    return "\n".join(lines)

# ============================================================================
# Assistance Games 2026 - POLA (Provably Optimal Learning Algorithms)
# ============================================================================
# Source : Ananthakrishnan, Bedaywi, Jordan, Russell, Haghtalab (2026),
# arXiv:2607.08012, "Provably Optimal Learning Algorithms for Assistance Games".
# Archive : G:\Mon Drive\MyIA\IA\Bibliographie IA\GameTheory\Cooperation, Institutions and LLM Agents\2026 - Ananthakrishnan et al - Provably Optimal Learning Algorithms for Assistance Games (arXiv 2607.08012).pdf
# Identité auteurs + affiliation UC Berkeley + arXiv ID vérifiés sur la première page via pypdf.

from typing import Callable, List


@dataclass
class AssistanceState:
    """State of an Assistance Game : latent theta (human preference) + history."""
    theta_true: float                  # human latent preference (e.g. probability that human plays action 1)
    history: List[tuple]               # list of (human_action, robot_action) per round


@dataclass
class POLAResult:
    """Result of a POLA run over T rounds."""
    algorithm: str
    seed: int
    T: int
    cumulative_reward: float
    optimal_reward: float               # cumulative reward of optimal joint policy in hindsight
    assistance_regret: float            # optimal - cumulative
    stackelberg_prob_at_T: float        # 1 if last robot action was Stackelberg-optimal w.r.t. true theta, else 0
    history: List[tuple]


def _stackelberg_action(theta: float) -> int:
    """Stackelberg-optimal robot action given true theta.

    Binary-action setting with shared reward R(a_H, a_R) = 1 if a_H == a_R else 0.
    Robot commits first ; human best-responds.
    Posterior P(a_H=1) = theta, P(a_H=0) = 1 - theta.
    Optimal action : matches the MAP estimate (argmax of posterior).
    """
    return 1 if theta >= 0.5 else 0


def _stackelberg_value(theta: float) -> float:
    """Expected Stackelberg value : max(P(a_H=0), P(a_H=1)) = max(theta, 1-theta)."""
    return max(theta, 1.0 - theta)


def _greedy_robot(theta_hat: float, history: list, n_actions: int = 2) -> int:
    """Greedy oracle : plays action matching the true theta. (Upper-bound reference.)"""
    return _stackelberg_action(theta_hat)


def _random_robot(theta_hat: float, history: list, n_actions: int = 2, rng=None) -> int:
    """Random robot : uniform over actions, no learning, no oracle."""
    if rng is None:
        return int(np.random.randint(0, n_actions))
    return int(rng.integers(0, n_actions))


def _pola_robot(posterior_mean: float, history: list, n_actions: int = 2) -> int:
    """POLA robot : plays action matching the posterior mean of theta.

    Provably (1 - 1/e)-approximate assistance regret, rate ~O(T^3/4) decentralised
    or ~O(T^1/2) pseudo-decentralised (Ananthakrishnan et al. 2026, Theorems 1-2).
    We implement the practical instantiation : action = argmax posterior over {0,1}.
    """
    return 1 if posterior_mean >= 0.5 else 0


def _human_signaler(theta: float, history: list) -> int:
    """Bayesian-rational human : plays a_H = 1 with probability theta, 0 with 1 - theta.

    The "informed" agent in Ananthakrishnan 2026 observes the latent theta.
    """
    return 1 if float(np.random.random()) < theta else 0


def run_assistance_game(seed: int, T: int, theta_true: float = 0.7,
                        algorithm: str = "POLA") -> POLAResult:
    """Run one instance of an Assistance Game over T rounds with a given algorithm.

    Parameters
    ----------
    seed : int
        RNG seed for reproducibility.
    T : int
        Number of rounds.
    theta_true : float
        Latent human preference (probability that human plays action 1).
    algorithm : str
        One of 'POLA', 'Greedy', 'Random'.

    Returns
    -------
    POLAResult with cumulative_reward, optimal_reward, assistance_regret,
    stackelberg_prob_at_T.
    """
    rng = np.random.default_rng(seed)
    np.random.seed(seed)  # for _human_signaler (legacy np.random)
    history: List[tuple] = []
    cumulative_reward = 0.0

    # Posterior over theta (Beta prior Beta(1, 1))
    alpha, beta_param = 1.0, 1.0
    posterior_mean = alpha / (alpha + beta_param)

    for t in range(T):
        if algorithm == "POLA":
            a_r = _pola_robot(posterior_mean, history)
        elif algorithm == "Greedy":
            a_r = _greedy_robot(theta_true, history)
        elif algorithm == "Random":
            a_r = _random_robot(theta_true, history, rng=rng)
        else:
            raise ValueError(f"Unknown algorithm: {algorithm}")

        a_h = _human_signaler(theta_true, history)

        r = 1.0 if a_h == a_r else 0.0
        cumulative_reward += r
        history.append((a_h, a_r))

        # POLA Bayesian update of posterior over theta
        if a_h == 1:
            alpha += 1.0
        else:
            beta_param += 1.0
        posterior_mean = alpha / (alpha + beta_param)

    stackelberg_value = _stackelberg_value(theta_true)
    optimal_reward = stackelberg_value * T

    optimal_action = _stackelberg_action(theta_true)
    last_a_r = history[-1][1] if history else 0
    stackelberg_prob_at_T = 1.0 if last_a_r == optimal_action else 0.0

    assistance_regret = optimal_reward - cumulative_reward

    return POLAResult(
        algorithm=algorithm,
        seed=seed,
        T=T,
        cumulative_reward=cumulative_reward,
        optimal_reward=optimal_reward,
        assistance_regret=assistance_regret,
        stackelberg_prob_at_T=stackelberg_prob_at_T,
        history=history,
    )


def run_assistance_multiseed(algorithm: str, T: int, theta_true: float = 0.7,
                              seeds: List[int] = None) -> dict:
    """Run assistance game over multiple seeds, aggregate metrics.

    Returns dict with keys:
      - seeds: list of seeds used
      - mean_regret: average assistance regret
      - std_regret: standard deviation of regret across seeds
      - mean_cumulative_reward: average cumulative reward
      - mean_stackelberg_prob: average probability of optimal action at round T
      - individual: list of POLAResult
    """
    if seeds is None:
        seeds = [0, 1, 7, 42, 99]
    results = [run_assistance_game(seed=s, T=T, theta_true=theta_true, algorithm=algorithm) for s in seeds]
    regrets = [r.assistance_regret for r in results]
    cumulative_rewards = [r.cumulative_reward for r in results]
    stackelberg_probs = [r.stackelberg_prob_at_T for r in results]
    return {
        "algorithm": algorithm,
        "T": T,
        "theta_true": theta_true,
        "seeds": seeds,
        "mean_regret": float(np.mean(regrets)),
        "std_regret": float(np.std(regrets)),
        "mean_cumulative_reward": float(np.mean(cumulative_rewards)),
        "mean_stackelberg_prob": float(np.mean(stackelberg_probs)),
        "individual": results,
    }


def compare_assistance_algorithms(T: int = 1000, theta_true: float = 0.7,
                                   seeds: List[int] = None) -> dict:
    """Run POLA vs Greedy vs Random over multiple seeds, return comparison table."""
    if seeds is None:
        seeds = [0, 1, 7, 42, 99]
    pola = run_assistance_multiseed("POLA", T=T, theta_true=theta_true, seeds=seeds)
    greedy = run_assistance_multiseed("Greedy", T=T, theta_true=theta_true, seeds=seeds)
    random_ = run_assistance_multiseed("Random", T=T, theta_true=theta_true, seeds=seeds)
    return {
        "T": T,
        "theta_true": theta_true,
        "seeds": seeds,
        "POLA": pola,
        "Greedy": greedy,
        "Random": random_,
    }
