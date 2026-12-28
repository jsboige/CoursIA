"""Paquet du systeme multi-agents Lean du carnet Lean-09-SK-Multi-Agents.

Le carnet garde le recit et les extraits ; ce paquet porte l'implementation
(#29402). Il suit le patron deja en place dans la serie : `lean_runner.py` vit a
cote du carnet et le carnet l'importe par `sys.path`.

    from lean09_sk.state import ProofState, ProofStrategy
    from lean09_sk.plugins import LeanSearchPlugin
    from lean09_sk.agents import create_agents
    from lean09_sk.orchestration import ProofAgentGroupChat
"""

from .agents import SimpleAgent, create_agents
from .lean_interact_runner import EtatPreuve, LeanInteractRunner, MessageLean
from .orchestration import ProofAgentGroupChat
from .plugins import (
    LeanSearchPlugin,
    LeanTacticPlugin,
    LeanVerificationPlugin,
    ProofStateManagerPlugin,
)
from .state import ProofPhase, ProofState, ProofStrategy, TacticAttempt, TacticDifficulty

__all__ = [
    "EtatPreuve",
    "LeanInteractRunner",
    "LeanSearchPlugin",
    "LeanTacticPlugin",
    "LeanVerificationPlugin",
    "MessageLean",
    "ProofAgentGroupChat",
    "ProofPhase",
    "ProofState",
    "ProofStateManagerPlugin",
    "ProofStrategy",
    "SimpleAgent",
    "TacticAttempt",
    "TacticDifficulty",
    "create_agents",
]
