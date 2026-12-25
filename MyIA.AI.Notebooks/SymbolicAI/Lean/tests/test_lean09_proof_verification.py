"""Contrôles des annonces de preuve Lean-09."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean09_sk.orchestration import ProofAgentGroupChat  # noqa: E402
from lean09_sk.state import ProofState  # noqa: E402


def test_une_reponse_invalide_ne_doit_pas_terminer_la_preuve():
    """Une syntaxe de preuve ne remplace pas une vérification Lean."""
    state = ProofState(theorem_statement="theorem t : False")
    chat = ProofAgentGroupChat(agents={}, state=state, use_sk=False)

    chat._update_state_from_response("SearchAgent", "theorem t : False := by rfl")

    assert chat.proof_candidate == "theorem t : False := by rfl"
    assert not state.proof_complete
    assert state.final_proof is None


def test_une_preuve_d_un_autre_enonce_ne_termine_pas_la_preuve():
    """Même une preuve plausible ne suffit pas pour un autre théorème."""
    state = ProofState(theorem_statement="theorem t : False")
    chat = ProofAgentGroupChat(agents={}, state=state, use_sk=False)

    chat._update_state_from_response("VerifierAgent", "theorem u : True := by trivial")

    assert chat.proof_candidate == "theorem u : True := by trivial"
    assert not state.proof_complete
    assert state.final_proof is None
