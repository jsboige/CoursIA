"""Verification de la trajectoire de regle modifiee SC-02b."""

import json
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
ICT_SERIES = ROOT / "MyIA.AI.Notebooks" / "IIT" / "ICT-Series"
ARTIFACT = (
    ROOT
    / "MyIA.AI.Notebooks"
    / "SymbolicAI"
    / "SmartContracts"
    / "00-Foundations"
    / "sc2b_resultats"
    / "trajectoire_regle_modifiee.json"
)
sys.path.insert(0, str(ICT_SERIES))

from ict.free_coordinates import (  # noqa: E402
    EvolutiveGame,
    OntologicalMove,
    candidate_key,
    quorum_mechanism,
)


def _artifact():
    return json.loads(ARTIFACT.read_text(encoding="utf-8"))


def test_sc2b_rule_change_is_replayed_with_identical_trace():
    result = _artifact()
    assert result["schema_version"] == 1
    assert result["rejouable"] is True
    assert len(result["passes"]) == 2
    assert result["passes"][0]["trace"] == result["passes"][1]["trace"]
    assert result["passes"][0]["empreinte_trajectoire"] == result["empreinte_identique"]
    assert result["passes"][1]["empreinte_trajectoire"] == result["empreinte_identique"]

    for passe in result["passes"]:
        amendment = passe["amendement"]
        assert amendment["issue"]["etat"] == "Adoptee"
        assert amendment["issue"]["pour"] == 2
        assert amendment["issue"]["contre"] == 1

        later = passe["decision_ulterieure"]
        control = later["controle"]
        changed = later["regle_modifiee"]
        assert later["votes_identiques_dans_les_deux_branches"] is True
        assert control["quorum"] == 2
        assert control["issue"]["etat"] == "Adoptee"
        assert (control["issue"]["pour"], control["issue"]["contre"]) == (2, 1)
        assert changed["quorum"] == 3
        assert changed["issue"]["etat"] == "Rejetee"
        assert (changed["issue"]["pour"], changed["issue"]["contre"]) == (2, 1)


def test_free_coordinates_quorum_oracle_agrees_on_adoption_threshold():
    game = EvolutiveGame(
        agents=("Alice", "Bob", "Carole"),
        lexicon=frozenset({"quorum-2"}),
        actions=frozenset({"decision"}),
    )
    amendment = OntologicalMove(
        proposer="Alice",
        new_concepts=("quorum-3",),
        opened_actions={"quorum-3": ("decision-sous-quorum-3",)},
    )
    decision = OntologicalMove(
        proposer="Bob",
        new_concepts=("exclusion-de-Carole",),
        opened_actions={"exclusion-de-Carole": ("Carole-exclue",)},
    )

    for move in (amendment, decision):
        candidate = candidate_key(move)
        votes = {candidate: {"Alice", "Bob"}}
        _, admitted_at_two = quorum_mechanism(game, (move,), votes, quorum=2)
        _, admitted_at_three = quorum_mechanism(game, (move,), votes, quorum=3)
        assert admitted_at_two == (move,)
        assert admitted_at_three == ()
