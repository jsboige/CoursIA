"""#16457 lot 4 -- the counterfactual: what would fall if a premise were withdrawn.

The module under test is the local declared adaptation of the EPITA-IS
producer `_jtms_counterfactual_withdrawals` and reader `_jtms_counterfactual_finding`
(pin 9f1ecd05a, issue #3547). The upstream witness drives them through the
pipeline's own `_invoke_jtms`, which is not vendored here: this file runs the
module on the engine the notebook `Argumentation-06-JTMS` teaches -- its
committed engine cell, loaded as is -- with the upstream witness's data carried
as is from ``test_jtms_counterfactual_u5.py``: four notes on a town market, the
supports ``A -> B -> C`` and an isolated ``D``. The issue numbers cited below
(#3547, #3570) are those of the EPITA-IS repository.

The planted text: A (« the survey shows residents want the market moved »)
supports B, which supports C ; D stands alone. Withdrawing A releases B and C
while D holds ; a second live support on B keeps everything standing ; the
pass moves nothing in the network it questions.

No model, no network, no JVM.
"""

from __future__ import annotations

import json
import sys
import types
from pathlib import Path

import pytest

ARGUMENT_ANALYSIS_DIR = (
    Path(__file__).resolve().parents[2]
    / "MyIA.AI.Notebooks"
    / "SymbolicAI"
    / "ArgumentAnalysis"
)
if str(ARGUMENT_ANALYSIS_DIR) not in sys.path:
    sys.path.insert(0, str(ARGUMENT_ANALYSIS_DIR))

from argumentation_lib import _jtms_counterfactual as cf  # noqa: E402

NOTEBOOK = (
    ARGUMENT_ANALYSIS_DIR / "Argumentation-06-JTMS" / "Argumentation-06-JTMS-Python.ipynb"
)
#: First line of the engine cell the students run (stdlib alone).
ENGINE_MARKER = "# Cellule [2] - Le moteur JTMS complet"

# --- the upstream witness's data, carried as is -------------------------------

A_TEXT = "The survey shows residents want the market moved"
B_TEXT = "So the market will move to the square"
C_TEXT = "So the square's parking must be rebuilt"
D_TEXT = "The square's lighting is already scheduled for replacement"

UNITS = {
    "A": A_TEXT,
    "B": B_TEXT,
    "C": C_TEXT,
    "D": D_TEXT,
}


@pytest.fixture(scope="session")
def jtms_class():
    """The engine class of the committed notebook -- never a double.

    The module's contract IS the surface of that engine (``beliefs``,
    ``justifications``, ``label()``, ``retract()``). Loading the cell the
    notebook ships proves the notebook cell will work ; a copy of the engine
    written here would drift from it.
    """
    notebook = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
    for cell in notebook["cells"]:
        source = "".join(cell["source"])
        if cell["cell_type"] == "code" and source.startswith(ENGINE_MARKER):
            # A real module registered in sys.modules: dataclasses resolves
            # ``sys.modules[cls.__module__]`` to read the class namespace, and a
            # bare dict would make that lookup return None.
            module = types.ModuleType("jtms_engine_cell")
            sys.modules[module.__name__] = module
            exec(compile(source, str(NOTEBOOK), "exec"), module.__dict__)  # noqa: S102
            return module.__dict__["JTMS"]
    raise AssertionError(f"engine cell not found in {NOTEBOOK.name}")


def _network(jtms_class, supports=(("A", "B"), ("B", "C")), units=UNITS):
    """``A -> B -> C`` plus every unit no support concludes (``D``) as a premise.

    In this engine a premise is a belief carrying an unconditional
    justification (``add_premise``) ; a belief supported only by rules falls
    when its rule goes. Handing ``add_premise`` to B and C would keep them
    standing after the withdrawal -- nothing would ever fall.
    """
    network = jtms_class()
    derived = {conclusion for _, conclusion in supports}
    for name in units:
        if name not in derived:
            network.add_premise(name)
    for premise, conclusion in supports:
        network.add_justification(conclusion, in_list=[premise])
    return network


def _entry(withdrawals, premise):
    for candidate in withdrawals:
        if candidate["premise"] == premise:
            return candidate
    return None


def _falls(entry):
    return [fall["name"] for fall in entry["falls"]] if entry else []


class TestTheWithdrawalDropsTheDependents:
    def test_withdrawing_a_drops_b_and_c(self, jtms_class):
        """The witness: A's entry falls exactly B and C, in cascade order."""
        withdrawals, _, _ = cf.counterfactual_withdrawals(_network(jtms_class))
        entry = _entry(withdrawals, "A")
        assert entry is not None, withdrawals
        assert _falls(entry) == ["B", "C"]

    def test_withdrawing_b_drops_c_only(self, jtms_class):
        withdrawals, _, _ = cf.counterfactual_withdrawals(_network(jtms_class))
        assert _falls(_entry(withdrawals, "B")) == ["C"]

    def test_d_stands_alone_and_never_falls(self, jtms_class):
        """D has no justification ever -- there is nothing to lose."""
        network = _network(jtms_class)
        withdrawals, _, _ = cf.counterfactual_withdrawals(network)
        assert _entry(withdrawals, "D") is None
        for entry in withdrawals:
            assert "D" not in _falls(entry)
        for entry in withdrawals:
            assert entry["rest_stands"] is True, entry

    def test_premises_tested_is_said(self, jtms_class):
        """Two beliefs premise a support edge (A and B); the count travels."""
        _, tested, capped = cf.counterfactual_withdrawals(_network(jtms_class))
        assert tested == 2
        assert capped is False

    def test_records_carry_the_text(self, jtms_class):
        """The sentence names texts, never bare identifiers."""
        network = _network(jtms_class)
        withdrawals, _, _ = cf.counterfactual_withdrawals(
            network, text_of=lambda name: UNITS[name]
        )
        entry = _entry(withdrawals, "A")
        assert entry["text"] == A_TEXT
        assert [fall["text"] for fall in entry["falls"]] == [B_TEXT, C_TEXT]


class TestMutationControl:
    def test_a_second_live_support_keeps_everything_standing(self, jtms_class):
        """D also supports B: withdrawing A then drops NEITHER B nor C -- the
        pass measures justification structure, not graph reachability."""
        supports = (("A", "B"), ("B", "C"), ("D", "B"))
        withdrawals, tested, _ = cf.counterfactual_withdrawals(
            _network(jtms_class, supports=supports)
        )
        assert _entry(withdrawals, "A") is None, withdrawals
        assert _entry(withdrawals, "D") is None, withdrawals
        # B's own entry still falls C (withdrawing B kills C's only rule).
        assert _falls(_entry(withdrawals, "B")) == ["C"]
        assert tested == 3  # D now premises a support edge: it is asked


class TestPositiveControlAndSideEffects:
    def test_the_pass_moves_nothing_in_the_network(self, jtms_class):
        """The withdrawals are questions asked on a copy, never retractions."""
        network = _network(jtms_class)
        before = network.label()
        rules_before = len(network.justifications)
        chain_before = network.retraction_chain("A")

        network = _network(jtms_class)
        withdrawals, _, _ = cf.counterfactual_withdrawals(network)
        assert withdrawals  # the pass DID run

        assert network.label() == before
        assert len(network.justifications) == rules_before
        assert network.retraction_chain("A") == chain_before

    def test_a_belief_already_out_is_never_a_fall(self, jtms_class):
        """C's only justification is ALREADY dead (its rule was retracted): C
        is OUT before the pass. Withdrawing A must not claim C's fall -- a fall
        is an IN -> OUT move, and C has nothing left to lose."""
        network = _network(jtms_class, supports=(("A", "B"), ("A", "C")))
        assert network.label()["C"] == "IN"
        network.retract("C")
        assert network.label() == {"A": "IN", "B": "IN", "C": "OUT", "D": "IN"}

        withdrawals, tested, _ = cf.counterfactual_withdrawals(network)
        assert tested == 1  # A premises the only live support edge
        entry = _entry(withdrawals, "A")
        assert _falls(entry) == ["B"]
        assert "C" not in _falls(entry)

    def test_a_defence_edge_is_neither_a_candidate_nor_a_fall(self, jtms_class):
        """`out_list` is a defence, not a support: C holds only while A is OUT.
        Withdrawing A brings C IN -- a resurrection is not a fall."""
        network = jtms_class()
        network.add_premise("A")
        network.add_justification("B", in_list=["A"])
        network.add_justification("C", in_list=[], out_list=["A"])
        assert network.label() == {"A": "IN", "B": "IN", "C": "OUT"}

        withdrawals, tested, _ = cf.counterfactual_withdrawals(network)
        assert tested == 1  # A premises the only support edge
        assert _falls(_entry(withdrawals, "A")) == ["B"]
        assert network.label() == {"A": "IN", "B": "IN", "C": "OUT"}


class TestTheRestHoldsClause:
    """#3570 minor -- « le reste tient » is a claim, made only when a rest
    exists: on a 2-belief A->B network the falls take everything else, and the
    sentence must not claim an empty rest.
    """

    TWO_UNITS = {"A": A_TEXT, "B": B_TEXT}

    def test_the_clause_is_not_claimed_when_nothing_else_stands(self, jtms_class):
        network = _network(
            jtms_class,
            supports=(("A", "B"),),
            units=self.TWO_UNITS,
        )
        withdrawals, _, _ = cf.counterfactual_withdrawals(network)
        entry = _entry(withdrawals, "A")
        assert entry is not None, withdrawals
        assert _falls(entry) == ["B"]
        # The producer records that no belief survives the withdrawal...
        assert entry["rest_stands"] is False, entry
        # ...and the render claims no rest: the sentence ends at the fall.
        assert cf.counterfactual_sentence(entry) == "si « A » est retiré, « B » perd sa seule justification"

    def test_the_sentence_is_the_issue_canonical_one(self, jtms_class):
        network = _network(jtms_class)
        withdrawals, _, _ = cf.counterfactual_withdrawals(
            network, text_of=lambda name: UNITS[name]
        )
        assert cf.counterfactual_sentence(_entry(withdrawals, "A")) == (
            f"si « {A_TEXT} » est retiré, « {B_TEXT} » et « {C_TEXT} » "
            "perdent leur seule justification ; le reste tient"
        )
        assert cf.counterfactual_sentence(_entry(withdrawals, "B")) == (
            f"si « {B_TEXT} » est retiré, « {C_TEXT} » perd sa seule justification ; le reste tient"
        )

    def test_the_clause_is_not_claimed_on_a_false_flag(self):
        """The flag is read, never presumed: an older record without it renders
        as it always did (default True), a False one stops at the fall."""
        entry = {"premise": "A", "falls": [{"name": "B"}]}
        assert cf.counterfactual_sentence(entry).endswith("; le reste tient")
        entry["rest_stands"] = False
        assert cf.counterfactual_sentence(entry) == "si « A » est retiré, « B » perd sa seule justification"

    def test_no_fall_no_sentence(self):
        assert cf.counterfactual_sentence({"premise": "A", "falls": []}) == ""


class TestTheBound:
    def test_the_cap_stops_the_pass_and_says_so(self, jtms_class):
        network = _network(jtms_class)
        withdrawals, tested, capped = cf.counterfactual_withdrawals(network, cap=1)
        assert tested == 1
        assert capped is True
        assert [entry["premise"] for entry in withdrawals] == ["A"]

    def test_the_default_cap_is_the_upstream_one(self):
        assert cf.COUNTERFACTUAL_PREMISE_CAP == 25
