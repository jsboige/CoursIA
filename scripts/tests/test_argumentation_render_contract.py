"""#16457 lot 3 -- the render contract of Act II, movements channel, no LLM.

The module under test is the EPITA-IS ``movement_render_contract.py``
(303aa6cd), body as is; only its three import lines point at local seams.
The upstream witness drives it through the Act II narrative plugin (async
LLM, prompt builder), which is not vendored here: this file calls the
contract's own entry points on the upstream witness's data -- its three
movements, its one review item, and its four stubbed writers, carried as
is from ``test_movement_render_contract_3560.py``. The issue numbers cited
below (#3560, #3249) are those of the EPITA-IS repository.

No model, no network, no JVM.
"""

from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

ARGUMENT_ANALYSIS_DIR = (
    Path(__file__).resolve().parents[2]
    / "MyIA.AI.Notebooks"
    / "SymbolicAI"
    / "ArgumentAnalysis"
)
if str(ARGUMENT_ANALYSIS_DIR) not in sys.path:
    sys.path.insert(0, str(ARGUMENT_ANALYSIS_DIR))

from argumentation_lib import _movement_render_contract as contract  # noqa: E402
from argumentation_lib._fr_accord import accord  # noqa: E402
from argumentation_lib._gate_verdict import GateVerdict  # noqa: E402
from argumentation_lib._taxonomy_writer_names import (  # noqa: E402
    generic_fallacy_name,
)

# --- the upstream witness's data, carried as is -------------------------------

UNITS = {
    # Three arguments, three fallacy families: three movements.
    "arg_1": "Un cas unique est monté en règle pour justifier la mesure.",
    "arg_2": "Le camp rival est disqualifié par sa personne plutôt que par ses idées.",
    "arg_3": "Deux voies seulement sont offertes à l'auditoire du débat.",
}
FALLACIES = {
    "arg_1": ("Généralisation hâtive", "Erreur de raisonnement"),
    "arg_2": ("Appel à la peur", "Influence"),
    "arg_3": ("Faux dilemme", "Tricherie"),
}
QUOTE = "Trois chiffres sur quatre appuient la mesure, sans jamais la qualifier."

#: Treats ONE movement of three, states no count.
TREAT_ONE = (
    "### Le mouvement de la généralisation\n\n"
    "Le discours ouvre sur une généralisation hâtive : un cas isolé devient "
    "la règle du récit. Le procédé raccourcit le raisonnement et la lecture "
    "reste provisoire ; le récit suit ce fil d'abord."
)
#: Same prose, with a WRONG movement count (1 measured drop is 2).
TREAT_ONE_WRONG_COUNT = (
    TREAT_ONE + "\n\n(1 mouvement non traité sur 3 ; 1 constat de couverture non "
    "repris sur 1.)"
)
#: Same prose, with the EXACT counts: the writer counted, the contract holds.
TREAT_ONE_COUNTED = (
    TREAT_ONE + "\n\n(2 mouvements non traités sur 3 ; 1 constat de couverture non "
    "repris sur 1.)"
)
#: Carries everything: all three movements by their finding names, and the
#: review item by its passage.
TREAT_ALL = (
    "### Le mouvement de la généralisation\n\n"
    "Le discours ouvre sur une généralisation hâtive : un cas isolé devient "
    "la règle du récit.\n\n"
    "### Le mouvement de la peur\n\n"
    "Un appel à la peur disqualifie le rival par sa personne plutôt que par "
    "ses idées.\n\n"
    "### Le mouvement du dilemme\n\n"
    "Un faux dilemme n'offre que deux chemins à l'auditoire.\n\n"
    "### Le battement de clôture\n\n"
    "La revue de couverture relève enfin que trois chiffres sur quatre "
    "appuient la mesure, sans jamais la qualifier."
)
#: Anchor words that must NEVER appear in a motif -- it carries counts only.
ANCHOR_WORDS = (
    "généralisation",
    "hâtive",
    "peur",
    "dilemme",
    "chiffres sur quatre",
)


def _movements() -> list[SimpleNamespace]:
    """One movement per fallacy family -- the shape the contract reads."""

    return [
        SimpleNamespace(
            theme=family,
            arguments=[
                SimpleNamespace(
                    arg_id=arg_id,
                    description=UNITS[arg_id],
                    fallacies=[
                        SimpleNamespace(
                            type=FALLACIES[arg_id][0], taxonomy_path="1.2.3"
                        )
                    ],
                    coverage_procedes=[],
                    coverage_lines=[],
                )
            ],
        )
        for arg_id, (_, family) in FALLACIES.items()
    ]


def _state() -> SimpleNamespace:
    """One review item on a passage no extracted unit carries."""

    return SimpleNamespace(
        coverage_review={
            "status": "ok",
            "items": [
                {
                    "unit_id": "",
                    "quote": QUOTE,
                    "offset": 0,
                    "conclusion": "cet argument conclut par lui-même que la mesure tient",
                    "routed": {},
                }
            ],
        }
    )


def _apply(prose: str) -> tuple[str, str]:
    return contract.apply_render_contract(prose, SimpleNamespace(movements=_movements()), _state())


def _reading(prose: str):
    return contract.read_render_contract(
        prose, SimpleNamespace(movements=_movements()), _state()
    )


class TestTheMovementsChannel:
    def test_an_untreated_movement_without_its_count_is_measured(self):
        reading = _reading(TREAT_ONE)

        assert (reading.movements_total, reading.movements_treated) == (3, 1)
        assert reading.movements_untreated == 2
        assert set(reading.untreated_movement_themes) == {"Influence", "Tricherie"}
        assert reading.stated_movement_drops is None
        assert reading.movements_count_missing_or_wrong

    def test_the_check_reddens_when_the_count_is_missing(self):
        verdict = contract.check_render_contract(_reading(TREAT_ONE))

        assert verdict.band == "FAIL"
        assert not verdict.passed
        assert verdict.reasons == [
            "2 mouvements absents du récit sur 3 remis, compte du rédacteur : aucun (#3560)"
        ]

    def test_the_check_reddens_when_the_count_is_wrong(self):
        verdict = contract.check_render_contract(_reading(TREAT_ONE_WRONG_COUNT))

        assert verdict.band == "FAIL"
        assert "compte du rédacteur : 1" in verdict.reasons[0]

    def test_an_exact_count_by_the_writer_needs_no_pipeline_line(self):
        verdict = contract.check_render_contract(_reading(TREAT_ONE_COUNTED))

        assert verdict.band == "PASS"
        assert verdict.reasons == []

    def test_a_prose_that_carries_everything_is_returned_byte_identical(self):
        narrative, motif = _apply(TREAT_ALL)

        assert narrative == TREAT_ALL
        # The movements channel is clean; the motif still tells the AUDITOR
        # that the item channel was measured-not-counted. Counts only.
        assert motif == (
            "Acte II : 1 constat de couverture remis au rédacteur : 0 sur unités "
            "examinées, 0 sur unités non examinées, 1 sans unité portée par un "
            "mouvement examiné, mesure non éprouvée sur ce canal — aucun compte énoncé "
            "(#3560)"
        )

    def test_the_producer_appends_the_count_line_the_writer_left_out(self):
        narrative, motif = _apply(TREAT_ONE)

        assert narrative == TREAT_ONE + "\n(Compte du récit : 3 mouvements remis au rédacteur, 1 traité ici.)"
        assert motif.startswith("Acte II : 2 mouvements absents du récit sur 3 remis")
        assert motif.endswith("(#3560)")

    def test_the_exact_count_keeps_the_prose_byte_identical(self):
        narrative, motif = _apply(TREAT_ONE_COUNTED)

        assert narrative == TREAT_ONE_COUNTED
        assert "mouvements absents" not in motif
        assert motif.startswith("Acte II : 1 constat de couverture remis au rédacteur : ")


class TestWhatTheContractDoesNotState:
    def test_the_item_channel_states_no_count_until_its_measure_is_proven(self):
        """The untreated review item never reaches the reader's count line."""

        reading = _reading(TREAT_ONE_COUNTED)

        assert reading.items_total == 1
        assert reading.items_treated == 0
        assert reading.items_measured is False
        assert not reading.items_count_missing_or_wrong
        assert "constat" not in contract.render_count_line(reading)
        assert "non repris" not in _apply(TREAT_ONE)[1]
        # The auditor's motif names the channel and withholds the count.
        motif = _apply(TREAT_ONE_COUNTED)[1]
        assert "mesure non éprouvée sur ce canal — aucun compte énoncé" in motif
        assert "non repris" not in motif

    def test_the_unmeasured_item_channel_never_reddens_the_check(self):
        """Movements all counted, item untreated: the check passes."""

        assert contract.check_render_contract(_reading(TREAT_ONE_COUNTED)).band == "PASS"

    def test_the_motif_carries_counts_never_an_anchor(self):
        _, motif = _apply(TREAT_ONE)

        for word in ANCHOR_WORDS:
            assert word not in motif

    def test_a_second_differing_count_is_not_a_datum(self):
        prose = TREAT_ONE + "\n\n(2 mouvements non traités sur 3)\n(1 mouvement non traité sur 3)"

        assert _reading(prose).stated_movement_drops == 2


class TestTheTreatmentMeasure:
    def test_a_movement_named_by_its_theme_alone_counts_as_treated(self):
        prose = "Le récit s'arrête sur l'influence du camp rival."

        reading = _reading(prose)

        assert reading.untreated_movement_themes == (
            "Erreur de raisonnement",
            "Tricherie",
        )

    def test_a_unit_description_sharing_four_words_counts_as_treated(self):
        prose = "Deux voies seulement sont offertes à l'auditoire, dit l'orateur."

        reading = _reading(prose)

        assert reading.movements_treated == 1

    def test_three_shared_words_in_a_row_do_not_count_as_treated(self):
        """The window is four words, not two or three.

        The prose borrows « par sa personne » and « par ses idées » from the
        second unit and welds them with a word the unit does not use: its
        longest common run is three words. A narrower window reads the
        movement as treated.
        """
        prose = "L'orateur est jugé par sa personne et par ses idées."

        reading = _reading(prose)

        assert reading.movements_treated == 0
        assert "Influence" in reading.untreated_movement_themes

    def test_a_non_attack_movement_is_recognised_by_its_vocabulary(self):
        evidence = SimpleNamespace(
            movements=[SimpleNamespace(theme="Les soutiens qui tiennent", arguments=[])]
        )

        reading = contract.read_render_contract(
            "Ce qui tient le débat est nommé ici.", evidence, SimpleNamespace()
        )

        assert reading.movements_treated == 1
        assert reading.movements_count_missing_or_wrong is False


class TestTheLocalSeams:
    def test_accord_computes_the_plural_from_the_count(self):
        assert accord(1, "mouvement absent", "mouvements absents") == "1 mouvement absent"
        assert accord(2, "mouvement absent", "mouvements absents") == "2 mouvements absents"
        assert accord(0, "constat") == "0 constats"

    def test_the_verdict_passes_on_pass_and_warn_only(self):
        assert GateVerdict(band="PASS").passed
        assert GateVerdict(band="WARN").passed
        assert not GateVerdict(band="FAIL").passed
        merged = GateVerdict(band="PASS", reasons=["a"]).merge(
            GateVerdict(band="FAIL", reasons=["b"])
        )
        assert (merged.band, merged.reasons) == ("FAIL", ["a", "b"])

    def test_a_name_without_an_example_is_returned_unchanged(self):
        assert generic_fallacy_name("Ad hominem", "1.2.3") == "Ad hominem"
        assert generic_fallacy_name("") == ""

    def test_a_name_with_an_example_falls_back_to_the_example_stripped(self):
        """Taxonomy resolution is not vendored: the upstream last resort applies."""

        name = generic_fallacy_name("Appel à la peur « la France qui se lève tôt »", "1.2.3")

        assert name == "Appel à la peur"

    def test_the_consigne_teaches_the_fixed_counted_form(self):
        assert "« N mouvements non traités sur M »" in contract.MOVEMENT_COUNT_RULE


@pytest.mark.parametrize("count", [0, 1, 3])
def test_no_movements_means_nothing_to_count(count):
    evidence = SimpleNamespace(movements=_movements()[:count])

    reading = contract.read_render_contract("Le récit.", evidence, SimpleNamespace())

    assert reading.movements_total == count
    assert reading.movements_treated == 0
    assert reading.movements_count_missing_or_wrong is (count > 0)


# --- #3560, the count line's « sur M » (EPITA-IS de9e80da2) ---------------------
#
# Carried from the upstream witness ``test_render_contract_total_3560.py``, on
# its own data. One upstream case is not carried: the end-to-end one drives
# the Act II builder (``build_act2_narrative``), which is not vendored here.


def _total_evidence() -> SimpleNamespace:
    """Three movements a beat treats by its theme alone."""
    return SimpleNamespace(
        movements=[
            SimpleNamespace(theme="alpha", arguments=[]),
            SimpleNamespace(theme="beta", arguments=[]),
            SimpleNamespace(theme="gamma", arguments=[]),
        ]
    )


#: One review item no beat of these fixtures can treat.
_ONE_ITEM_STATE = {
    "coverage_review": {
        "status": "ok",
        "items": [{"quote": "one two three four", "offset": 0}],
    }
}


def _total_read(prose: str, state=None):
    return contract.read_render_contract(prose, _total_evidence(), state or {})


class TestTheStatedTotal:
    def test_the_reading_captures_the_stated_total_when_the_line_carries_one(self):
        reading = _total_read(
            "alpha. 2 mouvements non traités sur 9 ; 1 constat de couverture non "
            "repris sur 7",
            _ONE_ITEM_STATE,
        )
        assert reading.stated_movement_drops == 2
        assert reading.stated_movement_total == 9
        assert reading.stated_item_drops == 1
        assert reading.stated_item_total == 7

    def test_the_stated_total_stays_absent_when_the_line_carries_none(self):
        reading = _total_read("alpha. 2 mouvements non traités ; 1 constat de couverture.")
        assert reading.stated_movement_drops == 2
        assert reading.stated_movement_total is None
        assert reading.stated_item_total is None

    def test_n_and_m_come_from_the_same_line(self):
        reading = _total_read(
            "alpha. 2 mouvements non traités sur 9 (puis 1 mouvement non traité sur 3)"
        )
        assert (reading.stated_movement_drops, reading.stated_movement_total) == (2, 9)

    def test_a_right_count_over_a_wrong_total_fails_and_names_both_totals(self):
        reading = _total_read("alpha. 2 mouvements non traités sur 9")
        assert reading.movements_total == 3
        assert reading.movements_untreated == 2
        assert reading.stated_movement_drops == 2
        verdict = contract.check_render_contract(reading)
        assert verdict.band == "FAIL"
        assert verdict.reasons == ["total du rédacteur : 9, 3 mouvements remis (#3560)"]

    def test_a_wrong_total_fails_even_when_nothing_was_dropped(self):
        reading = _total_read("alpha beta gamma. 0 mouvement non traité sur 9")
        assert reading.movements_untreated == 0
        verdict = contract.check_render_contract(reading)
        assert verdict.band == "FAIL"
        assert verdict.reasons == ["total du rédacteur : 9, 3 mouvements remis (#3560)"]

    def test_a_wrong_count_and_a_wrong_total_name_each_defect(self):
        verdict = contract.check_render_contract(
            _total_read("alpha. 1 mouvement non traité sur 9")
        )
        assert verdict.band == "FAIL"
        assert verdict.reasons == [
            "2 mouvements absents du récit sur 3 remis, compte du rédacteur : 1 (#3560)",
            "total du rédacteur : 9, 3 mouvements remis (#3560)",
        ]

    @pytest.mark.parametrize("tail", ["", " sur 3"])
    def test_a_line_without_total_or_with_the_right_one_keeps_the_reading(self, tail):
        reading = _total_read("alpha. 2 mouvements non traités" + tail)
        assert contract.check_render_contract(reading).band == "PASS"
        assert contract.render_count_line(reading) == ""
        assert "total du rédacteur" not in contract.render_contract_motif(reading)

    def test_the_producer_states_the_true_total_beside_the_wrong_one(self):
        narrative, motif = contract.apply_render_contract(
            "alpha. 2 mouvements non traités sur 9", _total_evidence(), {}
        )
        assert narrative == (
            "alpha. 2 mouvements non traités sur 9\n"
            "(Compte du récit : 3 mouvements remis au rédacteur, 1 traité ici.)"
        )
        assert motif == "Acte II : total du rédacteur : 9 pour 3 mouvements remis (#3560)"

    def test_a_line_with_the_right_total_and_count_stays_byte_identical(self):
        narrative, motif = contract.apply_render_contract(
            "alpha. 2 mouvements non traités sur 3", _total_evidence(), {}
        )
        assert narrative == "alpha. 2 mouvements non traités sur 3"
        assert motif == ""

    def test_a_wrong_item_total_fails_the_verdict_and_is_recorded_not_told(self):
        reading = _total_read(
            "alpha beta gamma. 1 constat de couverture non repris sur 9", _ONE_ITEM_STATE
        )
        assert reading.items_measured is False
        assert (reading.items_total, reading.stated_item_drops, reading.stated_item_total) == (1, 1, 9)
        verdict = contract.check_render_contract(reading)
        assert verdict.band == "FAIL"
        assert verdict.reasons == [
            "total du rédacteur : 9, 1 constat de couverture remis (#3560)"
        ]
        assert contract.render_count_line(reading) == ""
        assert "total du rédacteur : 9 pour 1 constat de couverture remis" in (
            contract.render_contract_motif(reading)
        )

    def test_a_wrong_item_total_also_states_the_line_once_the_measure_is_proven(
        self, monkeypatch
    ):
        monkeypatch.setattr(contract, "COVERAGE_ITEM_MEASURE_PROVEN", True)
        reading = _total_read(
            "alpha beta gamma. 1 constat de couverture non repris sur 9", _ONE_ITEM_STATE
        )
        assert reading.items_measured is True
        assert contract.render_count_line(reading) == (
            "(Compte du récit : 1 constat de couverture remis au rédacteur, "
            "0 repris ici.)"
        )
