"""Témoins de provenance éditoriale du portage EPITA."""

import sys
from pathlib import Path
from types import SimpleNamespace

SERIES = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis"
sys.path.insert(0, str(SERIES))

from argumentation_lib._editorial_frame import editorial_span_for  # noqa: E402
from argumentation_lib._fallacy_attribution import (  # noqa: E402
    author_pair_on_document,
    move_author_disagreement,
    move_author_on_frame,
    unit_editorial_note,
)


def state_for(raw, text, author="speaker"):
    return SimpleNamespace(
        raw_text=raw,
        identified_arguments={"u": text},
        argument_provenance={"u": {"offset": raw.index(text), "move_author": author}},
    )


def test_cadre_mesure_par_le_vrai_chemin_et_hors_note():
    text = "Une proposition"
    state = state_for("Avant [Note de traduction : Une proposition] puis après", text)
    entry = {"target_argument_id": "u", "move_author": "speaker"}
    assert unit_editorial_note(state, "u") is True
    assert author_pair_on_document(state, entry) == ("editorial", "")
    state = state_for("Une proposition [Note de traduction suffisamment longue]", text, "reported")
    entry["move_author"] = "editorial"
    assert unit_editorial_note(state, "u") is False
    assert author_pair_on_document(state, entry) == ("reported", "")


def test_cadre_non_mesure_et_refus_sans_provenance():
    state = SimpleNamespace()
    entry = {"target_argument_id": "u", "move_author": "editorial"}
    assert unit_editorial_note(state, "u") is None
    assert author_pair_on_document(state, entry) == ("editorial", "")
    author, label, refusal = move_author_on_frame("editorial", "note", "", False)
    assert (author, label) == ("", "")
    assert refusal


def test_notes_imbriquees_et_notation_courte():
    raw = "[Note extérieure longue [Note intérieure suffisamment longue] fin]"
    start = raw.index("intérieure")
    span = editorial_span_for(raw, start, start + len("intérieure"))
    assert raw[slice(*span)] == "[Note intérieure suffisamment longue]"
    assert editorial_span_for("[x]", 1, 2) is None


def test_desaccord_exige_deux_auteurs_reconnus():
    assert move_author_disagreement("reported", "speaker") == ("speaker", "reported")
    assert move_author_disagreement("reported", "reported") is None
    assert move_author_disagreement("reported", "") is None
    assert move_author_disagreement("inconnu", "speaker") is None
