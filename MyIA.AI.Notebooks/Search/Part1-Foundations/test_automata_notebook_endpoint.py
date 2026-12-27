"""Tests du contrat automates porté par Search-10 (tranche 7 de #35056).

Le carnet d'origine est maintenant la source de vérité : le cœur et l'endpoint
sont extraits de ses cellules annotées, puis exécutés tels quels dans un espace
de noms frais. Les 18 cas de l'ancien test_automata_core.py sont conservés ;
les deux tests de transport visent désormais le vrai code d'endpoint du carnet
au lieu du frontend FastAPI retiré.
"""
from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
from typing import Any

import pytest

NOTEBOOK = Path(__file__).with_name("Search-10-SymbolicAutomata-Python.ipynb")
ENDPOINT_ANNOTATION = "# POST /automata/run"

EVEN_A = {
    "states": ["q_even", "q_odd"],
    "input_symbols": ["a", "b"],
    "transitions": {
        "q_even": {"a": "q_odd", "b": "q_even"},
        "q_odd": {"a": "q_even", "b": "q_odd"},
    },
    "initial_state": "q_even",
    "final_states": ["q_even"],
}
ENDS_B = {
    "states": ["p0", "p1"],
    "input_symbols": ["a", "b"],
    "transitions": {
        "p0": {"a": "p0", "b": "p1"},
        "p1": {"a": "p0", "b": "p1"},
    },
    "initial_state": "p0",
    "final_states": ["p1"],
}


def _source(cell: dict[str, Any]) -> str:
    source = cell["source"]
    return "".join(source) if isinstance(source, list) else source


def _cells() -> list[dict[str, Any]]:
    return json.loads(NOTEBOOK.read_text(encoding="utf-8"))["cells"]


def _endpoint(cells: list[dict[str, Any]]) -> tuple[int, str]:
    found = []
    for index, cell in enumerate(cells):
        if cell["cell_type"] != "code":
            continue
        source = _source(cell)
        first = source.splitlines()[0].strip() if source.strip() else ""
        if first.startswith("# GET ") or first.startswith("# POST "):
            found.append((index, first, source))
    assert len(found) == 1, f"une seule annotation HTTP attendue, trouve: {found}"
    index, annotation, source = found[0]
    assert annotation == ENDPOINT_ANNOTATION
    return index, source


@pytest.fixture(scope="session")
def endpoint_runtime() -> tuple[dict[str, Any], str]:
    cells = _cells()
    endpoint_index, endpoint_source = _endpoint(cells)
    prep = [
        _source(cell)
        for cell in cells[:endpoint_index]
        if cell["cell_type"] == "code"
        and "def automata_run(" in _source(cell)
    ]
    assert len(prep) == 1, "cellule qui porte le coeur automata_run introuvable"
    namespace: dict[str, Any] = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(prep[0], "<Search-10-preparation>", "exec"), namespace)
    return namespace, endpoint_source


def _invoke(
    endpoint_runtime: tuple[dict[str, Any], str], request: Any
) -> tuple[dict[str, Any], list[str]]:
    base, source = endpoint_runtime
    namespace = dict(base)
    namespace["REQUEST"] = request
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        exec(compile(source, "<Search-10-endpoint>", "exec"), namespace)
    lines = [line for line in output.getvalue().splitlines() if line.strip()]
    assert lines, "l'endpoint n'a rien écrit sur stdout"
    return json.loads(lines[0]), lines


def test_payload_must_be_dict(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, "pas un objet JSON")
    assert response["status"] == "invalid"


def test_automaton_must_be_dict(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": "q_even", "word": "aa"})
    assert response["status"] == "invalid"


def test_automaton_missing_fields(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    spec = dict(EVEN_A)
    del spec["final_states"]
    response, _ = _invoke(endpoint_runtime, {"automaton": spec, "word": "aa"})
    assert response["status"] == "invalid"


def test_automaton_invalid_transition(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    spec = {
        "states": ["q_even", "q_odd"],
        "input_symbols": ["a", "b"],
        "transitions": {
            "q_even": {"a": "q_odd", "b": "q_ghost"},
            "q_odd": {"a": "q_even", "b": "q_odd"},
        },
        "initial_state": "q_even",
        "final_states": ["q_even"],
    }
    response, _ = _invoke(endpoint_runtime, {"automaton": spec, "word": "aa"})
    assert response["status"] == "invalid"


def test_unknown_op(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(
        endpoint_runtime, {"automaton": EVEN_A, "op": "minify", "word": "aa"}
    )
    assert response["status"] == "invalid"


def test_accepts_nominal_measured(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "word": "aa"})
    assert response["status"] == "ok"
    assert response["data"] == {"accepted": True, "trace": ["q_even", "q_odd", "q_even"]}


def test_accepts_rejected_word(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "word": "ab"})
    assert response["data"]["accepted"] is False
    assert response["data"]["trace"] == ["q_even", "q_odd", "q_odd"]


def test_accepts_empty_word(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "word": ""})
    assert response["data"] == {"accepted": True, "trace": ["q_even"]}


def test_word_must_be_string(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "word": 12})
    assert response["status"] == "invalid"


def test_word_outside_alphabet(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "word": "abc"})
    assert response["status"] == "invalid"


def test_complement_flips_verdict(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "complement"})
    complement = response["data"]["automaton"]
    replay, _ = _invoke(endpoint_runtime, {"automaton": complement, "word": "ab"})
    assert replay["data"]["accepted"] is True
    replay, _ = _invoke(endpoint_runtime, {"automaton": complement, "word": "aa"})
    assert replay["data"]["accepted"] is False


def test_union_nominal(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "union", "other": ENDS_B})
    result = response["data"]["automaton"]
    for word, expected in (("aa", True), ("ab", True), ("a", False)):
        replay, _ = _invoke(endpoint_runtime, {"automaton": result, "word": word})
        assert replay["data"]["accepted"] is expected


def test_intersection_nominal(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "intersection", "other": ENDS_B})
    result = response["data"]["automaton"]
    for word, expected in (("aab", True), ("aa", False), ("ab", False)):
        replay, _ = _invoke(endpoint_runtime, {"automaton": result, "word": word})
        assert replay["data"]["accepted"] is expected


def test_serialize_roundtrip_after_state_rename(
    endpoint_runtime: tuple[dict[str, Any], str]
) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "complement"})
    serialized = response["data"]["automaton"]
    assert isinstance(serialized["states"][0], str)
    response, _ = _invoke(endpoint_runtime, {"automaton": serialized, "op": "complement"})
    replay, _ = _invoke(endpoint_runtime, {"automaton": response["data"]["automaton"], "word": "aa"})
    assert replay["data"]["accepted"] is True


def test_binary_op_alphabet_mismatch(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    other = {
        "states": ["p0", "p1"],
        "input_symbols": ["0", "1"],
        "transitions": {"p0": {"0": "p0", "1": "p1"}, "p1": {"0": "p0", "1": "p1"}},
        "initial_state": "p0",
        "final_states": ["p1"],
    }
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "union", "other": other})
    assert response["status"] == "invalid"


def test_binary_op_missing_other(endpoint_runtime: tuple[dict[str, Any], str]) -> None:
    response, _ = _invoke(endpoint_runtime, {"automaton": EVEN_A, "op": "union"})
    assert response["status"] == "invalid"


def test_endpoint_cell_runs_the_real_service_code(
    endpoint_runtime: tuple[dict[str, Any], str]
) -> None:
    response, lines = _invoke(endpoint_runtime, json.dumps({"automaton": EVEN_A, "word": "aa"}))
    assert response["status"] == "ok"
    assert response["data"]["accepted"] is True
    assert response["data"]["trace"] == ["q_even", "q_odd", "q_even"]
    assert len(lines) == 1


def test_endpoint_rejects_invalid_http_payload(
    endpoint_runtime: tuple[dict[str, Any], str]
) -> None:
    response, _ = _invoke(endpoint_runtime, json.dumps({"automaton": EVEN_A, "word": "abc"}))
    assert response["status"] == "invalid"
    assert response["error"].startswith("entrée invalide")


def test_endpoint_unwraps_gateway_envelope(
    endpoint_runtime: tuple[dict[str, Any], str]
) -> None:
    # Forme reelle injectee par Kernel Gateway notebook-http : chaine JSON
    # d'enveloppe {"body": <corps brut>, "args": {}, "path": {}, "headers": {}}.
    envelope = json.dumps(
        {"body": {"automaton": EVEN_A, "word": "aa"}, "args": {}, "path": {},
         "headers": {"Content-Type": "application/json"}}
    )
    response, _ = _invoke(endpoint_runtime, envelope)
    assert response["status"] == "ok"
    assert response["data"] == {"accepted": True, "trace": ["q_even", "q_odd", "q_even"]}
