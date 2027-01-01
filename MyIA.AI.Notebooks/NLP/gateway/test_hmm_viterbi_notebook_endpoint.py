"""Tests du contrat HMM / Viterbi porte par NLP-03-HMM-Viterbi-Python.ipynb (tranche 5 de #35056).

Le carnet d'origine est maintenant la source de verite : le coeur et
l'endpoint sont extraits de ses cellules, puis executes tels quels dans un
espace de noms frais. Les 18 cas de l'ancien test du module de service sont
conserves ; trois cas de transport visent desormais le vrai code d'endpoint
du carnet au lieu de l'ancien carnet de service.
"""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
from typing import Any

import pytest

NOTEBOOK = Path(__file__).resolve().parents[1] / "NLP-03-HMM-Viterbi-Python.ipynb"
ENDPOINT_ANNOTATION = "# POST /nlp/viterbi"

# Modele meteo classique (celui du docstring de l'ancien coeur et du carnet).
WEATHER = {
    "states": ["EnSoleil", "Pluie"],
    "pi": [0.6, 0.4],
    "A": [[0.7, 0.3], [0.4, 0.6]],
    "B": {
        "EnSoleil": {"promenade": 0.7, "magasin": 0.4, "nettoyage": 0.1},
        "Pluie": {"promenade": 0.1, "magasin": 0.4, "nettoyage": 0.6},
    },
}


def weather(obs):
    """Copie du modele meteo avec la suite d'observations donnee."""
    p = dict(WEATHER)
    p["observations"] = obs
    return p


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
def service_runtime() -> tuple[dict[str, Any], str]:
    cells = _cells()
    endpoint_index, endpoint_source = _endpoint(cells)
    prep = [
        _source(cell)
        for cell in cells[:endpoint_index]
        if cell["cell_type"] == "code" and "def hmm_run(" in _source(cell)
    ]
    assert len(prep) == 1, "cellule qui porte le coeur hmm_run introuvable"
    namespace: dict[str, Any] = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(prep[0], namespace)
    return namespace, endpoint_source


def run(payload: Any, service_runtime) -> dict[str, Any]:
    return service_runtime[0]["hmm_run"](payload)


def _invoke_endpoint(endpoint_source: str, namespace: dict[str, Any], request: Any) -> dict[str, Any]:
    local = dict(namespace)
    local["REQUEST"] = request
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        exec(endpoint_source, local)
    return json.loads(buffer.getvalue().strip().splitlines()[-1])


# ------------------------------------------------------------------------ ok

def test_happy_path_status_ok(service_runtime):
    r = run(weather(["promenade", "magasin", "nettoyage"]), service_runtime)
    assert r["status"] == "ok"
    assert r["n_states"] == 2
    assert r["n_observations"] == 3


def test_path_length_matches_observations(service_runtime):
    r = run(weather(["promenade", "magasin", "nettoyage", "promenade"]), service_runtime)
    assert len(r["best_path"]) == 4


def test_path_uses_declared_states(service_runtime):
    r = run(weather(["promenade", "magasin", "nettoyage"]), service_runtime)
    assert all(s in WEATHER["states"] for s in r["best_path"])


def test_deterministic(service_runtime):
    a = run(weather(["promenade", "magasin", "nettoyage"]), service_runtime)
    b = run(weather(["promenade", "magasin", "nettoyage"]), service_runtime)
    assert a["best_path"] == b["best_path"]
    assert a["best_path_log_prob"] == b["best_path_log_prob"]


def test_forward_geq_viterbi(service_runtime):
    # P(observations) somme sur TOUS les chemins >= la meilleure trajectoire.
    r = run(weather(["promenade", "magasin", "nettoyage"]), service_runtime)
    assert r["observation_log_prob"] >= r["best_path_log_prob"] - 1e-9


def test_single_observation(service_runtime):
    r = run(weather(["promenade"]), service_runtime)
    assert r["status"] == "ok"
    assert len(r["best_path"]) == 1


def test_single_state_model(service_runtime):
    p = {
        "states": ["S"],
        "observations": ["x", "y", "z"],
        "pi": [1.0],
        "A": [[1.0]],
        "B": {"S": {"x": 0.5, "y": 0.3, "z": 0.2}},
    }
    r = run(p, service_runtime)
    assert r["status"] == "ok"
    assert r["best_path"] == ["S", "S", "S"]


def test_unknown_observation_symbol_is_floored_not_error(service_runtime):
    # 'tempeste' absent de B : le decodage reste defini (floor HMM_EPS), pas d'erreur.
    r = run(weather(["promenade", "tempeste", "nettoyage"]), service_runtime)
    assert r["status"] == "ok"
    assert len(r["best_path"]) == 3


def test_floor_value_is_pinned_to_hmm_eps(service_runtime):
    # HMM_EPS = 1e-9 : un symbole absent de B contribue log(1e-9), pas une
    # autre valeur du plancher (avec 1e-3, la log-probabilite differerait).
    import math

    p = {
        "states": ["S"],
        "observations": ["x", "tempeste"],
        "pi": [1.0],
        "A": [[1.0]],
        "B": {"S": {"x": 0.5}},
    }
    r = run(p, service_runtime)
    assert r["status"] == "ok"
    assert r["best_path"] == ["S", "S"]
    assert r["best_path_log_prob"] == pytest.approx(math.log(0.5) + math.log(1e-9))


def test_strongly_informative_model_picks_obvious_path(service_runtime):
    # Emissions quasi deterministes : le chemin optimal est evident.
    p = {
        "states": ["A", "B"],
        "observations": ["a", "a", "b", "b"],
        "pi": [0.5, 0.5],
        "A": [[0.9, 0.1], [0.1, 0.9]],
        "B": {
            "A": {"a": 0.95, "b": 0.05},
            "B": {"a": 0.05, "b": 0.95},
        },
    }
    r = run(p, service_runtime)
    assert r["best_path"] == ["A", "A", "B", "B"]


# -------------------------------------------------------------------- invalid

def test_missing_states_invalid(service_runtime):
    p = {k: v for k, v in weather(["x"]).items() if k != "states"}
    assert run(p, service_runtime)["status"] == "invalid"


def test_empty_observations_invalid(service_runtime):
    assert run(weather([]), service_runtime)["status"] == "invalid"


def test_pi_length_mismatch_invalid(service_runtime):
    p = weather(["x"])
    p["pi"] = [0.5, 0.5, 0.0]  # 3 valeurs pour 2 etats
    assert run(p, service_runtime)["status"] == "invalid"


def test_pi_sum_not_one_invalid(service_runtime):
    p = weather(["x"])
    p["pi"] = [0.6, 0.2]  # bonne longueur, somme 0.8
    assert run(p, service_runtime)["status"] == "invalid"


def test_transition_shape_mismatch_invalid(service_runtime):
    p = weather(["x"])
    p["A"] = [[0.7, 0.3, 0.0], [0.4, 0.6, 0.0]]  # 3 colonnes pour 2 etats
    assert run(p, service_runtime)["status"] == "invalid"


def test_negative_probability_invalid(service_runtime):
    p = weather(["x"])
    p["pi"] = [-0.6, 1.6]
    assert run(p, service_runtime)["status"] == "invalid"


def test_missing_emission_state_invalid(service_runtime):
    p = weather(["x"])
    p["B"] = {"EnSoleil": {"x": 1.0}}  # etat 'Pluie' manquant
    assert run(p, service_runtime)["status"] == "invalid"


def test_non_dict_payload_invalid(service_runtime):
    assert run(["pas", "un", "dict"], service_runtime)["status"] == "invalid"
    assert run(None, service_runtime)["status"] == "invalid"


def test_run_never_raises(service_runtime):
    for bad in [None, 42, "x", [], {"states": "x"}, {"states": 5}]:
        assert run(bad, service_runtime)["status"] in ("ok", "invalid", "error")


# ------------------------------------------------------------------- transport

def test_endpoint_cell_runs_the_real_service_code(service_runtime):
    namespace, endpoint_source = service_runtime
    result = _invoke_endpoint(endpoint_source, namespace, weather(["promenade", "magasin", "nettoyage"]))
    assert result["status"] == "ok"
    assert result["best_path"] == ["EnSoleil", "EnSoleil", "Pluie"]
    assert result["n_states"] == 2
    assert result["n_observations"] == 3


def test_endpoint_unwraps_gateway_envelope(service_runtime):
    namespace, endpoint_source = service_runtime
    envelope = json.dumps({"body": json.dumps(weather(["promenade", "magasin", "nettoyage"])), "args": {}, "path": {}, "headers": {}})
    result = _invoke_endpoint(endpoint_source, namespace, envelope)
    assert result["status"] == "ok"
    assert result["best_path"] == ["EnSoleil", "EnSoleil", "Pluie"]


def test_endpoint_rejects_invalid_http_payload(service_runtime):
    namespace, endpoint_source = service_runtime
    result = _invoke_endpoint(endpoint_source, namespace, "{pas du json")
    assert result["status"] == "invalid"
