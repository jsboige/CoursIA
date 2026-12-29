"""Tests du contrat MDP porte par RL-05 (tranche 4 de #35056).

Le carnet d'origine est maintenant la source de verite : le coeur et les
endpoints sont extraits de ses cellules annotees, puis executes tels quels
dans un espace de noms frais. Tous les cas des deux anciens fichiers de
tests (`test_mdp_value_iteration_core.py`, `test_mdp_policy_iteration_core.py`)
sont conserves ; les tests de transport visent desormais le vrai code
d'endpoint du carnet, au lieu des modules retires.
"""
from __future__ import annotations

import contextlib
import copy
import io
import json
from pathlib import Path
from typing import Any

import pytest

NOTEBOOK = (
    Path(__file__).resolve().parent.parent
    / "RL-05-MDP-Programmation-Dynamique-Q-Learning-Python.ipynb"
)
ENDPOINT_ANNOTATIONS = {"# POST /rl/mdp-value-iteration", "# POST /rl/mdp-policy-iteration"}


def _source(cell: dict[str, Any]) -> str:
    source = cell["source"]
    return "".join(source) if isinstance(source, list) else source


def _cells() -> list[dict[str, Any]]:
    return json.loads(NOTEBOOK.read_text(encoding="utf-8"))["cells"]


def _http_cells(cells: list[dict[str, Any]]) -> dict[str, tuple[int, str]]:
    found: dict[str, tuple[int, str]] = {}
    for index, cell in enumerate(cells):
        if cell["cell_type"] != "code":
            continue
        source = _source(cell)
        first = source.splitlines()[0].strip() if source.strip() else ""
        if first.startswith("# GET ") or first.startswith("# POST "):
            found[first] = (index, source)
    return found


@pytest.fixture(scope="session")
def service_runtime() -> tuple[dict[str, Any], dict[str, str]]:
    cells = _cells()
    http = _http_cells(cells)
    assert set(http) == ENDPOINT_ANNOTATIONS, f"endpoints attendus {ENDPOINT_ANNOTATIONS}, trouves {set(http)}"
    core_index = min(index for index, _ in http.values())
    prep = [
        _source(cell)
        for cell in cells[:core_index]
        if cell["cell_type"] == "code" and "def run_value_iteration(" in _source(cell)
    ]
    assert len(prep) == 1, "cellule qui porte le coeur run_value_iteration introuvable"
    namespace: dict[str, Any] = {}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(compile(prep[0], "<RL-05-preparation>", "exec"), namespace)
    endpoints = {annotation: source for annotation, (_, source) in http.items()}
    return namespace, endpoints


@pytest.fixture(scope="session")
def run_vi(service_runtime: tuple[dict[str, Any], dict[str, str]]):
    return service_runtime[0]["run_value_iteration"]


@pytest.fixture(scope="session")
def run_pi(service_runtime: tuple[dict[str, Any], dict[str, str]]):
    return service_runtime[0]["run_policy_iteration"]


# --- MDP minimal a main : politique et valeurs optimales connues ------------
# Dans B, "goB" reste et rapporte +10 a chaque pas : V*(B) = 10 / (1 - 0.9) = 100.
# Dans A, "goB" amene en B : V*(A) = 0.9 * V*(B) = 90. Politique optimale : goB partout.
TINY = {
    "states": ["A", "B"],
    "actions": ["goA", "goB"],
    "T": {
        "A": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
        "B": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
    },
    "R": {
        "A": {"goA": 0.0, "goB": 0.0},
        "B": {"goA": 0.0, "goB": 10.0},
    },
    "gamma": 0.9,
}


def build_gridworld():
    """Variante du gridworld 4x3 d'AIMA : deux obstacles et deux terminaux."""
    cols, rows = 4, 3
    obstacles = {(1, 1), (1, 3)}
    terminal_reward = {(0, 3): 1.0, (2, 0): -1.0}
    step_cost = -0.04
    cells = [(r, c) for r in range(rows) for c in range(cols) if (r, c) not in obstacles]
    states = [f"{r},{c}" for (r, c) in cells]
    actions = ["N", "S", "E", "W"]
    delta = {"N": (-1, 0), "S": (1, 0), "E": (0, 1), "W": (0, -1)}

    def in_bounds(r, c):
        return 0 <= r < rows and 0 <= c < cols

    def is_obs(r, c):
        return (r, c) in obstacles

    T: dict = {}
    R: dict = {}
    for (r, c) in cells:
        T[f"{r},{c}"] = {}
        R[f"{r},{c}"] = {}
        for a in actions:
            if (r, c) in terminal_reward:
                T[f"{r},{c}"][a] = {f"{r},{c}": 1.0}
                R[f"{r},{c}"][a] = 0.0
                continue
            dr, dc = delta[a]
            nr, nc = r + dr, c + dc
            if not in_bounds(nr, nc) or is_obs(nr, nc):
                nr, nc = r, c
            perps = [(-1, 0), (1, 0)] if a in ("N", "S") else [(0, -1), (0, 1)]
            outcomes: dict[str, float] = {}

            def add(rr, cc, p):
                if not in_bounds(rr, cc) or is_obs(rr, cc):
                    rr, cc = r, c
                key = f"{rr},{cc}"
                outcomes[key] = outcomes.get(key, 0.0) + p

            add(nr, nc, 0.8)
            add(r + perps[0][0], c + perps[0][1], 0.1)
            add(r + perps[1][0], c + perps[1][1], 0.1)
            T[f"{r},{c}"][a] = outcomes
            R[f"{r},{c}"][a] = sum(
                probability * terminal_reward.get(tuple(map(int, state.split(","))), step_cost)
                for state, probability in outcomes.items()
            )
    return states, actions, T, R


def _gridworld_payload():
    states, actions, T, R = build_gridworld()
    return {"states": states, "actions": actions, "T": T, "R": R, "gamma": 0.9}


# --- Iteration de la valeur (anciens test_mdp_value_iteration_core.py) ------


@pytest.mark.parametrize("invalid", [float("nan"), float("inf"), float("-inf"), 10**400])
@pytest.mark.parametrize("field", ["T", "R"])
def test_vi_unsupported_numeric_values_rejected(invalid: float | int, field: str, run_vi) -> None:
    payload = copy.deepcopy(TINY)
    if field == "T":
        payload["T"]["A"]["goA"]["A"] = invalid
    else:
        payload["R"]["A"]["goA"] = invalid
    assert run_vi(payload)["status"] == "invalid"


def test_vi_valid_contract_ok(run_vi):
    out = run_vi(TINY)
    assert out["status"] == "ok"
    assert set(out) >= {"status", "policy", "value", "iterations", "converged", "n_states"}
    assert out["n_states"] == 2


def test_vi_optimal_policy_tiny(run_vi):
    assert run_vi(TINY)["policy"] == {"A": "goB", "B": "goB"}


def test_vi_optimal_value_tiny(run_vi):
    out = run_vi(TINY)
    assert out["value"]["B"] == pytest.approx(100.0, abs=1e-3)
    assert out["value"]["A"] == pytest.approx(90.0, abs=1e-3)


def test_vi_converged_before_cap(run_vi):
    out = run_vi({**TINY, "max_iterations": 1000})
    assert out["converged"] is True
    assert out["iterations"] < 1000


def test_vi_determinism(run_vi):
    a = run_vi(TINY)
    b = run_vi(TINY)
    assert a["policy"] == b["policy"]
    assert a["value"] == b["value"]
    assert a["iterations"] == b["iterations"]


def test_vi_greedy_policy_is_argmax_of_value(run_vi):
    out = run_vi(TINY)
    states, actions, T, R = TINY["states"], TINY["actions"], TINY["T"], TINY["R"]
    gamma = TINY["gamma"]
    V = out["value"]
    for s in states:
        best = max(
            actions,
            key=lambda a: R[s][a] + gamma * sum(T[s][a].get(sp, 0.0) * V[sp] for sp in states),
        )
        assert out["policy"][s] == best


def test_vi_non_dict_payload_invalid(run_vi):
    out = run_vi("pas un dict")
    assert out["status"] == "invalid"
    assert "error" in out


def test_vi_empty_states_invalid(run_vi):
    assert run_vi({**TINY, "states": []})["status"] == "invalid"


def test_vi_duplicate_states_invalid(run_vi):
    assert run_vi({**TINY, "states": ["A", "A"]})["status"] == "invalid"


def test_vi_missing_reward_action_invalid(run_vi):
    R = {"A": {"goA": 0.0}, "B": {"goA": 0.0, "goB": 10.0}}
    assert run_vi({**TINY, "R": R})["status"] == "invalid"


def test_vi_transition_not_normalized_invalid(run_vi):
    T = {
        "A": {"goA": {"A": 0.5}, "goB": {"B": 1.0}},
        "B": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
    }
    out = run_vi({**TINY, "T": T})
    assert out["status"] == "invalid"
    assert "somme" in out["error"]


def test_vi_negative_transition_invalid(run_vi):
    T = {
        "A": {"goA": {"A": 1.1}, "goB": {"B": 1.0}},
        "B": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
    }
    assert run_vi({**TINY, "T": T})["status"] == "invalid"


@pytest.mark.parametrize("gamma", [1.0, -0.1, 1.5])
def test_vi_gamma_out_of_range_invalid(gamma, run_vi):
    out = run_vi({**TINY, "gamma": gamma})
    assert out["status"] == "invalid"
    assert "gamma" in out["error"]


def test_vi_missing_transition_state_invalid(run_vi):
    T = {"A": {"goA": {"A": 1.0}, "goB": {"B": 1.0}}}  # B manquant
    assert run_vi({**TINY, "T": T})["status"] == "invalid"


def test_vi_gridworld_converges(run_vi):
    out = run_vi(_gridworld_payload())
    assert out["status"] == "ok"
    assert out["converged"] is True
    assert out["n_states"] == 10


def test_vi_gridworld_terminal_extremes(run_vi):
    out = run_vi(_gridworld_payload())
    _, actions, T, R = build_gridworld()
    values = out["value"]
    for terminal in ("0,3", "2,0"):
        assert values[terminal] == 0.0
        for action in actions:
            assert T[terminal][action] == {terminal: 1.0}
            assert R[terminal][action] == 0.0
    assert values["0,2"] > values["2,1"]


# --- Iteration de la politique (anciens test_mdp_policy_iteration_core.py) --


def test_pi_stable_policy_requires_converged_evaluation(run_pi) -> None:
    payload = {
        "states": ["s"], "actions": ["a"],
        "T": {"s": {"a": {"s": 1.0}}},
        "R": {"s": {"a": 1.0}}, "gamma": 0.9,
        "theta": 1e-6, "max_iterations": 1,
    }
    out = run_pi(payload)
    assert out["value"]["s"] == 1.0
    assert out["converged"] is False


def test_pi_final_changed_policy_gets_bounded_evaluation(run_pi) -> None:
    payload = {
        "states": ["s"], "actions": ["a", "b"],
        "T": {"s": {"a": {"s": 1.0}, "b": {"s": 1.0}}},
        "R": {"s": {"a": 0.0, "b": 1.0}}, "gamma": 0.9,
        "theta": 1e-6, "max_iterations": 1,
    }
    out = run_pi(payload)
    assert out["policy"] == {"s": "b"}
    assert out["value"]["s"] == 1.0
    assert out["converged"] is False


@pytest.mark.parametrize("invalid", [float("nan"), float("inf"), float("-inf"), 10**400])
@pytest.mark.parametrize("field", ["T", "R"])
def test_pi_unsupported_numeric_values_rejected(invalid: float | int, field: str, run_pi) -> None:
    payload = copy.deepcopy(TINY)
    if field == "T":
        payload["T"]["A"]["goA"]["A"] = invalid
    else:
        payload["R"]["A"]["goA"] = invalid
    assert run_pi(payload)["status"] == "invalid"


def test_pi_valid_contract_ok(run_pi):
    out = run_pi(TINY)
    assert out["status"] == "ok"
    assert set(out) >= {"status", "policy", "value", "improvement_steps", "converged", "n_states"}
    assert out["n_states"] == 2


def test_pi_optimal_policy_tiny(run_pi):
    assert run_pi(TINY)["policy"] == {"A": "goB", "B": "goB"}


def test_pi_optimal_value_tiny(run_pi):
    out = run_pi(TINY)
    assert out["value"]["B"] == pytest.approx(100.0, abs=1e-3)
    assert out["value"]["A"] == pytest.approx(90.0, abs=1e-3)


def test_pi_converged_before_cap(run_pi):
    out = run_pi({**TINY, "max_iterations": 100})
    assert out["converged"] is True
    assert out["improvement_steps"] < 100


def test_pi_determinism(run_pi):
    a = run_pi(TINY)
    b = run_pi(TINY)
    assert a["policy"] == b["policy"]
    assert a["value"] == b["value"]


# --- Croisement avec l'iteration de la valeur -------------------------------


def test_agrees_with_value_iteration_on_tiny(run_vi, run_pi):
    pi = run_pi(TINY)
    vi = run_vi(TINY)
    assert pi["policy"] == vi["policy"]
    for s in TINY["states"]:
        assert pi["value"][s] == pytest.approx(vi["value"][s], abs=1e-3)


def test_agrees_with_value_iteration_on_gridworld(run_vi, run_pi):
    payload = _gridworld_payload()
    pi = run_pi(payload)
    vi = run_vi(payload)
    assert pi["policy"] == vi["policy"]
    for s in payload["states"]:
        assert pi["value"][s] == pytest.approx(vi["value"][s], abs=1e-3)


def test_policy_iteration_fewer_steps_than_value_backups(run_vi, run_pi):
    """Compare les compteurs sur cet exemple, sans comparer les coûts de calcul."""
    payload = _gridworld_payload()
    pi = run_pi(payload)
    vi = run_vi(payload)
    assert pi["improvement_steps"] < vi["iterations"]


# --- Entrées hors contrat (politique) ---------------------------------------


def test_pi_non_dict_payload_invalid(run_pi):
    assert run_pi("pas un dict")["status"] == "invalid"


def test_pi_empty_states_invalid(run_pi):
    assert run_pi({**TINY, "states": []})["status"] == "invalid"


def test_pi_duplicate_states_invalid(run_pi):
    assert run_pi({**TINY, "states": ["A", "A"]})["status"] == "invalid"


def test_pi_missing_reward_action_invalid(run_pi):
    R = {"A": {"goA": 0.0}, "B": {"goA": 0.0, "goB": 10.0}}
    assert run_pi({**TINY, "R": R})["status"] == "invalid"


def test_pi_transition_not_normalized_invalid(run_pi):
    T = {
        "A": {"goA": {"A": 0.5}, "goB": {"B": 1.0}},
        "B": {"goA": {"A": 1.0}, "goB": {"B": 1.0}},
    }
    out = run_pi({**TINY, "T": T})
    assert out["status"] == "invalid"
    assert "somme" in out["error"]


@pytest.mark.parametrize("gamma", [1.0, -0.1])
def test_pi_gamma_out_of_range_invalid(gamma, run_pi):
    assert run_pi({**TINY, "gamma": gamma})["status"] == "invalid"


def test_pi_gridworld_converges_and_extremes(run_pi):
    out = run_pi(_gridworld_payload())
    _, actions, T, R = build_gridworld()
    assert out["status"] == "ok"
    assert out["converged"] is True
    for terminal in ("0,3", "2,0"):
        assert out["value"][terminal] == 0.0
        for action in actions:
            assert T[terminal][action] == {terminal: 1.0}
            assert R[terminal][action] == 0.0
    assert out["value"]["0,2"] > out["value"]["2,1"]


# --- Transport : les vraies cellules d'endpoint du carnet -------------------


def _invoke(
    service_runtime: tuple[dict[str, Any], dict[str, str]], annotation: str, request: Any
) -> dict[str, Any]:
    base, endpoints = service_runtime
    namespace = dict(base)
    namespace["REQUEST"] = request
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        exec(compile(endpoints[annotation], f"<RL-05-endpoint-{annotation}>", "exec"), namespace)
    lines = [line for line in output.getvalue().splitlines() if line.strip()]
    assert lines, "l'endpoint n'a rien écrit sur stdout"
    return json.loads(lines[0])


def test_endpoint_vi_envelope_nominal(service_runtime) -> None:
    response = _invoke(
        service_runtime,
        "# POST /rl/mdp-value-iteration",
        {"body": json.dumps(TINY), "args": {}, "path": {}, "headers": {}},
    )
    assert response["status"] == "ok"
    assert response["policy"] == {"A": "goB", "B": "goB"}
    assert response["value"]["B"] == pytest.approx(100.0, abs=1e-3)


def test_endpoint_pi_envelope_nominal(service_runtime) -> None:
    response = _invoke(
        service_runtime,
        "# POST /rl/mdp-policy-iteration",
        {"body": json.dumps(TINY), "args": {}, "path": {}, "headers": {}},
    )
    assert response["status"] == "ok"
    assert response["policy"] == {"A": "goB", "B": "goB"}
    assert response["value"]["B"] == pytest.approx(100.0, abs=1e-3)


def test_endpoint_vi_raw_dict_body(service_runtime) -> None:
    response = _invoke(service_runtime, "# POST /rl/mdp-value-iteration", dict(TINY))
    assert response["status"] == "ok"
    assert response["converged"] is True


def test_endpoint_pi_raw_dict_body(service_runtime) -> None:
    response = _invoke(service_runtime, "# POST /rl/mdp-policy-iteration", dict(TINY))
    assert response["status"] == "ok"
    assert response["converged"] is True


def test_endpoint_vi_invalid_body_is_not_an_exception(service_runtime) -> None:
    response = _invoke(service_runtime, "# POST /rl/mdp-value-iteration", "pas un objet JSON")
    assert response["status"] == "invalid"
    assert "error" in response


def test_endpoint_pi_invalid_body_is_not_an_exception(service_runtime) -> None:
    response = _invoke(service_runtime, "# POST /rl/mdp-policy-iteration", "pas un objet JSON")
    assert response["status"] == "invalid"
    assert "error" in response


def test_endpoint_vi_invalid_mdp(service_runtime) -> None:
    bad = copy.deepcopy(TINY)
    bad["gamma"] = 1.0
    response = _invoke(service_runtime, "# POST /rl/mdp-value-iteration", bad)
    assert response["status"] == "invalid"
    assert "gamma" in response["error"]


def test_endpoint_pi_invalid_mdp(service_runtime) -> None:
    bad = copy.deepcopy(TINY)
    bad["gamma"] = 1.0
    response = _invoke(service_runtime, "# POST /rl/mdp-policy-iteration", bad)
    assert response["status"] == "invalid"
    assert "gamma" in response["error"]
