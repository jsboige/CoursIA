# -*- coding: utf-8 -*-
"""Tests du service CFR OpenSpiel porte par le carnet phare (tranche 3 de #35056).

Le service n'a plus de module dedie : le coeur (``solve_cfr``) et la cellule
annotee ``# POST /gametheory/cfr`` vivent dans
``../GameTheory-13-ImperfectInfo-CFR-Python.ipynb``, section 11. Ces tests
verifient les trois parties du contrat :

1. **Structure** : le carnet porte exactement une annotation HTTP, et la
   cellule de coeur qui la precede definit ``solve_cfr`` dans le carnet
   (aucun import de ``openspiel_cfr_core``) ;
2. **Coeur** : les cas de ``test_openspiel_cfr_core.py`` (module retire)
   sont rejoues contre les fonctions extraites du carnet ;
3. **Endpoint** : cette cellule, executee telle quelle avec les formes de
   ``REQUEST`` que Kernel Gateway injecte (chaine JSON, dict, absence),
   rend le JSON attendu.

Aucun reseau, aucun service : les cellules sont executees dans un espace de
noms neuf, exactement comme le kernel les executerait apres le seed.

Cable dans ``.github/workflows/scripts-tests.yml``.
"""
from __future__ import annotations

import io
import json
import os
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import pytest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

GATEWAY_DIR = Path(__file__).resolve().parent
NOTEBOOK = (GATEWAY_DIR / ".." / "GameTheory-13-ImperfectInfo-CFR-Python.ipynb").resolve()

ANNOTATION = "# POST /gametheory/cfr"


def load_cells():
    """Cellules du carnet phare, dans l'ordre."""
    with NOTEBOOK.open(encoding="utf-8") as handle:
        return json.load(handle)["cells"]


def source_of(cell):
    return "".join(cell["source"])


def endpoint_indices(cells):
    """Indices des cellules dont la PREMIERE ligne est une annotation HTTP.

    C'est la regle exacte de Kernel Gateway en mode ``notebook-http`` : une
    annotation ailleurs qu'en premiere ligne n'enregistre aucune ressource.
    """
    found = []
    for index, cell in enumerate(cells):
        if cell["cell_type"] != "code":
            continue
        first = source_of(cell).splitlines()[0].strip() if source_of(cell).strip() else ""
        if first.startswith("# GET ") or first.startswith("# POST "):
            found.append((index, first))
    return found


def core_cell_source(cells, endpoint_index):
    """Source de la cellule de coeur : celle qui precede l'endpoint et qui
    definit ``solve_cfr`` dans le carnet."""
    for cell in cells[:endpoint_index]:
        if cell["cell_type"] == "code" and "def solve_cfr(" in source_of(cell):
            return source_of(cell)
    raise AssertionError("cellule de coeur introuvable avant l'endpoint")


class TestEndpointStructure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cells = load_cells()

    def test_flagship_notebook_exists(self):
        self.assertTrue(NOTEBOOK.is_file(), NOTEBOOK)

    def test_exactly_one_http_annotation_and_it_is_the_cfr_endpoint(self):
        annotations = endpoint_indices(self.cells)
        self.assertEqual(
            [first for _, first in annotations],
            [ANNOTATION],
            "le carnet phare doit porter exactement une annotation HTTP : %s"
            % (annotations,),
        )

    def test_core_lives_in_the_notebook_before_the_endpoint(self):
        """Le coeur est defini dans le carnet, pas importe d'un module."""
        index = endpoint_indices(self.cells)[0][0]
        core = core_cell_source(self.cells, index)
        self.assertIn("def solve_cfr(", core)
        self.assertNotIn("from openspiel_cfr_core import", core)
        self.assertNotIn("import openspiel_cfr_core", core)

    def test_no_module_core_remains(self):
        """Le module retire par la tranche 3 ne doit pas revenir."""
        self.assertFalse((GATEWAY_DIR / "openspiel_cfr_core.py").exists())
        self.assertFalse((GATEWAY_DIR / "openspiel-cfr-service.ipynb").exists())


def _exec_core():
    """Espace de noms neuf charge avec la cellule de coeur du carnet."""
    cells = load_cells()
    index = endpoint_indices(cells)[0][0]
    namespace = {}
    with redirect_stdout(io.StringIO()):
        exec(compile(core_cell_source(cells, index), "<coeur>", "exec"), namespace)
    return namespace


@pytest.fixture(scope="module")
def core():
    ns = _exec_core()
    return ns["solve_cfr"], ns["DEFAULT_ITERATIONS"], ns["MAX_ITERATIONS"]


def test_kuhn_convergence(core):
    solve_cfr, _default, _max = core
    result = solve_cfr("kuhn_poker", 300)
    assert result["status"] == "ok"
    assert result["exploitability"] < 0.05
    # nash_conv = somme des regrets = 2 x exploitability (jeu a somme nulle,
    # 2 joueurs) ; les deux valeurs sont arrondies a 1e-6.
    assert result["nash_conv"] == pytest.approx(2 * result["exploitability"], abs=2e-6)
    assert result["policy"], "la strategie moyenne ne doit pas etre vide"


def test_more_iterations_improve_convergence(core):
    solve_cfr, _default, _max = core
    low = solve_cfr("kuhn_poker", 20)
    high = solve_cfr("kuhn_poker", 500)
    assert high["exploitability"] < low["exploitability"]


def test_policy_probabilities_sum_to_one(core):
    solve_cfr, _default, _max = core
    result = solve_cfr("kuhn_poker", 100)
    for infoset, actions in result["policy"].items():
        assert actions, infoset
        assert sum(actions.values()) == pytest.approx(1.0, abs=1e-4)


def test_deterministic(core):
    solve_cfr, _default, _max = core
    assert solve_cfr("kuhn_poker", 50) == solve_cfr("kuhn_poker", 50)


def test_matrix_rps_via_transform(core):
    solve_cfr, _default, _max = core
    result = solve_cfr("matrix_rps", 300)
    assert result["status"] == "ok"
    assert result["exploitability"] < 0.01


def test_leduc_runs(core):
    solve_cfr, _default, _max = core
    result = solve_cfr("leduc_poker", 50)
    assert result["status"] == "ok"
    assert len(result["policy"]) > 100


def test_default_iterations(core):
    solve_cfr, default, _max = core
    assert solve_cfr("kuhn_poker")["iterations"] == default


@pytest.mark.parametrize("game", ["poker", "", None, 42, "KUHN_POKER"])
def test_invalid_game(core, game):
    solve_cfr, _default, _max = core
    result = solve_cfr(game, 10)
    assert result["status"] == "invalid"
    assert "error" in result


@pytest.mark.parametrize(
    "iterations", [0, -1, 5001, 10.5, "100", True]
)
def test_invalid_iterations(core, iterations):
    solve_cfr, _default, _max = core
    result = solve_cfr("kuhn_poker", iterations)
    assert result["status"] == "invalid"
    assert "error" in result


class TestEndpointBehaviour(unittest.TestCase):
    """Execute reellement les cellules du carnet, sans reseau ni service."""

    @classmethod
    def setUpClass(cls):
        cells = load_cells()
        index = endpoint_indices(cells)[0][0]
        cls.endpoint_source = source_of(cells[index])
        cls.namespace = _exec_core()

    def run_endpoint(self, request):
        namespace = dict(self.namespace)
        namespace["REQUEST"] = request
        buffer = io.StringIO()
        with redirect_stdout(buffer):
            exec(compile(self.endpoint_source, "<endpoint>", "exec"), namespace)
        lines = [line for line in buffer.getvalue().splitlines() if line.strip()]
        self.assertTrue(lines, "l'endpoint n'a rien ecrit sur la sortie standard")
        return json.loads(lines[0]), lines

    def test_local_mode_runs_the_demo(self):
        """Hors gateway (REQUEST absent), la cellule sert de demonstration."""
        response, lines = self.run_endpoint(None)
        self.assertEqual(response["status"], "ok", response)
        self.assertEqual(response["game"], "kuhn_poker")
        self.assertEqual(response["iterations"], 300)
        self.assertLess(response["exploitability"], 0.01)
        self.assertTrue(
            any("Verification locale" in line for line in lines),
            "le mode local doit confronter la mesure a la borne de la section 6",
        )

    def test_gateway_json_string_form(self):
        """Forme mesuree sur gateway 3.x : REQUEST est une chaine JSON."""
        response, _ = self.run_endpoint(
            json.dumps({"body": {"game": "kuhn_poker", "iterations": 100}})
        )
        self.assertEqual(response["status"], "ok", response)
        self.assertEqual(response["iterations"], 100)

    def test_gateway_dict_form(self):
        """Les versions qui injectent un dict direct restent acceptees."""
        response, _ = self.run_endpoint({"body": {"game": "kuhn_poker", "iterations": 100}})
        self.assertEqual(response["status"], "ok", response)

    def test_invalid_game_is_reported_not_swallowed(self):
        response, _ = self.run_endpoint({"body": {"game": "poker", "iterations": 10}})
        self.assertEqual(response["status"], "invalid", response)
        self.assertIn("error", response)


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v", "-p", "no:cacheprovider"]))
