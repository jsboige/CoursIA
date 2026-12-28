# -*- coding: utf-8 -*-
"""Tests du service Z3 Sudoku porte par le carnet phare (tranche 2 de #35056).

Le service n'a plus de module dedie : le coeur (``parse_puzzle``,
``solve_grid``, ``solve_request``) et la cellule annotee
``# POST /sudoku/solve`` vivent dans ``../Z3-02-Sudoku-Python.ipynb``,
section 4. Ces tests verifient les trois parties du contrat :

1. **Structure** : le carnet porte exactement une annotation HTTP, et la
   cellule de coeur qui la precede definit ``solve_request`` dans le carnet
   (aucun import de ``z3_sudoku_core``) ;
2. **Coeur** : les cas de ``test_z3_sudoku_core.py`` (module retire) sont
   rejoues contre les fonctions extraites du carnet ;
3. **Endpoint** : cette cellule, executee telle quelle avec les formes de
   ``REQUEST`` que Kernel Gateway injecte (chaine JSON, dict, corps
   stringifie, enveloppe surnumeraire), rend le JSON attendu.

Aucun reseau, aucun service : les cellules sont executees dans un espace de
noms neuf, exactement comme le kernel les executerait apres le seed.

Cable dans ``.github/workflows/scripts-tests.yml``.
"""
import io
import json
import os
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

GATEWAY_DIR = Path(__file__).resolve().parent
NOTEBOOK = (GATEWAY_DIR / ".." / "Z3-02-Sudoku-Python.ipynb").resolve()

ANNOTATION = "# POST /sudoku/solve"
PUZZLE_FACILE = (
    "530070000"
    "600195000"
    "098000060"
    "800060003"
    "400803001"
    "700020006"
    "060000280"
    "000419005"
    "000080079"
)
SOLUTION_FACILE = (
    "534678912"
    "672195348"
    "198342567"
    "859761423"
    "426853791"
    "713924856"
    "961537284"
    "287419635"
    "345286179"
)
# Puzzle contradictoire : deux 5 sur la premiere ligne -> insatisfiable.
PUZZLE_UNSAT = (
    "550070000"
    "600195000"
    "098000060"
    "800060003"
    "400803001"
    "700020006"
    "060000280"
    "000419005"
    "000080079"
)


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
    definit ``solve_request`` dans le carnet."""
    for cell in cells[:endpoint_index]:
        if cell["cell_type"] == "code" and "def solve_request(" in source_of(cell):
            return source_of(cell)
    raise AssertionError("cellule de coeur introuvable avant l'endpoint")


class TestEndpointStructure(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cells = load_cells()

    def test_flagship_notebook_exists(self):
        self.assertTrue(NOTEBOOK.is_file(), NOTEBOOK)

    def test_exactly_one_http_annotation_and_it_is_the_sudoku_endpoint(self):
        annotations = endpoint_indices(self.cells)
        self.assertEqual(
            [first for _, first in annotations],
            [ANNOTATION],
            "le carnet phare doit porter exactement une annotation HTTP : %s"
            % (annotations,),
        )

    def test_endpoint_precedes_the_summary(self):
        """La section service est pedagogiquement placee avant le recapitulatif."""
        index = endpoint_indices(self.cells)[0][0]
        rest = [source_of(c).lstrip() for c in self.cells[index + 1 :]]
        self.assertTrue(
            any(s.startswith("## Recapitulatif") for s in rest),
            "le recapitulatif doit rester la derniere section du carnet",
        )

    def test_core_lives_in_the_notebook_before_the_endpoint(self):
        """Le coeur est defini dans le carnet, pas importe d'un module."""
        index = endpoint_indices(self.cells)[0][0]
        core = core_cell_source(self.cells, index)
        for definition in ("def parse_puzzle(", "def solve_grid(", "def solve_request("):
            self.assertIn(definition, core)
        self.assertNotIn("from z3_sudoku_core import", core)
        self.assertNotIn("import z3_sudoku_core", core)

    def test_no_module_core_remains(self):
        """Le module retire par la tranche 2 ne doit pas revenir."""
        self.assertFalse((GATEWAY_DIR / "z3_sudoku_core.py").exists())


class TestCore(unittest.TestCase):
    """Cas de l'ancien test_z3_sudoku_core.py, rejoues sur le carnet."""

    @classmethod
    def setUpClass(cls):
        cells = load_cells()
        index = endpoint_indices(cells)[0][0]
        cls.namespace = {}
        with redirect_stdout(io.StringIO()):
            exec(
                compile(core_cell_source(cells, index), "<coeur>", "exec"),
                cls.namespace,
            )
        # staticmethod : sans lui, l'acces via self injecte la classe comme
        # premier argument (les fonctions extraites sont des fonctions libres).
        cls.parse_puzzle = staticmethod(cls.namespace["parse_puzzle"])
        cls.solve_grid = staticmethod(cls.namespace["solve_grid"])
        cls.solve_request = staticmethod(cls.namespace["solve_request"])

    def test_grille_valide(self):
        grille = self.parse_puzzle(PUZZLE_FACILE)
        self.assertIsNotNone(grille)
        self.assertEqual(len(grille), 9)
        self.assertEqual(grille[0][:3], [5, 3, 0])
        self.assertEqual(grille[8][8], 9)

    def test_points_comme_vides(self):
        self.assertEqual(
            self.parse_puzzle(PUZZLE_FACILE.replace("0", ".")),
            self.parse_puzzle(PUZZLE_FACILE),
        )

    def test_separateurs_ignores(self):
        formate = "\n".join(PUZZLE_FACILE[i * 9 : (i + 1) * 9] for i in range(9))
        self.assertEqual(self.parse_puzzle(formate), self.parse_puzzle(PUZZLE_FACILE))

    def test_longueur_invalide(self):
        self.assertIsNone(self.parse_puzzle(PUZZLE_FACILE[:-1]))
        self.assertIsNone(self.parse_puzzle(PUZZLE_FACILE + "0"))
        self.assertIsNone(self.parse_puzzle(""))

    def test_caractere_invalide(self):
        self.assertIsNone(self.parse_puzzle(PUZZLE_FACILE[:-1] + "x"))

    def test_entree_non_chaine(self):
        self.assertIsNone(self.parse_puzzle(None))
        self.assertIsNone(self.parse_puzzle(42))

    def test_resolution_facile(self):
        solution = self.solve_grid(self.parse_puzzle(PUZZLE_FACILE))
        self.assertIsNotNone(solution)
        compact = "".join(str(v) for ligne in solution for v in ligne)
        self.assertEqual(compact, SOLUTION_FACILE)

    def test_insatisfiable(self):
        self.assertIsNone(self.solve_grid(self.parse_puzzle(PUZZLE_UNSAT)))

    def test_sat(self):
        reponse = self.solve_request(PUZZLE_FACILE)
        self.assertEqual(reponse["status"], "sat")
        self.assertEqual(reponse["solution"], SOLUTION_FACILE)
        self.assertGreaterEqual(reponse["time_ms"], 0.0)

    def test_unsat(self):
        reponse = self.solve_request(PUZZLE_UNSAT)
        self.assertEqual(reponse["status"], "unsat")
        self.assertIsNone(reponse["solution"])

    def test_invalid(self):
        reponse = self.solve_request("trop court")
        self.assertEqual(reponse["status"], "invalid")
        self.assertIsNone(reponse["solution"])

    def test_la_solution_respecte_les_indices(self):
        reponse = self.solve_request(PUZZLE_FACILE)
        for i, ch in enumerate(PUZZLE_FACILE):
            if ch != "0":
                self.assertEqual(reponse["solution"][i], ch, f"case {i} alteree")


class TestEndpointBehaviour(unittest.TestCase):
    """Execute reellement les cellules du carnet, sans reseau ni service."""

    @classmethod
    def setUpClass(cls):
        cells = load_cells()
        index = endpoint_indices(cells)[0][0]
        cls.endpoint_source = source_of(cells[index])
        cls.namespace = {}
        with redirect_stdout(io.StringIO()):
            exec(
                compile(core_cell_source(cells, index), "<coeur>", "exec"),
                cls.namespace,
            )

    def run_endpoint(self, request, extra=None):
        """Execute la cellule d'endpoint avec la forme de REQUEST demandee.

        ``extra`` simule les globales que le seed laisse en place avant
        l'endpoint (par exemple ``solution_facile``, calculee en section 2).
        """
        namespace = dict(self.namespace)
        namespace.update(extra or {})
        namespace["REQUEST"] = request
        buffer = io.StringIO()
        with redirect_stdout(buffer):
            exec(compile(self.endpoint_source, "<endpoint>", "exec"), namespace)
        lines = [line for line in buffer.getvalue().splitlines() if line.strip()]
        self.assertTrue(lines, "l'endpoint n'a rien ecrit sur la sortie standard")
        return json.loads(lines[0]), lines

    def assert_solved(self, response):
        self.assertEqual(response["status"], "sat", response)
        self.assertEqual(response["solution"], SOLUTION_FACILE, response)
        self.assertIsInstance(response["time_ms"], float)

    def test_local_mode_runs_the_demo_and_checks_the_course_solver(self):
        """Hors gateway (REQUEST absent), la cellule sert de demonstration.

        Le noyau a deja execute tout le carnet au seed : ``solution_facile``
        (section 2) est donc presente, et la cellule doit confronter la reponse
        du service au resultat du solveur du cours.
        """
        solution_carnet = [
            [int(SOLUTION_FACILE[9 * r + c]) for c in range(9)] for r in range(9)
        ]
        response, lines = self.run_endpoint(None, {"solution_facile": solution_carnet})
        self.assert_solved(response)
        self.assertTrue(
            any("Verification locale" in line for line in lines),
            "le mode local doit confronter le service au solveur du carnet",
        )
        self.assertTrue(
            any("solution identique" in line for line in lines),
            "le service et le solveur du carnet doivent rendre la meme solution : %s"
            % (lines,),
        )

    def test_gateway_json_string_form(self):
        """Forme mesuree sur gateway 3.x : REQUEST est une chaine JSON."""
        response, _ = self.run_endpoint(json.dumps({"body": {"puzzle": PUZZLE_FACILE}}))
        self.assert_solved(response)

    def test_gateway_dict_form(self):
        """Les versions qui injectent un dict direct restent acceptees."""
        response, _ = self.run_endpoint({"body": {"puzzle": PUZZLE_FACILE}})
        self.assert_solved(response)

    def test_body_received_as_raw_json_string(self):
        """Corps non parse par la gateway : chaine JSON brute dans ``body``."""
        response, _ = self.run_endpoint(
            {"body": json.dumps({"puzzle": PUZZLE_FACILE})}
        )
        self.assert_solved(response)

    def test_one_too_many_envelope_is_unwrapped(self):
        """Client qui enveloppe son payload une fois de trop (review #22555)."""
        response, _ = self.run_endpoint(
            json.dumps({"body": {"body": json.dumps({"puzzle": PUZZLE_FACILE})}})
        )
        self.assert_solved(response)

    def test_invalid_input_is_reported_not_swallowed(self):
        response, _ = self.run_endpoint({"body": {"puzzle": "trop court"}})
        self.assertEqual(response["status"], "invalid", response)
        self.assertIsNone(response["solution"])
        self.assertNotEqual(response["status"], "sat")

    def test_unsat_input_is_reported(self):
        response, _ = self.run_endpoint({"body": {"puzzle": PUZZLE_UNSAT}})
        self.assertEqual(response["status"], "unsat", response)
        self.assertIsNone(response["solution"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
