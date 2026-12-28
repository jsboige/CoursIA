# -*- coding: utf-8 -*-
"""Tests du lanceur du service Kernel Gateway Z3 Sudoku (issue #22439).

Le coeur vit dans le carnet phare (tranche 2 de #35056) : le preflight
verifie le carnet et les dependances ``kernel_gateway`` / ``z3``, plus
aucun module a localiser.

Cables dans ``.github/workflows/scripts-tests.yml``.

Execution locale : ``python test_run_gateway.py`` ou ``python -m pytest``.
"""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# Deux lanceurs de la flotte portent le nom ``run_gateway`` (Z3 Sudoku #22439,
# TrueSkill #27217) et leurs fichiers de tests tournent dans le meme processus
# pytest (liste explicite de scripts-tests.yml) : le module du voisin peut deja
# sieger dans ``sys.modules``. On l'evicte avant d'importer, quel que soit
# l'ordre de collecte, sinon ce fichier testerait le lanceur du voisin (4
# echecs mesures sur le jumeau TrueSkill, run 44297348528).
sys.modules.pop("run_gateway", None)

import run_gateway
from run_gateway import build_arguments, core_dir, main, preflight


class TestCoreDir(unittest.TestCase):
    def test_core_dir_is_the_launcher_directory(self):
        """Le dossier servi est celui du lanceur, quoi qu'il arrive au cwd."""
        self.assertEqual(core_dir(), Path(run_gateway.__file__).resolve().parent)

    def test_core_dir_ignores_current_working_directory(self):
        """Defaut corrige par #22439 : le demarrage ne depend plus du cwd."""
        reference = core_dir()
        previous = os.getcwd()
        with tempfile.TemporaryDirectory() as ailleurs:
            try:
                os.chdir(ailleurs)
                self.assertEqual(core_dir(), reference)
            finally:
                os.chdir(previous)


class TestPreflight(unittest.TestCase):
    def test_real_directory_is_ready(self):
        """Le dossier livre passe le preflight sans aucun probleme."""
        self.assertEqual(preflight(core_dir()), [])

    def test_empty_directory_reports_missing_notebook(self):
        """Sans carnet, le manque est nomme, pas devine.

        Le nom du carnet est neutralise le temps du test : le vrai vit un
        niveau au-dessus du dossier servi, et un ``../`` depuis un dossier
        temporaire dependrait du contenu de son parent.
        """
        original = run_gateway.SERVICE_NOTEBOOK
        run_gateway.SERVICE_NOTEBOOK = "carnet-de-service-absent.ipynb"
        try:
            with tempfile.TemporaryDirectory() as vide:
                problems = preflight(Path(vide))
        finally:
            run_gateway.SERVICE_NOTEBOOK = original
        self.assertTrue(
            any("carnet de service absent" in p for p in problems), problems
        )

    def test_service_notebook_is_the_flagship_notebook(self):
        """Le carnet servi est le carnet phare : un seul fichier, deux usages."""
        serves = (core_dir() / run_gateway.SERVICE_NOTEBOOK).resolve()
        self.assertTrue(serves.is_file(), serves)
        self.assertEqual(serves.name, "Z3-02-Sudoku-Python.ipynb")
        self.assertEqual(serves.parent.name, "Z3-API")
        # L'ancien carnet de service dedie est retire : sa fonction est portee
        # par les cellules de la section 4 du carnet phare.
        self.assertFalse((core_dir() / "z3-sudoku-service.ipynb").exists())
        # Et le coeur ne vit plus dans un module *_core.py du dossier gateway/.
        self.assertEqual(list(core_dir().glob("*_core.py")), [])


class TestCommandLine(unittest.TestCase):
    def test_seed_uri_is_relative_to_the_served_directory(self):
        """Le seed est relatif : le gateway se place lui-meme dans le dossier.

        Le carnet servi vivant un niveau au-dessus du lanceur, le chemin porte
        un ``../`` : il reste relatif au dossier ou le gateway se place, donc
        ouvert par le kernel quel que soit le repertoire de lancement.
        """
        arguments = build_arguments(core_dir(), 8900, [])
        self.assertIn(
            "--KernelGatewayApp.seed_uri=../Z3-02-Sudoku-Python.ipynb", arguments
        )
        self.assertIn("--KernelGatewayApp.port=8900", arguments)
        self.assertIn("--JupyterWebsocketPersonality.list_kernels=True", arguments)
        self.assertNotIn(str(core_dir()), " ".join(arguments))

    def test_check_only_returns_zero_on_the_real_directory(self):
        """`--check-only` sort 0 : c'est la sonde utilisable en CI."""
        self.assertEqual(main(["--check-only"]), 0)

    def test_check_core_cell_accepts_the_real_notebook(self):
        """Le carnet reel porte une cellule de coeur compilable."""
        self.assertEqual(
            run_gateway.check_core_cell(
                core_dir() / run_gateway.SERVICE_NOTEBOOK
            ),
            [],
        )

    def test_check_core_cell_rejects_a_notebook_without_annotation(self):
        """Sans annotation ``# POST /sudoku/solve`` en premiere ligne, la
        ressource n'est jamais enregistree : le preflight refuse, meme si
        ``solve_request`` est defini ailleurs dans le carnet (mutant M1)."""
        with tempfile.TemporaryDirectory() as vide:
            notebook = Path(vide) / "Z3-02-Sudoku-Python.ipynb"
            notebook.write_text(
                json.dumps(
                    {
                        "cells": [
                            {
                                "cell_type": "code",
                                "source": ["def solve_request(request):\n", "    return {}\n"],
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            problems = run_gateway.check_core_cell(notebook)
        self.assertTrue(any("cellule annotee absente" in p for p in problems))

    def test_check_core_cell_rejects_a_notebook_without_solve_request(self):
        """Une cellule de coeur ne doit pas etre un quasi-homologue :
        ``solve_request_v2`` avant l'endpoint ne suffit pas (mutant M4)."""
        with tempfile.TemporaryDirectory() as vide:
            notebook = Path(vide) / "Z3-02-Sudoku-Python.ipynb"
            notebook.write_text(
                json.dumps(
                    {
                        "cells": [
                            {
                                "cell_type": "code",
                                "source": [
                                    "def solve_request_v2(request):\n",
                                    "    return {}\n",
                                ],
                            },
                            {
                                "cell_type": "code",
                                "source": ["# POST /sudoku/solve\n"],
                            },
                        ]
                    }
                ),
                encoding="utf-8",
            )
            problems = run_gateway.check_core_cell(notebook)
        self.assertTrue(any("cellule de coeur absente" in p for p in problems))

    def test_check_core_cell_rejects_uncompilable_core(self):
        """Une cellule de coeur qui ne compile pas est refusee."""
        with tempfile.TemporaryDirectory() as vide:
            notebook = Path(vide) / "Z3-02-Sudoku-Python.ipynb"
            notebook.write_text(
                json.dumps(
                    {
                        "cells": [
                            {
                                "cell_type": "code",
                                "source": ["def solve_request(:\n"],
                            },
                            {
                                "cell_type": "code",
                                "source": ["# POST /sudoku/solve\n"],
                            },
                        ]
                    }
                ),
                encoding="utf-8",
            )
            problems = run_gateway.check_core_cell(notebook)
        self.assertTrue(any("non compilable" in p for p in problems))

    def test_check_core_cell_rejects_a_core_that_raises_at_exec(self):
        """Une cellule de coeur qui compile et definit ``solve_request``
        mais leve a l'execution est refusee : la compilation seule la
        laissait passer (mutant M3)."""
        with tempfile.TemporaryDirectory() as vide:
            notebook = Path(vide) / "Z3-02-Sudoku-Python.ipynb"
            notebook.write_text(
                json.dumps(
                    {
                        "cells": [
                            {
                                "cell_type": "code",
                                "source": [
                                    "def solve_request(request):\n",
                                    "    return {}\n",
                                    'raise RuntimeError("coeur defectueux")\n',
                                ],
                            },
                            {
                                "cell_type": "code",
                                "source": ["# POST /sudoku/solve\n"],
                            },
                        ]
                    }
                ),
                encoding="utf-8",
            )
            problems = run_gateway.check_core_cell(notebook)
        self.assertTrue(any("non executable" in p for p in problems))

    def test_check_only_fails_fast_when_the_notebook_is_missing(self):
        """Un carnet absent sort 2 immediatement, sans demarrer le gateway."""
        previous = os.getcwd()
        with tempfile.TemporaryDirectory() as vide:
            original = run_gateway.core_dir
            run_gateway.core_dir = lambda: Path(vide)
            try:
                os.chdir(vide)
                code = main(["--check-only"])
            finally:
                run_gateway.core_dir = original
                os.chdir(previous)
        self.assertEqual(code, run_gateway.EXIT_PREFLIGHT)


if __name__ == "__main__":
    unittest.main(verbosity=2)
