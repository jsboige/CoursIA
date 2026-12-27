"""Tests de la boucle et de son contrat avec le planificateur."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

CASE_STUDIES = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks" / "CaseStudies"
sys.path.insert(0, str(CASE_STUDIES))
import boucle_revisable as boucle  # noqa: E402


class LoopTests(unittest.TestCase):
    def test_runs_both_policies(self):
        def fake_solve(available, remaining):
            return [(next(m for m in sorted(available) if job in boucle.CAPABILITIES[m]), job)
                    for job in sorted(remaining)]

        with patch.object(boucle, "solve", side_effect=fake_solve):
            baseline = boucle.run(False)
            revised = boucle.run(True)
        self.assertEqual((baseline["terminees"], baseline["appels_planificateur"]), (1, 1))
        self.assertEqual((revised["terminees"], revised["appels_planificateur"]), (4, 2))
        self.assertFalse(baseline["evenements"][-1]["succes"])
        self.assertTrue(revised["evenements"][-1]["succes"])

    def test_invalid_remaining_tasks_are_rejected(self):
        for remaining in (set(), {"j1", "j3"}, {"inconnue"}):
            with self.subTest(remaining=remaining):
                with self.assertRaises(ValueError):
                    boucle.solve({"m1"}, remaining)

    def test_planner_failure_is_not_hidden(self):
        # Le plan rendu est syntaxiquement plausible : seul le `returncode` peut
        # faire echouer ce cas. Un `stdout` vide ferait tomber le flux sur les
        # gardes de plan absent, et le test passerait sans que le garde d'echec
        # du planificateur soit exerce (mutant survivant, revue Hermes 03/12).
        plan_echec = {"returncode": 1, "stderr": "erreur",
                      "stdout": "execute m1 j4 j4 (1)\n"}
        with patch.object(boucle, "plan", return_value=plan_echec):
            with self.assertRaises(RuntimeError):
                boucle.solve({"m1"}, {"j4"})

    def test_incomplete_and_duplicate_plans_are_rejected(self):
        for stdout in ("", "execute m1 j3 j4 (1)\nexecute m1 j3 j4 (1)\n"):
            with self.subTest(stdout=stdout):
                with patch.object(boucle, "plan", return_value={"returncode": 0, "stderr": "", "stdout": stdout}):
                    with self.assertRaises(RuntimeError):
                        boucle.solve({"m1"}, {"j3", "j4"})

    def test_out_of_order_plan_is_rejected(self):
        response = {"returncode": 0, "stderr": "", "stdout":
                    "execute m1 j4 j4 (1)\nexecute m1 j3 j4 (1)\n"}
        with patch.object(boucle, "plan", return_value=response):
            with self.assertRaises(RuntimeError):
                boucle.solve({"m1"}, {"j3", "j4"})

    def test_wrong_successor_is_rejected(self):
        response = {"returncode": 0, "stderr": "", "stdout": "execute m1 j4 j3 (1)\n"}
        with patch.object(boucle, "plan", return_value=response):
            with self.assertRaises(RuntimeError):
                boucle.solve({"m1"}, {"j4"})

    def test_unavailable_resource_is_rejected(self):
        response = {"returncode": 0, "stderr": "", "stdout": "execute m2 j4 j4 (1)\n"}
        with patch.object(boucle, "plan", return_value=response):
            with self.assertRaises(RuntimeError):
                boucle.solve({"m1"}, {"j4"})


if __name__ == "__main__":
    unittest.main()
