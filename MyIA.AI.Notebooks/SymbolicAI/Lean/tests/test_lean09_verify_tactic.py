"""Contrôles de `verify_tactic_step` sans tactique fournie (revue #35221)."""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean09_sk.lean_interact_runner import LeanInteractRunner  # noqa: E402
from lean09_sk.plugins import LeanVerificationPlugin  # noqa: E402


class _ServeurInterdit:
    """Sentinelle : le REPL ne doit pas être sollicité sans tactique."""

    def run(self, *args, **kwargs):
        raise AssertionError("le REPL a été appelé sans tactique")


def _runner_sans_repl():
    runner = LeanInteractRunner(project_dir="C:/inexistant", repl_dir="C:/inexistant")
    runner._server = _ServeurInterdit()
    return runner


def test_verify_tactic_liste_vide_rend_une_etape_en_erreur():
    etapes = _runner_sans_repl().verify_tactic("theorem t : True", [])

    assert len(etapes) == 1
    assert etapes[0].valide is False
    assert etapes[0].proof_status == "Error"
    assert etapes[0].erreur == "aucune tactique fournie"
    assert etapes[0].tactique == ""


@pytest.mark.parametrize("sans_tactique", ["", " ; ", None])
def test_verify_tactic_step_sans_tactique_rend_une_erreur_typee(sans_tactique):
    plugin = LeanVerificationPlugin(_runner_sans_repl())

    resultat = json.loads(
        plugin.verify_tactic_step("", sans_tactique, "theorem t : True")
    )

    assert resultat["tactic_valid"] is False
    assert resultat["proof_status"] == "Error"
    assert resultat["error"] == "aucune tactique fournie"
    assert resultat["remaining_goals"] == []
    assert resultat["messages"] == []
    assert resultat["applied_tactics"] == ""
    assert resultat["backend"] == "lean_interact"
