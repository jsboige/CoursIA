"""La nouvelle vérification doit contourner le cache de contenu."""
import importlib.util
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))


def _charger_verifier():
    """Charge ``prover.verifier`` sans trainer la stack LLM (#29123).

    Meme procede que ``test_prover_organ_refused.py`` : ``prover/verifier.py``
    tire ``LEAN_PROJECT_DIR`` de ``prover.config``, qui importe
    ``agent_framework_openai`` au top-level ; sur un runner CI nu, l'import
    du module de test meurt a la COLLECTE (le garde-fou de
    ``tests/conftest.py`` ne reclasse que les erreurs survenues dans un test).
    Un ``prover.config`` minimal est installe le temps de l'import, puis
    retire -- la session reste dans l'etat d'un runner nu.
    """
    try:
        from prover import verifier
        return verifier
    except ModuleNotFoundError as exc:
        if exc.name not in ("agent_framework", "agent_framework_openai"):
            raise
    import os
    import types

    config = types.ModuleType("prover.config")
    config.LEAN_PROJECT_DIR = os.getenv("LEAN_PROJECT_DIR")
    sys.modules["prover.config"] = config
    try:
        from prover import verifier
        return verifier
    finally:
        del sys.modules["prover.config"]


verifier_mod = _charger_verifier()
from prover.state import ProofState, SorryContext
from prover.tools import TacticTools


def test_reverify_recompile_le_contenu_identique(tmp_path, monkeypatch):
    spec = importlib.util.spec_from_file_location("temoin_refus", Path(__file__).with_name("test_prover_organ_refused.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    fichier = tmp_path / "Test.lean"
    texte = "theorem t : True := by trivial\n"
    fichier.write_text(texte, encoding="utf-8")
    class Verificateur:
        appels = []
        @classmethod
        def invalidate(cls, path):
            pass
        def verify_project_file(self, path, force=False):
            self.appels.append(force)
            return {"success": force, "raw_output": "", "cached": not force}
    verificateur = Verificateur()
    monkeypatch.setattr(verifier_mod, "get_verifier", lambda *a: verificateur)
    outils = TacticTools(ProofState(theorem_statement="t"), str(fichier), SorryContext(filepath=str(fichier), sorry_line=1, indentation=0, indent_str="", full_file=texte))
    assert json.loads(outils.compile())["cached"] is False
    assert module._fonctions()["_reverify_compiles_clean"](str(fichier), outils) is True
    assert verificateur.appels == [True, True]
