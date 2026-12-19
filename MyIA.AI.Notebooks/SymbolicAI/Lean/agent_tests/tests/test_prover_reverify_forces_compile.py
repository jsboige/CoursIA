"""La nouvelle vérification doit contourner le cache de contenu."""
import importlib.util
import json
import sys
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))


def _patch_verifier(monkeypatch, factory):
    """Route le build check a ``factory`` sans importer la stack LLM.

    ``prover/verifier.py`` tire ``prover.config``, qui importe
    ``python-dotenv`` puis ``agent_framework_openai`` : sur un runner sans la
    pile, l'import du module REEL meurt. Le conftest #21331 ne reclasse en
    SKIP que les ``ModuleNotFoundError`` nommant un paquet de la pile, pas
    ``dotenv`` : le test echoue au lieu d'etre saute.

    Le build check resout ``get_verifier`` a l'appel (par
    ``from .verifier import get_verifier``) : un module factice pose dans
    ``sys.modules`` suffit. Meme geste que
    ``test_prover_lost_progress_veto.py`` (#30776).
    """
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = factory
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)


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
    _patch_verifier(monkeypatch, lambda *a: verificateur)
    outils = TacticTools(ProofState(theorem_statement="t"), str(fichier), SorryContext(filepath=str(fichier), sorry_line=1, indentation=0, indent_str="", full_file=texte))
    assert json.loads(outils.compile())["cached"] is False
    assert module._fonctions()["_reverify_compiles_clean"](str(fichier), outils) is True
    assert verificateur.appels == [True, True]
