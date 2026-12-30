"""La nouvelle vérification doit contourner le cache de contenu."""
import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))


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
    verifier_mod = ModuleType("prover.verifier")
    verifier_mod.get_verifier = lambda *a: verificateur
    monkeypatch.setitem(sys.modules, "prover.verifier", verifier_mod)
    outils = TacticTools(ProofState(theorem_statement="t"), str(fichier), SorryContext(filepath=str(fichier), sorry_line=1, indentation=0, indent_str="", full_file=texte))
    assert json.loads(outils.compile())["cached"] is False
    assert module._fonctions()["_reverify_compiles_clean"](str(fichier), outils) is True
    assert verificateur.appels == [True, True]
