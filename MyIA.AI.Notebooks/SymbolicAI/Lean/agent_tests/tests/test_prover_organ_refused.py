"""Le refus d'admission ne constitue jamais un verdict de compilation."""
import ast
import base64
import difflib
import importlib.util
import json
import sys
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from prover import verifier as verifier_mod
from prover.state import ProofState, SorryContext
from prover.tools import TacticTools


def _fonctions():
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    noms = {"_ReverifyUnknown", "_reverify_compiles_clean", "_final_verify_is_false_negative", "_normalized_diff_lines", "_write_verified_archive", "_write_unknown_scaffold_patch", "_trace_verdict_safe", "_archive_and_restore_unknown", "_unknown_outcome_message", "_consume_reverify_tri_state"}
    module = ast.Module(body=[n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in noms], type_ignores=[])
    env = {"__name__": "prover.provers", "__package__": "prover", "Path": Path, "Optional": __import__("typing").Optional, "json": json, "base64": base64, "difflib": difflib, "_NOEOL_CANONICAL": "\\ No newline at end of file\n", "_NOEOL_SENTINEL_A": "\\1 No newline at end of file\n", "_NOEOL_SENTINEL_B": "\\2 No newline at end of file\n"}
    exec(compile(module, source, "exec"), env)
    return env


def test_refus_propage_et_archive_avant_restauration(tmp_path, monkeypatch, capsys):
    spec = importlib.util.spec_from_file_location("lean_server_refus", ROOT / "lean_server.py")
    server = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(server)
    monkeypatch.setattr(server, "_organ_run", lambda *a, **k: (-2, "", "error: admission refusée"))
    verifier = server.LeanVerifier(str(tmp_path))
    resultat = verifier._run_lake_build(tmp_path, "Test.lean")
    assert resultat["organ_refused"] is True
    assert "error:" in resultat["organ_refused_reason"]
    assert verifier.check_axioms("Test", declarations=["t"])["organ_refused"]
    assert verifier.search_lean("Test", "True")["organ_refused"]
    cible = tmp_path / "Test.lean"
    original = "theorem t : True := by sorry\n"
    candidate = "theorem t : True := by trivial\n"
    cible.write_text(candidate, encoding="utf-8")
    class FauxVerificateur:
        def verify_project_file(self, *args, **kwargs):
            return resultat
    monkeypatch.setattr(verifier_mod, "get_verifier", lambda *a: FauxVerificateur())
    monkeypatch.setattr(FauxVerificateur, "invalidate", lambda *a: None, raising=False)
    outils = TacticTools(ProofState(theorem_statement="t"), str(cible), SorryContext(filepath=str(cible), sorry_line=1, indentation=0, indent_str="", full_file=original))
    payload = json.loads(outils.compile())
    assert payload["organ_refused"] and "error:" in payload["organ_refused_reason"]
    env = _fonctions()
    assert not env["_final_verify_is_false_negative"]({"organ_refused": True, "error_count": 0})
    etat = env["_reverify_compiles_clean"](str(cible), outils)
    assert isinstance(etat, env["_ReverifyUnknown"]) and etat.reason == "organ_refused"
    trace = SimpleNamespace(output_dir=str(tmp_path), log=lambda *a: None)
    ecrire_archive = env["_write_verified_archive"]
    def verifier_avant_restauration(path, texte):
        assert cible.read_text(encoding="utf-8") == candidate
        return ecrire_archive(path, texte)
    env["_write_verified_archive"] = verifier_avant_restauration
    sortie = env["_consume_reverify_tri_state"](str(cible), outils, trace, original, 1, "demo", "test", 0, False)
    assert sortie["unknown"] and sortie["restored"]
    assert base64.b64encode(candidate.encode()).decode() in Path(sortie["patch"]).read_text(encoding="utf-8")
    assert cible.read_text(encoding="utf-8") == original
    assert "ORGAN_REFUSED" in capsys.readouterr().out
