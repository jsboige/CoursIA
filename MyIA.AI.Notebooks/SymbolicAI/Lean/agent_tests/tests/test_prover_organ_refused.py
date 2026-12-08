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


def _charger_verifier():
    """Charge ``prover.verifier`` sans trainer la stack LLM (#29123).

    ``prover/verifier.py`` tire ``LEAN_PROJECT_DIR`` de ``prover.config``, qui
    importe ``agent_framework_openai`` au top-level : sur un runner CI nu,
    l'import du module meurt a la COLLECTE -- le garde-fou de
    ``tests/conftest.py`` ne reclasse que les ``ModuleNotFoundError`` survenus
    dans un test ou une fixture, pas ceux de l'import du module de test.

    On installe donc un ``prover.config`` minimal -- la seule constante
    consommee par ``verifier.py``, avec la meme valeur que le vrai module --
    le temps de l'import, puis on le retire : la session reste dans l'etat
    d'un runner nu (les suites qui genuinely besoin de la stack LLM
    continuent d'etre skippees par le conftest).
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
from prover import prover_gates
from prover.state import ProofState, SorryContext
from prover.tools import TacticTools


def _fonctions():
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    tree = ast.parse(source)
    noms = {"_reverify_compiles_clean", "_normalized_diff_lines", "_write_verified_archive", "_write_unknown_scaffold_patch", "_trace_verdict_safe", "_archive_and_restore_unknown", "_unknown_outcome_message", "_apply_refusal_leg", "_consume_reverify_tri_state"}
    module = ast.Module(body=[n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in noms], type_ignores=[])
    env = {"__name__": "prover.provers", "__package__": "prover", "Path": Path, "Optional": __import__("typing").Optional, "json": json, "base64": base64, "difflib": difflib, "_NOEOL_CANONICAL": "\\ No newline at end of file\n", "_NOEOL_SENTINEL_A": "\\1 No newline at end of file\n", "_NOEOL_SENTINEL_B": "\\2 No newline at end of file\n",
           # La couche de decision vit dans prover/prover_gates.py depuis
           # l'extraction #26364 : le consommateur et sa classe d'etat
           # sont injectes ici, sans la pile LLM.
           "_ReverifyUnknown": prover_gates._ReverifyUnknown,
           "_final_verify_is_false_negative": prover_gates._final_verify_is_false_negative,
           "decide_reverify_leg": prover_gates.decide_reverify_leg,
           "reverify_leg_verdict": prover_gates.reverify_leg_verdict,
           "REVERIFY_LEG_PRESERVE": prover_gates.REVERIFY_LEG_PRESERVE,
           "REVERIFY_LEG_UNKNOWN": prover_gates.REVERIFY_LEG_UNKNOWN}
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


def test_candidate_aggravee_restauree_meme_si_l_archive_echoue(tmp_path, capsys):
    """#1453 iteration-2 : un refus d'organe ne doit jamais laisser sur le
    disque une candidate AGGRAVEE (plus de ``sorry``, rien de prouve).

    Scenario : l'organe refuse la verification finale, la candidate est
    regressee (regression en attente), ET l'archive du patch echoue. Avant le
    correctif, ``_archive_and_restore_unknown`` ne restaure que si le patch
    a pu etre ecrit : la candidate aggravee restait sur le disque.
    """
    env = _fonctions()
    cible = tmp_path / "Demo.lean"
    original = "theorem demo : True := by sorry\n"
    candidate = "theorem demo : True := by\n  sorry\n  sorry\n"
    cible.write_text(candidate, encoding="utf-8")
    trace = SimpleNamespace(output_dir=str(tmp_path), log=lambda *a: None)
    # L'archive du patch scaffold echoue : rien n'est ecrit, rien n'est archive.
    env["_write_unknown_scaffold_patch"] = lambda *a, **k: None
    resultat = env["_apply_refusal_leg"](
        trace, str(cible), original, "demo_organ_refused.patch",
        reason="organ_refused", pending_regression=True)
    assert resultat["patch"] is None
    assert resultat["regressed"] is True
    assert resultat["restored"] is True
    assert cible.read_text(encoding="utf-8") == original
    assert "ORGAN_REFUSED" in capsys.readouterr().out


def test_candidate_non_regressee_conserve_le_contrat_18432(tmp_path):
    """Le contrat #18432 ne bouge pas : une candidate qui n'est pas regressee
    reste sur le disque quand l'archive est impossible (on ne detruit jamais
    la seule copie du travail)."""
    env = _fonctions()
    cible = tmp_path / "Demo.lean"
    original = "theorem demo : True := by sorry\n"
    candidate = "theorem demo : True := by trivial\n"
    cible.write_text(candidate, encoding="utf-8")
    trace = SimpleNamespace(output_dir=str(tmp_path), log=lambda *a: None)
    env["_write_unknown_scaffold_patch"] = lambda *a, **k: None
    resultat = env["_apply_refusal_leg"](
        trace, str(cible), original, "demo_organ_refused.patch",
        reason="organ_refused", pending_regression=False)
    assert resultat["restored"] is False
    assert resultat["regressed"] is False
    assert cible.read_text(encoding="utf-8") == candidate


def test_branche_organ_refused_passe_la_regression_au_garde():
    """La branche ``organ_refused`` du multi-agent doit transmettre
    ``_pending_regression`` au garde et reporter son verdict ``regressed``."""
    source = (ROOT / "prover" / "provers.py").read_text(encoding="utf-8")
    depart = source.index("_apply_refusal_leg(")
    fin = source.index("elif _pending_regression:", depart)
    bloc = source[depart:fin]
    assert "pending_regression=_pending_regression" in bloc
    assert 'regressed = _res["regressed"]' in bloc
