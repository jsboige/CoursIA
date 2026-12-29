"""Tests de l'organe `scripts/lean/godel_rewrite.py` (See #16775).

Aucun Lean, aucun lake, aucun reseau : l'execution Lean est neutralisee par
monkeypatch de `run_lean` et `count_sorry`. Ce qui est verifie :

- la metrique declaree : ancien cout 2, nouveau cout 1, jetons du `*` ;
- l'integrite du catalogue contre les VRAIS fichiers du lac `conway_lean`
  (ancre presente exactement une fois, reecriture absente, helper intact) ;
- le certificat : equivalence, couts `decide`, inegalite stricte, jetons
  encodables et relus a l'identique ;
- `verdict_for` / `aggregate_verdict` / `preconditions_met` ;
- la passe `evaluate_candidate` : `--apply` reecrit et accepte -> IMPROVES ;
  refus Lean -> FAILED et arbre restaure ; sorry en hausse -> FAILED et
  arbre restaure ; ancre absente -> NO_REWRITE ;
- `main` : preconditions non remplies -> exit 2, aucun fichier touche ;
- l'argv de remise a `lean_exec.py` : payload apres `--`, jamais de `lake`
  execute directement.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import godel_rewrite as g  # noqa: E402

CONWAY = (
    Path(__file__).resolve().parents[3]
    / "MyIA.AI.Notebooks" / "SciencesCalcul" / "Informatique" / "Automata"
    / "conway_lean"
)


def _candidate() -> g.Candidate:
    return next(c for c in g.CATALOGUE if c.id == "fractranStep-single-mul")


# --------------------------------------------------------------------------- #
# Metrique declaree
# --------------------------------------------------------------------------- #

def test_metric_old_two_new_one():
    cand = _candidate()
    old_ev = g.measure(cand, cand.old)
    new_ev = g.measure(cand, cand.new)
    assert old_ev.cost == 2
    assert new_ev.cost == 1
    assert old_ev.tokens.count("*") == 2
    assert new_ev.tokens.count("*") == 1
    assert "fracMulNat" in old_ev.tokens
    assert "fracMulNat" not in new_ev.tokens
    assert new_ev.cost < old_ev.cost


def test_tokens_ignore_comments_and_spaces():
    toks = g.lean_tokens("def x := a * b -- a * b * c\n")
    assert toks == ["def", "x", ":=", "a", "*", "b"]
    assert "*" not in g.lean_tokens("-- * *\n")
    assert g.lean_tokens("f.num % f.den == 0") == ["f.num", "%", "f.den", "==", "0"]


# --------------------------------------------------------------------------- #
# Catalogue contre les vrais fichiers du lac
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("rel", ["Conway/Fractran.lean", "Conway/Fractran_en.lean"])
def test_catalogue_anchor_present_once_in_target(rel):
    cand = _candidate()
    path = CONWAY / rel
    if not path.exists():
        pytest.skip(f"fichier cible absent : {path}")
    text = path.read_text(encoding="utf-8")
    assert text.count(cand.old) == 1, "l'ancre du candidat doit etre unique"
    assert cand.new not in text, "la reecriture ne doit pas etre deja appliquee"
    for _name, helper_src in cand.helpers:
        assert text.count(helper_src) == 1, "le helper doit rester unique"


def test_catalogue_old_snippet_identical_fr_en():
    cand = _candidate()
    paths = [CONWAY / rel for rel in cand.targets]
    if not all(p.exists() for p in paths):
        pytest.skip("lac conway_lean absent")
    snippets = []
    for path in paths:
        text = path.read_text(encoding="utf-8")
        start = text.index(cand.old)
        snippets.append(text[start:start + len(cand.old)])
    assert len(set(snippets)) == 1


# --------------------------------------------------------------------------- #
# Certificat
# --------------------------------------------------------------------------- #

def test_certificate_contains_proof_and_metric():
    cand = _candidate()
    old_ev = g.measure(cand, cand.old)
    new_ev = g.measure(cand, cand.new)
    cert = g.build_certificate(cand, old_ev, new_ev, "IMPROVES")
    assert "#16775" in cert
    assert "theorem godel_fractranStep_equiv" in cert
    assert "theorem godel_rewrite_improves" in cert
    assert "godelMulCost godelNewTokens = 1 := by decide" in cert
    assert "godelMulCost godelOldTokens = 2 := by decide" in cert
    assert "namespace GodelBefore" in cert
    assert "namespace GodelAfter" in cert
    assert "def godelOldTokens : List String := [" in cert
    assert "def godelNewTokens : List String := [" in cert
    # jetons encodables : aucun reste de placeholder
    assert "@" not in cert.replace("@[", "").replace("-/", "")


def test_certificate_tokens_roundtrip():
    cand = _candidate()
    old_ev = g.measure(cand, cand.old)
    new_ev = g.measure(cand, cand.new)
    cert = g.build_certificate(cand, old_ev, new_ev, "IMPROVES")
    line = next(
        l for l in cert.splitlines() if l.startswith("def godelNewTokens")
    )
    literal = line.split(":=", 1)[1].strip()
    tokens = json.loads(literal)
    assert tokens == list(new_ev.tokens)
    assert tokens.count("*") == 1


def test_lean_string_literal_rejects_unsafe_token():
    with pytest.raises(ValueError):
        g._lean_string_literal('a"b')
    with pytest.raises(ValueError):
        g._lean_string_literal("a\\b")


# --------------------------------------------------------------------------- #
# Verdicts et preconditions
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("deltas,expected", [
    ([-1], "IMPROVES"),
    ([0], "NO_IMPROVEMENT"),
    ([1], "NO_IMPROVEMENT"),
    ([-1, 2], "TRADE-OFF"),
    ([-1, 0], "IMPROVES"),
])
def test_verdict_for(deltas, expected):
    assert g.verdict_for(deltas) == expected


def test_aggregate_verdict():
    assert g.aggregate_verdict(["IMPROVES"]) == "IMPROVES"
    assert g.aggregate_verdict(["NO_IMPROVEMENT", "IMPROVES"]) == "IMPROVES"
    assert g.aggregate_verdict(["IMPROVES", "TRADE-OFF"]) == "TRADE-OFF"
    assert g.aggregate_verdict(["NO_IMPROVEMENT"]) == "NO_IMPROVEMENT"


def test_preconditions_fail_closed():
    assert g.preconditions_met("success", "success")
    assert not g.preconditions_met("failure", "success")
    assert not g.preconditions_met("success", "skipped")
    assert not g.preconditions_met("", "")


def test_substitute_once_requires_single_anchor():
    with pytest.raises(g.AnchorError):
        g.substitute_once("abc", "zz", "y")
    with pytest.raises(g.AnchorError):
        g.substitute_once("zz zz", "zz", "y")
    assert g.substitute_once("a zz b", "zz", "y") == "a y b"


# --------------------------------------------------------------------------- #
# Passe d'un candidat (Lean neutralise)
# --------------------------------------------------------------------------- #

def _ok_run(*_args, **_kwargs):
    return g.LeanRun(True, "ok", 0, "", "")


def _ko_run(*_args, **_kwargs):
    return g.LeanRun(False, "child_failed", 1, "", "error: refute")


def _make_lake(tmp_path: Path, copy_targets: bool = True) -> Path:
    lake_dir = tmp_path / "lake"
    (lake_dir / "Conway").mkdir(parents=True)
    cand = _candidate()
    if copy_targets:
        for rel in cand.targets:
            src = CONWAY / rel
            if not src.exists():
                pytest.skip(f"lac conway_lean absent : {src}")
            (lake_dir / rel).write_bytes(src.read_bytes())
    else:
        for rel in cand.targets:
            (lake_dir / rel).write_text("def unrelated := 1\n", encoding="utf-8")
    return lake_dir


def test_evaluate_apply_improves(tmp_path, monkeypatch):
    cand = _candidate()
    lake_dir = _make_lake(tmp_path)
    monkeypatch.setattr(g, "run_lean", _ok_run)
    monkeypatch.setattr(g, "count_sorry", lambda _p: 1)
    out_dir = tmp_path / "out"
    res = g.evaluate_candidate(cand, lake_dir, out_dir, True, None, 1)
    assert res["verdict"] == "IMPROVES"
    assert res["certificate_accepted"] is True
    assert res["rewrite_accepted"] is True
    assert res["applied"] is True
    assert res["metric"]["old"] == 2 and res["metric"]["new"] == 1
    assert res["sorry_before"] == 1 and res["sorry_after"] == 1
    assert Path(res["certificate"]).exists()
    for rel in cand.targets:
        text = (lake_dir / rel).read_text(encoding="utf-8")
        assert cand.new in text and cand.old not in text


def test_evaluate_lean_refuses_restores_tree(tmp_path, monkeypatch):
    cand = _candidate()
    lake_dir = _make_lake(tmp_path)
    before = {rel: (lake_dir / rel).read_bytes() for rel in cand.targets}
    monkeypatch.setattr(g, "run_lean", _ko_run)
    monkeypatch.setattr(g, "count_sorry", lambda _p: 1)
    res = g.evaluate_candidate(cand, lake_dir, tmp_path / "out", True, None, 1)
    assert res["verdict"] == "FAILED"
    assert not res.get("applied")
    for rel in cand.targets:
        assert (lake_dir / rel).read_bytes() == before[rel]


def test_evaluate_sorry_increase_restores_tree(tmp_path, monkeypatch):
    cand = _candidate()
    lake_dir = _make_lake(tmp_path)
    before = {rel: (lake_dir / rel).read_bytes() for rel in cand.targets}
    monkeypatch.setattr(g, "run_lean", _ok_run)
    monkeypatch.setattr(g, "count_sorry", lambda _p: 2)
    res = g.evaluate_candidate(cand, lake_dir, tmp_path / "out", True, None, 1)
    assert res["verdict"] == "FAILED"
    assert "sorry augmente" in res["reason"]
    for rel in cand.targets:
        assert (lake_dir / rel).read_bytes() == before[rel]


def test_evaluate_anchor_missing_no_rewrite(tmp_path, monkeypatch):
    cand = _candidate()
    lake_dir = _make_lake(tmp_path, copy_targets=False)
    monkeypatch.setattr(g, "run_lean", _ok_run)
    monkeypatch.setattr(g, "count_sorry", lambda _p: 1)
    res = g.evaluate_candidate(cand, lake_dir, tmp_path / "out", True, None, 1)
    assert res["verdict"] == "NO_REWRITE"
    assert "ancre" in res["reason"]


# --------------------------------------------------------------------------- #
# main et argv
# --------------------------------------------------------------------------- #

def test_main_refuses_when_precondition_fails(capsys):
    rc = g.main(["--lake", "conway", "--build-status", "failure",
                 "--axiom-status", "success"])
    assert rc == 2
    report = json.loads(capsys.readouterr().out)
    assert report["verdict"] == "REFUSED"
    assert "candidates" not in report


def test_main_refuses_apply_with_lean_bin(capsys):
    rc = g.main(["--lake", "conway", "--build-status", "success",
                 "--axiom-status", "success", "--apply",
                 "--lean-bin", "/usr/bin/lean"])
    assert rc == 2
    report = json.loads(capsys.readouterr().out)
    assert report["verdict"] == "REFUSED"


def test_lean_exec_argv_shape(tmp_path):
    payload = ["lake", "env", "lean", "/tmp/cert.lean"]
    argv = g._lean_exec_argv(
        payload, cwd=tmp_path, timeout=10, stdout_file=tmp_path / "o.txt",
        stderr_file=tmp_path / "e.txt",
    )
    assert argv[0] == sys.executable
    assert Path(argv[1]).name == "lean_exec.py"
    assert Path(argv[1]).parent == Path(g.LEAN_DIR)
    assert argv[2] == "run"
    assert argv[-len(payload) - 1] == "--"
    assert argv[-len(payload):] == payload
    assert "--caller" in argv
    assert argv[argv.index("--caller") + 1] == "godel_rewrite"
