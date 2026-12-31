"""Le choix du backend est transmis uniquement sur demande explicite."""
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SPEC = importlib.util.spec_from_file_location("nbu_backend_test", ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "lean_notebook_utils.py")
nbu = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(nbu)


def test_backend_optionnel(monkeypatch, tmp_path):
    appels = []
    def capture(argv, timeout):
        appels.append(argv)
        return 0, json.dumps({"run_id": "test", "status": "done", "child_exit_code": 0}), ""
    monkeypatch.setattr(nbu, "_run_capture", capture)
    monkeypatch.delenv("LEAN_EXEC_BACKEND", raising=False)
    assert nbu._organ_run(str(tmp_path), ["lake", "build"], 5, organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]
    monkeypatch.setenv("LEAN_EXEC_BACKEND", "native")
    assert nbu._organ_run(str(tmp_path), ["lake", "build"], 5, organ="organ.py")[0] == 0
    argv = appels[-1]
    i = argv.index("--backend")
    assert argv[i + 1] == "native" and i < argv.index("--")


def test_backend_invalide_echec_visible(monkeypatch, tmp_path):
    monkeypatch.setenv("LEAN_EXEC_BACKEND", "invalide")
    monkeypatch.setattr(nbu, "_run_capture", lambda *a: (2, "", "invalid choice"))
    rc, _, erreur = nbu._organ_run(str(tmp_path), ["lake", "build"], 5, organ="organ.py")
    assert rc == -2 and "invalid choice" in erreur


def test_outil_absent_ne_devient_pas_un_succes(monkeypatch, tmp_path):
    payload = {
        "run_id": "test", "status": "dead_tool", "exit_code": 122,
        "child_exit_code": None, "reason": "outil absent: lake",
    }
    monkeypatch.setattr(nbu, "_run_capture", lambda *a: (122, json.dumps(payload), ""))
    rc, _, erreur = nbu._organ_run(str(tmp_path), ["lake", "build"], 5, organ="organ.py")
    assert rc != 0
    assert "outil absent: lake" in erreur


def test_verdict_sans_code_enfant_ne_devient_pas_un_succes(monkeypatch, tmp_path):
    payload = {"run_id": "test", "status": "done", "child_exit_code": None}
    monkeypatch.setattr(nbu, "_run_capture", lambda *a: (0, json.dumps(payload), ""))
    rc, _, erreur = nbu._organ_run(str(tmp_path), ["lake", "build"], 5, organ="organ.py")
    assert rc != 0
    assert "code" in erreur
