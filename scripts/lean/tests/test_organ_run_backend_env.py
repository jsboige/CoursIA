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


# --- #35514 : le lac avec cache et sans epinglage connue ------------------
#
# L'organe refuse l'auto-epinglage en fail-closed (« cache .lake/build present
# sans epingle connue : origine inconnue ») ; l'appelant passe alors le
# backend explicitement. Les trois etats du dry-run sont distingues :
# sans cache, epingle, epinglage inconnu.


def _lac(tmp_path, cache: bool):
    lac = tmp_path / "lac"
    (lac / ".lake").mkdir(parents=True, exist_ok=True)
    (lac / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    if cache:
        (lac / ".lake" / "build").mkdir(parents=True, exist_ok=True)
    return lac


def _dry_run(pinned, available):
    return {
        "backend": {
            "requested": "auto", "pinned": pinned, "available": available,
            "chosen": None, "would_write_pin": False,
        },
        "verdict": "REFUS" if pinned is None else "ADMIS",
    }


def _prepare(monkeypatch, dry_run):
    appels = []

    def capture(argv, timeout):
        appels.append(argv)
        return 0, json.dumps({"run_id": "test", "status": "done", "child_exit_code": 0}), ""

    monkeypatch.setattr(nbu, "_run_capture", capture)
    monkeypatch.setattr(nbu, "_organ_dry_run", lambda organ, cwd: dry_run)
    monkeypatch.delenv("LEAN_EXEC_BACKEND", raising=False)
    nbu._ORGAN_BACKEND_CACHE.clear()
    return appels


def test_cache_sans_epinglage_connue_backend_explicite(monkeypatch, tmp_path):
    appels = _prepare(monkeypatch, _dry_run(None, ["wsl"]))
    lac = _lac(tmp_path, cache=True)
    assert nbu._organ_run(str(lac), ["lake", "build"], 5, organ="organ.py")[0] == 0
    argv = appels[-1]
    i = argv.index("--backend")
    assert argv[i + 1] == "wsl" and i < argv.index("--")


def test_lac_deja_epingle_laisse_l_auto_epinglage(monkeypatch, tmp_path):
    appels = _prepare(monkeypatch, _dry_run("wsl", ["wsl"]))
    lac = _lac(tmp_path, cache=True)
    assert nbu._organ_run(str(lac), ["lake", "build"], 5, organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]


def test_lac_sans_cache_laisse_l_auto_epinglage(monkeypatch, tmp_path):
    appels = _prepare(monkeypatch, _dry_run(None, ["wsl"]))
    lac = _lac(tmp_path, cache=False)
    assert nbu._organ_run(str(lac), ["lake", "build"], 5, organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]


def test_dry_run_muet_ne_bloque_pas(monkeypatch, tmp_path):
    appels = _prepare(monkeypatch, None)
    lac = _lac(tmp_path, cache=True)
    assert nbu._organ_run(str(lac), ["lake", "build"], 5, organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]


def test_variable_d_environnement_prime_sur_l_auto_detection(monkeypatch, tmp_path):
    appels = _prepare(monkeypatch, _dry_run(None, ["wsl"]))
    monkeypatch.setenv("LEAN_EXEC_BACKEND", "native")
    lac = _lac(tmp_path, cache=True)
    assert nbu._organ_run(str(lac), ["lake", "build"], 5, organ="organ.py")[0] == 0
    argv = appels[-1]
    i = argv.index("--backend")
    assert argv[i + 1] == "native"


def test_parse_json_block_sans_run_id():
    """Le dry-run rend un objet SANS ``run_id`` : un parseur exigeant cette
    clef dirait « organe muet » sur une reponse pleine."""
    brut = json.dumps({"backend": {"pinned": None, "available": ["wsl"]}})
    assert nbu._parse_json_block(brut)["backend"]["available"] == ["wsl"]
    assert nbu._parse_json_block("") is None
    assert nbu._parse_json_block("pas du json") is None
