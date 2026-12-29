"""La demande de backend d'execution Lean traverse l'appelant (#35514).

Trois maillons sont verifies ici, chacun par son propre temoin :

1. l'appelant -- le lanceur du prouveur -- decide s'il DEMANDE un backend,
   et ne le devine jamais ;
2. le contrat de l'environnement -- ``LEAN_EXEC_BACKEND`` -- porte la
   demande jusqu'au client ``lean_notebook_utils`` ;
3. le client transmet la demande a l'organe sous forme de ``--backend``,
   apres le ``--`` de separation.

Ce que la revue du coordinateur du 29/12/2026 demande sur #35514 : « garder
le refus ; que le lanceur du prouveur passe ``LEAN_EXEC_BACKEND``, que la
fonction lit deja ». Le refus de l'organe n'est donc pas teste ici : il
vient de l'organe lui-meme, et ce module ne fait que lui laisser la main.
"""

import ast
import importlib.util
import json
import os
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
AGENT_TESTS = ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"
HELPER = AGENT_TESTS / "lean_backend_request.py"
CLIENT = ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "lean_notebook_utils.py"
LANCEUR = AGENT_TESTS / "run_prover_bg.py"


def _charger(path: Path, nom: str):
    spec = importlib.util.spec_from_file_location(nom, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def demande():
    return _charger(HELPER, "lean_backend_request_test")


@pytest.fixture(scope="module")
def client():
    return _charger(CLIENT, "nbu_backend_test")


# --- 1. l'appelant decide, il ne devine pas -------------------------------


def test_sans_demande_aucun_backend(demande):
    backend, motif = demande.decider_backend(None, {})
    assert backend is None
    assert "organe" in motif


def test_l_option_l_emporte_sur_l_environnement(demande):
    env = {demande.VARIABLE_ENV: "wsl"}
    backend, motif = demande.decider_backend("native", env)
    assert backend == "native"
    assert "--lean-backend" in motif


def test_l_environnement_seul_suffit(demande):
    backend, motif = demande.decider_backend(None, {demande.VARIABLE_ENV: "wsl"})
    assert backend == "wsl"
    assert demande.VARIABLE_ENV in motif


def test_auto_herite_est_une_absence_et_est_retire(demande):
    env = {demande.VARIABLE_ENV: " auto "}
    backend, motif = demande.decider_backend(None, env)
    assert backend is None
    assert "auto" in motif

    backend, _ = demande.appliquer_backend(None, env)
    assert backend is None
    assert demande.VARIABLE_ENV not in env


def test_demande_hors_organe_refusee(demande):
    with pytest.raises(demande.DemandeBackendInvalide):
        demande.decider_backend("invalide", {})
    with pytest.raises(demande.DemandeBackendInvalide):
        demande.decider_backend(None, {demande.VARIABLE_ENV: "invalide"})


def test_application_pose_la_variable_et_ne_touche_rien_sinon(demande):
    env = {}
    backend, _ = demande.appliquer_backend("native", env)
    assert backend == "native"
    assert env[demande.VARIABLE_ENV] == "native"

    env_vide = {}
    backend, _ = demande.appliquer_backend(None, env_vide)
    assert backend is None
    assert demande.VARIABLE_ENV not in env_vide


def test_les_backends_de_l_organe_sont_les_seuls_admis(demande):
    assert demande.BACKENDS_ORGANE == ("native", "wsl")


# --- 2. le lanceur expose la demande et l'applique -------------------------


def _arbre_lanceur():
    return ast.parse(LANCEUR.read_text(encoding="utf-8"))


def test_le_lanceur_expose_l_option_avec_les_choix_de_l_organe(demande):
    trouve = False
    for node in ast.walk(_arbre_lanceur()):
        if not isinstance(node, ast.Call):
            continue
        if getattr(node.func, "attr", "") != "add_argument":
            continue
        if not node.args:
            continue
        premier = node.args[0]
        if not isinstance(premier, ast.Constant) or premier.value != "--lean-backend":
            continue
        trouve = True
        mots = {kw.arg: kw.value for kw in node.keywords if kw.arg}
        assert "choices" in mots, "l'option doit lister les backends de l'organe"
        valeurs = mots["choices"]
        # Les choix viennent de la constante unique du module d'appelant :
        # le lanceur n'a pas sa propre liste a maintenir.
        assert isinstance(valeurs, ast.Call)
        assert getattr(valeurs.func, "id", "") == "list"
        assert [elt.id for elt in valeurs.args] == ["BACKENDS_ORGANE"]
        assert isinstance(mots["default"], ast.Constant)
        assert mots["default"].value is None
    assert trouve, "l'option --lean-backend doit exister dans le lanceur"


def test_le_lanceur_applique_la_demande_avant_le_run():
    source = LANCEUR.read_text(encoding="utf-8")
    assert "from lean_backend_request import" in source
    appelle = False
    for node in ast.walk(_arbre_lanceur()):
        if isinstance(node, ast.Call) and getattr(node.func, "id", "") == "appliquer_backend":
            appelle = True
    assert appelle, "le lanceur doit appliquer la demande de backend"


# --- 3. le contrat de l'environnement atteint l'organe ---------------------


def test_le_client_transmet_la_demande_a_l_organe(demande, client, monkeypatch, tmp_path):
    appels = []

    def capture(argv, timeout):
        appels.append(argv)
        return 0, json.dumps({"run_id": "test", "status": "done",
                               "child_exit_code": 0}), ""

    monkeypatch.setattr(client, "_run_capture", capture)
    monkeypatch.delenv("LEAN_EXEC_BACKEND", raising=False)
    assert client._organ_run(str(tmp_path), ["lake", "build"], 5,
                             organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]

    monkeypatch.setenv("LEAN_EXEC_BACKEND", "native")
    assert client._organ_run(str(tmp_path), ["lake", "build"], 5,
                             organ="organ.py")[0] == 0
    argv = appels[-1]
    i = argv.index("--backend")
    assert argv[i + 1] == "native" and i < argv.index("--")

    monkeypatch.setenv("LEAN_EXEC_BACKEND", "auto")
    backend, motif = demande.appliquer_backend(None, os.environ)
    assert backend is None and "auto" in motif
    assert "LEAN_EXEC_BACKEND" not in os.environ
    assert client._organ_run(str(tmp_path), ["lake", "build"], 5,
                             organ="organ.py")[0] == 0
    assert "--backend" not in appels[-1]


def test_le_client_rend_visible_un_backend_invalide(client, monkeypatch, tmp_path):
    monkeypatch.setenv("LEAN_EXEC_BACKEND", "invalide")
    monkeypatch.setattr(client, "_run_capture", lambda *a: (2, "", "invalid choice"))
    rc, _, erreur = client._organ_run(str(tmp_path), ["lake", "build"], 5,
                                      organ="organ.py")
    assert rc == -2 and "invalid choice" in erreur
