"""Le rejeu sur la base doit prouver le résultat de chaque test."""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import pr_gate_red_decide as decide  # noqa: E402
import pr_gate_red_replay as replay  # noqa: E402


def git(*args):
    return subprocess.run(
        ["git", *args], check=True, capture_output=True, encoding="utf-8"
    ).stdout


@pytest.fixture
def depot(tmp_path, monkeypatch):
    for key in (
        "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_TEMPLATE_DIR", "GIT_CONFIG_COUNT", "GIT_CONFIG", "GIT_CONFIG_PARAMETERS",
        "PYTEST_ADDOPTS", "PYTEST_PLUGINS", "PYTHONPATH",
    ):
        monkeypatch.delenv(key, raising=False)
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", os.devnull)
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    monkeypatch.setenv("PYTEST_DISABLE_PLUGIN_AUTOLOAD", "1")
    repo = tmp_path / "repo"
    repo.mkdir()
    monkeypatch.chdir(repo)
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    git("init", "-q")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "Test")
    git("config", "gc.auto", "0")
    git("config", "maintenance.auto", "false")
    Path("test_mix.py").write_text('''import pytest

def test_ok(): pass

def test_ko(): assert 1 == 2

@pytest.mark.skip(reason="non execute")
def test_skip(): pass

@pytest.mark.xfail(reason="attendu")
def test_xfail(): assert 1 == 2

@pytest.mark.xfail(reason="succes inattendu non strict")
def test_xpass(): pass

@pytest.mark.xfail(strict=True, reason="succes inattendu")
def test_xpass_strict(): pass

@pytest.mark.xfail(False, reason="autre plateforme")
def test_marque_inactive(): pass

@pytest.mark.parametrize("val", [1, 2])
def test_param(val): pass

@pytest.fixture
def casse(): raise ValueError("fixture")

def test_fixture(casse): pass

@pytest.fixture
def mauvais_teardown():
    yield
    raise ValueError("teardown")

def test_ko_teardown(mauvais_teardown): assert 1 == 2
''', encoding="utf-8")
    Path("test_vide.py").write_text("# aucun test\n", encoding="utf-8")
    Path("test_collecte.py").write_text('raise ValueError("collecte")\n', encoding="utf-8")
    Path("test_artefact.py").write_text(
        'from pathlib import Path\n'
        'def test_ecrit():\n'
        '    Path("resultat.txt").write_text("ok")\n',
        encoding="utf-8",
    )
    git("add", ".")
    git("commit", "-qm", "base")
    avant = git("worktree", "list", "--porcelain")
    yield
    assert git("worktree", "list", "--porcelain") == avant
    assert git("status", "--porcelain") == ""


def _ligne(nodeid, verdict="candidat_introduit_par_la_pr"):
    return {"test": nodeid, "kind": "test", "verdict": verdict}


def test_un_fichier_rouge_ne_prouve_pas_le_resultat_de_tous_ses_tests(depot):
    # La collecte et le fichier absent ne doivent pas empêcher le rejeu suivant.
    resultat = replay.replay_on_base("HEAD", ["test_collecte.py", "absent.py", "test_vide.py", "test_mix.py"])
    assert json.loads(json.dumps(resultat)) == {
        "test_collecte.py": [], "absent.py": [], "test_vide.py": [], "test_mix.py": ["test_mix.py::test_ko"],
    }
    lignes = {
        nom: _ligne("test_mix.py::" + nom, "inconnu")
        for nom in ("test_ok", "test_ko", "test_param[1]", "test_marque_inactive")
    }
    inconnus = {
        "test_mix.py::test_skip": "ignore",
        "test_mix.py::test_xfail": "echec attendu (XFAIL) lors du rejeu",
        "test_mix.py::test_xpass_strict": "succes inattendu du corps du test (XPASS strict) lors du rejeu",
        "test_mix.py::test_xpass": "succes inattendu du corps du test (XPASS non strict) lors du rejeu",
        "test_mix.py::test_param[3]": "identifiant absent du rejeu",
        "test_mix.py::test_fixture": "fixture",
        "test_mix.py::test_ko_teardown": "fixture",
        "test_collecte.py::test_x": "collecte",
        "test_vide.py::test_x": "aucun test collecte ou selectionne",
        "absent.py::test_x": "fichier absent",
    }
    lignes.update({nom: _ligne(nom) for nom in inconnus})
    decide.apply_replay(list(lignes.values()), resultat)
    assert lignes["test_ko"]["verdict"] == "herite_de_la_base"
    for nom in ("test_ok", "test_param[1]", "test_marque_inactive"):
        assert lignes[nom]["verdict"] == "candidat_introduit_par_la_pr"
    for nom, indice in inconnus.items():
        assert lignes[nom]["verdict"] == "inconnu", nom
        assert indice in lignes[nom]["raison"], nom
        assert lignes[nom]["remede"], nom
    for nom in ("test_mix.py::test_xfail", "test_mix.py::test_xpass",
                "test_mix.py::test_xpass_strict", "test_mix.py::test_param[3]"):
        assert lignes[nom]["raison"] == inconnus[nom]


def test_un_delai_ne_constitue_pas_une_reussite(depot, monkeypatch):
    # Simuler seulement le délai du fils pytest, pour ne pas dépendre de la charge CI.
    run = subprocess.run

    def avec_delai(args, **kwargs):
        if args[0] == sys.executable:
            raise subprocess.TimeoutExpired(args, kwargs["timeout"])
        return run(args, **kwargs)

    monkeypatch.setattr(subprocess, "run", avec_delai)
    resultat = replay.replay_on_base("HEAD", ["test_mix.py"])
    ligne = _ligne("test_mix.py::test_ok")
    decide.apply_replay([ligne], resultat)
    assert ligne["verdict"] == "inconnu"
    assert "delai" in ligne["raison"]


def test_un_artefact_est_signale_sans_perdre_le_diagnostic(depot, tmp_path, capsys):
    try:
        resultat = replay.replay_on_base("HEAD", ["test_mix.py", "test_artefact.py"])
        assert resultat["test_mix.py"] == ["test_mix.py::test_ko"]
        arbre, = tmp_path.glob("classify-pr-gate-red-*")
        sortie = capsys.readouterr()
        assert str(arbre) in sortie.err
        assert not sortie.out
        assert (arbre / "resultat.txt").read_text() == "ok"
    finally:
        for arbre in tmp_path.glob("classify-pr-gate-red-*"):
            (arbre / "resultat.txt").unlink(missing_ok=True)
            git("worktree", "remove", str(arbre))


def test_preuves_absentes_vides_et_erreur_prioritaire():
    resultat = replay.Releve()
    resultat["test_a.py"] = ["test_a.py::test_ko"]
    resultat.preuves["test_a.py"] = {
        "erreur": "collecte incomplete",
        "rapports": {"test_a.py::test_ok": [
            ["setup", "passed", False], ["call", "passed", False],
            ["teardown", "passed", False],
        ]},
    }
    resultat.preuves["test_b.py"] = {"rapports": {"test_b.py::test_vide": []}}
    lignes = [_ligne(n) for n in (
        "test_a.py::test_ko", "test_a.py::test_ok", "test_b.py::test_vide",
        "test_b.py::test_absent[1]", "test_c.py::test_x",
    )]
    decide.apply_replay(lignes, resultat)
    assert all(ligne["verdict"] == "inconnu" for ligne in lignes)
    assert [ligne["raison"] for ligne in lignes] == [
        "collecte incomplete", "collecte incomplete",
        "preuve du rejeu incomplete ou ambigue", "identifiant absent du rejeu",
        "preuve du rejeu indisponible",
    ]
