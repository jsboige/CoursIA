"""Comparaison bornée de candidats de renommage du catalogue."""

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))
import generate_catalog as catalog  # noqa: E402


def git(repo, *args):
    return subprocess.run(
        ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false", *args],
        cwd=repo, check=True, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    ).stdout.strip()


def content(name, changed):
    return "".join(f"{name}-{i:03d}".ljust(60, "y" if i < changed else "x") + "\n"
                   for i in range(100))


def test_paires_renommees_copie_et_homonyme(tmp_path, monkeypatch):
    git(tmp_path, "init", "-q")
    old = "MyIA.AI.Notebooks/ancien"
    new = "MyIA.AI.Notebooks/nouveau"
    for directory in (old, new):
        (tmp_path / directory).mkdir(parents=True)
    for name in ("r85", "r99", "copie", "homonyme", "exact"):
        (tmp_path / old / f"{name}.ipynb").write_bytes(content(name, 0).encode("utf-8"))
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "initial")
    for name, changes in (("r85", 15), ("r99", 1), ("homonyme", 100)):
        (tmp_path / old / f"{name}.ipynb").unlink()
        (tmp_path / new / f"{name}.ipynb").write_bytes(content(name, changes).encode("utf-8"))
    (tmp_path / new / "copie.ipynb").write_bytes(content("copie", 0).encode("utf-8"))
    (tmp_path / old / "exact.ipynb").rename(tmp_path / new / "exact.ipynb")
    git(tmp_path, "add", "-A")
    git(tmp_path, "commit", "-qm", "deplacement")
    commit = git(tmp_path, "rev-parse", "HEAD")
    monkeypatch.setattr(catalog, "REPO_ROOT", tmp_path)
    commits, _ = catalog._run_git_log()
    candidates = catalog.find_rename_candidates(commits)
    assert {item["nouveau"] for item in candidates} == {
        f"{new}/r85.ipynb", f"{new}/r99.ipynb", f"{new}/homonyme.ipynb"
    }
    assert all(item["commit"] == commit and not item["ambigu"] for item in candidates)
    assert any((f"{old}/exact.ipynb", f"{new}/exact.ipynb") in c["renames"]
               for c in commits)
    for name, score in (("r85", "R085"), ("r99", "R099")):
        result = catalog.inspect_rename_candidate(
            commit, f"{old}/{name}.ipynb", f"{new}/{name}.ipynb")
        assert result.startswith(score + "\t")
    copy = catalog.inspect_rename_candidate(commit, f"{old}/copie.ipynb", f"{new}/copie.ipynb")
    assert copy.startswith("A\t")
    different = catalog.inspect_rename_candidate(
        commit, f"{old}/homonyme.ipynb", f"{new}/homonyme.ipynb")
    assert "R0" not in different and "D\t" in different and "A\t" in different


def test_decouverte_ambigue_et_hors_perimetre():
    commits = [{
        "sha": "abcdef0123", "deleted": [
            "MyIA.AI.Notebooks/a/meme.ipynb", "MyIA.AI.Notebooks/b/meme.ipynb",
            "ailleurs/meme.ipynb", "MyIA.AI.Notebooks/a/autre.txt"],
        "added": ["MyIA.AI.Notebooks/c/meme.ipynb",
                  "MyIA.AI.Notebooks/d/meme.ipynb", "ailleurs/meme.ipynb",
                  "MyIA.AI.Notebooks/c/autre.txt"],
    }]
    result = catalog.find_rename_candidates(commits)
    assert len(result) == 4
    assert all(row["ambigu"] for row in result)
    assert {(row["ancien"], row["nouveau"]) for row in result} == {
        (f"MyIA.AI.Notebooks/{old}/meme.ipynb", f"MyIA.AI.Notebooks/{new}/meme.ipynb")
        for old in ("a", "b") for new in ("c", "d")
    }


def test_options_cli(monkeypatch, capsys):
    monkeypatch.setattr(catalog, "_run_git_log", lambda **kw: ([], 0.0))
    monkeypatch.setattr(sys, "argv", ["catalog", "--candidats-renommages"])
    catalog.main()
    payload = json.loads(capsys.readouterr().out)
    assert payload["candidats"] == []
    assert "Aucune similarité" in payload["limites"]
    monkeypatch.setattr(sys, "argv", ["catalog", "--candidats-renommages", "--audit-renommages"])
    with pytest.raises(SystemExit) as conflict:
        catalog.main()
    assert conflict.value.code == 2
    monkeypatch.setattr(sys, "argv", ["catalog", "--candidat-renommage", "--help", "a", "b"])
    with pytest.raises(SystemExit) as exc:
        catalog.main()
    assert exc.value.code != 0


def test_argument_invalide_et_erreur_git(tmp_path, monkeypatch):
    monkeypatch.setattr(catalog, "REPO_ROOT", tmp_path)
    with pytest.raises(ValueError):
        catalog.inspect_rename_candidate("--help", "a", "b")
    with pytest.raises(catalog.GitMetadataUnavailable):
        catalog.inspect_rename_candidate("abcdef0123", "MyIA.AI.Notebooks/a.ipynb",
                                         "MyIA.AI.Notebooks/b.ipynb")


def test_clone_partiel_sans_telechargement(tmp_path, monkeypatch):
    source = tmp_path / "source"
    source.mkdir()
    git(source, "init", "-q")
    git(source, "config", "uploadpack.allowFilter", "true")
    old = "MyIA.AI.Notebooks/ancien/a.ipynb"
    new = "MyIA.AI.Notebooks/nouveau/a.ipynb"
    (source / old).parent.mkdir(parents=True)
    (source / new).parent.mkdir(parents=True)
    (source / old).write_bytes(content("a", 0).encode())
    git(source, "add", ".")
    git(source, "commit", "-qm", "initial")
    (source / old).rename(source / new)
    (source / new).write_bytes(content("a", 15).encode())
    git(source, "add", "-A")
    git(source, "commit", "-qm", "deplacement")
    commit = git(source, "rev-parse", "HEAD")
    clone = tmp_path / "partiel"
    git(tmp_path, "clone", "--filter=blob:none", "--no-checkout", source.as_uri(), str(clone))
    # Le serveur local reste accessible : un succès signalerait un fetch indésirable.
    monkeypatch.setattr(catalog, "REPO_ROOT", clone)
    commits, _ = catalog._run_git_log(no_lazy_fetch=True)
    assert catalog.find_rename_candidates(commits)[0]["commit"] == commit
    with pytest.raises(catalog.GitMetadataUnavailable):
        catalog.inspect_rename_candidate(commit, old, new)


def test_reseau_desactive(monkeypatch, tmp_path):
    monkeypatch.setattr(catalog, "REPO_ROOT", tmp_path)
    def run(*args, **kwargs):
        assert kwargs["env"]["GIT_NO_LAZY_FETCH"] == "1"
        assert kwargs["timeout"] == catalog.GIT_LOG_TIMEOUT_SECONDS
        return subprocess.CompletedProcess(args[0], 0, stdout="", stderr="")
    monkeypatch.setattr(catalog.subprocess, "run", run)
    assert catalog.inspect_rename_candidate("abcdef0123", "MyIA.AI.Notebooks/a.ipynb",
                                            "MyIA.AI.Notebooks/b.ipynb") == ""


def test_noms_modifies_ambiguite_et_borne():
    module = catalog.rename_candidates
    prefix = "MyIA.AI.Notebooks/"
    commits = [
        {"sha": "petit", "deleted": [prefix + "a/Foo.ipynb", prefix + "b/Foo.ipynb"],
         "added": [prefix + "c/foo.ipynb", prefix + "c/Food.ipynb"]},
        {"sha": "trop-grand", "deleted": [prefix + "x/a.ipynb"] * 3,
         "added": [prefix + "x/b.ipynb"] * 2},
    ]
    result = module.find_changed_name_candidates(commits, max_pairs=4)
    assert len(result["candidats"]) == 4
    assert all(item["ambigu"] for item in result["candidats"])
    assert result["commits_omis"] == [{"commit": "trop-grand", "paires": 6}]
    assert any(item["proximite_nom"] == 1 for item in result["candidats"])
    with pytest.raises(ValueError):
        module.find_changed_name_candidates(commits, max_pairs=0)


def test_ambiguite_inclut_alternative_de_meme_nom():
    prefix = "MyIA.AI.Notebooks/"
    commits = [{"sha": "abc", "deleted": [prefix + "a/Foo.ipynb"],
                "added": [prefix + "b/Foo.ipynb", prefix + "b/foo.ipynb"]}]
    result = catalog.rename_candidates.find_changed_name_candidates(commits)
    assert len(result["candidats"]) == 1
    assert result["candidats"][0]["nouveau"] == prefix + "b/foo.ipynb"
    assert result["candidats"][0]["ambigu"] is True


def test_noms_modifies_sur_vrai_depot_git(tmp_path, monkeypatch):
    git(tmp_path, "init", "-q")
    old = "MyIA.AI.Notebooks/ancien/Cours-01.ipynb"
    new = "MyIA.AI.Notebooks/nouveau/cours-01b.ipynb"
    (tmp_path / old).parent.mkdir(parents=True)
    (tmp_path / new).parent.mkdir(parents=True)
    (tmp_path / old).write_bytes(content("cours", 0).encode())
    git(tmp_path, "add", ".")
    git(tmp_path, "commit", "-qm", "initial")
    (tmp_path / old).unlink()
    (tmp_path / new).write_bytes(content("cours", 15).encode())
    git(tmp_path, "add", "-A")
    git(tmp_path, "commit", "-qm", "renommage")
    commit = git(tmp_path, "rev-parse", "HEAD")
    monkeypatch.setattr(catalog, "REPO_ROOT", tmp_path)
    commits, _ = catalog._run_git_log(no_lazy_fetch=True)
    result = catalog.rename_candidates.find_changed_name_candidates(commits)
    assert [(row["ancien"], row["nouveau"]) for row in result["candidats"]] == [(old, new)]
    assert result["commits_omis"] == []
    assert catalog.inspect_rename_candidate(commit, old, new).startswith("R085\t")


def test_cli_noms_modifies_sans_reseau(monkeypatch, capsys):
    def fake_log(**kwargs):
        assert kwargs == {"no_lazy_fetch": True}
        return ([{"sha": "abc", "deleted": ["MyIA.AI.Notebooks/a/Foo.ipynb"],
                  "added": ["MyIA.AI.Notebooks/a/foo.ipynb"]}], 0.0)
    monkeypatch.setattr(catalog, "_run_git_log", fake_log)
    monkeypatch.setattr(sys, "argv", ["rename_candidates", "--min-ratio", "0.9"])
    catalog.rename_candidates.main()
    payload = json.loads(capsys.readouterr().out)
    assert len(payload["candidats"]) == 1
    assert payload["commits_omis"] == []
    assert "pas des contenus" in payload["limites"]


def test_cli_noms_modifies_signale_echec_git(monkeypatch, capsys):
    def fail(**kwargs):
        raise catalog.GitMetadataUnavailable("objets indisponibles")
    monkeypatch.setattr(catalog, "_run_git_log", fail)
    monkeypatch.setattr(sys, "argv", ["rename_candidates"])
    with pytest.raises(SystemExit) as exc:
        catalog.rename_candidates.main()
    assert exc.value.code == 1
    assert "objets indisponibles" in capsys.readouterr().err
