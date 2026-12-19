"""Tests de la garde CI en cliquet des identifiants stables (#30906 tranche 1).

La garde reutilise deux organes deja testes (filtre PR-introduit, lecteur
d'identifiant) ; on teste sa logique propre : la selection des carnets AJOUTES
(A seulement, ni M ni R), le respect du filtre d'appartenance a la PR, et les
trois sorties de `main` (propre / carnet sans id ou hors format / fichier
absent au checkout).
"""
from __future__ import annotations

import io
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))  # scripts/ci
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "notebook_tools"))

import check_new_notebook_ids as guard  # noqa: E402


def _mk_nb(dirpath: Path, name: str, with_id: bool) -> Path:
    dirpath.mkdir(parents=True, exist_ok=True)
    p = dirpath / name
    metadata = (
        {"coursia": {"id": "nb-0123456789"}} if with_id else {"kernelspec": {"name": "python3"}}
    )
    nb = {"cells": [], "metadata": metadata, "nbformat": 4, "nbformat_minor": 5}
    p.write_text(json.dumps(nb, indent=2), encoding="utf-8")
    return p


# --- selection des carnets ajoutes ---


def test_new_notebook_paths_only_added():
    rows = [
        ("A", "S/A.ipynb", "S/A.ipynb"),
        ("M", "S/B.ipynb", "S/B.ipynb"),
        ("R100", "S/old.ipynb", "S/new.ipynb"),
    ]
    assert guard.new_notebook_paths(rows, None) == ["S/A.ipynb"]


def test_new_notebook_paths_respects_owned():
    rows = [
        ("A", "S/A.ipynb", "S/A.ipynb"),
        ("A", "S/B.ipynb", "S/B.ipynb"),
    ]
    # B n'est pas propre a la PR : le filtre le retire avant la selection A.
    assert guard.new_notebook_paths(rows, {"S/A.ipynb"}) == ["S/A.ipynb"]


def test_new_notebook_paths_deletion_not_added():
    rows = [("D", "S/gone.ipynb", "S/gone.ipynb")]
    assert guard.new_notebook_paths(rows, None) == []


# --- sorties de main ---


def _run_main(tmp_path, stdin_text, owned, monkeypatch, capsys):
    import filter_pr_introduced_notebooks as fpi

    monkeypatch.setattr(fpi, "pr_owned_paths", lambda *a, **k: owned)
    monkeypatch.setattr(sys, "stdin", io.StringIO(stdin_text))
    code = guard.main(["--base", "origin/main", "--repo-root", str(tmp_path)])
    return code, capsys.readouterr()


def test_main_added_with_id_passes(tmp_path, monkeypatch, capsys):
    _mk_nb(tmp_path / "S", "A.ipynb", with_id=True)
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 0, out


def test_main_added_without_id_fails(tmp_path, monkeypatch, capsys):
    _mk_nb(tmp_path / "S", "A.ipynb", with_id=False)
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 1
    assert "sans identifiant" in out.err


def test_main_added_bad_format_fails(tmp_path, monkeypatch, capsys):
    p = _mk_nb(tmp_path / "S", "A.ipynb", with_id=True)
    nb = json.loads(p.read_text(encoding="utf-8"))
    nb["metadata"]["coursia"]["id"] = "nb-TOOLONG"
    p.write_text(json.dumps(nb), encoding="utf-8")
    code, out = _run_main(tmp_path, "A\tS/A.ipynb\n", {"S/A.ipynb"}, monkeypatch, capsys)
    assert code == 1
    assert "hors format" in out.err


def test_main_modified_notebook_ignored(tmp_path, monkeypatch, capsys):
    # Un M sans id n'est PAS un ajout : le cliquet ne le vise pas.
    _mk_nb(tmp_path / "S", "B.ipynb", with_id=False)
    code, _ = _run_main(tmp_path, "M\tS/B.ipynb\n", {"S/B.ipynb"}, monkeypatch, capsys)
    assert code == 0


def test_main_added_missing_file_exit2(tmp_path, monkeypatch, capsys):
    code, out = _run_main(tmp_path, "A\tS/ghost.ipynb\n", {"S/ghost.ipynb"}, monkeypatch, capsys)
    assert code == 2
    assert "absent au checkout" in out.err


def test_main_added_copy_duplicate_fails(tmp_path, monkeypatch, capsys):
    # Témoin du point 1 : un jumeau/decoupage cree par COPIE herite l'identifiant
    # de sa source ; la garde (format seul ne suffirait pas) detecte le doublon,
    # nomme l'autre porteur et donne le remede `mint --reissue`.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "source.ipynb", with_id=True)   # source pre-existante, id nb-0123456789
    _mk_nb(base, "copy.ipynb", with_id=True)      # copie : MEME identifiant
    rel = "MyIA.AI.Notebooks/S/copy.ipynb"
    code, out = _run_main(tmp_path, f"A\t{rel}\n", {rel}, monkeypatch, capsys)
    assert code == 1, out
    assert "deja porte par" in out.err
    assert "MyIA.AI.Notebooks/S/source.ipynb" in out.err
    assert "mint --reissue" in out.err


@pytest.mark.parametrize("quote_paths", ["true", "false"])
@pytest.mark.parametrize(("name", "champ_git_true", "champ_git_false"), [
    ("Créateur de mail personnalisé.ipynb",
     r'"MyIA.AI.Notebooks/S/Cr\303\251ateur de mail personnalis\303\251.ipynb"',
     "MyIA.AI.Notebooks/S/Créateur de mail personnalisé.ipynb"),
    pytest.param(
        'résumé\t"copie"\\303.ipynb',
        r'"MyIA.AI.Notebooks/S/r\303\251sum\303\251\t\"copie\"\\303.ipynb"',
        r'"MyIA.AI.Notebooks/S/résumé\t\"copie\"\\303.ipynb"',
        marks=pytest.mark.skipif(os.name == "nt", reason="tabulation, guillemets et antislash dans un nom POSIX"),
    ),
    pytest.param(
        "note\nmultiligne.ipynb",
        r'"MyIA.AI.Notebooks/S/note\nmultiligne.ipynb"',
        r'"MyIA.AI.Notebooks/S/note\nmultiligne.ipynb"',
        marks=pytest.mark.skipif(os.name == "nt", reason="saut de ligne dans un nom POSIX"),
    ),
])
def test_cli_sur_diff_git(tmp_path, quote_paths, name, champ_git_true, champ_git_false, monkeypatch):
    monkeypatch.setenv("PYTHONIOENCODING", "utf-8")

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=tmp_path)

    git("init", "-q")
    git("config", "user.name", "Test")
    git("config", "user.email", "test@example.invalid")
    git("config", "core.quotePath", quote_paths)
    dossier = tmp_path / "MyIA.AI.Notebooks" / "S"
    source = _mk_nb(dossier, "source.ipynb", with_id=False)
    git("add", ".")
    git("commit", "-qm", "base")
    base = git("rev-parse", "HEAD").decode("ascii").strip()
    ajout = _mk_nb(dossier, name, with_id=True)
    git("add", ".")
    git("commit", "-qm", "ajout")

    # Mesurer l’ajout par son chemin exact, même pour un nom contenant un séparateur.
    ajout_git = git("diff", "-z", "--name-status", "-M", base + "...HEAD", "--", "MyIA.AI.Notebooks/**/*.ipynb")
    assert ajout_git.split(b"\0") == [b"A", ajout.relative_to(tmp_path).as_posix().encode("utf-8"), b""]
    # Le workflow transmet un diff en lignes. Le filtre recoupe ce témoin
    # avec les chemins que le vrai dépôt attribue aux commits propres à la PR.
    champ = champ_git_true if quote_paths == "true" else champ_git_false
    diff = f"A\t{champ}\n".encode("utf-8")
    refs = ["--base", base, "--main-ref", base, "--head-ref", "HEAD"]
    ci = Path(guard.__file__).parent
    lignes = subprocess.check_output(
        [sys.executable, str(ci / "filter_pr_introduced_notebooks.py"), *refs],
        cwd=tmp_path, input=diff,
    )
    assert lignes == diff and lignes.startswith(b"A\t")

    def verifier(code, message):
        resultat = subprocess.run(
            [sys.executable, guard.__file__, *refs], cwd=tmp_path,
            input=lignes, capture_output=True,
        )
        assert resultat.returncode == code, resultat.stderr
        assert message in resultat.stderr
        return resultat.stderr.decode("utf-8")

    verifier(0, b"1 carnet(s) ajoute(s), tous identifies")
    source.write_bytes(ajout.read_bytes())
    diagnostic = verifier(1, b"deja porte par MyIA.AI.Notebooks/S/source.ipynb")
    assert len(diagnostic.splitlines()) == 2
    if "\n" in name:
        assert "chemin exact en un seul argument" in diagnostic
    elif "\\" in name:
        assert "ne peut pas resoudre ce chemin" in diagnostic
    else:
        commande = diagnostic.split("`python ", 1)[1].split("`", 1)[0]
        arguments = shlex.split(commande)
        outil = Path(guard.notebook_ids.__file__).relative_to(ci.parents[1])
        assert arguments == [outil.as_posix(), "mint", "--reissue", ajout.relative_to(tmp_path).as_posix()]
        (tmp_path / outil).parent.mkdir(parents=True)
        shutil.copyfile(guard.notebook_ids.__file__, tmp_path / outil)
        subprocess.run([sys.executable, *arguments, "--apply"], cwd=tmp_path, check=True)
        verifier(0, b"1 carnet(s) ajoute(s), tous identifies")
        assert guard.notebook_ids.read_id(source) == "nb-0123456789"
    _mk_nb(dossier, name, with_id=False)
    verifier(1, b"sans identifiant")
    ajout.unlink()
    verifier(2, b"absent au checkout")
