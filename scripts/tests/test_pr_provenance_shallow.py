"""Tests de detection d'un clone Git peu profond (#34161).

Les clones sont reels et locaux; la provenance doit refuser de conclure si
l'historique est tronque, y compris depuis un worktree.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import pr_provenance as pp  # noqa: E402
from test_pr_provenance import _Repo  # noqa: E402




def _source_with_pr_branch(tmp_path: Path) -> tuple[_Repo, str]:
    """Depot source : deux commits sur `main`, une branche `pr` avancee.

    Rend (repo, tete de la branche `pr`). La branche `pr` touche
    `own/pr.txt` ; `main` porte `base.txt` puis `main.txt`.
    """
    repo = _Repo(tmp_path / "source")
    repo.write("base.txt", "base\n")
    repo.commit("base.txt", message="base")
    repo.git("checkout", "-q", "-b", "pr")
    repo.write("own/pr.txt", "pr\n")
    head = repo.commit("own/pr.txt", message="pr work")
    repo.git("checkout", "-q", "main")
    repo.write("main.txt", "main\n")
    repo.commit("main.txt", message="main update")
    return repo, head


def _clone(source: _Repo, target: Path, *extra: str) -> None:
    subprocess.run(
        ["git", "clone", "-q", *extra, f"file://{source.root}", str(target)],
        check=True, capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    )


def test_shallow_clone_is_detected_and_provenance_refused(tmp_path, monkeypatch):
    # Clone reel --depth 1 : le fichier `.git/shallow` existe, et les deux
    # fonctions de chemins refusent de conclure (`None`, fail-CLOSED) au
    # lieu de rendre tout l'arbre comme modifie.
    _source, head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "shallow"
    _clone(_source, target, "--depth", "1")
    monkeypatch.chdir(target)

    assert (target / ".git" / "shallow").is_file()
    assert pp.is_shallow_repo() is True
    assert pp.files_against_main({"number": 1, "headRefOid": head}) is None
    assert pp.files_changed_against_main(
        {"number": 1, "headRefOid": head}) is None


def test_shallow_clone_worktree_detected_via_commondir(tmp_path, monkeypatch):
    # Worktree d'un clone --depth 1 : le fichier `shallow` vit dans le
    # commondir, pas dans le gitdir du worktree (`.git/worktrees/<nom>`)
    # ; la detection doit suivre le fichier `commondir` (#34171).
    _source, head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "shallow"
    _clone(_source, target, "--depth", "1")
    worktree = tmp_path / "shallow-wt"
    subprocess.run(["git", "-C", str(target), "worktree", "add", "-q",
                    str(worktree)], check=True, capture_output=True,
                   text=True, encoding="utf-8", errors="replace")
    monkeypatch.chdir(worktree)

    assert (target / ".git" / "shallow").is_file()
    assert not (worktree / ".git").is_dir()  # `.git` = fichier `gitdir:`
    assert pp.is_shallow_repo() is True
    assert pp.files_against_main({"number": 1, "headRefOid": head}) is None
    assert pp.files_changed_against_main(
        {"number": 1, "headRefOid": head}) is None


def test_full_clone_worktree_is_not_shallow(tmp_path, monkeypatch):
    # Controle : worktree d'un clone complet, detection negative.
    _source, head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "full"
    _clone(_source, target)
    worktree = tmp_path / "full-wt"
    subprocess.run(["git", "-C", str(target), "worktree", "add", "-q",
                    str(worktree)], check=True, capture_output=True,
                   text=True, encoding="utf-8", errors="replace")
    monkeypatch.chdir(worktree)

    assert pp.is_shallow_repo() is False
    assert pp.files_against_main({"number": 1, "headRefOid": head}) == [
        "own/pr.txt"]


def test_full_clone_is_not_shallow_and_provenance_measures(tmp_path, monkeypatch):
    # Controle sur le meme depot, clone complet : detection negative et
    # chemins reels de la branche `pr` (et non tout l'arbre).
    _source, head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "full"
    _clone(_source, target)
    monkeypatch.chdir(target)

    assert not (target / ".git" / "shallow").exists()
    assert pp.is_shallow_repo() is False
    assert pp.files_against_main({"number": 1, "headRefOid": head}) == [
        "own/pr.txt"]


def test_shallow_clone_detected_from_a_subdirectory(tmp_path, monkeypatch):
    # Depuis un sous-dossier, `.git` n'est pas dans le repertoire courant :
    # la detection remonte les parents, comme Git (#34171).
    _source, head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "shallow"
    _clone(_source, target, "--depth", "1")
    nested = target / "a" / "b"
    nested.mkdir(parents=True)
    monkeypatch.chdir(nested)

    assert not (nested / ".git").exists()
    assert pp.is_shallow_repo() is True
    assert pp.files_against_main({"number": 1, "headRefOid": head}) is None


def test_shallow_worktree_detected_from_a_subdirectory(tmp_path, monkeypatch):
    # Meme lecture depuis le sous-dossier d'un worktree : le `gitdir:` se
    # resout par rapport au dossier qui porte le fichier `.git`.
    _source, _head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "shallow"
    _clone(_source, target, "--depth", "1")
    worktree = tmp_path / "shallow-wt"
    subprocess.run(["git", "-C", str(target), "worktree", "add", "-q",
                    str(worktree)], check=True, capture_output=True,
                   text=True, encoding="utf-8", errors="replace")
    nested = worktree / "a"
    nested.mkdir()
    monkeypatch.chdir(nested)

    assert pp.is_shallow_repo() is True


def test_full_clone_subdirectory_is_not_shallow(tmp_path, monkeypatch):
    # Controle : le meme sous-dossier d'un clone complet.
    _source, _head = _source_with_pr_branch(tmp_path)
    target = tmp_path / "full"
    _clone(_source, target)
    nested = target / "a" / "b"
    nested.mkdir(parents=True)
    monkeypatch.chdir(nested)

    assert pp.is_shallow_repo() is False
