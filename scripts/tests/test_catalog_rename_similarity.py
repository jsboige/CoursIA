"""Historique des carnets retouchés pendant un déplacement de dossier (#26198)."""

import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import generate_catalog as catalog  # noqa: E402
from nommage import rename_ledger_io as ledger  # noqa: E402

OLD = "MyIA.AI.Notebooks/InformationCalcul/Complexity"
NEW = "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity"
LATE = "Complexity-08g-Regle110AG-Compression-Python.ipynb"


def _git(repo, *args, **env):
    return subprocess.run(
        ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false", *args],
        cwd=repo, env={**os.environ, **env}, check=True, capture_output=True,
        text=True, encoding="utf-8",
    ).stdout


def _commit(repo, day):
    stamp = f"2026-12-{day}T08:00:00+00:00"
    _git(repo, "add", "--all")
    _git(repo, "commit", "-m", stamp, GIT_AUTHOR_DATE=stamp, GIT_COMMITTER_DATE=stamp)


def _content(tag, changes=0):
    # Cent lignes distinctes de même taille, sous les 64 octets du bloc Git.
    return "".join(f"{tag}-{i:03d}".ljust(60, "y" if i < changes else "x") + "\n"
                   for i in range(100)).encode("ascii")


def test_historique_r085_r099_et_homonyme_independant(tmp_path, monkeypatch):
    """Le registre complète -M100% sans confondre déplacement, copie et homonyme."""
    _git(tmp_path, "init", "-q")
    old, new = tmp_path / OLD, tmp_path / NEW
    old.mkdir(parents=True)
    new.mkdir(parents=True)
    changes = {"retouche.ipynb": 15, LATE: 1, "exact1.ipynb": 0, "exact2.ipynb": 0,
               "homonyme.ipynb": 100}
    for name in [*changes, "copie.ipynb"]:
        (old / name).write_bytes(_content(name))
    _commit(tmp_path, "11")

    for name, count in changes.items():
        (old / name).unlink()
        (new / name).write_bytes(_content(name, count))
    (new / "copie.ipynb").write_bytes((old / "copie.ipynb").read_bytes())
    _commit(tmp_path, "12")

    # Mesurer les scores sur les objets de la fixture, sans les attribuer au
    # journal de production (qui doit fonctionner même sans ces blobs).
    diff = _git(tmp_path, "diff-tree", "-r", "-M", "--name-status", "HEAD^", "HEAD")
    assert f"R085\t{OLD}/retouche.ipynb\t{NEW}/retouche.ipynb" in diff
    assert f"R099\t{OLD}/{LATE}\t{NEW}/{LATE}" in diff
    assert diff.count("R100\t") == 2
    assert f"D\t{OLD}/homonyme.ipynb" in diff
    assert f"A\t{NEW}/homonyme.ipynb" in diff

    monkeypatch.setattr(catalog, "REPO_ROOT", tmp_path)
    prefix = NEW.removeprefix("MyIA.AI.Notebooks/") + "/"
    before = catalog.build_git_metadata()
    for name in ("retouche.ipynb", LATE):
        assert before[prefix + name]["revisions"] == 1

    # L'entrée de 08g vient du registre livré, pas d'un alias simulé.
    rows = [row for row in catalog._load_rename_ledger_rows(ROOT)
            if row[0] == f"{OLD}/{LATE}"]
    assert rows == [(f"{OLD}/{LATE}", f"{NEW}/{LATE}", "2026-12-12")]
    ledger.append_rows(tmp_path, "fixture", [
        (*rows[0], "test"),
        (f"{OLD}/retouche.ipynb", f"{NEW}/retouche.ipynb", "2026-12-12", "test"),
    ], date="2026-12-12")
    after = catalog.build_git_metadata()
    for name in ("retouche.ipynb", LATE, "exact1.ipynb", "exact2.ipynb"):
        entry = after[prefix + name]
        assert entry["revisions"] == 2
        assert entry["first_commit"] == "2026-12-11"
        assert entry["last_validation"] == "2026-12-12"
    for name in ("copie.ipynb", "homonyme.ipynb"):
        entry = after[prefix + name]
        assert entry == before[prefix + name]
        assert entry["revisions"] == 1
        assert entry["first_commit"] == "2026-12-12"
