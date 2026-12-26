"""Regressions du diff Git et de la selection du lot lourd."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

from scripts.tests.test_heavy_batch import CI_DIR, _git, _repo, heavy_batch



def test_run_one_transmet_les_chemins_git_exacts_et_selectionne(tmp_path: Path) -> None:
    """Le vrai selecteur voit les chemins non cites, meme avec blancs et controles."""
    names = ["Créateur de mail personnalisé.ipynb", "ASCII.ipynb",
             "-tiret.ipynb", "espace ordinaire.ipynb"]
    if os.name == "posix":
        names += [" espace final .ipynb ", 'guillemet".ipynb',
                  "tab\tligne\nretour\r.ipynb"]
    origin = tmp_path / "origin.git"
    _git(tmp_path, "init", "--bare", "-b", "main", str(origin))
    seed = tmp_path / "seed"
    _git(tmp_path, "clone", str(origin), str(seed))
    (seed / "tests").mkdir()
    # Le nom d'une ref peut aussi etre un chemin suivi dans le worktree.
    (seed / "origin").mkdir()
    (seed / "origin" / "main").write_text("collision\n", encoding="utf-8")
    (seed / "tests" / "test_carnet.py").write_text(
        f'# {names[0]}\n# {names[1]}\ndef test_carnet():\n    assert True\n',
        encoding="utf-8",
    )
    for name in names:
        (seed / name).write_text("base\n", encoding="utf-8")
    _git(seed, "add", "--", ".")
    _git(seed, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-m", "base")
    _git(seed, "push", "origin", "main")
    for number, subset in [(1, names[:1]), (2, names[1:2]), (3, names)]:
        _git(seed, "checkout", "-B", f"pr{number}", "main")
        for name in subset:
            (seed / name).write_text("modifie\n", encoding="utf-8")
        _git(seed, "add", "--", ".")
        _git(seed, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-m", "pr")
        _git(seed, "push", "origin", f"HEAD:refs/pull/{number}/merge")
    clone = tmp_path / "clone"
    _git(tmp_path, "clone", str(origin), str(clone))
    captured = tmp_path / "arguments.json"
    selector = tmp_path / "selector.py"
    selector.write_text(
        "import json, runpy, sys\n"
        f"open({str(captured)!r}, 'w', encoding='utf-8').write(json.dumps(sys.argv[1:]))\n"
        f"runpy.run_path({str(CI_DIR / 'select_tests.py')!r}, run_name='__main__')\n",
        encoding="utf-8",
    )
    for number, expected in [(1, names[:1]), (2, names[1:2]), (3, names)]:
        result = heavy_batch.run_one(clone, number, tmp_path / "work", selector)
        assert result["statut"] == "vert", result
        assert result["tests_selectionnes"] == 1
        assert result["fichiers_touches"] == len(expected)
        args = json.loads(captured.read_text(encoding="utf-8"))
        assert {arg.removeprefix("--changed=") for arg in args if arg.startswith("--changed=")} == set(expected)
        assert not (tmp_path / "work" / f"pr-{number}").exists()

    # Le diff vide ne doit pas declencher le diff implicite a trois points.
    _git(seed, "push", "origin", "main:refs/pull/4/merge")
    result = heavy_batch.run_one(clone, 4, tmp_path / "work", selector)
    assert result["statut"] == "aucun-test-concerne", result
    assert result["fichiers_touches"] == 0
    args = json.loads(captured.read_text(encoding="utf-8"))
    commit = _git(seed, "rev-parse", "main").strip()
    assert args[-2:] == ["--diff", f"{commit}..{commit}"]
    assert not (tmp_path / "work" / "pr-4").exists()


def test_run_one_diff_impossible_est_non_mesurable_et_nettoie(monkeypatch, tmp_path: Path) -> None:
    clone, _ = _repo(tmp_path, {1: {"a.txt": "A\n"}})
    run_git = heavy_batch.run_git

    def retire_base(root, args, check=True):
        result = run_git(root, args, check=check)
        if args[:2] == ["worktree", "add"] and result[0] == 0:
            _git(root, "update-ref", "-d", "refs/remotes/origin/main")
        return result

    monkeypatch.setattr(heavy_batch, "run_git", retire_base)
    record = heavy_batch.run_one(clone, 1, tmp_path / "work", CI_DIR / "select_tests.py")
    assert record["statut"] == "non-mesurable"
    assert "tests_selectionnes" not in record
    assert not (tmp_path / "work" / "pr-1").exists()
    assert subprocess.run(["git", "-C", str(clone), "show-ref", "--verify", "--quiet",
                           "refs/pr/1/merge"]).returncode != 0
