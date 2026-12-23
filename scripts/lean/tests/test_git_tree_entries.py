"""Chemins Git non ASCII dans la couverture des axiomes (#32896)."""
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_axiom_gate_coverage as _organ  # noqa: E402


def test_tree_lookup_handles_quoted_accented_path(tmp_path, monkeypatch):
    """Conserver les octets du chemin malgré la citation des accents (#32896)."""
    def git(*args):
        return subprocess.run(
            ["git", "-c", "core.quotePath=false", *args],
            cwd=tmp_path, check=True, capture_output=True,
        ).stdout

    git("init", "-q")
    git("config", "--local", "core.quotePath", "true")
    path = "cours/Été en forêt.lean"
    target = tmp_path / path
    target.parent.mkdir()
    target.write_text("-- test\n", encoding="utf-8")
    git("add", "--", path)
    ref = git("write-tree").decode("ascii").strip()

    # La sortie NUL donne les octets bruts. Sans -z et avec la citation
    # activée, le même arbre donne un nom entre guillemets.
    raw = git("ls-tree", "-r", "-z", "--name-only", ref)
    assert raw == path.encode("utf-8") + b"\0"
    quoted = git("-c", "core.quotePath=true", "ls-tree", "-r", "--name-only", ref)
    assert quoted.startswith(b'"')

    entries = _organ.git_tree_entries(tmp_path, ref)
    assert {p.encode("utf-8") for p in entries} == {b"cours", raw[:-1]}
    monkeypatch.setattr(_organ, "_REPO_ROOT", tmp_path)
    assert _organ.path_exists_at(ref, path)
    assert not _organ.path_exists_at(ref, "cours/Été en forêt.absent.lean")
