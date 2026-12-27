#!/usr/bin/env python3
"""Tests for i18n_scope.py -- le perimetre du scan des jumeaux i18n (#24143).

Le contrat que ces tests pinnent est celui de l'ancienne garde : le scratch
d'agent est saute par le scan repo-wide SEULEMENT, et seulement SOUS la racine
balayee. Le module est extrait de `check_i18n_siblings.py` (plafond de 800
lignes, #31199) ; un test de couture verifie que la dependance reste a sens
unique.

Le CABLAGE est mesure ici aussi : `find_en_files(..., repo_wide=True)` et
`main(["--all"])` sont les seuls appelants qui balaient repo-wide, et c'est par
eux que le scratch pouvait compter comme ORPHAN (#24143). Ces tests importent la
garde -- la dependance a sens unique porte sur les modules, pas sur les tests.

Dual-mode: runnable directly (``python scripts/lean/tests/test_i18n_scope.py``)
or under pytest (auto-collected by scripts-tests.yml on any ``scripts/**`` change).
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_i18n_siblings import find_en_files, main  # noqa: E402
from i18n_scope import (  # noqa: E402
    EXCLUDE_PARTS,
    SCRATCH_PARTS,
    in_scratch,
    is_excluded,
)

MODULE = Path(__file__).resolve().parent.parent / "i18n_scope.py"
GATE = Path(__file__).resolve().parent.parent / "check_i18n_siblings.py"


def test_scratch_is_recognised_below_the_scanned_root(tmp_path: Path) -> None:
    root = tmp_path / "repo"
    inside = root / ".tmp" / "c787" / "committed_en.lean"
    inside.parent.mkdir(parents=True)
    assert in_scratch(inside, root) is True
    assert in_scratch(root / "Lake" / "Foo_en.lean", root) is False


def test_path_outside_the_root_is_not_scratch(tmp_path: Path) -> None:
    """La garde erre strict, jamais lax : hors racine, le fichier reste dans le
    scope (un `ValueError` de `relative_to` ne vaut pas scratch)."""
    root = tmp_path / "repo"
    outside = tmp_path / ".tmp" / "elsewhere_en.lean"
    outside.parent.mkdir(parents=True)
    assert in_scratch(outside, root) is False


def test_a_checkout_stored_under_tmp_is_not_scratch(tmp_path: Path) -> None:
    """Une copie du depot rangee sous une composante `.tmp` n'est pas du
    scratch : ses chemins se mesurent contre LEUR racine, ou `.tmp` disparait.
    Sans cela, le scan rendrait un « nothing to check » exit 0 silencieux."""
    checkout = tmp_path / ".tmp" / "clone"
    target = checkout / "Lake" / "Foo_en.lean"
    target.parent.mkdir(parents=True)
    assert in_scratch(target, checkout) is False
    assert is_excluded(target, repo_wide=True, root=checkout) is False


def test_explicit_path_stays_literal(tmp_path: Path) -> None:
    """Un chemin explicite reste mesure : une copie de scratch peut etre
    interrogee volontairement."""
    root = tmp_path / "repo"
    target = root / ".tmp" / "probe_en.lean"
    target.parent.mkdir(parents=True)
    assert is_excluded(target, repo_wide=False, root=root) is False
    assert is_excluded(target, repo_wide=True, root=root) is True


def test_repo_wide_scan_skips_agent_scratch(tmp_path: Path) -> None:
    """#24143 : une copie `*_en.lean` dans le scratch gitignore comptait comme
    ORPHAN et faisait rendre exit 1 a `--all` sur un checkout sain. Seul le scan
    repo-wide la saute ; l'appel par defaut garde le chemin litteral."""
    (tmp_path / "Good_en.lean").write_text("x", encoding="utf-8")
    scratch = tmp_path / ".tmp" / "probe" / "Foo_en.lean"
    scratch.parent.mkdir(parents=True)
    scratch.write_text("x", encoding="utf-8")
    assert {p.name for p in find_en_files([tmp_path])} == {"Good_en.lean", "Foo_en.lean"}
    assert {p.name for p in find_en_files([tmp_path], repo_wide=True)} == {"Good_en.lean"}


def test_scratch_counts_only_below_the_scanned_root(tmp_path: Path) -> None:
    """Un checkout range sous une composante `.tmp` n'est pas du scratch, et la
    racine balayee elle-meme ne l'est jamais quel que soit son nom : sans cela,
    le scan repo-wide rendrait un « nothing to check » exit 0 silencieux."""
    checkout = tmp_path / ".tmp" / "clone"
    inner = checkout / ".tmp" / "before"
    inner.mkdir(parents=True)
    (checkout / "Baz_en.lean").write_text("x", encoding="utf-8")
    (inner / "Qux_en.lean").write_text("x", encoding="utf-8")
    assert {p.name for p in find_en_files([checkout], repo_wide=True)} == {"Baz_en.lean"}
    root_named_tmp = tmp_path / "elsewhere" / ".tmp"
    root_named_tmp.mkdir(parents=True)
    (root_named_tmp / "Top_en.lean").write_text("x", encoding="utf-8")
    assert {p.name for p in find_en_files([root_named_tmp], repo_wide=True)} == {"Top_en.lean"}


def test_main_all_scan_skips_scratch_but_an_explicit_path_does_not(
        tmp_path: Path, capsys, monkeypatch) -> None:
    """Le cablage compte autant que l'aide : `--all` est le seul appelant qui
    balaie repo-wide, et il derive la racine de la position de ce fichier."""
    (tmp_path / "Mod.lean").write_text("namespace Fixture.Mod\ndef x := 1\n", encoding="utf-8")
    (tmp_path / "Mod_en.lean").write_text(
        "namespace Fixture.Mod_en\ndef x := 1\n", encoding="utf-8")
    scratch = tmp_path / ".tmp" / "probe" / "Foo_en.lean"
    scratch.parent.mkdir(parents=True)
    scratch.write_text("theorem foo : True := trivial\n", encoding="utf-8")
    monkeypatch.setattr(
        "check_i18n_siblings.__file__",
        str(tmp_path / "scripts" / "lean" / "check_i18n_siblings.py"),
    )

    assert main(["--all"]) == 0
    out = capsys.readouterr().out
    assert "ORPHAN" not in out and "0 orphan" in out

    # Sans --all, le meme arbre est un PATH explicite : le scratch reste mesure.
    assert main([str(tmp_path)]) == 1
    assert "ORPHAN" in capsys.readouterr().out


def test_scratch_needs_both_repo_wide_and_a_root(tmp_path: Path) -> None:
    target = tmp_path / ".tmp" / "probe_en.lean"
    target.parent.mkdir(parents=True)
    assert is_excluded(target) is False
    assert is_excluded(target, repo_wide=True) is False


def test_vendored_trees_are_excluded_in_every_mode(tmp_path: Path) -> None:
    root = tmp_path / "repo"
    for part in sorted(EXCLUDE_PARTS):
        target = root / part / "Foo_en.lean"
        assert is_excluded(target) is True, part
        assert is_excluded(target, repo_wide=True, root=root) is True, part


def test_scratch_parts_is_the_gitignored_tmp_directory() -> None:
    assert SCRATCH_PARTS == frozenset({".tmp"})


def test_seam_dependency_is_one_way() -> None:
    """Le frere ne connait pas la garde : aucun import inverse, aucun cycle."""
    source = MODULE.read_text(encoding="utf-8")
    assert "from check_i18n_siblings" not in source
    assert "import check_i18n_siblings" not in source
    assert "from i18n_scope import" in GATE.read_text(encoding="utf-8")


if __name__ == "__main__":
    raise SystemExit(__import__("pytest").main([__file__, "-q"]))
