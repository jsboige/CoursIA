#!/usr/bin/env python3
"""#32290 -- la PORTE RACINE du garde de claim : un motif LITERAL vise le
fichier de ce nom a la RACINE, pas tous les fichiers de ce nom.

Defaut mesure (avant ce correctif) : `check_lane_claim.py --paths README.md`
sortait en 2 (BLOCKED) sur 74 PRs ouvertes de la flotte, dont 73 qui ne
touchaient qu'un README IMBRIQUE (`docs/cadrage/README.md`,
`MyIA.AI.Notebooks/GameTheory/README.md`, ...) et AUCUNE le README racine.
La cause : le repli sur le NOM DE BASE s'appliquait aussi aux motifs
LITTERAUX, alors que la grammaire de LECTURE de la clause `paths:` (#19465,
fusionnee) dit deja qu'un mot nu est le nom litteral d'un fichier RACINE --
les deux couches se contredisaient.

Ce fichier est le temoin : il ECHOUE sur l'organe d'avant (le motif litteral
attrape le README imbrique) et PASSE sur l'organe d'apres.

Run: python -m pytest scripts/tests/test_check_lane_claim_root_scope.py -q
"""
from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent

# Le module pur est charge EN PREMIER : l'organe fait
# `from claim_scope import ...` (via `claim_grammar`), et il doit trouver
# CETTE instance -- une seule pour les deux, sinon l'organe et le temoin ne
# parleraient pas du meme objet.
if "claim_scope" in sys.modules:
    cs = sys.modules["claim_scope"]
else:
    _SPEC_PUR = importlib.util.spec_from_file_location(
        "claim_scope", SCRIPTS / "coordination" / "claim_scope.py")
    cs = importlib.util.module_from_spec(_SPEC_PUR)
    sys.modules.setdefault("claim_scope", cs)
    _SPEC_PUR.loader.exec_module(cs)

sys.path.insert(0, str(SCRIPTS))
import check_lane_claim as clc  # noqa: E402


def _pr(number, files, body="", headRefName=None, title=None):
    """Build a synthetic OPEN PR dict for `_run_check_paths`."""
    return {
        "number": number,
        "title": title or f"PR #{number}",
        "headRefName": headRefName or f"feat/pr-{number}",
        "body": body,
        "files": [{"path": p} for p in files],
    }


# --- le motif LITERAL est ancre a la racine -----------------------------------

def test_literal_pattern_matches_the_root_file():
    assert clc._path_matches("README.md", ["README.md"]) is True
    assert clc._path_matches_pair("README.md", "README.md") is True


def test_literal_pattern_does_not_catch_a_nested_file():
    # LE CAS DU DEFAUT : avant le correctif, ce verdict valait True.
    assert clc._path_matches("docs/cadrage/README.md", ["README.md"]) is False
    assert clc._path_matches(
        "MyIA.AI.Notebooks/GameTheory/README.md", ["README.md"]) is False
    assert clc._path_matches_pair(
        "MyIA.AI.Notebooks/GameTheory/README.md", "README.md") is False


def test_literal_pattern_with_a_separator_is_unchanged():
    assert clc._path_matches(
        "scripts/check_lane_claim.py", ["scripts/check_lane_claim.py"]) is True
    assert clc._path_matches(
        "vendor/scripts/check_lane_claim.py",
        ["scripts/check_lane_claim.py"]) is False


# --- le motif a META garde le repli sur le nom de base ------------------------

def test_glob_meta_pattern_keeps_the_basename_fallback():
    assert clc._path_matches("knot_lean/Foo.lean", ["*.lean"]) is True
    assert clc._path_matches("Foo.lean", ["*.lean"]) is True
    assert clc._path_matches("src/app.py", ["*.lean"]) is False


def test_universal_basename_form_is_explicit():
    # La forme universelle s'ecrit desormais `--paths '*README.md'`.
    assert clc._path_matches("docs/cadrage/README.md", ["*README.md"]) is True
    assert clc._path_matches("README.md", ["*README.md"]) is True


# --- bout en bout : le mode `--paths` -----------------------------------------

def test_paths_mode_a_nested_readme_does_not_block_a_root_claim():
    # AVANT : exit 2 (BLOCKED) sur un README imbrique qui n'est pas le
    # README racine demande.
    rc = clc._run_check_paths(
        paths=["README.md"],
        my_lane="myia-po-2025:CoursIA-2",
        prs=[_pr(9001, ["docs/cadrage/README.md"])],
    )
    assert rc == 0


def test_paths_mode_the_root_readme_still_blocks():
    # La VRAIE collision reste bloquee : le README racine est touche.
    rc = clc._run_check_paths(
        paths=["README.md"],
        my_lane="myia-po-2025:CoursIA-2",
        prs=[_pr(9002, ["README.md"])],
    )
    assert rc == 2


def test_paths_mode_the_universal_form_still_blocks_on_a_nested_readme():
    rc = clc._run_check_paths(
        paths=["*README.md"],
        my_lane="myia-po-2025:CoursIA-2",
        prs=[_pr(9003, ["docs/cadrage/README.md"])],
    )
    assert rc == 2


# --- parite de la grammaire : l'organe et son jumeau ----------------------

TABLE = (
    ("README.md", "README.md"),
    ("docs/cadrage/README.md", "README.md"),
    ("MyIA.AI.Notebooks/GameTheory/README.md", "README.md"),
    ("scripts/check_lane_claim.py", "scripts/check_lane_claim.py"),
    ("vendor/scripts/check_lane_claim.py", "scripts/check_lane_claim.py"),
    ("knot_lean/Foo.lean", "*.lean"),
    ("Foo.lean", "*.lean"),
    ("docs/cadrage/README.md", "*README.md"),
    ("scripts/notebook_tools/twin_pairs.d/search-8-mcts.yaml",
     "scripts/notebook_tools/twin_pairs.d/search-{6,8,9}-*.yaml"),
)


def test_organ_and_twin_agree_on_every_pair():
    # Les deux copies de la grammaire doivent rester identiques (#32290).
    for path, pattern in TABLE:
        assert clc._path_matches_pair(path, pattern) == \
            cs._path_matches_pair(path, pattern), (path, pattern)


def test_batch_matcher_agrees_with_the_single_path_predicate():
    # La forme EN LOT (`_matching_tracked_indices`) doit rendre le meme
    # verdict que la forme unitaire (`_path_matches`) : sans cela, un motif
    # litteral se comporte differently selon la forme appelee.
    tracked = ["README.md", "docs/cadrage/README.md", "src/foo.py", "foo.py"]
    for patterns in (["README.md"], ["*README.md"], ["foo.py"], ["*.py"]):
        attendu = {i for i, path in enumerate(tracked)
                   if clc._path_matches(path, patterns)}
        assert clc._matching_tracked_indices(patterns, tracked) == attendu
