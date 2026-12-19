#!/usr/bin/env python3
"""Tests de `scripts/ci/shard_pytest_paths.py` (#29389).

Trois proprietes sont verrouillees :

1. **Determinisme** : la partition depend du chemin RELATIF du fichier,
   pas de l'ordre de parcours ni du systeme de fichiers ;
2. **Exhaustivite** : les deux jambes se completent exactement -- l'union
   est la liste entiere, l'intersection est vide ;
3. **Inertie** : sans `SHARD_INDEX` / `SHARD_TOTAL`, le plugin ne change
   rien a la collecte (une session pytest locale, ou un autre workflow,
   collecte l'integralite).

Le test d'integration lance un vrai pytest dans un arbre temporaire : c'est
la seule preuve qui montre que le hook `pytest_ignore_collect` ecarte
effectivement les fichiers de l'autre jambe.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
CI_DIR = REPO_ROOT / "scripts" / "ci"

_spec = importlib.util.spec_from_file_location(
    "shard_pytest_paths", CI_DIR / "shard_pytest_paths.py"
)
assert _spec and _spec.loader
mod = importlib.util.module_from_spec(_spec)
sys.modules["shard_pytest_paths"] = mod
_spec.loader.exec_module(mod)

shard_of = mod.shard_of
partition = mod.partition
is_test_file = mod.is_test_file


def test_shard_of_is_deterministic():
    assert shard_of("scripts/tests/test_a.py", 2) == shard_of("scripts/tests/test_a.py", 2)


def test_shard_of_ignores_the_path_separator():
    assert shard_of("scripts/tests/test_a.py", 2) == shard_of("scripts\\tests\\test_a.py", 2)


def test_shard_of_stays_in_range():
    for index in range(200):
        assert 0 <= shard_of(f"scripts/tests/test_{index}.py", 3) < 3


def test_partition_covers_every_file_exactly_once():
    files = [f"scripts/tests/test_{index}.py" for index in range(97)]
    legs = partition(files, 2)
    flat = [name for leg in legs for name in leg]
    assert sorted(flat) == sorted(files)
    assert len(flat) == len(set(flat))


def test_partition_is_balanced_on_a_realistic_corpus():
    files = [f"scripts/tests/test_{index}.py" for index in range(1000)]
    legs = partition(files, 2)
    counts = [len(leg) for leg in legs]
    # Une partition par hachage equilibre a +/- 10 % sur mille fichiers.
    assert all(400 <= count <= 600 for count in counts), counts


def test_is_test_file_follows_the_pytest_defaults():
    assert is_test_file("test_alpha.py")
    assert is_test_file("alpha_test.py")
    assert not is_test_file("alpha.py")
    assert not is_test_file("conftest.py")


def _run_pytest(tree: Path, index: str | None, total: str | None) -> list[str]:
    """Collecte les tests d'un arbre temporaire, en leg ou sans leg.

    Les variables de jambe sont **retirees** de l'environnement herite avant
    d'etre posees : en CI, le job `Scripts Tests (CPU)` exporte
    `SHARD_INDEX` / `SHARD_TOTAL`, et un sous-processus qui les heriterait
    filtrerait sa propre collecte -- le test « plugin inerte »echouerait
    alors dans la jambe 2 et pas en local. Le sous-processus doit voir
    exactement l'environnement que le test lui demande.
    """
    env = dict(os.environ)
    env.pop("SHARD_INDEX", None)
    env.pop("SHARD_TOTAL", None)
    env["PYTHONPATH"] = str(CI_DIR)
    if index is not None:
        env["SHARD_INDEX"] = index
    if total is not None:
        env["SHARD_TOTAL"] = total
    completed = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            "-p",
            "shard_pytest_paths",
            str(tree),
            "--collect-only",
            "-q",
            "--no-header",
            "-p",
            "no:cacheprovider",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        cwd=str(tree),
    )
    if completed.returncode not in (0, 5):
        raise AssertionError(
            f"pytest a rendu {completed.returncode} :\n{completed.stdout[-2000:]}\n{completed.stderr[-2000:]}"
        )
    return [line.strip() for line in completed.stdout.splitlines() if "::" in line]


def _tree(tmp_path: Path, count: int) -> Path:
    tree = tmp_path / "suite"
    tree.mkdir()
    for index in range(count):
        (tree / f"test_{index}.py").write_text(
            "def test_one():\n    assert True\n", encoding="utf-8"
        )
    return tree


def test_plugin_is_inert_without_the_environment(tmp_path):
    tree = _tree(tmp_path, 6)
    collected = _run_pytest(tree, None, None)
    assert len(collected) == 6


def test_legs_partition_the_collection(tmp_path):
    tree = _tree(tmp_path, 6)
    first = _run_pytest(tree, "1", "2")
    second = _run_pytest(tree, "2", "2")
    assert sorted(first + second) == sorted(_run_pytest(tree, None, None))
    assert not set(first) & set(second)


def test_cli_reports_the_partition(tmp_path):
    tree = _tree(tmp_path, 4)
    completed = subprocess.run(
        [
            sys.executable,
            str(CI_DIR / "shard_pytest_paths.py"),
            "--total",
            "2",
            "--roots",
            str(tree),
            "--json",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=str(REPO_ROOT),
    )
    assert completed.returncode == 0, completed.stderr
    report = json.loads(completed.stdout)
    assert report["total"] == 2
    assert report["files"] == 4
    assert sum(leg["files"] for leg in report["legs"]) == 4


# --------------------------------------------------------------------------
# Coherence entre la declaration de la CI et le module (#29389)
# --------------------------------------------------------------------------


def _ci_shard_declaration() -> tuple[list[int], int]:
    """(jambes de la matrice, `SHARD_TOTAL`) lus du workflow de la CI.

    Le nombre de jambes est declare TROIS fois : la matrice `shard: [...]`,
    la variable `SHARD_TOTAL` du job, et le defaut du rapport CLI. Une
    divergence des trois produirait soit une jambe muette (matrice >
    `SHARD_TOTAL`), soit une jambe qui collecte hors partition
    (`SHARD_TOTAL` > matrice). Ces deux tests la verrouillent.
    """
    text = (REPO_ROOT / ".github" / "workflows" / "scripts-tests.yml").read_text(
        encoding="utf-8"
    )
    matrix = re.search(r"^\s*shard:\s*\[([0-9,\s]+)\]\s*$", text, re.MULTILINE)
    assert matrix, "matrice `shard: [...]` introuvable dans le workflow"
    legs = [int(value) for value in matrix.group(1).split(",") if value.strip()]
    total = re.search(r"^\s*SHARD_TOTAL:\s*'([0-9]+)'\s*$", text, re.MULTILINE)
    assert total, "variable `SHARD_TOTAL` introuvable dans le workflow"
    return legs, int(total.group(1))


def test_la_matrice_et_le_total_de_jambes_sont_coherents():
    legs, total = _ci_shard_declaration()
    assert legs == list(range(1, len(legs) + 1)), legs
    assert total == len(legs), (legs, total)


def test_le_total_par_defaut_du_cli_suit_la_declaration_de_la_ci():
    legs, total = _ci_shard_declaration()
    assert mod.DEFAULT_TOTAL == total
    assert mod.DEFAULT_TOTAL == len(legs)
