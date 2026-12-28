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


# --------------------------------------------------------------------------
# Partition ponderee par le COUT (#29389)
# --------------------------------------------------------------------------


def test_estimate_cost_reads_the_file_size(tmp_path):
    rel = "scripts/tests/test_cost.py"
    path = tmp_path / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("x" * 123, encoding="utf-8")
    assert mod.estimate_cost(rel, tmp_path) == 123


def test_estimate_cost_of_a_missing_file_is_zero(tmp_path):
    assert mod.estimate_cost("scripts/tests/absent.py", tmp_path) == 0


def test_partition_by_cost_covers_every_file_exactly_once():
    files = [f"scripts/tests/test_{index}.py" for index in range(97)]
    weights = {rel: len(rel) for rel in files}
    legs = mod.partition_by_cost(files, 3, weights)
    flat = [name for leg in legs for name in leg]
    assert sorted(flat) == sorted(files)
    assert len(flat) == len(set(flat))


def test_partition_by_cost_balances_the_cost_not_the_file_count():
    """Trois fichiers lourds, beaucoup de fichiers legers.

    Le hachage repartit les FICHIERS : il peut laisser les trois fichiers
    lourds dans une meme jambe. La partition ponderee les etale.
    """
    files = [f"scripts/tests/test_heavy_{index}.py" for index in range(3)]
    files += [f"scripts/tests/test_light_{index}.py" for index in range(60)]
    weights = {rel: (10_000 if "heavy" in rel else 10) for rel in files}
    legs = mod.partition_by_cost(files, 3, weights)
    charges = [sum(weights[rel] for rel in leg) for leg in legs]
    mean = sum(charges) / len(charges)
    assert max(charges) <= mean * 1.05 + 1, charges


def test_partition_by_cost_is_deterministic():
    files = [f"scripts/tests/test_{index}.py" for index in range(50)]
    weights = {rel: index for index, rel in enumerate(files)}
    first = mod.partition_by_cost(files, 3, weights)
    second = mod.partition_by_cost(list(reversed(files)), 3, weights)
    assert first == second


def test_shard_map_without_weights_is_the_hash_partition():
    files = [f"scripts/tests/test_{index}.py" for index in range(40)]
    assert mod.shard_map(files, 3) == {
        rel: mod.shard_of(rel, 3) for rel in files
    }


def test_shard_filter_falls_back_to_the_hash_without_a_mapping():
    filt = mod._ShardFilter(Path("/tmp"), 0, 3)
    rel = "scripts/tests/test_a.py"
    assert filt.owns(rel) == (mod.shard_of(rel, 3) == 0)


def test_shard_filter_uses_the_cost_mapping_when_there_is_one():
    rel = "scripts/tests/test_a.py"
    owner = mod._ShardFilter(Path("/tmp"), 1, 3, {rel: 1})
    other = mod._ShardFilter(Path("/tmp"), 0, 3, {rel: 1})
    assert owner.owns(rel)
    assert not other.owns(rel)


def test_cost_partition_is_at_least_as_balanced_as_the_hash_partition():
    """Temoin sur le corpus REEL du depot (#29389).

    Le desequilibre mesure est le cout estime par jambe (octets de test
    collects) : max / moyenne. La partition ponderee le ramene a une
    valeur proche de 1 ; la partition par hachage n'a aucune garantie.
    """
    roots = mod._default_roots(REPO_ROOT)
    files = mod.enumerate_test_files(roots, REPO_ROOT)
    assert files, "aucun fichier de test trouve sous les racines declarees"
    weights = {rel: mod.estimate_cost(rel, REPO_ROOT) for rel in files}

    def imbalance(legs: list[list[str]]) -> float:
        charges = [sum(weights.get(rel, 0) for rel in leg) for leg in legs]
        mean = sum(charges) / len(charges)
        return max(charges) / mean

    hashed = mod.partition(files, 3)
    weighted = mod.partition_by_cost(files, 3, weights)
    assert imbalance(weighted) <= imbalance(hashed)
    assert imbalance(weighted) <= 1.15, imbalance(weighted)


# --------------------------------------------------------------------------
# Couts MESURES (#25510) : la table remplace le proxy par la mesure
# --------------------------------------------------------------------------


def test_cost_weights_without_a_table_falls_back_to_the_file_size(tmp_path):
    rel = "scripts/tests/test_c.py"
    path = tmp_path / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("x" * 77, encoding="utf-8")
    poids = mod.cost_weights([rel], tmp_path, "absent.json")
    assert poids == {rel: 77.0}


def test_cost_weights_with_a_table_uses_the_measured_duration(tmp_path):
    rel = "scripts/tests/test_c.py"
    path = tmp_path / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("x" * 77, encoding="utf-8")
    (tmp_path / "table.json").write_text(
        json.dumps({"files": {rel: 12.5}}), encoding="utf-8"
    )
    poids = mod.cost_weights([rel], tmp_path, "table.json")
    assert poids == {rel: 12.5}


def test_cost_weights_calibrates_an_unmeasured_file(tmp_path):
    mesure = "scripts/tests/test_mesure.py"
    hors = "scripts/tests/test_hors.py"
    for rel, taille in ((mesure, 100), (hors, 300)):
        path = tmp_path / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("x" * taille, encoding="utf-8")
    (tmp_path / "table.json").write_text(
        json.dumps({"files": {mesure: 2.0}}), encoding="utf-8"
    )
    poids = mod.cost_weights([mesure, hors], tmp_path, "table.json")
    assert poids[mesure] == 2.0
    # 2 s pour 100 octets -> 300 octets valent 6 s.
    assert poids[hors] == 6.0


def test_cost_weights_are_deterministic(tmp_path):
    rel = "scripts/tests/test_c.py"
    path = tmp_path / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("x" * 77, encoding="utf-8")
    (tmp_path / "table.json").write_text(
        json.dumps({"files": {rel: 12.5}}), encoding="utf-8"
    )
    assert mod.cost_weights([rel], tmp_path, "table.json") == mod.cost_weights(
        [rel], tmp_path, "table.json"
    )


def test_the_measured_table_exists_and_covers_the_real_corpus():
    """La table n'est pas un artefact de travail : elle est versionnee.

    Elle doit exister, porter sa provenance, et couvrir une part
    significative des fichiers de test reels -- sinon la repartition
    retomberait silencieusement sur le proxy par la taille.
    """
    table_path = REPO_ROOT / "scripts" / "ci" / "test_cost_table.json"
    assert table_path.is_file(), "table de couts absente du depot"
    donnees = json.loads(table_path.read_text(encoding="utf-8"))
    assert donnees.get("source"), "table sans provenance"
    assert donnees.get("measured_at"), "table sans date de mesure"
    assert donnees.get("unit") == "seconds"
    fichiers = donnees.get("files") or {}
    assert len(fichiers) >= 20, len(fichiers)
    # L'ancre : sans elle, la repartition retombe sur le modele ajuste sur les
    # seuls fichiers lents, qui surestime d'environ trente fois les fichiers
    # non mesures (revue du 22/12 sur #33593).
    assert donnees.get("corpus_total_seconds"), "table sans ancre de corpus"
    assert donnees.get("corpus_files"), "table sans effectif de corpus"
    assert (
        float(donnees["corpus_total_seconds"]) > sum(fichiers.values())
    ), "l'ancre ne couvre pas les durees tabulees"
    roots = mod._default_roots(REPO_ROOT)
    reels = set(mod.enumerate_test_files(roots, REPO_ROOT))
    couverts = reels & set(fichiers)
    assert len(couverts) >= 20, len(couverts)


def test_le_rapport_json_nomme_le_fondement_des_poids(capsys):
    """Le rapport dit d'ou viennent les poids : mesure, modele ou taille."""
    code = mod.main(["--total", "3", "--json"])
    rapport = json.loads(capsys.readouterr().out)
    assert code == 0
    assert rapport["cost_basis"] in {"taille", "budget_residuel", "modele"}
    assert "cost_anchor_seconds" in rapport
    assert rapport["cost_unit"] in {"secondes", "octets"}


def test_the_measured_partition_is_at_least_as_balanced_as_the_size_one():
    """Temoin REEL : la mesure balance mieux que le proxy de TAILLE (#25510).

    La comparaison porte sur les fichiers MESURES : c'est la seule population
    ou les deux ponderations different. Partout ailleurs -- les fichiers
    ambiants mis a part -- les deux repartitions repartissent les memes
    poids, et les comparer n'aurait aucun sens.

    Les deux repartitions sont evaluees dans la **meme metrique** -- le cout
    reel mesure : c'est la seule qui dise si une jambe va etre decoupee.
    Comparer la partition mesuree a une repartition de HACHAGE (le regime
    par defaut) ne demontraitait rien du proxy de taille que le nom du test
    annonce.
    """
    roots = mod._default_roots(REPO_ROOT)
    files = mod.enumerate_test_files(roots, REPO_ROOT)
    assert files, "aucun fichier de test trouve sous les racines declarees"
    module = mod._measured_costs_module()
    assert module is not None
    table = module.load_table(REPO_ROOT)
    mesures = [rel for rel in files if rel in table]
    assert len(mesures) >= 20, len(mesures)

    poids_mesures = {rel: float(table[rel]) for rel in mesures}
    poids_taille = {rel: float(mod.estimate_cost(rel, REPO_ROOT)) for rel in mesures}

    def imbalance(legs: list[list[str]], poids: dict[str, float]) -> float:
        charges = [sum(poids.get(rel, 0) for rel in leg) for leg in legs]
        moyenne = sum(charges) / len(charges)
        return max(charges) / moyenne

    par_mesure = mod.partition_by_cost(mesures, 3, poids_mesures)
    par_taille = mod.partition_by_cost(mesures, 3, poids_taille)
    par_hachage = mod.partition(mesures, 3)
    # La partition mesuree doit battre le PROXY DE TAILLE et le HACHAGE sur
    # la population mesuree, et rester equilibree.
    assert imbalance(par_mesure, poids_mesures) <= imbalance(par_taille, poids_mesures)
    assert imbalance(par_mesure, poids_mesures) <= imbalance(
        par_hachage, poids_mesures
    )
    assert imbalance(par_mesure, poids_mesures) <= 1.10
