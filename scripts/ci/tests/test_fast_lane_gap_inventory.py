from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
CI_DIR = REPO_ROOT / "scripts" / "ci"

_spec = importlib.util.spec_from_file_location(
    "fast_lane_gap_inventory", CI_DIR / "fast_lane_gap_inventory.py"
)
assert _spec and _spec.loader
mod = importlib.util.module_from_spec(_spec)
sys.modules["fast_lane_gap_inventory"] = mod
_spec.loader.exec_module(mod)


def _ecrire(racine: Path, relative: str, texte: str) -> None:
    chemin = racine / relative
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(texte, encoding="utf-8")


def _depot(tmp_path: Path) -> Path:
    """Un depot minimal : un registre (une garde absorbee) et trois workflows."""
    _ecrire(
        tmp_path,
        "scripts/ci/fast_lane_registry.d/tranche1.yaml",
        "group: TRANCHE1\nguards:\n"
        "  - name: check-links\n"
        "    argv: ['python', 'scripts/check_docs_links.py']\n"
        "    source: docs-link-check.yml\n",
    )
    _ecrire(
        tmp_path,
        ".github/workflows/absorbe.yml",
        "name: Absorbe\non:\n  pull_request:\njobs:\n  check-links:\n"
        "    name: check-links\n    runs-on: ubuntu-latest\n"
        "    steps:\n      - run: python scripts/check_docs_links.py\n",
    )
    _ecrire(
        tmp_path,
        ".github/workflows/autonome.yml",
        "name: Autonome\non:\n  pull_request:\njobs:\n  mon-garde:\n"
        "    name: Mon garde (advisory)\n    runs-on: ubuntu-latest\n"
        "    steps:\n      - run: python scripts/ci/check_quelque_chose.py\n",
    )
    _ecrire(
        tmp_path,
        ".github/workflows/suite.yml",
        "name: Suite\non:\n  push:\n    branches: [main]\njobs:\n  tests:\n"
        "    name: Tests\n    runs-on: ubuntu-latest\n"
        "    steps:\n      - run: python -m pytest scripts/tests\n",
    )
    _ecrire(
        tmp_path,
        ".github/workflows/hote.yml",
        "name: Hote\non:\n  pull_request:\njobs:\n  always-on-guards:\n"
        "    name: Always-on guards\n    runs-on: ubuntu-latest\n"
        "    steps:\n      - run: python scripts/ci/fast_lane.py --scan-thread\n",
    )
    _ecrire(
        tmp_path,
        ".github/workflows/cron.yml",
        "name: Cron\non:\n  workflow_dispatch:\njobs:\n  balayage:\n"
        "    name: Balayage\n    runs-on: ubuntu-latest\n"
        "    steps:\n      - run: python scripts/ci/balayage.py\n",
    )
    return tmp_path


def test_une_garde_absorbee_ne_figure_pas_dans_l_inventaire(tmp_path):
    """Le nom de check-run d'une garde absorbee est dans le registre : elle
    ne paie plus sa place dans la file."""
    lignes = mod.inventaire(_depot(tmp_path))
    assert "check-links" not in {ligne["check_run"] for ligne in lignes}


def test_une_garde_autonome_figure_dans_l_inventaire(tmp_path):
    lignes = mod.inventaire(_depot(tmp_path))
    gardes = [ligne for ligne in lignes if ligne["genre"] == "garde"]
    assert [ligne["check_run"] for ligne in gardes] == ["Mon garde (advisory)"]
    assert gardes[0]["workflow"] == "autonome.yml"
    assert gardes[0]["declencheurs"] == ["pull_request"]


def test_une_suite_de_tests_est_distinguée_d_un_garde(tmp_path):
    """Une suite n'est pas un garde : elle ne s'absorbe pas de la meme facon."""
    lignes = mod.inventaire(_depot(tmp_path))
    suites = [ligne for ligne in lignes if ligne["genre"] == "suite"]
    assert [ligne["workflow"] for ligne in suites] == ["suite.yml"]


def test_le_hote_de_la_voie_rapide_n_est_pas_une_charge_autonome(tmp_path):
    """Un job qui appelle la voie rapide est son hote, pas une cible."""
    lignes = mod.inventaire(_depot(tmp_path))
    assert "always-on-guards.yml" not in {ligne["workflow"] for ligne in lignes}


def test_un_workflow_dispatch_seul_ne_paie_pas_la_file(tmp_path):
    """`workflow_dispatch` ne coute rien a une PR : il ne figure pas."""
    lignes = mod.inventaire(_depot(tmp_path))
    assert "cron.yml" not in {ligne["workflow"] for ligne in lignes}


def test_le_rendu_table_le_genre_et_le_declencheur(tmp_path):
    rendu = mod.rendre(mod.inventaire(_depot(tmp_path)))
    assert "| `autonome.yml` | `mon-garde` | garde | pull_request |" in rendu
    assert "garde(s)" in rendu


def test_l_inventaire_du_depot_reel_est_lisible():
    """Le depot lui-meme passe l'organe (l'inventaire n'est pas vide a tort)."""
    lignes = mod.inventaire(REPO_ROOT)
    assert lignes, "l'inventaire du depot ne devrait pas etre vide"
    assert all(ligne["check_run"] for ligne in lignes)
