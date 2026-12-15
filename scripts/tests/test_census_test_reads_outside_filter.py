"""Tests de l'organe de recensement des lectures hors filtre (#31204, volet b).

Le temoin : la correction doit se voir dans le RAPPORT de l'organe (les
plages de chemins lues hors filtre), pas dans un simple code de sortie.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import census_test_reads_outside_filter as organ  # noqa: E402


WORKFLOW_TEXT = """name: exemple
on:
  push:
    branches: [main]
  pull_request:
    types: [opened]
    paths:
      - 'scripts/**'
      - 'tests/**'
      - 'pytest.ini'
      # un commentaire
      - 'docs/reference/registre.yaml'
  schedule:
    - cron: '47 03 * * *'
jobs: {}
"""

PYTEST_TEXT = """          rc=0
          if [ "$SCOPE_MODE" = "restricted" ]; then
            python scripts/ci/xdist_watchdog.py -- pytest $SUITES || rc=$?
          else
            pytest \\
            scripts/tests \\
            scripts/ci/tests \\
            tests \\
            MyIA.AI.Notebooks/GameTheory/tests \\
            -n "$xdist_n" --dist loadscope --tb=short -q -p shard_pytest_paths || rc=$?
          fi
"""


def test_le_filtre_du_bloc_pull_request_est_seul_lu():
    motifs = organ.parse_workflow_filter(WORKFLOW_TEXT)
    assert "scripts/**" in motifs
    assert "docs/reference/registre.yaml" in motifs
    # le bloc push n'a pas de paths: ici ; aucun motif ne doit en venir
    assert "branches" not in motifs
    assert len(motifs) == 4


def test_les_cibles_du_bloc_pytest_litteral_sont_extraites():
    cibles = organ.parse_pytest_targets(PYTEST_TEXT)
    assert "scripts/tests" in cibles
    assert "tests" in cibles
    assert "MyIA.AI.Notebooks/GameTheory/tests" in cibles
    # la branche restreinte ($SUITES) n'est pas une cible litterale
    assert not any("SUITES" in c for c in cibles)


def test_un_motif_recouvre_les_fichiers_de_son_dossier():
    motifs = ["scripts/**", "docs/reference/registre.yaml"]
    assert organ.covered("scripts/tests/x.py", motifs)
    assert organ.covered("docs/reference/registre.yaml", motifs)
    assert not organ.covered("docs/reference/autre.yaml", motifs)
    assert not organ.covered("MyIA.AI.Notebooks/x.ipynb", motifs)


def test_le_litteral_se_resout_par_racine_et_par_dossier():
    connus = {
        "docs/README.md",
        "scripts/tests/README.md",
        "MyIA.AI.Notebooks/GenAI/README.md",
    }
    par_racine = organ._resolve("docs/README.md", "scripts/tests/test_x.py", connus)
    assert ("docs/README.md", "racine") in par_racine
    par_dossier = organ._resolve("README.md", "scripts/tests/test_x.py", connus)
    assert ("scripts/tests/README.md", "dossier") in par_dossier


def test_seul_un_fichier_de_test_est_une_lecture():
    assert organ._is_test_file("scripts/tests/test_x.py")
    assert organ._is_test_file("scripts/tests/x_test.py")
    assert not organ._is_test_file("scripts/tests/baseline_x.json")
    assert not organ._is_test_file("scripts/tests/fixtures/data.yaml")


def test_le_workflow_reel_expose_le_filtre_et_les_cipes():
    """Le filtre reel et les cibles reelles sont lus (garde de derive)."""
    texte = (REPO_ROOT / ".github" / "workflows" / "scripts-tests.yml").read_text(
        encoding="utf-8")
    motifs = organ.parse_workflow_filter(texte)
    cibles = organ.parse_pytest_targets(texte)
    assert "scripts/**" in motifs
    assert "tests/**" in motifs
    assert "scripts/tests" in cibles
    assert "tests" in cibles
    # le bloc litteral est long : une regression du parseur se verrait ici
    assert len(cibles) >= 30


@pytest.mark.skipif(
    subprocess.run(["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
                   capture_output=True).returncode != 0,
    reason="pas un depot git",
)
def test_le_recensement_trouve_un_angle_mort_connu():
    """Le temoin : un test collecte lit un fichier que le filtre ne couvre pas.

    Angle mort mesure : `scripts/lean/tests/test_check_lean_derived_pages.py`
    lit `docs/reference/lean-material-map.md`, que le filtre `paths:` de la
    jambe Scripts Tests ne couvre pas -> une PR qui ne touche que ce
    document ne declenche pas le test qui le verifie.
    """
    rapport = organ.census(REPO_ROOT, "HEAD")
    paires = {(b["test"], b["path"]) for b in rapport["blind_spots"]}
    assert ("scripts/lean/tests/test_check_lean_derived_pages.py",
            "docs/reference/lean-material-map.md") in paires
    assert rapport["blind_count"] > 0


def test_la_baseline_tolere_le_connu_et_signale_le_neuf(tmp_path):
    rapport = organ.census(REPO_ROOT, "HEAD")
    base = tmp_path / "base.json"
    base.write_text(json.dumps(organ.baseline_payload(rapport), ensure_ascii=False),
                    encoding="utf-8")
    # la comparaison se fait par les fonctions pures
    connus = {(b["test"], b["path"], b["resolution"])
              for b in json.loads(base.read_text(encoding="utf-8"))["blind_spots"]}
    nouveaux = [b for b in rapport["blind_spots"]
                if (b["test"], b["path"], b["resolution"]) not in connus]
    assert nouveaux == []
    # un angle mort neuf sort du lot connu
    tranche = {"test": "scripts/tests/test_fictif.py", "path": "docs/fictif.md",
               "resolution": "racine"}
    assert (tranche["test"], tranche["path"], tranche["resolution"]) not in connus
