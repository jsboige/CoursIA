"""Tests du temoin des agregats geles (#30822, voie 1, arbitrage c0274).

Le temoin est un detecteur : il se valide par ses controles. Le controle
POSITIF prouve qu'un diff qui ecrit un fichier gele rend le verdict rouge ;
les controles negatifs prouvent que les depots de fragments (le chemin
sanctionne par la convention gele + union), les diffs vides et les diffs
etrangers restent verts ; le controle de bornage prouve sur un depot
factice que la PR n'est chargee que de ce qu'ELLE change (merge-base, pas
l'avancement de la base apres le branchement).
"""
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
ORGAN = CI_DIR / "check_frozen_aggregates.py"
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "frozen-aggregates-witness.yml"

sys.path.insert(0, str(CI_DIR))
import check_frozen_aggregates as w  # noqa: E402


def test_frozen_set_pinned():
    """L'ensemble geles est EXACTEMENT les trois agregats de la voie 1."""
    assert set(w.FROZEN_AGGREGATES) == {
        "scripts/notebook_tools/live_read_registry.json",
        "scripts/tests/baseline_nb_nav_coverage.json",
        "scripts/notebook_tools/pedagogy_density_baseline.json",
    }


@pytest.mark.parametrize("frozen", sorted(w.FROZEN_AGGREGATES))
def test_controle_positif_un_gele_dans_le_diff(frozen):
    """Controle positif : un diff qui ecrit UN fichier gele est rouge."""
    assert w.offending([frozen, "README.md"]) == [frozen]


def test_controles_negatifs():
    """Fragments seuls (le chemin sanctionne), vide et etranger : vert."""
    fragments = [f"{d}2026-12-11-branche.json" for d in w.FROZEN_AGGREGATES.values()]
    assert w.offending(fragments) == []
    assert w.offending([]) == []
    assert w.offending(["README.md", "MyIA.AI.Notebooks/Foo.ipynb"]) == []


def test_rapport_nomme_le_dossier_de_fragments():
    """Le verdict rouge dit le geste a faire : deposer dans le .d/."""
    text, rc = w.report(["scripts/tests/baseline_nb_nav_coverage.json"])
    assert rc == w.EXIT_FROZEN_WRITE
    assert "FROZEN WRITE" in text
    assert "baseline_nb_nav_coverage.d/" in text


def test_self_test_sortie_zero():
    """Le self-test (controles positif + negatif) passe en l'etat."""
    proc = subprocess.run([sys.executable, str(ORGAN), "--self-test"],
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    assert proc.returncode == 0, proc.stdout + proc.stderr


def _git(repo: Path, *args: str) -> None:
    subprocess.run(["git", "-C", str(repo), *args],
                   check=True, capture_output=True, text=True,
                   encoding="utf-8", errors="replace")


def test_diff_borne_au_merge_base(tmp_path):
    """La PR n'est chargee que de SON diff, pas de l'avancement de main.

    Depot factice : l'agregat existe a la base ; main l'ecrit APRES le
    branchement ; la PR (qui ne le touche pas) doit rester verte, puis la
    PR qui l'ecrit est chargee de son ecriture.
    """
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "temoin@test")
    _git(tmp_path, "config", "user.name", "temoin")
    agg = tmp_path / "scripts" / "tests" / "baseline_nb_nav_coverage.json"
    agg.parent.mkdir(parents=True)
    agg.write_text("{}", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "base")
    _git(tmp_path, "branch", "pr")
    # main avance et ecrase l'agregat, APRES le point de branchement.
    agg.write_text("{\"derive-main\": true}", encoding="utf-8")
    _git(tmp_path, "commit", "-q", "-am", "main avance")
    _git(tmp_path, "checkout", "-q", "pr")
    (tmp_path / "autre.md").write_text("x", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "pr sans ecris dans l'agregat")
    changed = w.changed_files("main", "pr", tmp_path)
    assert changed is not None
    assert w.offending(changed) == []
    # La PR ecrit l'agregat : elle est chargee de son ecriture.
    agg.write_text("{\"entree-pr\": true}", encoding="utf-8")
    _git(tmp_path, "commit", "-q", "-am", "pr ecrit l'agregat")
    changed = w.changed_files("main", "pr", tmp_path)
    assert changed is not None
    assert w.offending(changed) == ["scripts/tests/baseline_nb_nav_coverage.json"]


def test_workflow_cable_sur_les_trois_geles():
    """Structurelle : le workflow se declenche sur les trois geles et
    invoque le temoin -- un temoin non cable dans son workflow est un
    temoin absent."""
    text = WORKFLOW.read_text(encoding="utf-8")
    for frozen in w.FROZEN_AGGREGATES:
        assert f"- '{frozen}'" in text, f"chemin gele absent du filtre: {frozen}"
    assert "check_frozen_aggregates.py" in text
    assert "origin/" in text and "--head HEAD" in text
