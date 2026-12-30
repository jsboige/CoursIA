"""Temoin de routage des trois sweeps restants (#17397, 28/12).

Les sweeps `pr-gate-rerun`, `stale-guard-red-sweep` et
`adjacency-stale-sweep` surveillent le parc (rouges du gate, gardes
stale, adjacence) : ils ne doivent pas y tourner. Ce temoin verrouille
le routage heberge et la sortie de l'allowlist locale, et re-lance le
certificat de besoins locaux (`audit_self_hosted_needs.py`) sur une
copie re-laquee en forme locale : si quelqu'un ajoute un secret de
depot, un `container:` ou un `uses:` qui exige la toolchain locale,
le certificat tombe et le routage doit etre reconsidere. La grammaire
de l'audit n'est pas recopiee : c'est l'audit lui-meme qui est appele.
"""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import check_self_hosted_runner_policy as policy  # noqa: E402
from audit_self_hosted_needs import audit_workflow  # noqa: E402

#: La forme locale que les workflows portaient avant le routage heberge.
LOCAL_RUNS_ON = "[self-hosted, coursia-ephemeral, coursia-linux]"

SWEEPS = [
    "pr-gate-rerun.yml",
    "stale-guard-red-sweep.yml",
    "adjacency-stale-sweep.yml",
]

#: Gardes routées vers `ubuntu-latest` par les lots de l'étape 4 de #17397
#: (Python pur, déclencheurs `push: main` / `schedule` / `workflow_dispatch`
#: uniquement, aucun besoin local). Le lot du 30/12 (batch 6) ajoute les
#: cinq ci-dessous ; les lots précédents vivent dans leur propre témoin
#: tant que leurs PR ne sont pas fusionnées sur `main`.
GUARDS = [
    "banner-guard.yml",
    "base-not-main-advisory.yml",
    "ci-overflow-probe.yml",
    "corroboration-python-nu.yml",
    "detect-dup-selftest.yml",
]

ROUTED = SWEEPS + GUARDS


def _runs_on(path: Path) -> dict[str, object]:
    """Les `runs-on` de chaque job du workflow, nom du job -> valeur."""
    import yaml

    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    jobs = data.get("jobs") or {}
    return {
        str(job.get("name") or nom): job.get("runs-on")
        for nom, job in jobs.items()
    }


@pytest.mark.parametrize("workflow_name", ROUTED)
def test_le_sweep_ne_tourne_pas_sur_le_parc_quelle_surveille(workflow_name: str):
    runs = _runs_on(REPO_ROOT / ".github" / "workflows" / workflow_name)
    assert runs, "le workflow doit exposer au moins un job"
    for nom, value in runs.items():
        assert "self-hosted" not in str(value), (
            f"le job {nom} de {workflow_name} tourne encore sur le parc "
            f"qu'il surveille : {value!r}"
        )


@pytest.mark.parametrize("workflow_name", ROUTED)
def test_le_sweep_est_hors_de_l_allowlist_des_workflows_locaux(
    workflow_name: str,
):
    # Fail-closed : une jambe locale sans entree d'allowlist est rouge.
    # L'allowlist suit le routage, pas l'inverse.
    assert workflow_name not in policy.SELF_HOSTED_WORKFLOW_ALLOWLIST


@pytest.mark.parametrize("workflow_name", ROUTED)
def test_le_certificat_de_besoins_locaux_survit_au_routage(
    tmp_path, workflow_name: str
):
    """Le certificat reste valable : ce job n'a besoin de rien du parc.

    L'audit ne classe que les jobs `self-hosted`. Le temoin re-laque donc
    la forme locale sur une copie, puis AUDITE la copie : le certificat
    porte sur les BESOINS du job, pas sur son routage.
    """
    source = REPO_ROOT / ".github" / "workflows" / workflow_name
    copie = tmp_path / workflow_name
    shutil.copyfile(source, copie)
    texte = copie.read_text(encoding="utf-8")
    assert "runs-on: ubuntu-latest" in texte, (
        "le routage heberge attendu est absent : le temoin ne prouve "
        "plus rien"
    )
    copie.write_text(
        texte.replace("runs-on: ubuntu-latest", f"runs-on: {LOCAL_RUNS_ON}"),
        encoding="utf-8",
    )
    verdict = audit_workflow(copie)
    assert verdict.has_local_need is False, (
        f"le job exige des besoins locaux : {verdict.families} -- le "
        f"routage heberge ne serait plus sur"
    )


def test_la_politique_locale_reste_conforme():
    resultat = policy.scan_workflows()
    assert resultat.violations == []
    assert resultat.broken == []
