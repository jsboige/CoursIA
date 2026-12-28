"""Temoin de routage de l'observateur du gate (#17397, pilote du 20/12).

L'observateur `pr-gate-sweep-health-advisory.yml` mesure l'etat du balayage
`pr-gate-stale-sweep.yml`. Le principe de #17397 est « un gate ne doit pas
dependre du parc qu'il mesure » : l'observateur etait sur le pool
`coursia-linux`, alors que le balayage qu'il observe etait deja sur
`ubuntu-latest`. Ce temoin verrouille le routage et la sortie de
l'allowlist locale.

Deux formes de preuve, volontairement :

- le **routage** (le job est heberge, l'observateur est hors allowlist) :
  c'est ce qui a change, et c'est ce qui doit tomber si quelqu'un revient
  au pool local ;
- le **certificat de besoins** : l'audit des besoins locaux
  (`scripts/ci/audit_self_hosted_needs.py`) ne classe que les jobs
  *self-hosted*. Pour qu'il ait encore quelque chose a dire sur ce workflow
  une fois heberge, le temoin re-laque la forme locale sur une COPIE et
  l'audite : si quelqu'un ajoute un secret de depot, un `container:` ou un
  `uses:` qui exige la toolchain locale, le certificat tombe et le routage
  doit etre reconsidere. La grammaire de l'audit n'est pas recopiee : c'est
  l'audit lui-meme qui est appele.
"""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import check_self_hosted_runner_policy as policy  # noqa: E402
from audit_self_hosted_needs import audit_workflow  # noqa: E402

WORKFLOW_NAME = "pr-gate-sweep-health-advisory.yml"
OBSERVER = REPO_ROOT / ".github" / "workflows" / WORKFLOW_NAME
SWEEP = REPO_ROOT / ".github" / "workflows" / "pr-gate-stale-sweep.yml"

#: La forme locale que le workflow portait avant le routage heberge.
LOCAL_RUNS_ON = "[self-hosted, coursia-ephemeral, coursia-linux]"


def _runs_on(path: Path) -> dict[str, object]:
    """Les `runs-on` de chaque job du workflow, nom du job -> valeur."""
    import yaml

    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    jobs = data.get("jobs") or {}
    return {
        str(job.get("name") or nom): job.get("runs-on")
        for nom, job in jobs.items()
    }


def test_l_observateur_du_gate_ne_tourne_pas_sur_le_parc_quil_mesure():
    runs = _runs_on(OBSERVER)
    assert runs, "le workflow doit exposer au moins un job"
    for nom, value in runs.items():
        assert "self-hosted" not in str(value), (
            f"le job {nom} de l'observateur tourne encore sur le parc "
            f"qu'il mesure : {value!r}"
        )


def test_l_observateur_est_hors_de_l_allowlist_des_workflows_locaux():
    # Fail-closed : une jambe locale sans entree d'allowlist est rouge.
    # L'allowlist suit le routage, pas l'inverse.
    assert WORKFLOW_NAME not in policy.SELF_HOSTED_WORKFLOW_ALLOWLIST


def test_le_balayage_observe_est_deja_heberge():
    runs = _runs_on(SWEEP)
    assert runs, "le balayage observe doit exposer au moins un job"
    for nom, value in runs.items():
        assert "self-hosted" not in str(value), (
            f"le balayage {nom} est de retour sur le parc : l'observateur "
            f"reviendrait a dependre de ce qu'il mesure"
        )


def test_le_certificat_de_besoins_locaux_survit_au_routage(tmp_path):
    """Le certificat reste valable : ce job n'a besoin de rien du parc.

    L'audit ne classe que les jobs `self-hosted`. Le temoin re-laque donc la
    forme locale sur une copie, puis AUDITE la copie : le certificat porte
    sur les BESOINS du job, pas sur son routage.
    """
    copie = tmp_path / WORKFLOW_NAME
    shutil.copyfile(OBSERVER, copie)
    texte = copie.read_text(encoding="utf-8")
    assert "runs-on: ubuntu-latest" in texte, (
        "le routage heberge attendu est absent : le temoin ne prouve plus rien"
    )
    copie.write_text(
        texte.replace("runs-on: ubuntu-latest", f"runs-on: {LOCAL_RUNS_ON}"),
        encoding="utf-8",
    )
    verdict = audit_workflow(copie)
    assert verdict.has_local_need is False, (
        f"le job exige des besoins locaux : {verdict.families} -- le routage "
        f"heberge ne serait plus sur"
    )


def test_la_politique_locale_reste_conforme():
    resultat = policy.scan_workflows()
    assert resultat.violations == []
    assert resultat.broken == []
