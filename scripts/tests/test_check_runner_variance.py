#!/usr/bin/env python3
"""Tests de l'organe et du workflow de la garde de variance (#15574, #31033).

L'organe (`scripts/ci/check_runner_variance.py`) collecte la fenetre
mesuree, lit le log de la branche de donnees et rend le verdict ; la
DECISION elle-meme vit dans le module pur
(`scripts/ci/runner_variance_decision.py`), teste dans
test_runner_variance_decision.py. Le temoin d'equivalence du calcul
d'origine est dans test_runner_variance_equivalence.py.

Ce fichier verifie le CONTRAT DE LA CLI de l'organe (forme du verdict,
verdict degrade, instrument casse) et le CONTRAT DU WORKFLOW (syntaxe bash
de chaque etape, absence de recherche d'issue par titre, permissions,
une issue et une seule, et seulement sur signal).
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "runner-variance-guard.yml"
MODULE = REPO_ROOT / "scripts" / "ci" / "runner_variance_decision.py"

# Le module vit dans scripts/ci (convention scripts/tests : cf
# test_check_absorbed_check_run_identity.py ; scripts-tests.yml collecte
# scripts/tests, pas scripts/ci).
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_runner_variance as organ  # noqa: E402

NOW = datetime(2026, 12, 7, 18, 0, 0, tzinfo=timezone.utc)
BASE = datetime(2026, 12, 7, 17, 0, 0, tzinfo=timezone.utc)


def _job(name: str, runner: str | None, minutes: float,
         conclusion: str = "success") -> dict:
    started = BASE
    return {
        "name": name,
        "status": "completed",
        "conclusion": conclusion,
        "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "completed_at": (started + timedelta(minutes=minutes)).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),
        "runner_name": runner,
    }


def _fenetre(lent: str | None = None, minutes_lent: float = 7.0) -> list[dict]:
    """Une fenetre de quatre jobs, dont un runner lent (3x la mediane)."""
    jobs = []
    for index in range(4):
        runner = lent if (lent and index == 1) else "pool-%index"
        minutes = minutes_lent if (lent and index == 1) else 2.0
        jobs.append(_job("tests", runner, minutes))
    return [{"id": 1, "name": "CI", "status": "completed", "jobs": jobs}]


# --- Le contrat de la CLI de l'organe ----------------------------------------


def test_le_verdict_porte_le_log_et_les_issues(monkeypatch, tmp_path, capsys):
    """Le verdict dit quoi ecrire (le log) et quoi faire (les issues)."""
    monkeypatch.setattr(organ, "collect_runs", lambda *a, **k: [])
    code = organ.main(["--now", NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "--window-minutes", "60", "--json"])
    assert code == 0
    verdict = json.loads(capsys.readouterr().out)
    assert "measured" not in verdict  # le workflow lit .measured // true
    assert verdict["runs_measured"] == 0
    assert verdict["signals"] == []
    assert verdict["issues"] == []
    assert json.loads(verdict["log_document"])["entries"]


def test_le_verdict_degrade_ne_touche_rien(monkeypatch, capsys):
    """Quota de la plateforme : verdict degrade, exit 0, ni issue ni log."""
    def rate_limite(*args, **kwargs):
        raise organ.RateLimitError(
            "gh api rate-limited for repos/o/r/actions/runs: gh: API rate "
            "limit exceeded for installation")

    monkeypatch.setattr(organ, "collect_runs", rate_limite)
    code = organ.main(["--now", NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "--window-minutes", "60", "--json"])
    verdict = json.loads(capsys.readouterr().out)
    assert code == 0
    assert verdict["measured"] is False
    assert "log_document" not in verdict


def test_un_instrument_casse_sort_en_2(monkeypatch, capsys):
    """Un instrument casse reste fail-loud : exit 2, jamais un zero propre."""
    def casse(*args, **kwargs):
        raise organ.MeasurementError("actions/runs response has no workflow_runs list")

    monkeypatch.setattr(organ, "collect_runs", casse)
    code = organ.main(["--now", NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "--window-minutes", "60", "--json"])
    assert code == 2


def test_le_log_de_la_branche_de_donnees_est_relu(monkeypatch, tmp_path, capsys):
    """L'organe lit le log du fichier, pas le corps d'une issue."""
    monkeypatch.setattr(organ, "collect_runs", lambda *a, **k: [])
    log = tmp_path / "runner-variance-log.json"
    log.write_text(json.dumps({"entries": [], "signaled": {}}), encoding="utf-8")
    code = organ.main(["--now", NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                        "--window-minutes", "60", "--log-file", str(log),
                        "--json"])
    assert code == 0
    verdict = json.loads(capsys.readouterr().out)
    assert verdict["log_entries"] == 1


# --- Le contrat du workflow --------------------------------------------------


def _yaml() -> dict:
    import yaml

    return yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))


def test_chaque_step_du_workflow_passe_bash_n():
    """Chaque run: du workflow doit etre analysable par bash.

    Le rouge e04d4e3f3b venait d'un programme jq entre apostrophes declare
    dans un run: : bash -n rendait unexpected EOF, et le workflow ne
    rougissait qu'au PREMIER vrai signalement. Le rendu du signal est
    maintenant produit par le module pur, mais la garde reste.
    """
    steps = _yaml()["jobs"]["measure-and-signal"]["steps"]
    tmp = tempfile.mkdtemp()
    try:
        for step in steps:
            if "run" not in step:
                continue
            script = Path(tmp) / "step.sh"
            script.write_text(step["run"], encoding="utf-8", newline="\n")
            # nom RELATIF + cwd : le bash MSYS local ne voit pas les chemins
            # absolus de %TEMP% (C:/... inclus) -- la forme relative passe
            # partout, local comme runner CI.
            proc = subprocess.run(["bash", "-n", "step.sh"],
                                  capture_output=True, text=True,
                                  encoding="utf-8", errors="replace", cwd=tmp)
            assert proc.returncode == 0, (
                f"bash -n ECHOUE sur le step {step.get('name')!r} : "
                f"{proc.stderr.strip()[:200]}")
    finally:
        # ignore_errors : sous pytest/Windows, un verrou transitoire
        # (WinError 32) peut survivre un instant a la mort du bash dont
        # c'etait le cwd -- le contenu est jetable, pas la peine d'echouer la
        # garde pour un menage refuse.
        shutil.rmtree(tmp, ignore_errors=True)


def test_le_workflow_ne_modifie_pas_l_issue_de_suivi():
    """La garde ne MODIFIE pas une issue de suivi : le log vit dans la branche.

    C'est le coeur de #31033 : une issue de suivi ne peut jamais etre fermee
    sans perdre l'etat du garde, et elle encombre l'urne. Le workflow n'edite
    donc le corps d'aucune issue (`gh issue edit`), et il n'atteint pas la
    cible par l'API de recherche brute (`search/issues`).

    Ce qui a change le 08/12 (demande du coordinateur, review 6232257039) :
    la CROISSANCE du compte se dit en COMMENTAIRE sur l'issue de SIGNAL que
    la garde elle-meme a ouverte -- pas sur l'issue de suivi, et pas dans une
    issue neuve (une issue neuve par croissance remplissait l'urne). Le
    TITRE de l'issue de signal est stable (le runner et son hote) : c'est lui
    qui sert de cle, et la correspondance est EXACTE.
    """
    texte = WORKFLOW.read_text(encoding="utf-8")
    assert "search/issues" not in texte
    assert "gh issue edit" not in texte
    # Le commentaire vise l'issue de SIGNAL, trouvee par son titre exact.
    assert "gh issue comment" in texte
    assert "select(.title == $t)" in texte


def test_le_workflow_ouvre_une_issue_seulement_sur_signal():
    """L'ouverture d'issue est gardee par le nombre de signaux a ouvrir."""
    texte = WORKFLOW.read_text(encoding="utf-8")
    assert "gh issue create" in texte
    assert ".issues | length" in texte
    assert "aucun signal nouveau" in texte


def test_le_workflow_declare_les_permissions_necessaires():
    """contents: write pour la branche de donnees, issues: write pour le signal."""
    permissions = _yaml()["permissions"]
    assert permissions["contents"] == "write"
    assert permissions["issues"] == "write"


def test_le_sparse_checkout_couvre_le_module_de_decision():
    """Le module pur doit etre dans le checkout, sinon le run echoue."""
    etapes = _yaml()["jobs"]["measure-and-signal"]["steps"]
    checkouts = [e for e in etapes if str(e.get("uses") or "").startswith("actions/checkout")]
    assert checkouts, "le workflow ne fait pas de checkout"
    sparse = checkouts[0]["with"]["sparse-checkout"]
    assert "scripts/ci" in sparse
    assert MODULE.is_file()


def test_le_workflow_lit_le_log_avant_de_decider():
    """Le log se lit avant la mesure : la fenetre se fusionne avec lui."""
    etapes = _yaml()["jobs"]["measure-and-signal"]["steps"]
    noms = [e.get("name") or "" for e in etapes]
    lecture = next(i for i, nom in enumerate(noms) if "Read the rolling log" in nom)
    mesure = next(i for i, nom in enumerate(noms) if "Measure the window" in nom)
    assert lecture < mesure


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
            except pytest.skip.Exception:
                print(f"SKIP {name}")
                continue
            print(f"PASS {name}")
    print("ALL_TESTS_PASSED")
