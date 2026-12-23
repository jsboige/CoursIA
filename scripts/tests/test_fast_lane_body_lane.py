"""La voie du CORPS de la PR (`fast_lane.py --body-lane`, #25510).

Trois gardes dont le verdict depend du corps de la PR (perimetre, derive de
kernel, identite d'ouverture) tournent dans `always-on-guards-edited.yml`, seul
workflow qui ecoute `edited`. Ce fichier verrouille ce qui rend ce partage sur : un seul
emetteur par nom de check-run, un rouge reste rouge, une edition du corps est
toujours remesuree.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest
import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import fast_lane  # noqa: E402
import fast_lane_registry  # noqa: E402

PERIMETER = "perimeter review guard (#11268)"
KERNEL_DRIFT = "Kernel drift guard (base vs PR)"
IDENTITY = "Identite d'ouverture de la PR (advisory)"
ARGS = ["--dry-run", "--repo", "o/r", "--pr-number", "7",
        "--base-sha", "deadbeef", "--head-sha", "deadbeef"]


@pytest.fixture
def engine(monkeypatch, tmp_path):
    """Le vrai registre, un moteur qui ne lance rien : `rcs` dicte les codes."""
    state = {"rcs": {}, "ran": [], "emitted": {}, "argv": {},
             "changed": ["README.md"]}

    def fake_argv(argv, ctx):
        state["ran"].append(argv[1])
        state["argv"][argv[1]] = fast_lane.substitute(argv, ctx)
        return state["rcs"].get(argv[1], 0), "journal de l'organe"

    monkeypatch.setattr(fast_lane, "changed_files", lambda _ref: state["changed"])
    monkeypatch.setattr(fast_lane, "run_argv", fake_argv)
    monkeypatch.setattr(fast_lane, "run_iter", lambda *a, **k: (0, ""))
    monkeypatch.setattr(fast_lane, "run_effects", lambda *a, **k: (0, "", []))
    monkeypatch.setattr(
        fast_lane, "git",
        lambda *a: subprocess.CompletedProcess(a, 0, "deadbeef", ""))
    monkeypatch.setattr(
        fast_lane, "emit_check_run",
        lambda _r, _s, name, conclusion, *a, **k:
        state["emitted"].__setitem__(name, conclusion) or True)
    monkeypatch.setenv("RUNNER_TEMP", str(tmp_path))
    return state


def _registry_guards():
    return [g for name, group in vars(fast_lane_registry).items()
            if name == "PILOT" or name.startswith("TRANCHE")
            or name.endswith("_GUARDS")
            if isinstance(group, list)
            for g in group if isinstance(g, fast_lane_registry.Guard)]


def test_the_body_guards_are_the_three_expected_ones():
    names = {g.name for g in _registry_guards() if g.body_lane}
    assert names == {PERIMETER, KERNEL_DRIFT, IDENTITY}


def test_each_guard_has_one_emitter_among_the_three_jobs(engine):
    """Contenu, effets de bord, corps : trois jobs, des ensembles DISJOINTS.
    Un nom publie par deux jobs laisserait le plus lent recouvrir l'autre.
    L'organe de la derive de kernel modifie la met dans son perimetre : elle
    ne sort du job de contenu que par son drapeau, pas par ses chemins."""
    engine["changed"] = ["README.md", "scripts/notebook_tools/check_kernel_drift.py"]
    seen = {}
    for flag in ([], ["--effects"], ["--body-lane"]):
        engine["emitted"].clear()
        fast_lane.main(ARGS + flag)
        seen[tuple(flag)] = set(engine["emitted"])

    assert seen[("--body-lane",)] == {PERIMETER, KERNEL_DRIFT, IDENTITY}
    assert not seen[()] & seen[("--body-lane",)]
    assert not seen[("--effects",)] & seen[("--body-lane",)]
    assert seen[()], "le job de contenu doit garder ses gardes"


@pytest.mark.parametrize("rc,conclusion,exit_code", [
    (0, "success", 0),
    (1, "failure", 1),   # assertion contredite
    (2, "failure", 1),   # perimetre NON mesure : ce n'est pas un vert
])
def test_the_perimeter_verdict_keeps_its_force(engine, rc, conclusion, exit_code):
    """Controles positif et negatif : le code de l'organe donne la conclusion
    du check-run reel, et un rouge rougit aussi le job hote."""
    engine["rcs"]["scripts/check_pr_perimeter.py"] = rc
    assert fast_lane.main(ARGS + ["--body-lane"]) == exit_code
    assert engine["emitted"][PERIMETER] == conclusion


def test_the_identity_notice_never_blocks(engine):
    engine["rcs"]["scripts/ci/check_lane_pr_identity.py"] = 1
    assert fast_lane.main(ARGS + ["--body-lane"]) == 0
    assert engine["emitted"][IDENTITY] == "neutral"


def test_a_body_edit_is_always_remeasured(engine):
    """La cle du cache est (arbre, base) : une edition du corps n'y change
    rien. Un vert memorise recouvrirait une assertion devenue fausse."""
    assert fast_lane.main(ARGS + ["--body-lane"]) == 0
    engine["rcs"]["scripts/check_pr_perimeter.py"] = 1
    assert fast_lane.main(ARGS + ["--body-lane"]) == 1
    assert engine["ran"].count("scripts/check_pr_perimeter.py") == 2


def test_the_live_body_reaches_the_kernel_drift_organ(engine, monkeypatch):
    """Le corps exporte par l'etape « Body live » (`PR_BODY`) arrive, octet pour
    octet, dans le fichier que la derive de kernel lit par `--body-file` : c'est
    la que vit son exemption `## Diagnostic derive`."""
    corps = "Grain: x\n\n## Diagnostic derive\nnoyau 3.12 -> 3.13, voulu.\n"
    monkeypatch.delenv("FAST_LANE_PR_BODY", raising=False)
    monkeypatch.setenv("PR_BODY", corps)
    engine["changed"] = ["MyIA.AI.Notebooks/Serie/x.ipynb"]
    assert fast_lane.main(ARGS + ["--body-lane"]) == 0
    argv = engine["argv"]["scripts/ci/run_absorbed_gate.py"]
    assert argv[2] == "kernel-drift"
    chemin = Path(argv[argv.index("--body-file") + 1])
    assert chemin.read_text(encoding="utf-8") == corps
    assert engine["emitted"][KERNEL_DRIFT] == "success"


def test_the_kernel_drift_verdict_keeps_its_force(engine):
    engine["changed"] = ["MyIA.AI.Notebooks/Serie/x.ipynb"]
    engine["rcs"]["scripts/ci/run_absorbed_gate.py"] = 1
    assert fast_lane.main(ARGS + ["--body-lane"]) == 1
    assert engine["emitted"][KERNEL_DRIFT] == "failure"


def _host() -> dict:
    return yaml.safe_load(
        (REPO_ROOT / ".github" / "workflows" / "always-on-guards-edited.yml")
        .read_text(encoding="utf-8"))


def test_the_host_workflow_runs_the_body_lane():
    doc = _host()
    (job,) = doc["jobs"].values()
    steps = [s for s in job["steps"] if "--body-lane" in str(s.get("run", ""))]
    assert len(steps) == 1
    step = steps[0]
    assert "!cancelled()" in step["if"], (
        "un organe rouge plus haut laisserait l'ancien verdict sur la tete")
    assert "continue-on-error" not in step, "un rouge doit rougir le job"
    assert step["env"]["FAST_LANE_PR"] == "${{ github.event.pull_request.number }}"
    assert doc["permissions"]["checks"] == "write", (
        "sans cette permission, aucun check-run n'est publie")
