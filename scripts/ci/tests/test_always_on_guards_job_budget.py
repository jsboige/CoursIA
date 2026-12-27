"""Le BUDGET DU JOB et l'AGREGAT de `always-on-guards.yml` (#32933).

Ce test execute le **vrai** bloc `run:` de l'agregat, avec les outcomes
injectes comme le templating du workflow les injecte -- c'est le shell du
workflow qui est mesure, pas une reecriture de sa logique dans le test
(meme methode que `test_cited_paths_step_shell.py`).

Deux proprietes sont epinglees ici, toutes deux mesurees sur le run
**50477254195** (PR #32023, tete `cd60a0db`, workflow `always-on-guards.yml`,
19/12/2026, trois tentatives du meme run) :

1. **Un step ANNULE est un organe bloquant.** Un step tue par un plafond --
   celui du step ou celui du JOB -- rend `outcome=cancelled`, pas `failure`.
   L'agregat ne lisait que `failure` : sur la tentative 2 du run 50477254195
   (11:33:32Z -> 11:57:01Z), le step `cited_paths` a ete coupe par le mur du
   job a 11:57:01Z et l'agregat a conclu **"Tous les organes always-on sont
   verts"** alors que l'organe n'avait pas ete mesure. Un vert muet est pire
   qu'un rouge (#31710, meme doctrine que le plafond interne du step).
2. **Le plafond du JOB couvre l'enveloppe mesuree.** Le contrat ecrit dans le
   workflow ("540 s reste sous le plafond du step (20 min) et sous celui du
   job (25 min)") est vrai organe par organe et faux pour le job : le
   `cited_paths` ne demarre qu'APRES la fast lane. Mesures :
   setup 10:38:47Z -> 10:40:50Z (2 min 03 s), fast lane 10:40:50Z ->
   11:02:54Z (22 min 04 s), plafond interne du `cited_paths` 540 s (9 min),
   etapes suivantes + cloture ~1 min. Enveloppe = ~34,3 min : sous 25 min,
   le mur du job tranche AVANT le plafond interne, et le depassement devient
   un `cancelled` muet au lieu du rc 124 nomme.
"""

from __future__ import annotations

import os
import pathlib
import re
import shutil
import subprocess

import pytest

yaml = pytest.importorskip("yaml")

REPO = pathlib.Path(__file__).resolve().parents[3]
WORKFLOW = REPO / ".github" / "workflows" / "always-on-guards.yml"

# --- Mesures du run 50477254195 (PR #32023, tete cd60a0db), 19/12/2026 ------
# Chaque duree est relevee sur le log de la jambe, pas estimee.
SETUP_S = 133  # 10:38:47Z -> 10:40:50Z (tentative 1)
FAST_LANE_S = 1324  # 10:40:50Z -> 11:02:54Z (22 min 04 s)
CITED_CAP_S = 540  # plafond INTERNE du step cited_paths (timeout 540)
QUEUE_S = 60  # etapes suivantes + cloture du job
ENVELOPPE_S = SETUP_S + FAST_LANE_S + CITED_CAP_S + QUEUE_S  # 2057 s = 34,3 min

_OUTCOME_RE = re.compile(r"\$\{\{\s*steps\.([A-Za-z0-9_]+)\.outcome\s*\}\}")
_OUTPUT_RE = re.compile(r"\$\{\{\s*steps\.([A-Za-z0-9_]+)\.outputs\.[A-Za-z0-9_]+\s*\}\}")


def _job() -> dict:
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    for job in doc["jobs"].values():
        step = next(
            (s for s in job.get("steps", []) if s.get("name") == "Agregat des verdicts bloquants"),
            None,
        )
        if step is not None:
            return job
    raise AssertionError("job always-on-guards introuvable dans always-on-guards.yml")


def _aggregate_run_block() -> str:
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    for job in doc["jobs"].values():
        step = next(
            (s for s in job.get("steps", []) if s.get("name") == "Agregat des verdicts bloquants"),
            None,
        )
        if step is not None:
            return step["run"]
    raise AssertionError("step 'Agregat des verdicts bloquants' introuvable")


def _render(run_block: str, outcomes: dict[str, str]) -> str:
    """Injecte les outcomes comme le templating du workflow le fait."""

    def sub_outcome(match: re.Match) -> str:
        return outcomes.get(match.group(1), "success")

    text = _OUTCOME_RE.sub(sub_outcome, run_block)
    # Les sorties (regime hot-subset, compte du cliquet axiom-gate) sont
    # vides ici : le scenario teste est un evenement PR, pas un skip.
    return _OUTPUT_RE.sub("", text)


def _run_aggregate(tmp_path: pathlib.Path, outcomes: dict[str, str]) -> subprocess.CompletedProcess:
    script = tmp_path / "aggregate.sh"
    script.write_text(_render(_aggregate_run_block(), outcomes), encoding="utf-8", newline="\n")
    proc = subprocess.run(
        ["bash", "-s"],
        input=script.read_text(encoding="utf-8").encode("utf-8"),
        cwd=tmp_path,
        capture_output=True,
        env=dict(os.environ),
    )
    return subprocess.CompletedProcess(
        proc.args,
        proc.returncode,
        proc.stdout.decode("utf-8", "replace"),
        proc.stderr.decode("utf-8", "replace"),
    )


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_un_step_annule_est_un_organe_bloquant(tmp_path):
    """`cancelled` = l'organe n'a pas ete mesure : il doit bloquer.

    C'est le cas mesure sur la tentative 2 du run 50477254195 : `cited_paths`
    coupe par le mur du job, agregat vert.
    """
    proc = _run_aggregate(tmp_path, {"cited_paths": "cancelled"})
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "cited_paths" in output, output
    assert "Tous les organes always-on sont verts" not in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_un_step_en_echec_bloque_et_le_nomme(tmp_path):
    proc = _run_aggregate(tmp_path, {"fastlane": "failure"})
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "fastlane" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_un_step_skippe_ne_bloque_pas(tmp_path):
    """Un skip d'evenement (hors PR) n'est pas un organe tombe."""
    proc = _run_aggregate(tmp_path, {name: "skipped" for name in ("cited_paths", "fastlane")})
    output = proc.stdout + proc.stderr
    assert proc.returncode == 0, output
    assert "Tous les organes always-on sont verts" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_tous_verts_reste_vert(tmp_path):
    proc = _run_aggregate(tmp_path, {})
    output = proc.stdout + proc.stderr
    assert proc.returncode == 0, output
    assert "Tous les organes always-on sont verts" in output, output


def test_le_plafond_du_job_couvre_l_enveloppe_mesuree():
    """Le mur du job doit arriver APRES le plafond interne du `cited_paths`.

    Enveloppe mesuree : setup + fast lane + plafond interne + queue. Sous ce
    total, le job coupe `cited_paths` avant que son plafond interne ne
    tranche -- et le depassement devient un `cancelled` muet au lieu d'un
    rc 124 nomme.
    """
    job = _job()
    timeout = job.get("timeout-minutes")
    assert timeout, job
    assert timeout * 60 >= ENVELOPPE_S, (
        f"plafond du job = {timeout} min, enveloppe mesuree = "
        f"{ENVELOPPE_S // 60} min {ENVELOPPE_S % 60} s (run 50477254195)"
    )
    # Un plafond sans borne haute transformerait un depassement en attente
    # de runner indefinie : la file CI ne doit pas porter ce cout-la.
    assert timeout <= 60, timeout


def test_le_plafond_interne_du_step_tire_avant_le_plafond_du_step():
    """540 s (interne) < plafond du step : le rc 124 nomme est atteignable."""
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    step = None
    for job in doc["jobs"].values():
        step = next((s for s in job.get("steps", []) if s.get("id") == "cited_paths"), None)
        if step is not None:
            break
    assert step is not None
    assert "timeout --kill-after=30 540" in step["run"], step["run"]
    assert step.get("timeout-minutes"), step
    assert step["timeout-minutes"] * 60 > CITED_CAP_S, step
