"""Le SHELL du step `cited_paths` de `always-on-guards.yml` (#31710).

Le step est un **garde bloquant** : son verdict entre dans l'agregat qui
colore le job de toutes les PRs internes. Ce test execute le **vrai** bloc
`run:` du workflow, avec un `python` factice -- c'est le shell du workflow qui
est mesure, pas une reecriture de sa logique dans le test (meme methode que
`scripts/ci/tests/test_hot_subset_step_regimes.py`).

Trois proprietes sont epinglees ici :

1. **rc 1 -- le rouge dit pourquoi.** Les jetons casses sont annotes
   (`::error file=...,line=...::`) avec la source et la ligne, et le total
   annonce quand la liste est tronquee a 20 annotations.
2. **rc 2 -- PAS un constat de citation.** Un instrument illisible (base ou
   tete) ne doit pas se lire comme une offense de la PR : le message le dit.
3. **rc 124 -- le depassement du plafond INTERNE est un rouge nomme.** Un
   step tue par `timeout-minutes` rend `outcome=cancelled`, et l'agregat ne
   lit que `failure` : le job resterait VERT et MUET. Le plafond interne
   (`timeout 540`) transforme le depassement en rc 124, donc en rouge qui
   nomme la mesure incomplete -- fail-closed, jamais un vert silencieux.
"""

from __future__ import annotations

import os
import pathlib
import shlex
import shutil
import stat
import subprocess

import pytest

yaml = pytest.importorskip("yaml")

REPO = pathlib.Path(__file__).resolve().parents[3]
WORKFLOW = REPO / ".github" / "workflows" / "always-on-guards.yml"


def _cited_paths_run_block() -> str:
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    for job in doc["jobs"].values():
        step = next((s for s in job.get("steps", []) if s.get("id") == "cited_paths"), None)
        if step is not None:
            return step["run"]
    raise AssertionError("step cited_paths introuvable dans always-on-guards.yml")


def _shim(directory: pathlib.Path, name: str, body: str) -> None:
    path = directory / name
    path.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8", newline="\n")
    path.chmod(path.stat().st_mode | stat.S_IEXEC)


def _run_step(tmp_path: pathlib.Path, rc: str, stdout: str) -> subprocess.CompletedProcess:
    """Execute le bloc `run:` du step avec un `python` factice."""
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    # Le shim ecrit la sortie de l'organe (le format des jetons) puis rend
    # le rc de l'organe.
    _shim(bin_dir, "python", 'printf \'%s\' "$FAKE_STDOUT"; exit "$FAKE_RC"')
    script = tmp_path / "step.sh"
    script.write_text(_cited_paths_run_block(), encoding="utf-8", newline="\n")
    env = dict(os.environ)
    env.pop("GITHUB_BASE_REF", None)
    exports = (
        f"FAKE_RC={shlex.quote(rc)}; export FAKE_RC\n"
        f"FAKE_STDOUT={shlex.quote(stdout)}; export FAKE_STDOUT\n"
    )
    body = (
        'PATH="$PWD/bin:$PATH"; export PATH\n'
        + exports
        + script.read_text(encoding="utf-8")
    )
    proc = subprocess.run(
        ["bash", "-s"],
        input=body.encode("utf-8"),
        cwd=tmp_path,
        capture_output=True,
        env=env,
    )
    return subprocess.CompletedProcess(
        proc.args,
        proc.returncode,
        proc.stdout.decode("utf-8", "replace"),
        proc.stderr.decode("utf-8", "replace"),
    )


# Un jeton casse, au format que l'organe rend (source:ligne [surface] cible).
JETON = "  docs/guide.md:12 [md] scripts/absent.py\n"


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_le_step_vert_ne_dit_rien(tmp_path):
    proc = _run_step(tmp_path, "0", "")
    output = proc.stdout + proc.stderr
    assert proc.returncode == 0, output
    assert "Aucune citation cassée nouvelle" in output, output
    assert "::error" not in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_le_rouge_nomme_le_jeton_avec_sa_source_et_sa_ligne(tmp_path):
    proc = _run_step(tmp_path, "1", JETON)
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "::error file=docs/guide.md,line=12::" in output, output
    assert "scripts/absent.py" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_le_rouge_annonce_le_total_quand_la_liste_est_tronquee(tmp_path):
    """Plus de 20 jetons : l'annotation dit combien, elle ne cache pas le reste."""
    proc = _run_step(tmp_path, "1", JETON * 25)
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "25 jetons cassés au total" in output, output
    assert "20 sont annotés" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_un_instrument_illisible_n_est_pas_un_constat_de_citation(tmp_path):
    proc = _run_step(tmp_path, "2", "")
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "PAS un constat de citation" in output, output
    assert "base ou tête illisible" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_le_depassement_du_plafond_interne_est_un_rouge_nomme(tmp_path):
    """rc 124 : le plafond interne a tranche. Le job doit rougir ET dire que
    la mesure est incomplète -- jamais un vert muet (outcome=cancelled)."""
    proc = _run_step(tmp_path, "124", "")
    output = proc.stdout + proc.stderr
    assert proc.returncode == 1, output
    assert "plafond interne" in output, output
    assert "INCOMPLETE" in output, output
    assert "PAS un constat de citation" in output, output


@pytest.mark.skipif(shutil.which("bash") is None, reason="shell bash requis pour executer le step")
def test_le_step_a_un_plafond_interne_et_un_plafond_de_job(tmp_path):
    """Les DEUX plafonds sont declares : l'interne (rc lisible) et celui du
    step (filet de securite)."""
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    step = None
    for job in doc["jobs"].values():
        step = next((s for s in job.get("steps", []) if s.get("id") == "cited_paths"), None)
        if step is not None:
            break
    assert step is not None
    assert "timeout --kill-after=30 540" in step["run"], step["run"]
    assert step.get("timeout-minutes"), step
