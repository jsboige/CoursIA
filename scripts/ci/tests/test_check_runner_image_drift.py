"""Tests de l'organe de retard des scripts embarques du runner (#31373).

Le cas fondateur : sur po-2025, `/opt/runner/entrypoint.sh` etait la version
de #22326 alors que `main` portait #22760 -- l'organe doit rendre STALE en
nommant l'image. Les autres cas couvrent les deux facons de se tromper :
crier au retard sur une simple difference de fins de ligne, ou rendre
« frais » quand rien n'a pu etre lu.
"""

from __future__ import annotations

import importlib.util
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "check_runner_image_drift.py"
_spec = importlib.util.spec_from_file_location("check_runner_image_drift", SCRIPT)
mod = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

NEW = {"entrypoint.sh": b"#!/bin/bash\nexport GIT_ALTERNATE_OBJECT_DIRECTORIES=x\n",
       "work_cache_health.sh": b"#!/bin/bash\nhealth v2\n"}
OLD = {"entrypoint.sh": b"#!/bin/bash\n# avant #22760\n",
       "work_cache_health.sh": b"#!/bin/bash\nhealth v1\n"}


def _write(directory: Path, files: dict[str, bytes]) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    for name, data in files.items():
        (directory / name).write_bytes(data)
    return directory


def _run(tmp_path: Path, run: dict | None, dist: dict | None,
         reference: dict | None) -> tuple[int, dict]:
    run_dir = _write(tmp_path / "run", run or {})
    dist_dir = _write(tmp_path / "dist", dist or {})
    ref_dir = _write(tmp_path / "ref", reference or {})
    report = mod.measure(run_dir, dist_dir, "main", ref_dir)
    rc = mod.main(["--run-dir", str(run_dir), "--dist-dir", str(dist_dir),
                   "--reference-dir", str(ref_dir)])
    return rc, report


def test_fresh_when_everything_matches_main(tmp_path):
    rc, report = _run(tmp_path, NEW, NEW, NEW)
    assert rc == 0
    assert report["verdict"] == "FRESH"


def test_stale_image_founding_case(tmp_path):
    """po-2025 : image et copie executee anterieures a #22760."""
    rc, report = _run(tmp_path, OLD, OLD, NEW)
    assert rc == 1
    assert report["verdict"] == "STALE"
    assert {e["copy"] for e in report["files"]} == {"image"}
    assert "supervise.sh pin" in mod.render(report)


def test_stale_volume_when_image_is_fresh(tmp_path):
    """Mode persistent : l'image est a jour, le volume /opt/runner non."""
    rc, report = _run(tmp_path, OLD, NEW, NEW)
    assert rc == 1
    assert {e["copy"] for e in report["files"]} == {"volume"}
    assert "volume persistent" in mod.render(report)


def test_single_stale_file_is_enough(tmp_path):
    run = dict(NEW, **{"work_cache_health.sh": OLD["work_cache_health.sh"]})
    rc, report = _run(tmp_path, run, run, NEW)
    assert rc == 1
    statuses = {e["file"]: e["status"] for e in report["files"]}
    assert statuses == {"entrypoint.sh": "FRESH", "work_cache_health.sh": "STALE"}


def test_crlf_only_difference_is_not_a_drift(tmp_path):
    crlf = {k: v.replace(b"\n", b"\r\n") for k, v in NEW.items()}
    rc, report = _run(tmp_path, crlf, crlf, NEW)
    assert rc == 0
    assert report["verdict"] == "FRESH"


def test_unreadable_reference_is_unknown_not_fresh(tmp_path):
    rc, report = _run(tmp_path, NEW, NEW, None)
    assert rc == 2
    assert report["verdict"] == "UNKNOWN"
    assert {e["reason"] for e in report["files"]} == {"reference-illisible"}


def test_slot_without_embedded_scripts_is_unknown(tmp_path):
    """Runner WSL natif : pas d'entrypoint conteneurise a comparer."""
    rc, report = _run(tmp_path, None, None, NEW)
    assert rc == 2
    assert {e["reason"] for e in report["files"]} == {"script-absent-du-slot"}


def test_stale_wins_over_unknown(tmp_path):
    run = {"entrypoint.sh": OLD["entrypoint.sh"]}
    rc, report = _run(tmp_path, run, run, NEW)
    assert rc == 1
    assert report["verdict"] == "STALE"


def test_network_failure_reads_as_unknown(monkeypatch):
    def boom(*_args, **_kwargs):
        raise mod.urllib.error.URLError("hors ligne")

    monkeypatch.setattr(mod.urllib.request, "urlopen", boom)
    assert mod.fetch_reference("entrypoint.sh", "main") is None


def test_le_constat_atteint_la_pr():
    """TEMOIN de cablage : le constat doit tomber sur la PR, depuis le slot.

    Sans ce pas, le retard redevient invisible : le garde de `supervise.sh`
    compare l'image a l'epingle, jamais a `main` (le silence du 26/10 au
    15/12 sur po-2025).
    """
    import yaml

    workflow = SCRIPT.parents[2] / ".github/workflows/mirror-state-pr-advisory.yml"
    data = yaml.safe_load(workflow.read_text(encoding="utf-8"))
    job = data["jobs"]["mirror"]
    assert "coursia-linux" in job["runs-on"]
    steps = [s for s in job["steps"]
             if "check_runner_image_drift.py" in str(s.get("run", ""))]
    assert len(steps) == 1, "un seul pas appelle l'organe"
    step = steps[0]
    # Un miroir fige (pas precedent rouge) ne masque pas ce constat.
    assert step.get("if") == "always()"
    run = step["run"]
    assert "::warning" in run
    # Ni quota ni dependance absente des slots po-2026.
    assert "gh api" not in run and "jq" not in run
    # Aucun pas du job ne fait de checkout : le job lit le slot tel quel.
    assert not any("actions/checkout" in str(s.get("uses", "")) for s in job["steps"])


def _pas_du_slot() -> str:
    import yaml

    workflow = SCRIPT.parents[2] / ".github/workflows/mirror-state-pr-advisory.yml"
    data = yaml.safe_load(workflow.read_text(encoding="utf-8"))
    (step,) = [s for s in data["jobs"]["mirror"]["steps"]
               if "check_runner_image_drift.py" in str(s.get("run", ""))]
    return step["run"]


def test_le_pas_du_slot_ne_rougit_jamais():
    """TEMOIN (#31373, mesure du 16/12) : ce pas est un AVERTISSEMENT.

    Apres le merge de #32369, toute PR basee avant l'arrivee de l'organe
    rendait 404 a sa tete, et le pas sortait en `::error::` + `exit 1` :
    le job du miroir rougissait sur des PRs qui n'y pouvaient rien.
    """
    run = _pas_du_slot()
    assert "::error" not in run
    assert "exit 1" not in run
    # Le repli : la tete de la PR d'abord, puis sa base, puis `main` --
    # ou l'organe vit (#32529 : la base de la PR s'intercale entre les deux).
    assert "github.event.pull_request.head.sha" in run
    assert "github.event.pull_request.base.sha" in run
    assert re.search(
        r'for ref in "\$\{\{ github\.event\.pull_request\.head\.sha \}\}" '
        r'"\$\{\{ github\.event\.pull_request\.base\.sha \}\}" main;',
        run,
    )


def _jouer_le_pas(
    tmp_path: Path,
    organe_sur: set[str],
    expiration: bool = False,
    succes_tardif: bool = False,
) -> subprocess.CompletedProcess:
    """Joue le pas reel avec curl simule, y compris les expirations.

    `succes_tardif` : la tete et la base de la PR expirent, `main` repond --
    le cas que la reserve du coordinateur du 17/12 nomrait ("deux expirations
    puis succes tardif"), absent des six reponses simulees d'alors.
    """
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    curl = bin_dir / "curl"
    refs = " ".join(sorted(organe_sur))
    if succes_tardif:
        corps = (
            "#!/bin/sh\n"
            "[ \"$2\" = --max-time ] && [ \"$3\" = 15 ] || exit 99\n"
            "url=''; dest=''\n"
            "while [ $# -gt 0 ]; do\n"
            "  case \"$1\" in -o) dest=\"$2\"; shift 2;; http*) url=\"$1\"; shift;; *) shift;; esac\n"
            "done\n"
            "case \"$url\" in\n"
            "  *\"/main/\"*) printf 'print(\"scripts du slot : a jour\")\\n' > \"$dest\"; exit 0;;\n"
            "esac\n"
            f"echo timeout >> '{tmp_path / 'timeouts'}'\n"
            "exit 28\n"
        )
    else:
        corps = (
            "#!/bin/sh\n"
            + ("[ \"$2\" = --max-time ] && [ \"$3\" = 15 ] || exit 99\n" if expiration else "")
            + (f"echo timeout >> '{tmp_path / 'timeouts'}'\nexit 28\n" if expiration else "")
            + "url=''; dest=''\n"
            "while [ $# -gt 0 ]; do\n"
            "  case \"$1\" in -o) dest=\"$2\"; shift 2;; http*) url=\"$1\"; shift;; *) shift;; esac\n"
            "done\n"
            f"for ref in {refs}; do\n"
            "  case \"$url\" in *\"/$ref/\"*) printf 'print(\"scripts du slot : a jour\")\\n' > \"$dest\"; exit 0;; esac\n"
            "done\n"
            "exit 22\n"
        )
    curl.write_text(corps, encoding="utf-8")
    curl.chmod(0o755)
    python3 = bin_dir / "python3"
    python3.write_text(f'#!/bin/sh\nexec "{sys.executable}" "$@"\n', encoding="utf-8")
    python3.chmod(0o755)
    # GitHub substitue les expressions AVANT bash : le shim doit les
    # remplacer toutes les deux, sinon `${{ ... }}` reste litteral et bash
    # echoue sur une substitution invalide.
    script = (_pas_du_slot()
              .replace("${{ github.event.pull_request.head.sha }}", "tete0123")
              .replace("${{ github.event.pull_request.base.sha }}", "base0456"))
    env = dict(os.environ, PATH=f"{bin_dir}{os.pathsep}{os.environ['PATH']}",
               RUNNER_TEMP=str(tmp_path), GITHUB_STEP_SUMMARY=str(tmp_path / "summary.md"))
    return subprocess.run(["bash", "-c", script], capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=env)


@pytest.mark.skipif(os.name == "nt" or shutil.which("bash") is None,
                    reason="le pas tourne sous bash sur un slot Linux")
def test_branche_nee_avant_l_organe_se_replie_sur_main(tmp_path):
    proc = _jouer_le_pas(tmp_path, {"main"})
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "organe recupere depuis la ref main" in proc.stdout
    assert "::error" not in proc.stdout


@pytest.mark.skipif(os.name == "nt" or shutil.which("bash") is None,
                    reason="le pas tourne sous bash sur un slot Linux")
def test_organe_introuvable_partout_avertit_sans_rougir(tmp_path):
    proc = _jouer_le_pas(tmp_path, set())
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "::warning" in proc.stdout
    assert "::error" not in proc.stdout


@pytest.mark.skipif(os.name == "nt" or shutil.which("bash") is None,
                    reason="le pas tourne sous bash sur un slot Linux")
def test_expiration_de_toutes_les_refs_reserve_la_marge_et_avertit(tmp_path):
    """Toutes les refs expirent : une tentative de 15 s par ref, pas plus.

    Le pas essaie trois refs (tete, base de la PR, main) : trois tentatives
    de 15 s, soit 45 s sur les 120 s du pas, plus 2 x 30 s pour la sonde de
    l'organe. L'enveloppe reste bornee et le pas avertit, il ne rougit pas.
    """
    proc = _jouer_le_pas(tmp_path, set(), expiration=True)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert (tmp_path / "timeouts").read_text(encoding="utf-8").splitlines() == [
        "timeout", "timeout", "timeout"
    ]
    assert "::warning" in proc.stdout
    assert "::error" not in proc.stdout


@pytest.mark.skipif(os.name == "nt" or shutil.which("bash") is None,
                    reason="le pas tourne sous bash sur un slot Linux")
def test_deux_expirations_puis_succes_tardif_produit_le_diagnostic(tmp_path):
    """Tete et base expirent, `main` repond : le diagnostic sort quand meme.

    Reserve du coordinateur (17/12) : deux expirations suffisent a couper le
    pas avant la NOTE, et une reussite tardive laisse peu de temps aux deux
    lectures de la sonde. Les reponses simulees d'alors (toutes reussies ou
    toutes expirees) ne couvraient pas ce cas-ci.

    Le pas tente les trois refs dans l'ordre : deux tentatives de 15 s
    echeouees, puis `main` repond -- l'organe est donc trouve, la sonde
    s'execute, le diagnostic est produit. Le pas ne rougit jamais.
    """
    proc = _jouer_le_pas(tmp_path, set(), succes_tardif=True)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    # Deux tentatives d'echec, puis la reussite sur `main` : 2 et non 3.
    assert (tmp_path / "timeouts").read_text(encoding="utf-8").splitlines() == [
        "timeout", "timeout"
    ]
    assert "organe recupere depuis la ref main" in proc.stdout
    # La sonde s'est executee : son rapport est dans la sortie du pas.
    assert "scripts du slot : a jour" in proc.stdout
    assert "::error" not in proc.stdout
