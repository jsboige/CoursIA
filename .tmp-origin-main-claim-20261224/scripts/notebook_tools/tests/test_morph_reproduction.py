"""Tests du lanceur de reproduction MORPH (#31491, grain B).

Le protocole complet (clone du dépôt amont, `lake build`, `morph compile/verify/
decompile/roundtrip`) n'est **jamais** exécuté ici : `subprocess.run` est mocké.
La reproduction réelle au pin reste couverte par les artefacts du checkout
(artefacts MORPH, journaux Lean), pas par ces tests.

Ce que ces tests verrouillent :
- le refus fail-closed (origine alien, arbre sale, HEAD hors pin) ;
- le fait que le scratch est **hors du dépôt suivi** ;
- le contrat du verdict `roundtrip` (le code de retour porte le verdict
  sémantique, pas un échec d'outil) ;
- la conservation du stdout complet (un rapport JSON plus long que la fenêtre
  `stdout_tail` doit rester relisible).
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from morph_reproduction import (  # noqa: E402
    ARTIFACTS,
    EXAMPLE_REL,
    EXAMPLE_THEOREM,
    PIN,
    REPO_ROOT,
    REPO_URL,
    TOOLCHAIN,
    UPSTREAM_VERSION,
    WORK,
    _portable_path,
    _portable_value,
    execute,
    prepare,
    verification_summary,
)


def _completed(cmd, returncode=0, stdout="", stderr=""):
    return subprocess.CompletedProcess(cmd, returncode, stdout, stderr)


def _fake_run(calls, responses=None):
    """`subprocess.run` mocké : chaque réponse est un CompletedProcess."""
    responses = responses or {}

    def fake_run(cmd, *args, **kwargs):
        calls.append((tuple(cmd), kwargs))
        for prefix, proc in responses.items():
            if tuple(cmd)[: len(prefix)] == tuple(prefix):
                return proc
        return _completed(cmd)

    return fake_run


# --- Le scratch est hors du dépôt suivi ------------------------------------


def test_scratch_hors_depot_suivi():
    """Le clone et les artefacts ne doivent jamais atterrir dans l'arbre suivi."""
    assert WORK != REPO_ROOT
    assert ARTIFACTS != REPO_ROOT
    # La propriete qui compte : le scratch est sous `.tmp/`, que `.gitignore`
    # exclut. Un clone de 68 Mo dans `scripts/` serait suivi par Git.
    assert ".tmp" in WORK.parts
    assert ".tmp" in ARTIFACTS.parts


def test_le_scratch_est_ignore_par_git():
    """Preuve par Git lui-meme : le chemin du clone sort du suivi."""
    proc = subprocess.run(
        ["git", "check-ignore", "-q", str(WORK)],
        cwd=REPO_ROOT,
        capture_output=True,
        check=False,
    )
    assert proc.returncode == 0, "le scratch du clone n'est pas ignoré par Git"


def test_scratch_sous_le_dossier_tmp_du_depot():
    assert WORK.parent.name == ".tmp"
    assert ARTIFACTS.parent.name == ".tmp"


# --- Les constantes d'épinglage -------------------------------------------


def test_pin_est_un_sha_complet():
    assert len(PIN) == 40
    assert all(c in "0123456789abcdef" for c in PIN)


def test_url_est_le_depot_amont():
    assert REPO_URL == "https://github.com/nllerpark/MORPH.git"
    assert UPSTREAM_VERSION
    assert TOOLCHAIN.startswith("leanprover/lean4:v")


def test_exemple_canonique_du_depot():
    assert EXAMPLE_REL == "examples/forward/am_gm_python.py"
    assert EXAMPLE_THEOREM == "am_gm_two_vars"


# --- Le refus fail-closed --------------------------------------------------


def test_refuse_un_dossier_sans_git(tmp_path, monkeypatch):
    alien = tmp_path / "alien"
    alien.mkdir()
    monkeypatch.setattr("morph_reproduction.WORK", alien)
    with pytest.raises(RuntimeError, match="sans dépôt Git"):
        prepare()


def test_refuse_une_origine_inattendue(tmp_path, monkeypatch):
    fake = tmp_path / "clone"
    (fake / ".git").mkdir(parents=True)
    calls: list = []
    monkeypatch.setattr("morph_reproduction.WORK", fake)
    monkeypatch.setattr(
        "morph_reproduction.run",
        _fake_run(calls, {("git", "remote"): _completed(["git"], stdout="https://example.invalid/x.git\n")}),
    )
    with pytest.raises(RuntimeError, match="origine inattendue"):
        prepare()


def test_refuse_un_checkout_sale(tmp_path, monkeypatch):
    fake = tmp_path / "clone"
    (fake / ".git").mkdir(parents=True)
    calls: list = []
    monkeypatch.setattr("morph_reproduction.WORK", fake)
    monkeypatch.setattr(
        "morph_reproduction.run",
        _fake_run(
            calls,
            {
                ("git", "remote"): _completed(["git"], stdout=REPO_URL + "\n"),
                ("git", "status"): _completed(["git"], stdout=" M fichier\n"),
            },
        ),
    )
    with pytest.raises(RuntimeError, match="sale"):
        prepare()


def test_refuse_un_head_hors_pin(tmp_path, monkeypatch):
    fake = tmp_path / "clone"
    (fake / ".git").mkdir(parents=True)
    calls: list = []
    monkeypatch.setattr("morph_reproduction.WORK", fake)
    monkeypatch.setattr(
        "morph_reproduction.run",
        _fake_run(
            calls,
            {
                ("git", "remote"): _completed(["git"], stdout=REPO_URL + "\n"),
                ("git", "status"): _completed(["git"], stdout=""),
                ("git", "checkout"): _completed(["git"]),
                ("git", "rev-parse"): _completed(["git"], stdout="0" * 40 + "\n"),
            },
        ),
    )
    with pytest.raises(RuntimeError, match="HEAD ne correspond pas au pin"):
        prepare()


def test_accepte_le_pin(tmp_path, monkeypatch):
    fake = tmp_path / "clone"
    (fake / ".git").mkdir(parents=True)
    calls: list = []
    monkeypatch.setattr("morph_reproduction.WORK", fake)
    monkeypatch.setattr(
        "morph_reproduction.run",
        _fake_run(
            calls,
            {
                ("git", "remote"): _completed(["git"], stdout=REPO_URL + "\n"),
                ("git", "status"): _completed(["git"], stdout=""),
                ("git", "checkout"): _completed(["git"]),
                ("git", "rev-parse"): _completed(["git"], stdout=PIN + "\n"),
            },
        ),
    )
    assert prepare() == fake


# --- Le contrat de sortie --------------------------------------------------


def test_execute_conserve_le_stdout_complet(tmp_path, monkeypatch):
    monkeypatch.setattr("morph_reproduction.ARTIFACTS", tmp_path)
    long_json = json.dumps({"trust": {"highest_status": "PROVED", "pad": "x" * 12000}})
    proc = _completed(["morph"], stdout=long_json)
    monkeypatch.setattr("morph_reproduction.run", lambda *a, **k: proc)
    record = execute("roundtrip", ["morph", "roundtrip"], tmp_path)
    # La fenetre `stdout_tail` est plus courte que le JSON : sans
    # `stdout_full`, le rapport serait illisible.
    assert len(record["stdout_tail"]) < len(long_json)
    assert json.loads(record["stdout_full"])["trust"]["highest_status"] == "PROVED"


def test_verification_summary_expose_statut_et_stades():
    payload = {
        "status": "PROVED",
        "trust_stages": {"KERNEL_VERIFIED": True},
        "sensitive_detail": "not exposed",
    }

    assert verification_summary(json.dumps(payload)) == {
        "status": "PROVED",
        "trust_stages": {"KERNEL_VERIFIED": True},
    }


def test_execute_ecrit_les_artefacts(tmp_path, monkeypatch):
    monkeypatch.setattr("morph_reproduction.ARTIFACTS", tmp_path)
    proc = _completed(["morph"], stdout="sur stdout\n", stderr="sur stderr\n")
    monkeypatch.setattr("morph_reproduction.run", lambda *a, **k: proc)
    record = execute("compile", ["morph", "compile"], tmp_path)
    assert (tmp_path / "compile.stdout.txt").read_text(encoding="utf-8") == "sur stdout\n"
    assert (tmp_path / "compile.stderr.txt").read_text(encoding="utf-8") == "sur stderr\n"
    assert record["returncode"] == 0


def test_execute_enregistre_le_code_de_retour(tmp_path, monkeypatch):
    monkeypatch.setattr("morph_reproduction.ARTIFACTS", tmp_path)
    proc = _completed(["morph"], returncode=1, stdout="")
    monkeypatch.setattr("morph_reproduction.run", lambda *a, **k: proc)
    record = execute("roundtrip", ["morph", "roundtrip"], tmp_path)
    assert record["returncode"] == 1


def test_rapport_utilise_des_chemins_relatifs_et_sanitise_les_sorties(tmp_path, monkeypatch):
    root = tmp_path / "checkout"
    work = root / ".tmp" / "morph-upstream"
    artifacts = root / ".tmp" / "morph-artifacts"
    monkeypatch.setattr("morph_reproduction.REPO_ROOT", root)
    monkeypatch.setattr("morph_reproduction.WORK", work)
    monkeypatch.setattr("morph_reproduction.ARTIFACTS", artifacts)

    report = _portable_value(
        {
            "repo": _portable_path(work),
            "artifact_dir": _portable_path(artifacts),
            "stdout_tail": f"Wrote output to {artifacts / 'am_gm.lean'}",
            "escaped_stdout": json.dumps({"file": str(artifacts / "am_gm.lean")}),
        }
    )

    assert report["repo"] == ".tmp/morph-upstream"
    assert report["artifact_dir"] == ".tmp/morph-artifacts"
    assert report["stdout_tail"] == "Wrote output to .tmp/morph-artifacts/am_gm.lean"
    assert json.loads(report["escaped_stdout"])["file"] == ".tmp/morph-artifacts/am_gm.lean"
    assert str(root) not in json.dumps(report)
    assert root.as_posix() not in json.dumps(report)


def test_chemin_externe_est_remplace_par_un_label_non_identifiant(tmp_path, monkeypatch):
    monkeypatch.setattr("morph_reproduction.REPO_ROOT", tmp_path / "checkout")
    external = tmp_path / "private-machine-path" / "morph-upstream"

    assert _portable_path(external) == "<external:morph-upstream>"
