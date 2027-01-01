"""Tests for learner_preflight.py.

Couvre chaque classe de manque via des fixtures (mocks), sans dépendre
de l'état réel de la machine. Le but : qu'un CI puisse exécuter ces
tests sur n'importe quelle machine (clone vierge inclus).

Note: ces tests utilisent `unittest.mock` pour stub les appels externes
(`shutil.which`, `subprocess.run`). Ils ne lancent ni Jupyter, ni
dotnet, ni Docker, ni WSL, ni GPU.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from unittest import mock

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from curriculum.learner_preflight import (
    Finding,
    Report,
    run_preflight,
    _python_version_ok,
    _jupyter_present,
    _kernels_present,
    _dotnet_sdk_present,
    _lean_present,
    _gpu_present,
    _docker_present,
    _api_keys_present,
)


def _lanceur_extension() -> str:
    """Extension rendant un lanceur resolvable par shutil.which sous Windows.

    Sous POSIX, le bit d'execution suffit ; sous Windows, shutil.which
    resout par PATHEXT : un nom sans extension n'est jamais trouve.
    """
    return ".cmd" if sys.platform == "win32" else ""


# ---------- Cas "tout va bien" ---------------------------------------------


def test_python_version_ok():
    f = _python_version_ok()
    assert f.ok, f.detail
    assert f.name == "python_version"


# ---------- Cas de manque typiques -----------------------------------------


def test_jupyter_missing():
    with mock.patch("shutil.which", return_value=None):
        f = _jupyter_present()
    assert not f.ok
    assert "absent" in f.detail
    assert f.repair


def test_kernels_all_present():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": {}, ".net-csharp": {}}}),
        stderr="",
    )
    with mock.patch("subprocess.run", return_value=fake_out):
        findings = _kernels_present(("python3", ".net-csharp"))
    assert len(findings) == 1
    assert findings[0].ok


def test_kernels_missing():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": {"spec": {"argv": ["python3"]}}}}),
        stderr="",
    )
    with mock.patch("subprocess.run", return_value=fake_out):
        findings = _kernels_present(("python3", ".net-csharp"))
    assert not findings[0].ok
    assert ".net-csharp" in findings[0].detail


def test_kernels_jupiter_missing():
    err = FileNotFoundError("jupyter not found")
    with mock.patch("subprocess.run", side_effect=err):
        findings = _kernels_present(("python3",))
    assert not findings[0].ok
    assert "jupyter kernelspec" in findings[0].detail


def test_dotnet_sdk_missing():
    with mock.patch("shutil.which", return_value=None):
        f = _dotnet_sdk_present()
    assert not f.ok
    assert "dotnet" in f.detail


def test_dotnet_sdk_present():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0, stdout="9.0.0\n", stderr="",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/dotnet"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _dotnet_sdk_present()
    assert f.ok
    assert "9.0.0" in f.detail


@mock.patch("platform.system", return_value="Windows")
def test_lean_present_no_wsl(_systeme):
    with mock.patch("shutil.which", return_value=None):
        f = _lean_present()
    assert not f.ok
    assert "WSL" in f.detail


def test_gpu_present():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="NVIDIA GeForce RTX 3090, 24576 MiB\n",
        stderr="",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/nvidia-smi"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _gpu_present()
    assert f.ok
    assert "RTX" in f.detail


def test_gpu_no_binary():
    with mock.patch("shutil.which", return_value=None):
        f = _gpu_present()
    assert not f.ok
    assert "nvidia-smi" in f.detail


def test_docker_present():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="Server: Docker Desktop\n\nServer Version: 24.0.0\n",
        stderr="",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/docker"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _docker_present()
    assert f.ok
    assert "docker" in f.detail


def test_docker_daemon_down():
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=1, stdout="", stderr="Cannot connect to Docker daemon",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/docker"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _docker_present()
    assert not f.ok


def test_api_keys_all_present():
    env = {"HF_TOKEN": "x", "OPENAI_API_KEY": "y"}
    with mock.patch.dict(os.environ if (os := __import__("os")) else {}, env, clear=False):
        findings = _api_keys_present(["HF_TOKEN", "OPENAI_API_KEY"])
    assert all(f.ok for f in findings)


def test_api_keys_missing():
    env = {"PATH": "/tmp"}
    with mock.patch.dict(os.environ if (os := __import__("os")) else {}, env, clear=True):
        findings = _api_keys_present(["HF_TOKEN", "OPENAI_API_KEY"])
    assert not any(f.ok for f in findings)
    assert any("HF_TOKEN" in f.detail or f.name == "env_HF_TOKEN" for f in findings)


def test_api_keys_empty_for_local():
    findings = _api_keys_present([])
    assert len(findings) == 1
    assert findings[0].ok


# ---------- run_preflight : couverture par profil --------------------------


def test_run_preflight_local_runs_python_jupyter_kernels():
    fake_jout = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": {"spec": {"argv": ["python3"]}}}}),
        stderr="",
    )
    with mock.patch("subprocess.run", return_value=fake_jout):
        report = run_preflight("local")
    assert report.profile == "local"
    assert {f.name for f in report.findings} == {
        "python_version", "jupyter_cli", "kernels",
    }


@mock.patch("platform.system", return_value="Windows")
def test_run_preflight_genai_runs_everything(_systeme):
    fake_jout = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": {}, ".net-csharp": {}}}),
        stderr="",
    )
    fake_dotnet = subprocess.CompletedProcess(
        args=[], returncode=0, stdout="9.0.0\n", stderr="",
    )
    fake_lake = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="Lake version 5.0.0 (Lean version 4.32.1)\n",
        stderr="",
    )
    fake_gpu = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="RTX 3090, 24576 MiB\n",
        stderr="",
    )
    fake_docker = subprocess.CompletedProcess(
        args=[], returncode=0, stdout="Server Version: 24.0.0\n", stderr="",
    )

    def fake_run(args, **kwargs):
        cmd = args[0] if args else ""
        if cmd == "jupyter":
            return fake_jout
        if cmd == "dotnet":
            return fake_dotnet
        if cmd == "wsl":
            return fake_lake
        if cmd == "nvidia-smi":
            return fake_gpu
        if cmd == "docker":
            return fake_docker
        if cmd == "curl":
            # Service probe : on declare qu'aucun service n'est joignable, donc
            # le preflight reste pret puisque la machine n'a pas ces services
            # en place dans le test. On revoie rc=7 (connection refused).
            return subprocess.CompletedProcess(args=[], returncode=7, stdout="", stderr="connection refused")
        raise AssertionError(f"unexpected command: {cmd}")

    with mock.patch("shutil.which", return_value="/usr/bin/x"), \
         mock.patch.dict(os.environ if (os := __import__("os")) else {}, {}, clear=True), \
         mock.patch("subprocess.run", side_effect=fake_run):
        report = run_preflight("genai")
    names = {f.name for f in report.findings}
    assert "python_version" in names
    assert "kernels" in names
    assert "dotnet_sdk" in names
    assert "lean4_wsl" in names
    assert "gpu_nvidia" in names
    assert "docker" in names
    assert "env_HF_TOKEN" in names


def test_run_preflight_unknown_profile():
    with pytest.raises(ValueError, match="Profil inconnu"):
        run_preflight("policier")


def test_report_to_dict_serializable():
    report = Report(profile="local")
    report.findings.append(Finding(
        name="x", ok=True, detail="d", repair="r",
    ))
    d = report.to_dict()
    json.dumps(d)  # must not raise
    assert d["profile"] == "local"
    assert d["ready"] is True
    assert d["findings"][0]["name"] == "x"


def test_report_not_ready_when_any_finding_fails():
    report = Report(profile="local")
    report.findings.append(Finding(name="a", ok=True, detail=""))
    report.findings.append(Finding(name="b", ok=False, detail="missing"))
    assert report.ready is False


# ---------- Acceptance #18208 : paliers + rc != 0 + service probe ---------
# Cf. arbitrage adjoint 2026-10-02T03:01:43Z.


def test_dotnet_sdk_rc_nonzero_is_failure():
    """Un `dotnet --version` qui retourne rc != 0 doit etre declare KO.

    Avant : le code rendait ok=True des que le binaire etait dans le PATH.
    """
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=1, stdout="", stderr="dotnet: command not found",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/dotnet"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _dotnet_sdk_present()
    assert not f.ok
    assert "rc=1" in f.detail


def test_dotnet_sdk_too_old_is_failure():
    """Un SDK < 9.0 doit etre declare KO avec message explicite."""
    fake_out = subprocess.CompletedProcess(
        args=[], returncode=0, stdout="8.0.203\n", stderr="",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/dotnet"), \
         mock.patch("subprocess.run", return_value=fake_out):
        f = _dotnet_sdk_present()
    assert not f.ok
    assert "8.0.203" in f.detail
    assert "9.0" in f.detail


@mock.patch("platform.system", return_value="Windows")
def test_lean_wsl_rc_nonzero_is_failure(_systeme):
    """Un `wsl --status` rc != 0 doit etre declare KO (et pas ok par defaut)."""
    fake_wsl = subprocess.CompletedProcess(
        args=[], returncode=1, stdout="",
        stderr="Wsl isn't installed. Run 'wsl --install'.",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/wsl"), \
         mock.patch("subprocess.run", return_value=fake_wsl):
        f = _lean_present()
    assert not f.ok
    assert "rc=1" in f.detail


@mock.patch("platform.system", return_value="Windows")
def test_lean_lake_rc_nonzero_is_failure(_systeme):
    """Un `lake --version` rc != 0 doit etre declare KO."""
    fake_wsl = subprocess.CompletedProcess(args=[], returncode=0, stdout="", stderr="")
    fake_lake = subprocess.CompletedProcess(
        args=[], returncode=127, stdout="",
        stderr="lake: command not found",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/wsl"), \
         mock.patch("subprocess.run", side_effect=[fake_wsl, fake_lake]):
        f = _lean_present()
    assert not f.ok
    assert "rc=127" in f.detail


def test_docker_present_with_service_probe_succeeds():
    """Le probe d'un service du profil reussit declare le preflight pret.

    Cf. PROFILE_DOCKER_SERVICES : pour genai, on sonde
    `http://127.0.0.1:8196/v1/health`. Si curl rc=0, je suis dit joignable.
    """
    fake_docker = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="Server Version: 24.0.0\n", stderr="",
    )
    fake_curl = subprocess.CompletedProcess(args=[], returncode=0, stdout="OK", stderr="")
    with mock.patch("shutil.which", return_value="/usr/bin/curl"), \
         mock.patch("subprocess.run", side_effect=[fake_docker, fake_curl]):
        f = _docker_present("genai")
    assert f.ok
    assert "joignable" in f.detail


def test_docker_present_no_service_probe_fails():
    """Daemon repond mais aucun service joignable = KO avec repair documentee.

    Cf. arbitrage adjoint : un daemon pret ne signifie pas un service pret.
    PROFILE_DOCKER_SERVICES["genai"] a 2 URLs, donc on consomme 2 fake_curl
    avant d'arriver au verdict.
    """
    fake_docker = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout="Server Version: 24.0.0\n", stderr="",
    )
    fake_curl_fail = subprocess.CompletedProcess(
        args=[], returncode=7, stdout="", stderr="connection refused",
    )
    with mock.patch("shutil.which", return_value="/usr/bin/curl"), \
         mock.patch("subprocess.run", side_effect=[fake_docker, fake_curl_fail, fake_curl_fail]):
        f = _docker_present("genai")
    assert not f.ok
    assert "joignable" in f.detail
    assert f.repair


def test_run_preflight_paliers_local_stops_at_stage_1():
    """Si le palier 1 manque, on ne declenche pas le palier 2 ni 3.

    On force shutil.which=None et subprocess.run a echouer pour _jupyter
    (file not found) et _kernels (jupyter not found). Resultat : palier 1
    contient au moins 1 KO, on retourne stage=1.
    """
    err_jupyter = FileNotFoundError("jupyter not found")
    with mock.patch("shutil.which", return_value=None), \
         mock.patch("subprocess.run", side_effect=err_jupyter):
        report = run_preflight("local")
    assert report.stage == 1
    assert not report.ready
    # Le palier 1 peut contenir python_version (toujours OK) + jupyter_cli KO
    # + kernels KO. On verifie au moins que palier 2 (dotnet_sdk) n'est PAS
    # dans les findings, et que jupyter_cli OU kernels est KO.
    names = {f.name for f in report.findings}
    assert "dotnet_sdk" not in names
    assert not all(f.ok for f in report.findings)


def test_run_preflight_paliers_genai_stops_at_2_if_stage2_fail():
    """Si dotnet_sdk KO au palier 2, on ne declenche pas genai (palier 3).

    Ordre d'execution : palier 1 = [_python_version_ok, _jupyter_present (1 sub),
    _kernels_present (1 sub)] -> OK ; palier 2 = [_dotnet_sdk_present (1 sub)] ->
    KO. Total = 3 fakes subprocess.run : 2 fake_jout + 1 fake_dotnet KO.
    """
    fake_jout = subprocess.CompletedProcess(
        args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": {}, ".net-csharp": {}}}),
        stderr="",
    )
    fake_dotnet = subprocess.CompletedProcess(
        args=[], returncode=1, stdout="", stderr="dotnet: error",
    )

    def fake_which(name):
        # _jupyter_present regarde "jupyter" ; _kernels_present lance
        # "jupyter kernelspec list" via subprocess.run ; _dotnet_sdk_present
        # regarde "dotnet". On rend tout disponible pour traverser palier 1
        # et tomber au palier 2.
        if name in ("jupyter", "dotnet"):
            return f"/usr/bin/{name}"
        return None

    with mock.patch("shutil.which", side_effect=fake_which), \
         mock.patch("subprocess.run", side_effect=[fake_jout, fake_jout, fake_dotnet]):
        report = run_preflight("genai")
    assert report.stage == 2
    assert not report.ready
    # Le palier 3 (gpu, docker, env) ne doit PAS avoir ete execute.
    names = {f.name for f in report.findings}
    assert "gpu_nvidia" not in names
    assert "docker" not in names


def test_report_stage_label_returns_palier_name():
    report = Report(profile="genai", stage=2)
    assert "dotnet" in report.stage_label().lower() or ".NET" in report.stage_label()
    report3 = Report(profile="genai", stage=3)
    assert "GenAI" in report3.stage_label() or "genai" in report3.stage_label().lower()

def test_kernels_failed_command_never_reports_ready():
    """Même si la sortie ressemble à une liste, un échec n'atteste rien."""
    result = subprocess.CompletedProcess(
        args=[], returncode=1,
        stdout="Available kernels:\n  python3 /some/kernels/python3\n",
        stderr="configuration impossible",
    )
    with mock.patch("subprocess.run", return_value=result):
        finding = _kernels_present(("python3",))[0]
    assert not finding.ok
    assert "rc=1" in finding.detail


def test_kernels_warning_on_stderr_is_not_a_kernel():
    result = subprocess.CompletedProcess(
        args=[], returncode=0, stdout=json.dumps({"kernelspecs": {}}),
        stderr="python3 /some/kernels/python3 is invalid\n",
    )
    with mock.patch("subprocess.run", return_value=result):
        finding = _kernels_present(("python3",))[0]
    assert not finding.ok
    assert "python3" in finding.detail


def test_local_refuse_lanceur_absolu_supprime(tmp_path, capsys):
    """L'inventaire existe, mais son exécutable a disparu : pas de faux prêt."""
    from curriculum.learner_preflight import main

    absent = str(tmp_path / "ancien environnement" / "bin" / "python")
    inventaire = {"kernelspecs": {"python3": {"resource_dir": str(tmp_path),
                  "spec": {"argv": [absent, "-m", "ipykernel_launcher", "-f", "{connection_file}"]}}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0, stdout=json.dumps(inventaire), stderr="")
    with mock.patch("shutil.which", side_effect=lambda nom, **kwargs: "/usr/bin/jupyter" if nom == "jupyter" else None), \
         mock.patch("subprocess.run", return_value=sortie) as run:
        assert main(["--parcours", "local", "--json"]) == 1
    rapport = json.loads(capsys.readouterr().out)
    kernel = next(f for f in rapport["findings"] if f["name"] == "kernels")
    assert not kernel["ok"] and "python3" in kernel["detail"] and absent in kernel["detail"]
    assert kernel["repair"]
    assert run.call_args.args[0] == ["jupyter", "kernelspec", "list", "--json"]


@pytest.mark.parametrize("lanceur", ["python", "python3", f"python{sys.version_info.major}.{sys.version_info.minor}"])
def test_local_accepte_python_reecrit_par_kernel_manager(lanceur):
    inventaire = {"kernelspecs": {"python3": {"spec": {"argv": [lanceur]}}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0, stdout=json.dumps(inventaire), stderr="")
    with mock.patch("subprocess.run", return_value=sortie), mock.patch("shutil.which", return_value=None):
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok


def test_local_lanceur_sur_path_et_inventaire_invalide(tmp_path, monkeypatch):
    executable = tmp_path / f"mon lanceur{_lanceur_extension()}"
    executable.write_text("#!/bin/sh\n", encoding="utf-8")
    executable.chmod(0o755)
    monkeypatch.setenv("PATH", str(tmp_path))
    inventaire = {"kernelspecs": {"python3": {"spec": {"argv": [executable.name]}}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0, stdout=json.dumps(inventaire), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok
        sortie.stdout = "pas du JSON"
        assert not _kernels_present(("python3",), verifier_lanceur=True)[0].ok


def test_local_structure_et_substitution_resource_dir(tmp_path):
    dossier = tmp_path / "dossier avec espaces"
    dossier.mkdir()
    lanceur = dossier / f"lanceur{_lanceur_extension()}"
    lanceur.write_text("#!/bin/sh\n", encoding="utf-8")
    lanceur.chmod(0o755)
    spec = {"resource_dir": str(dossier),
            "spec": {"argv": [f"{{resource_dir}}/lanceur{_lanceur_extension()}"]}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok
        if sys.platform == "win32":
            # Sous Windows, l'executabilite vient de l'extension (PATHEXT),
            # pas des bits de mode : un lanceur renomme en .txt est
            # introuvable, ce qui couvre le cas « non executable ».
            lanceur.rename(dossier / "lanceur.txt")
            spec["spec"]["argv"] = ["{resource_dir}/lanceur.txt"]
            sortie.stdout = json.dumps({"kernelspecs": {"python3": spec}})
        else:
            lanceur.chmod(0o644)
        assert not _kernels_present(("python3",), verifier_lanceur=True)[0].ok
        (dossier / "lanceur.txt" if sys.platform == "win32" else lanceur).unlink()
        assert not _kernels_present(("python3",), verifier_lanceur=True)[0].ok
        spec["spec"]["argv"] = "python3"
        sortie.stdout = json.dumps({"kernelspecs": {"python3": spec}})
        assert not _kernels_present(("python3",), verifier_lanceur=True)[0].ok


@pytest.mark.parametrize("lanceur", ["{prefix}/bin/python", "python3.999"])
def test_local_resolution_dependant_du_serveur_est_signalee(lanceur):
    spec = {"resource_dir": "/tmp", "spec": {"argv": [lanceur]}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie), mock.patch("shutil.which", return_value=None):
        finding = _kernels_present(("python3",), verifier_lanceur=True)[0]
    assert finding.ok
    assert "vérifier côté serveur" in finding.detail


def test_local_path_du_kernelspec_et_chemin_relatif(tmp_path, monkeypatch):
    dossier = tmp_path / "outils supplémentaires"
    dossier.mkdir()
    lanceur = dossier / f"wrapper{_lanceur_extension()}"
    lanceur.write_text("#!/bin/sh\n", encoding="utf-8")
    lanceur.chmod(0o755)
    monkeypatch.setenv("PATH", "/chemin/sans/commande")
    spec = {"resource_dir": str(tmp_path),
            "spec": {"argv": [f"wrapper{_lanceur_extension()}"],
                     "env": {"PATH": f"{dossier}{os.pathsep}${{PATH}}"}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok
        spec["spec"]["argv"] = [f"./wrapper{_lanceur_extension()}"]
        sortie.stdout = json.dumps({"kernelspecs": {"python3": spec}})
        finding = _kernels_present(("python3",), verifier_lanceur=True)[0]
        assert finding.ok and "vérifier côté serveur" in finding.detail


def test_local_arguments_du_kernel_doivent_etre_des_chaines():
    spec = {"spec": {"argv": ["python3", 42]}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        finding = _kernels_present(("python3",), verifier_lanceur=True)[0]
        assert not finding.ok and "invalide" in finding.detail
        spec["spec"]["argv"][1] = ""
        sortie.stdout = json.dumps({"kernelspecs": {"python3": spec}})
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok


def test_local_absolu_invalide_independant_du_path(tmp_path):
    absent = str(tmp_path / "absent")
    spec = {"spec": {"argv": [absent], "env": {"PATH": "${VARIABLE_INCONNUE}"}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        finding = _kernels_present(("python3",), verifier_lanceur=True)[0]
    assert not finding.ok and absent in finding.detail


@pytest.mark.skipif(sys.platform == "win32", reason="PATH distingue la casse sur POSIX")
def test_local_path_minuscule_ne_remplace_pas_path_posix(tmp_path, monkeypatch):
    dossier = tmp_path / "bin"
    dossier.mkdir()
    lanceur = dossier / "wrapper"
    lanceur.write_text("#!/bin/sh\n", encoding="utf-8")
    lanceur.chmod(0o755)
    monkeypatch.setenv("PATH", str(dossier))
    spec = {"spec": {"argv": ["wrapper"], "env": {"Path": "/absent"}}}
    sortie = subprocess.CompletedProcess(args=[], returncode=0,
        stdout=json.dumps({"kernelspecs": {"python3": spec}}), stderr="")
    with mock.patch("subprocess.run", return_value=sortie):
        assert _kernels_present(("python3",), verifier_lanceur=True)[0].ok


# ---------- Branche hors Windows : lake natif -------------------------------


@pytest.mark.parametrize("systeme", ["Linux", "Darwin"])
def test_lean_natif_present(systeme):
    sortie = subprocess.CompletedProcess(args=[], returncode=0, stdout="Lake version 5.0.0\n", stderr="")
    with mock.patch("platform.system", return_value=systeme), \
         mock.patch("shutil.which", return_value=None), \
         mock.patch("subprocess.run", return_value=sortie) as run:
        f = _lean_present()
    assert f.ok, f.detail
    assert f.name == "lean4_wsl"
    assert "Lake version 5.0.0" in f.detail
    assert run.call_count == 1
    assert run.call_args.args[0] == ["bash", "-lc", "lake --version"]


@pytest.mark.parametrize("code,erreur", [
    (127, "bash: lake: command not found"),
    (1, "error: no default toolchain configured"),
])
def test_lean_natif_absent_ou_en_echec(code, erreur):
    sortie = subprocess.CompletedProcess(args=[], returncode=code, stdout="", stderr=erreur)
    with mock.patch("platform.system", return_value="Linux"), \
         mock.patch("shutil.which", return_value=None), \
         mock.patch("subprocess.run", return_value=sortie):
        f = _lean_present()
    assert not f.ok
    assert f"rc={code}" in f.detail and erreur in f.detail
    assert "elan" in f.repair and "WSL" not in f.repair


def test_lean_natif_timeout():
    with mock.patch("platform.system", return_value="Linux"), \
         mock.patch("shutil.which", return_value=None), \
         mock.patch("subprocess.run", side_effect=subprocess.TimeoutExpired("bash", 10)):
        f = _lean_present()
    assert not f.ok
    assert "timeout" in f.detail and "wsl" not in f.detail
