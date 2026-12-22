#!/usr/bin/env python3
"""Tests de `scripts/notebook_tools/register_python_kernelspec.py` (#23997).

L'organe est le geste que le detecteur (`check_kernelspec_temp_paths.py`)
prescrit sans le faire : enregistrer un kernelspec Python sur un interpreteur
durable, et n'en ecrire aucun autre.

Chaque test passe par la vraie ligne de commande, en sous-process : aucun
module n'est charge dans `sys.modules` du processus de collecte (le defaut
de #29306 ne peut pas se rejouer ici). L'interpreteur vise n'est jamais celui
de la machine : c'est un fichier vide nomme `python`, pose hors de toute
racine temporaire connue du detecteur -- un poste ou le bac de test serait
lui-meme sous un temporaire saute ces cas, il ne les fausse pas.

Cas couverts :

1. `--help` rend 0 et nomme le sujet ;
2. un interpreteur durable est enregistre : `argv`, `language`, `display_name` ;
3. la definition ecrite passe le detecteur, sans option ;
4. refus (rc 1, rien ecrit) d'un `argv[0]` sous une racine temporaire, par
   `--temp-root` et par les racines de la machine ;
5. refus d'un scratchpad de session et d'un `.tmp` de depot ;
6. un refus ne touche pas une definition existante, et ne cree pas de
   sauvegarde ;
7. commande nue, chemin relatif et interpreteur absent sont des incidents
   (rc 2), jamais un enregistrement ;
8. un nom de kernelspec invalide est un incident ;
9. remplacer une definition Python sauvegarde l'ancienne octet pour octet ;
10. rejouer le meme enregistrement est idempotent (aucune sauvegarde) ;
11. une definition d'une autre langage n'est jamais remplacee ;
12. `--dry-run` n'ecrit rien et nomme la sauvegarde qu'il ferait ;
13. un interpreteur qui ne repond pas a la sonde `ipykernel` est un incident ;
14. la sonde reussit sur l'interpreteur du test, quand il porte `ipykernel` ;
15. `--json` porte verdict, action, raison et chemin ;
16. une variable d'environnement de l'interpreteur est resolue avant ecriture ;
17. sans `--kernelspec-dir`, la definition va dans le dossier que Jupyter lit :
    `JUPYTER_DATA_DIR/kernels`, `~/Library/Jupyter/kernels` sous macOS,
    `$XDG_DATA_HOME/jupyter/kernels` ou `~/.local/share/jupyter/kernels` sous
    Linux.

Non rejoue par la ligne de commande, dit ici : la post-condition (definition
relue que le detecteur refuserait, alors restauree) -- le meme predicat est
mesure avant l'ecriture sur la meme chaine, le cas ne se construit pas.

Usage : pytest scripts/tests/test_register_python_kernelspec.py
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

TOOL = Path(__file__).resolve().parents[1] / "notebook_tools" / "register_python_kernelspec.py"
DETECTOR = TOOL.parent / "check_kernelspec_temp_paths.py"
REPO_ROOT = Path(__file__).resolve().parents[2]

# Racine artificielle : les tests ne dependent ni de `%TEMP%` de la machine
# ni du systeme d'exploitation du runner.
FAKE_TEMP = os.path.join(os.path.abspath(os.sep), "coursia-fake-temp")
PYTHON = "python.exe" if os.name == "nt" else "python"


def _run(*args, env=None):
    """Lance l'organe en sous-process, depuis la racine du depot."""
    return subprocess.run([sys.executable, str(TOOL)] + list(args),
                          cwd=str(REPO_ROOT), capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=env, timeout=120)


def _kernels(tmp_path):
    """Le dossier de kernelspecs cible d'un test : `<bac>/kernels`."""
    return tmp_path / "kernels"


def _durable_interpreter(tmp_path):
    """Un interpreteur vide, durable pour le detecteur ; saute sinon."""
    interpreter = tmp_path / "durable" / "py313" / PYTHON
    interpreter.parent.mkdir(parents=True)
    interpreter.write_bytes(b"")
    probe = _run("sonde", str(interpreter), "--kernelspec-dir", str(_kernels(tmp_path)),
                 "--dry-run", "--skip-kernel-check", "--json")
    if probe.returncode == 1:
        pytest.skip("le bac de test est sous une racine temporaire de ce poste : "
                    f"{probe.stdout.strip()[:200]}")
    assert probe.returncode == 0, probe.stdout + probe.stderr
    return str(interpreter)


def _register(tmp_path, interpreter, *extra, name="coursia-canonical", env=None):
    return _run(name, interpreter, "--kernelspec-dir", str(_kernels(tmp_path)),
                "--skip-kernel-check", *extra, env=env)


def _kernel_json(tmp_path, name="coursia-canonical"):
    return _kernels(tmp_path) / name / "kernel.json"


def _write_definition(tmp_path, spec, name="coursia-canonical", raw=None):
    """Pose une definition existante ; rend les octets exactement ecrits."""
    path = _kernel_json(tmp_path, name)
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = raw if raw is not None else json.dumps(spec, indent=1).encode("utf-8")
    path.write_bytes(payload)
    return path, payload


def _siblings(path):
    return sorted(p.name for p in path.parent.iterdir() if p.name != path.name)


def test_help_is_part_of_the_contract():
    done = _run("--help")
    assert done.returncode == 0, done.stderr
    assert "usage:" in done.stdout
    assert "#23997" in done.stdout
    assert "temporaire" in done.stdout


def test_registers_a_durable_interpreter(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    done = _register(tmp_path, interpreter, "--display-name", "CoursIA")
    assert done.returncode == 0, done.stdout + done.stderr
    assert done.stdout.startswith("ENREGISTRE coursia-canonical -> "), done.stdout
    assert "check_kernelspec_temp_paths.py" in done.stdout, done.stdout

    spec = json.loads(_kernel_json(tmp_path).read_text(encoding="utf-8"))
    assert spec == {
        "argv": [interpreter, "-m", "ipykernel_launcher", "-f", "{connection_file}"],
        "display_name": "CoursIA",
        "language": "python",
    }


def test_written_definition_passes_the_detector(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    assert _register(tmp_path, interpreter).returncode == 0
    done = subprocess.run(
        [sys.executable, str(DETECTOR), "--kernelspec-dir", str(_kernels(tmp_path))],
        cwd=str(REPO_ROOT), capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=120)
    assert done.returncode == 0, done.stdout + done.stderr
    assert "CLEAN" in done.stdout, done.stdout


def test_refuses_a_temp_root_and_writes_nothing(tmp_path):
    ephemeral = os.path.join(FAKE_TEMP, "py313", PYTHON)
    done = _register(tmp_path, ephemeral, "--temp-root", FAKE_TEMP)
    assert done.returncode == 1, done.stdout + done.stderr
    assert "REFUSE coursia-canonical : argv[0]-ephemere (TEMP_ROOT)" in done.stdout
    assert "rien ecrit" in done.stdout
    assert not _kernels(tmp_path).exists()


def test_refuses_the_machine_temp_root_without_option(tmp_path):
    ephemeral = os.path.join(tempfile.gettempdir(), "nbenv", PYTHON)
    done = _register(tmp_path, ephemeral)
    assert done.returncode == 1, done.stdout + done.stderr
    assert "(TEMP_ROOT)" in done.stdout, done.stdout
    assert not _kernels(tmp_path).exists()


@pytest.mark.parametrize("shape, reason", [
    ("scratchpad", "SCRATCHPAD_COMPONENT"),
    ("repo-tmp", "REPO_TMP"),
])
def test_refuses_a_scratchpad_and_a_repo_tmp(tmp_path, shape, reason):
    _durable_interpreter(tmp_path)  # saute si le bac de test est lui-meme ephemere
    if shape == "scratchpad":
        ephemeral = os.path.join(str(tmp_path), "durable", "claude", "ws", "session",
                                 "scratchpad", "nbenv", PYTHON)
    else:
        repo = tmp_path / "repo"
        (repo / ".git").mkdir(parents=True)
        ephemeral = str(repo / ".tmp" / "venv" / PYTHON)
        Path(ephemeral).parent.mkdir(parents=True)
        Path(ephemeral).write_bytes(b"")
    done = _register(tmp_path, ephemeral)
    assert done.returncode == 1, done.stdout + done.stderr
    assert f"argv[0]-ephemere ({reason})" in done.stdout, done.stdout
    assert not _kernels(tmp_path).exists()


def test_refusal_leaves_an_existing_definition_untouched(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    path, payload = _write_definition(tmp_path, {
        "argv": [interpreter, "-m", "ipykernel_launcher", "-f", "{connection_file}"],
        "display_name": "existant", "language": "python"})
    ephemeral = os.path.join(FAKE_TEMP, "py313", PYTHON)
    done = _register(tmp_path, ephemeral, "--temp-root", FAKE_TEMP)
    assert done.returncode == 1, done.stdout + done.stderr
    assert path.read_bytes() == payload
    assert _siblings(path) == []


def test_bare_command_relative_path_and_missing_interpreter_are_incidents(tmp_path):
    _durable_interpreter(tmp_path)
    kernels = _kernels(tmp_path)
    cases = (
        ("python", "interpreteur-non-absolu"),
        (os.path.join("venv", PYTHON), "interpreteur-non-absolu"),
        (str(tmp_path / "durable" / "absent" / PYTHON), "interpreteur-absent"),
    )
    for interpreter, reason in cases:
        done = _register(tmp_path, interpreter)
        assert done.returncode == 2, (interpreter, done.stdout + done.stderr)
        assert f"INCIDENT coursia-canonical : {reason} -- rien ecrit" in done.stderr, done.stderr
    assert not kernels.exists()


@pytest.mark.parametrize("name", ["a/b", "..", ".cache", ""])
def test_invalid_kernel_name_is_an_incident(tmp_path, name):
    interpreter = _durable_interpreter(tmp_path)
    done = _register(tmp_path, interpreter, name=name)
    assert done.returncode == 2, done.stdout + done.stderr
    assert "nom-invalide" in done.stderr, done.stderr
    assert not _kernels(tmp_path).exists()


def test_replacing_a_python_definition_saves_the_previous_one(tmp_path):
    first = _durable_interpreter(tmp_path)
    second = str(tmp_path / "durable" / "py312" / PYTHON)
    Path(second).parent.mkdir(parents=True)
    Path(second).write_bytes(b"")
    # Octets volontairement differents du style de l'organe (cles dans un autre
    # ordre, fin de ligne CRLF) : la sauvegarde doit en garder chacun.
    raw = (b'{"argv": [' + json.dumps(first).encode("utf-8")
           + b'], "language": "python"}\r\n')
    path, payload = _write_definition(tmp_path, {}, raw=raw)

    done = _register(tmp_path, second)
    assert done.returncode == 0, done.stdout + done.stderr
    backups = _siblings(path)
    assert len(backups) == 1 and backups[0].startswith("kernel.json.bak-"), backups
    assert (path.parent / backups[0]).read_bytes() == payload
    assert "sauvegarde de la definition precedente" in done.stdout, done.stdout
    assert json.loads(path.read_text(encoding="utf-8"))["argv"][0] == second


def test_rerunning_the_same_registration_is_idempotent(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    assert _register(tmp_path, interpreter).returncode == 0
    path = _kernel_json(tmp_path)
    written = path.read_bytes()
    done = _register(tmp_path, interpreter)
    assert done.returncode == 0, done.stdout + done.stderr
    assert done.stdout.startswith("DEJA CONFORME coursia-canonical -> "), done.stdout
    assert path.read_bytes() == written
    assert _siblings(path) == []


def test_definition_of_another_language_is_never_replaced(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    path, payload = _write_definition(tmp_path, {
        "argv": ["wsl.exe", "-d", "Ubuntu", "--", "/home/u/venv/bin/python3"],
        "display_name": "Lean 4 (WSL)", "language": "lean4"}, name="lean4-wsl")
    done = _register(tmp_path, interpreter, name="lean4-wsl")
    assert done.returncode == 2, done.stdout + done.stderr
    assert "definition-existante-autre-langage" in done.stderr, done.stderr
    assert path.read_bytes() == payload
    assert _siblings(path) == []


def test_dry_run_writes_nothing_and_names_the_backup(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    assert _register(tmp_path, interpreter, "--dry-run").returncode == 0
    assert not _kernels(tmp_path).exists()

    path, payload = _write_definition(tmp_path, {
        "argv": [str(tmp_path / "durable" / "old" / PYTHON), "-m", "ipykernel_launcher",
                 "-f", "{connection_file}"],
        "display_name": "ancien", "language": "python"})
    done = _register(tmp_path, interpreter, "--dry-run")
    assert done.returncode == 0, done.stdout + done.stderr
    assert "AURAIT ECRIT coursia-canonical -> " in done.stdout, done.stdout
    assert "sauvegarde de la definition precedente : " in done.stdout, done.stdout
    assert ".bak-" in done.stdout, done.stdout
    assert path.read_bytes() == payload
    assert _siblings(path) == []


def test_interpreter_that_cannot_answer_the_kernel_probe_is_an_incident(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    done = _run("coursia-canonical", interpreter,
                "--kernelspec-dir", str(_kernels(tmp_path)))
    assert done.returncode == 2, done.stdout + done.stderr
    assert "sonde-ipykernel-non-verifiable" in done.stderr, done.stderr
    assert not _kernels(tmp_path).exists()


def test_kernel_probe_passes_on_the_test_interpreter_when_it_has_ipykernel(tmp_path):
    """La sonde `import ipykernel` est mesuree dans l'interpreteur cible."""
    probe = _run("coursia-canonical", sys.executable,
                 "--kernelspec-dir", str(_kernels(tmp_path)), "--dry-run")
    if probe.returncode == 1:
        pytest.skip("l'interpreteur du test est sous une racine temporaire de ce poste")
    if probe.returncode == 2 and "ipykernel-non-importable" in probe.stderr:
        pytest.skip("l'interpreteur du test n'importe pas ipykernel")
    assert probe.returncode == 0, probe.stdout + probe.stderr
    assert not _kernels(tmp_path).exists()

    done = _run("coursia-canonical", sys.executable,
                "--kernelspec-dir", str(_kernels(tmp_path)))
    assert done.returncode == 0, done.stdout + done.stderr
    assert json.loads(_kernel_json(tmp_path).read_text(encoding="utf-8"))["argv"][0] == sys.executable


def test_json_output_carries_verdict_action_reason_and_path(tmp_path):
    _durable_interpreter(tmp_path)
    ephemeral = os.path.join(FAKE_TEMP, "py313", PYTHON)
    done = _register(tmp_path, ephemeral, "--temp-root", FAKE_TEMP, "--json")
    assert done.returncode == 1, done.stdout + done.stderr
    payload = json.loads(done.stdout)
    assert payload["verdict"] == "REFUSE"
    assert payload["rc"] == 1
    assert payload["action"] == "refuse"
    assert payload["reason"] == "argv[0]-ephemere (TEMP_ROOT)"
    assert payload["backup"] is None
    assert payload["path"].endswith(os.path.join("coursia-canonical", "kernel.json"))
    assert not _kernels(tmp_path).exists()


def test_interpreter_environment_variable_is_resolved_before_writing(tmp_path):
    interpreter = _durable_interpreter(tmp_path)
    home = os.path.dirname(interpreter)
    written = (f"%COURSIA_TEST_PY%/{PYTHON}" if os.name == "nt"
               else f"$COURSIA_TEST_PY/{PYTHON}")
    env = dict(os.environ, COURSIA_TEST_PY=home)
    done = _register(tmp_path, written, env=env)
    assert done.returncode == 0, done.stdout + done.stderr
    assert json.loads(_kernel_json(tmp_path).read_text(encoding="utf-8"))["argv"][0] == interpreter


# Joue l'organe en se declarant sur une autre plateforme POSIX : la branche
# macOS se mesure ainsi sur un runner Linux.
_AS_PLATFORM = ("import runpy, sys; sys.platform = sys.argv[1]; "
                "sys.argv = sys.argv[2:]; sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0]); "
                "runpy.run_path(sys.argv[0], run_name='__main__')")


@pytest.mark.skipif(os.name == "nt", reason="dossiers Jupyter des systemes POSIX")
@pytest.mark.parametrize("platform, variables, expected", [
    ("linux", {}, ".local/share/jupyter/kernels"),
    ("linux", {"XDG_DATA_HOME": "xdg"}, "xdg/jupyter/kernels"),
    ("linux", {"JUPYTER_DATA_DIR": "jdd", "XDG_DATA_HOME": "xdg"}, "jdd/kernels"),
    ("darwin", {}, "Library/Jupyter/kernels"),
    ("darwin", {"XDG_DATA_HOME": "xdg"}, "Library/Jupyter/kernels"),
    ("darwin", {"JUPYTER_DATA_DIR": "jdd"}, "jdd/kernels"),
])
def test_default_directory_is_the_one_jupyter_reads(tmp_path, platform, variables, expected):
    interpreter = _durable_interpreter(tmp_path)
    home = tmp_path / "home"
    home.mkdir()
    env = {k: v for k, v in os.environ.items()
           if k not in ("JUPYTER_DATA_DIR", "XDG_DATA_HOME")}
    env.update(HOME=str(home), **{k: str(home / v) for k, v in variables.items()})
    done = subprocess.run([sys.executable, "-c", _AS_PLATFORM, platform, str(TOOL),
                           "essai-dossier", interpreter, "--skip-kernel-check"],
                          cwd=str(REPO_ROOT), capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=env, timeout=120)
    assert done.returncode == 0, done.stdout + done.stderr
    written = sorted(p.relative_to(home).as_posix() for p in home.rglob("kernel.json"))
    assert written == [f"{expected}/essai-dossier/kernel.json"]
