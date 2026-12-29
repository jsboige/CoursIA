"""Mirror of PythonNetLoader.CandidateInterpreters/PythonDirectories logic on a fake FS.

Hermes's proof (review body of #21247, c.586) showed the prior c.584 fix was a no-op:
- C:\\Python313/python.exe works (root = C:\\, child = Python313)
- C:\\Program Files\\Python313/python.exe fails (root = Program Files\\Python313,
  glob Python3* children matches nothing because the layout is the leaf itself)

This test reproduces the corrected logic and pins it. C# itself isn't built in CI
(only notebook hooks run), so the proof rides on the Python port.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def python_directories(root: Path) -> list[str]:
    """Mirror of C# PythonDirectories(root): list subdirs matching Python3*, sorted desc by minor."""
    if not root.is_dir():
        return []
    children = [
        d for d in root.iterdir()
        if d.is_dir() and d.name.startswith("Python3") and d.name[6:].isdigit()
    ]
    children.sort(key=lambda d: -int(d.name[6:]))
    return [str(d) for d in children]


def candidate_interpreters_windows(
    program_files: Path, program_files_x86: Path,
    local_app_data: Path, home: Path,
) -> list[str]:
    """Mirror of C# CandidateInterpreters() Windows branch with the corrected fix.

    The fix: pass program_files / program_files_x86 as the ROOT (not the leaf).
    python_directories then globs Python3* children at the right level.
    """
    roots: list[str] = []
    # legacy per-user top-level
    roots.extend(python_directories(Path("C:\\")))
    # all-users (cf #20270)
    if str(program_files):
        roots.extend(python_directories(program_files))
    if str(program_files_x86):
        roots.extend(python_directories(program_files_x86))
    # per-user local app data
    if str(local_app_data):
        roots.extend(python_directories(local_app_data / "Programs" / "Python"))
    # conda
    roots.extend([
        str(home / "miniconda3"),
        str(home / "anaconda3"),
        "C:\\ProgramData\\miniconda3",
        "C:\\ProgramData\\anaconda3",
    ])
    if str(local_app_data):
        roots.extend([str(local_app_data / "miniconda3"), str(local_app_data / "anaconda3")])
    roots.extend([str(home / "miniforge3"), str(home / "mambaforge")])
    out = []
    for root in roots:
        exe = Path(root) / "python.exe"
        if exe.is_file():
            out.append(str(exe))
    return out


CS_REL_PATH = "MyIA.AI.Notebooks/Config/PythonNetLoader.cs"


def _cs_source() -> str:
    """Source C# reellement livree (racine du depot = parents[2] de ce fichier)."""
    repo_root = Path(__file__).resolve().parents[2]
    return (repo_root / CS_REL_PATH).read_text(encoding="utf-8")


def _make_fake_fs(tmp: Path) -> dict[str, Path]:
    """Build a fake filesystem mirroring the measured layout of po-2027."""
    pf = tmp / "Program Files"
    (pf / "Python313").mkdir(parents=True)
    (pf / "Python313" / "python.exe").touch()
    (pf / "Python312").mkdir(parents=True)
    (pf / "Python312" / "python.exe").touch()
    # per-user top-level (legacy)
    (tmp / "Python39").mkdir()
    (tmp / "Python39" / "python.exe").touch()
    return {
        "program_files": pf,
        "program_files_x86": tmp / "Program Files (x86)",
        "local_app_data": tmp / "AppData" / "Local",
        "home": tmp / "home",
    }


def test_all_users_probe_finds_python_exe():
    """The c.586 corrected fix probes ProgramFiles/Python3xx/python.exe."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        env = _make_fake_fs(base)
        cands = candidate_interpreters_windows(
            program_files=env["program_files"],
            program_files_x86=env["program_files_x86"],
            local_app_data=env["local_app_data"],
            home=env["home"],
        )
        expected_313 = str(env["program_files"] / "Python313" / "python.exe")
        expected_312 = str(env["program_files"] / "Python312" / "python.exe")
        assert expected_313 in cands, f"missing {expected_313} in {cands}"
        assert expected_312 in cands, f"missing {expected_312} in {cands}"


def test_minor_sort_desc():
    """Python313 should be listed before Python312 (minor desc)."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        env = _make_fake_fs(base)
        cands = candidate_interpreters_windows(
            program_files=env["program_files"],
            program_files_x86=env["program_files_x86"],
            local_app_data=env["local_app_data"],
            home=env["home"],
        )
        expected_313 = str(env["program_files"] / "Python313" / "python.exe")
        expected_312 = str(env["program_files"] / "Python312" / "python.exe")
        assert cands.index(expected_313) < cands.index(expected_312), \
            f"313 not before 312: {cands}"


def test_cs_source_pins_the_root_form():
    """Epingle le FICHIER C# lui-meme, pas seulement son portage Python.

    Le portage ci-dessus reproduit la logique, mais il ne verrait pas une
    regression du `.cs` : le test resterait vert si la forme feuille (le no-op
    reproche par la review Hermes du 18/10) revenait dans la source. Ce test
    lit donc `PythonNetLoader.cs` et exige la forme racine.
    """
    src = _cs_source()
    # la RACINE est passee a l'enumerateur d'enfants
    assert "PythonDirectories(programFiles)" in src, "forme racine absente (ProgramFiles)"
    assert "PythonDirectories(programFilesX86)" in src, "forme racine absente (ProgramFilesX86)"
    # la forme feuille -- le no-op -- ne doit pas revenir
    assert 'PythonDirectories(Path.Combine(programFiles, "Python313"))' not in src, \
        "la forme feuille est revenue : l'enumerateur ne trouverait rien"
    # le consommateur construit root/python.exe : la racine est le dossier Python3xx
    assert 'Path.Combine(root, "python.exe")' in src, \
        "le consommateur ne construit plus root/python.exe"


def test_missing_shared_library_is_reported_as_such():
    """Un module installe sans libpython ne doit pas etre annonce absent.

    Sous Debian et Ubuntu, `python3` et `python3-venv` n'installent pas la
    bibliotheque partagee. La sonde rend alors une dll vide : le chargeur doit
    nommer la bibliotheque et son paquet, et non demander un `pip install`.
    """
    src = _cs_source()
    assert "if (string.IsNullOrEmpty(dll)) return null;" not in src, \
        "une dll vide redevient indiscernable d'un module absent"
    assert "withoutLibrary.Add(DescribeMissingLibrary(interpreter, version))" in src
    assert "sudo apt install libpython{version.ToString(2)}" in src


def test_conda_distributions_are_probed():
    """miniforge3, mambaforge et les installations sous %LOCALAPPDATA%."""
    with tempfile.TemporaryDirectory() as td:
        env = _make_fake_fs(Path(td))
        expected = [env["local_app_data"] / "miniconda3", env["local_app_data"] / "anaconda3",
                    env["home"] / "miniforge3", env["home"] / "mambaforge"]
        for root in expected:
            root.mkdir(parents=True)
            (root / "python.exe").touch()
        cands = candidate_interpreters_windows(**env)
        src = _cs_source()
        for root in expected:
            assert str(root / "python.exe") in cands
            assert f'"{root.name}")' in src, f"{root.name} absent de la source C#"


def _cs_probe_script() -> str:
    """Le script de sonde reellement livre, recompose depuis ses litteraux C#."""
    block = re.search(r'const string ProbeScript =(.*?);\n\s*\n', _cs_source(), re.S).group(1)
    return "".join(json.loads(lit) for lit in re.findall(r'"(?:[^"\\]|\\.)*"', block))


def _probe(modules: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, "-c", _cs_probe_script(), modules],
                          capture_output=True, text=True, timeout=60)


def test_probe_imports_every_listed_module():
    result = _probe("json, csv")
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["version"][0] == 3


def test_probe_rejects_interpreter_missing_one_module():
    """Un seul module absent ecarte l'interpreteur, ou qu'il soit dans la liste."""
    for modules in ("json,module_absent_xyz", "module_absent_xyz,json"):
        result = _probe(modules)
        assert result.returncode != 0
        assert "module_absent_xyz" in result.stderr


def test_pip_hint_names_the_package():
    assert '["sklearn"] = "scikit-learn"' in _cs_source()


def _parse_launcher_list(output: str) -> list[str]:
    """Portage de ParseLauncherList, avec le motif lu dans la source C#."""
    pattern = re.search(r'const string LauncherPathPattern = @"([^"]*)";', _cs_source()).group(1)
    return [m.group(0) for line in output.split("\n") if (m := re.search(pattern, line))]


def test_py_launcher_list_is_parsed():
    """Formats ancien et nouveau du lanceur, chemin avec espaces, CRLF."""
    output = (
        "Installed Pythons found by C:\\WINDOWS\\py.exe Launcher for Windows\r\n"
        " -V:3.13 *        C:\\Program Files\\Python313\\python.exe\r\n"
        " -3.12-64        D:\\outils\\py312\\python.exe *\r\n"
        "\r\n")
    assert _parse_launcher_list(output) == [
        "C:\\Program Files\\Python313\\python.exe", "D:\\outils\\py312\\python.exe"]
    assert _parse_launcher_list("No installed Pythons found!\r\n") == []


def test_python3_dll_relay_is_ignored():
    assert 'Equals("python3.dll", StringComparison.OrdinalIgnoreCase)' in _cs_source()


def test_timed_out_process_is_drained():
    """Aucun arret de processus ne laisse ses lectures en vol : tout passe par KillAndDrain."""
    source = _cs_source()
    assert source.count("process.Kill(") == 1
    assert source.count("{ KillAndDrain(process, stdout, stderr); return ") == 2


def test_legacy_per_user_still_works():
    """C:\\Python39/python.exe (per-user top-level) still probed."""
    with tempfile.TemporaryDirectory() as td:
        base = Path(td)
        env = _make_fake_fs(base)
        # Pretend the per-user C:\\ is `base`
        # The function hardcodes C:\\ -- so this test only confirms the glob
        # function is correct on the per-user root by mirroring it.
        per_user_root = base
        dirs = python_directories(per_user_root)
        # Python39 should be found
        assert any(d.endswith("Python39") for d in dirs), f"Python39 not in {dirs}"


if __name__ == "__main__":
    test_all_users_probe_finds_python_exe()
    print("OK: test_all_users_probe_finds_python_exe")
    test_minor_sort_desc()
    print("OK: test_minor_sort_desc")
    test_legacy_per_user_still_works()
    print("OK: test_legacy_per_user_still_works")
    print("All tests passed.")
