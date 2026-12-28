"""Garde d'idempotence de z3-build-deploy.ps1 sur un sous-module simulé.

La compilation est doublée par un `dotnet.cmd` ; les dépendances managées sont
de vraies assemblées versionnées, puisque le script lit leur version.
"""

import os
from pathlib import Path
import shutil
import subprocess

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "environment/z3-build-deploy.ps1"

Z3_PIN = "5.3.2"
EXPR_PIN = "1.3.1"

pytestmark = pytest.mark.skipif(os.name != "nt", reason="script de déploiement Windows")

SHELLS = [name for name in ("powershell.exe", "pwsh.exe") if shutil.which(name)]


def _run_ps(shell: str, *args: str, env: dict | None = None):
    return subprocess.run(
        [shell, "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass", "-File", *args],
        env=env, encoding="utf-8", errors="replace", capture_output=True, check=False,
    )


@pytest.fixture(scope="module")
def assemblies(tmp_path_factory) -> dict:
    """Compile une fois les deux dépendances, à la version épinglée."""
    directory = tmp_path_factory.mktemp("assemblies")
    built = {"Microsoft.Z3": directory / "Microsoft.Z3.dll",
             "ExpressionUtils": directory / "ExpressionUtils.dll"}
    lines = []
    for index, (path, version) in enumerate(
            zip(built.values(), (f"{Z3_PIN}.0", f"{EXPR_PIN}.0"))):
        lines.append(
            f"Add-Type -TypeDefinition '[assembly: System.Reflection.AssemblyVersion(\"{version}\")] "
            f"public class Stub{index} {{ }}' -OutputType Library -OutputAssembly '{path}'"
        )
    script = directory / "build.ps1"
    script.write_text("\n".join(lines) + "\n", encoding="utf-8")
    result = _run_ps("powershell.exe", str(script))
    assert all(path.is_file() for path in built.values()), result.stdout + result.stderr
    return built


@pytest.fixture(params=SHELLS)
def deployment(request, tmp_path: Path, assemblies):
    shell = request.param
    sub = tmp_path / "sub"
    project = sub / "solutions/Z3.Linq/Z3.Linq.csproj"
    project.parent.mkdir(parents=True)
    project.write_text("<Project />")
    (sub / "solutions/Directory.Packages.props").write_text(
        "<Project><ItemGroup>\n"
        f'  <PackageVersion Include="Microsoft.Z3" Version="{Z3_PIN}" />\n'
        f'  <PackageVersion Include="MiaPlaza.ExpressionUtils" Version="{EXPR_PIN}" />\n'
        "</ItemGroup></Project>\n"
    )
    nuget = tmp_path / "nuget"
    z3 = nuget / f"microsoft.z3/{Z3_PIN}"
    expr = nuget / f"miaplaza.expressionutils/{EXPR_PIN}"
    for package, name in ((z3, "Microsoft.Z3"), (expr, "ExpressionUtils")):
        target = package / "lib/netstandard2.0" / f"{name}.dll"
        target.parent.mkdir(parents=True)
        shutil.copyfile(assemblies[name], target)
    native = z3 / "runtimes/win-x64/native/libz3.dll"
    native.parent.mkdir(parents=True)
    native.write_bytes(b"native")

    commands = tmp_path / "bin"
    commands.mkdir()
    calls = tmp_path / "calls.log"
    (commands / "dotnet.cmd").write_text(
        "@echo off\n"
        'echo dotnet>>"%STUB_CALLS%"\n'
        'mkdir "%STUB_OUT%\\net8.0" 2>nul\n'
        'mkdir "%STUB_OUT%\\net10.0" 2>nul\n'
        'echo CollectionHandling>"%STUB_OUT%\\net8.0\\Z3.Linq.dll"\n'
        'echo CollectionHandling>"%STUB_OUT%\\net10.0\\Z3.Linq.dll"\n'
        'copy /y "%STUB_NATIVE%" "%STUB_OUT%\\net8.0\\libz3.dll" >nul\n'
        "exit /b 0\n"
    )
    env = os.environ.copy()
    env.update(
        PATH=os.pathsep.join((str(commands), env["PATH"])),
        NUGET_PACKAGES=str(nuget), STUB_CALLS=str(calls), STUB_NATIVE=str(native),
        STUB_OUT=str(project.parent / "bin" / "Release"),
        GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
    )
    # Le module pwsh 7 hérité ferait échouer Get-FileHash sous Windows PowerShell.
    env.pop("PSModulePath", None)

    def run(*args: str):
        return _run_ps(shell, str(SCRIPT), "-SubmoduleDir", str(sub), *args, env=env)

    return sub, run, native, calls


def _git(directory: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@invalid",
                    "-c", "commit.gpgsign=false", "-C", str(directory), *args],
                   check=True, capture_output=True)


def test_complete_deploy_is_accepted(deployment):
    sub, run, _native, calls = deployment
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    calls.unlink()
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    assert "already complete, verification incomplete" in result.stdout
    assert "submodule commit" in result.stdout
    assert "libz3" not in result.stdout
    assert not calls.exists()


def test_stale_native_library_forces_a_rebuild(deployment):
    sub, run, _native, _calls = deployment
    assert run().returncode == 0
    (sub / ".deploy/libz3.dll").write_bytes(b"older release")
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"libz3.dll: not the binary of Microsoft.Z3 {Z3_PIN}" in result.stdout
    assert (sub / ".deploy/libz3.dll").read_bytes() == b"native"


def test_native_library_without_cached_package_is_reported(deployment):
    _sub, run, native, calls = deployment
    assert run().returncode == 0
    native.unlink()
    calls.unlink()
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    assert "libz3.dll (pinned package not in the NuGet cache)" in result.stdout
    assert not calls.exists()


def test_props_elements_on_several_lines(deployment):
    sub, run, _native, _calls = deployment
    (sub / "solutions/Directory.Packages.props").write_text(
        "<Project><ItemGroup>\n"
        f'  <PackageVersion Include="Microsoft.Z3"\n      Version="{Z3_PIN}" />\n'
        f'  <PackageVersion\n      Version="{EXPR_PIN}"\n      Include="MiaPlaza.ExpressionUtils" />\n'
        "</ItemGroup></Project>\n"
    )
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"Pinned deps: Microsoft.Z3 {Z3_PIN}, MiaPlaza.ExpressionUtils {EXPR_PIN}" in result.stdout


def test_submodule_commit_is_compared_with_the_parent_gitlink(deployment):
    sub, run, _native, calls = deployment
    _git(sub, "init", "-q")
    _git(sub, "add", "solutions/Directory.Packages.props")
    _git(sub, "commit", "-qm", "fork")
    _git(sub.parent, "init", "-q")
    _git(sub.parent, "add", "sub")
    assert run().returncode == 0
    result = run()
    assert result.returncode == 0, result.stdout + result.stderr
    assert "submodule at the expected commit" in result.stdout

    _git(sub, "commit", "-qm", "other", "--allow-empty")
    calls.unlink()
    result = run()
    assert result.returncode == 1, result.stdout + result.stderr
    assert "the repository expects" in result.stdout
    assert "submodule update --init" in result.stdout
    assert not calls.exists()

    result = run("-Force")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "WARNING: building from commit" in result.stdout
