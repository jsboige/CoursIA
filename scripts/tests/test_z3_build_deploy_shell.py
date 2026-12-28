"""Vérifie les déploiements Z3 simulés sans téléchargement ni hôte macOS."""

import os
from pathlib import Path
import subprocess
import sys

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "environment/z3-build-deploy.sh"

#: Pins de la solution du fork (solutions/Directory.Packages.props).
Z3_PIN = "5.3.2"
EXPR_PIN = "1.3.1"


@pytest.fixture
def deployment(tmp_path: Path, bash: str, stub_as_function, request):
    """Deploie un sous-module simule.

    `layout="props"` reproduit la disposition REELLE de la solution : les
    versions vivent dans `solutions/Directory.Packages.props` (gestion
    centralisee) et le csproj ne porte aucun attribut `Version`.
    `layout="legacy"` reproduit l'ancienne disposition (versions dans le
    csproj), qui reste le repli du script.
    """
    layout = getattr(request, "param", "props")
    sub = tmp_path / "sub"
    project = sub / "solutions/Z3.Linq/Z3.Linq.csproj"
    project.parent.mkdir(parents=True)
    if layout == "legacy":
        project.write_text(
            '<PackageReference Include="Microsoft.Z3" Version="4.12.2"/>'
            '<PackageReference Include="MiaPlaza.ExpressionUtils" Version="1.2.0"/>'
        )
        z3_version, expr_version = "4.12.2", "1.2.0"
    else:
        project.write_text(
            '<PackageReference Include="Microsoft.Z3" />'
            '<PackageReference Include="MiaPlaza.ExpressionUtils" />'
        )
        props = sub / "solutions/Directory.Packages.props"
        props.write_text(
            f'<PackageVersion Include="Microsoft.Z3" Version="{Z3_PIN}" />\n'
            f'<PackageVersion Include="MiaPlaza.ExpressionUtils" Version="{EXPR_PIN}" />\n'
        )
        z3_version, expr_version = Z3_PIN, EXPR_PIN
    commands = tmp_path / "bin"
    commands.mkdir()
    nuget = tmp_path / "nuget"
    for name, content in (
        (f"microsoft.z3/{z3_version}/lib/netstandard2.0/Microsoft.Z3.dll", "managed"),
        (f"miaplaza.expressionutils/{expr_version}/lib/netstandard2.0/ExpressionUtils.dll", "expr"),
        (f"microsoft.z3/{z3_version}/runtimes/osx-x64/native/libz3.dylib", "x64"),
    ):
        path = nuget / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)

    def stub(name: str, body: str) -> None:
        # newline="\n" : un shebang CRLF casse l'interpreteur sous msys.
        path = commands / name
        path.write_text("#!/bin/bash\n" + body + "\n", newline="\n")
        path.chmod(0o755)

    stub("uname", 'if [[ "$1" == -s ]]; then echo "$TEST_OS"; else echo "$TEST_ARCH"; fi')
    output = project.parent / "bin/Release/net8.0"
    # Chemins en forme POSIX : MSYS bash mange les antislashs (issue #27685).
    stub("dotnet", f'mkdir -p "{output.as_posix()}"; echo CollectionHandling > "{output.as_posix()}/Z3.Linq.dll"; echo win > "{output.as_posix()}/libz3.dll"')
    # La wheel est synthétique ; sa corruption provoque une vraie erreur CRC zipfile.
    wheel_writer = tmp_path / "wheel.py"
    wheel_writer.write_text('''import os, pathlib, sys, zipfile
p = pathlib.Path(sys.argv[1]) / "z3_solver-test.whl"
with zipfile.ZipFile(p, "w") as z:
    z.writestr("z3/lib/" + os.environ["TEST_LIB"], "wheel")
if os.environ.get("CORRUPT") == "1":
    data = bytearray(p.read_bytes())
    data[data.index(b"wheel")] = ord("X")
    p.write_bytes(data)
''')
    stub("python3", f'''if [[ "$1" == -m ]]; then
  while [[ "$1" != -d ]]; do shift; done
  shift
  exec "{Path(sys.executable).as_posix()}" "{wheel_writer.as_posix()}" "$1"
fi
exec "{Path(sys.executable).as_posix()}" "$@"''')
    env = os.environ.copy()
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               NUGET_PACKAGES=nuget.as_posix(), HOME=tmp_path.as_posix())
    stub_as_function(commands, ("uname", "dotnet", "python3"), env)

    def run(os_name: str, arch: str, lib: str, force: str = "1", corrupt: str = "0"):
        run_env = env | {"TEST_OS": os_name, "TEST_ARCH": arch, "TEST_LIB": lib,
                         "Z3_FORCE": force, "CORRUPT": corrupt}
        return subprocess.run([bash, SCRIPT.as_posix(), sub.as_posix()], env=run_env,
                              encoding="utf-8", errors="replace",
                              capture_output=True, check=False)

    return sub, run, nuget


@pytest.mark.parametrize("os_name,arch,lib,content", [
    ("Darwin", "x86_64", "libz3.dylib", "x64"),
    ("Darwin", "arm64", "libz3.dylib", "wheel"),
    ("Linux", "x86_64", "libz3.so", "wheel"),
    ("MINGW64_NT", "x86_64", "libz3.dll", "win"),
])
def test_native_selection_and_idempotence(deployment, os_name, arch, lib, content):
    sub, run, _nuget = deployment
    result = run(os_name, arch, lib)
    assert result.returncode == 0, result.stdout + result.stderr
    assert (sub / ".deploy" / lib).read_text().strip() == content
    result = run(os_name, arch, lib, force="0")
    assert result.returncode == 0 and "already complete" in result.stdout


@pytest.mark.parametrize("os_name,arch,lib", [
    ("Darwin", "arm64", "libz3.dylib"), ("Linux", "x86_64", "libz3.so"),
])
def test_bad_crc_retry_and_preserve_existing(deployment, os_name, arch, lib):
    sub, run, _nuget = deployment
    result = run(os_name, arch, lib, corrupt="1")
    assert result.returncode != 0 and "CRC" in result.stderr
    assert not (sub / ".deploy").exists()
    assert not list(sub.glob(".deploy-stage.*"))
    result = run(os_name, arch, lib, force="0")
    assert result.returncode == 0 and "already complete" not in result.stdout
    assert (sub / ".deploy" / lib).read_text() == "wheel"
    result = run(os_name, arch, lib, corrupt="1")
    assert result.returncode != 0
    assert (sub / ".deploy" / lib).read_text() == "wheel"
    assert not list(sub.glob(".deploy-stage.*"))


# --- pins lus dans solutions/Directory.Packages.props -------------------------------

def test_pins_come_from_the_props_and_not_from_a_hardcoded_version(deployment):
    """Les dependances livrees suivent les pins, pas une version codee en dur.

    Le script copiait `miaplaza.expressionutils/1.2.0` en dur et lisait la
    version de Microsoft.Z3 dans le csproj -- qui ne porte aucun attribut
    `Version` depuis la gestion centralisee des packages : le script sortait
    alors 1 sur tout checkout reel.
    """
    sub, run, _nuget = deployment
    result = run("MINGW64_NT", "x86_64", "libz3.dll")
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"Pinned deps: Microsoft.Z3 {Z3_PIN}" in result.stdout
    assert f"MiaPlaza.ExpressionUtils {EXPR_PIN}" in result.stdout
    assert (sub / ".deploy" / "Microsoft.Z3.dll").read_text() == "managed"
    assert (sub / ".deploy" / "ExpressionUtils.dll").read_text() == "expr"


@pytest.mark.parametrize("deployment", ["legacy"], indirect=True)
def test_legacy_csproj_pins_are_still_read(deployment):
    """Repli : un sous-module ancien qui porte les versions dans le csproj."""
    sub, run, _nuget = deployment
    result = run("MINGW64_NT", "x86_64", "libz3.dll")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "Pinned deps: Microsoft.Z3 4.12.2" in result.stdout
    assert "MiaPlaza.ExpressionUtils 1.2.0" in result.stdout


def test_stale_deploy_is_rebuilt_instead_of_being_accepted(deployment):
    """La presence ne prouve pas la fraicheur : un .deploy/ perime est refait.

    Un `.deploy/` portant une dependance managee qui ne correspond plus au pin
    (copie anterieure, downgrade) passait le controle de presence et sortait 0
    sans etre repare.
    """
    sub, run, _nuget = deployment
    assert run("MINGW64_NT", "x86_64", "libz3.dll").returncode == 0
    deployed = sub / ".deploy" / "Microsoft.Z3.dll"
    deployed.write_text("downgraded")
    result = run("MINGW64_NT", "x86_64", "libz3.dll", force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "already complete" not in result.stdout
    assert "stale" in result.stdout
    assert deployed.read_text() == "managed"


def test_missing_pinned_package_does_not_force_a_rebuild(deployment):
    """Paquet epingle absent du cache local : on le dit, on ne reconstruit pas.

    Un `.deploy/` fourni par l'artefact du fork peut legitimement differer du
    cache local ; on ne declenche pas de reconstruction sur une hypothese.
    """
    sub, run, nuget = deployment
    assert run("MINGW64_NT", "x86_64", "libz3.dll").returncode == 0
    pinned = nuget / f"microsoft.z3/{Z3_PIN}/lib/netstandard2.0/Microsoft.Z3.dll"
    pinned.unlink()
    result = run("MINGW64_NT", "x86_64", "libz3.dll", force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "already complete" in result.stdout
    assert "non verifiee" in result.stdout
