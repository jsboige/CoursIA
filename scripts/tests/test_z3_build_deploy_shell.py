"""Vérifie les déploiements Z3 simulés sans téléchargement ni hôte macOS."""

import hashlib
import os
from pathlib import Path
import re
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
    # Chemins en forme POSIX : MSYS bash mange les antislashs (issue #27685).
    output = (project.parent / "bin/Release").as_posix()
    calls = (tmp_path / "calls.log").as_posix()
    managed = (nuget / f"microsoft.z3/{z3_version}/lib/netstandard2.0/Microsoft.Z3.dll").as_posix()
    package = (sub / f"_z3-feed/Microsoft.Z3.{z3_version}.nupkg").as_posix()
    # Comme la vraie restauration : le paquet du dossier _z3-feed passe dans le cache.
    stub("dotnet", f'''echo dotnet >> "{calls}"
if [[ -f "{package}" ]]; then printf managed > "{managed}"; fi
for tfm in net8.0 net10.0; do
  mkdir -p "{output}/$tfm"
  echo "CollectionHandling $tfm" > "{output}/$tfm/Z3.Linq.dll"
  echo win > "{output}/$tfm/libz3.dll"
done''')
    stub("curl", f'''echo "curl ${{@: -1}}" >> "{calls}"
while [[ "$1" != -o ]]; do shift; done
printf package > "$2"''')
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
    # `-c` : lecture de la version native. Les bibliothèques de la fixture sont
    # factices, leur contenu dit la version (le vrai code est éprouvé plus bas).
    stub("python3", f'''if [[ "$1" == -c ]]; then
  case "$(cat "$3")" in
    wheel) echo "{z3_version}" ;;
    old-wheel) echo 5.1.0 ;;
    *) exit 1 ;;
  esac
  exit 0
fi
if [[ "$1" == -m ]]; then
  echo "$*" >> "{calls}"
  while [[ "$1" != -d ]]; do shift; done
  shift
  exec "{Path(sys.executable).as_posix()}" "{wheel_writer.as_posix()}" "$1"
fi
exec "{Path(sys.executable).as_posix()}" "$@"''')
    env = os.environ.copy()
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               NUGET_PACKAGES=nuget.as_posix(), HOME=tmp_path.as_posix())
    stub_as_function(commands, ("uname", "dotnet", "curl", "python3"), env)

    def run(os_name: str, arch: str, lib: str, force: str = "1", corrupt: str = "0"):
        run_env = env | {"TEST_OS": os_name, "TEST_ARCH": arch, "TEST_LIB": lib,
                         "Z3_FORCE": force, "CORRUPT": corrupt}
        return subprocess.run([bash, SCRIPT.as_posix(), sub.as_posix()], env=run_env,
                              encoding="utf-8", errors="replace",
                              capture_output=True, check=False)

    return sub, run, nuget


@pytest.mark.parametrize("os_name,arch,lib,content", [
    ("Darwin", "x86_64", "libz3.dylib", "wheel"),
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


def test_pip_chooses_the_wheel_for_the_machine(deployment):
    """Aucune étiquette de plateforme figée.

    `manylinux2014_x86_64` et `macosx_11_0_arm64`, codées en dur, ne
    correspondaient plus aux wheels de z3-solver 5.3.2.0 : pip ne trouvait rien.
    """
    sub, run, _nuget = deployment
    assert run("Linux", "x86_64", "libz3.so").returncode == 0
    calls = (sub.parent / "calls.log").read_text()
    assert f"z3-solver=={Z3_PIN}.0" in calls
    assert "--platform" not in calls


# --- .deploy/ livré par le fork : complet, sauf la bibliothèque native ---------------

def test_only_the_native_library_is_added_to_a_complete_deploy(deployment):
    """Cas d'un clone neuf sous Linux : rien n'est recompilé ni remplacé."""
    sub, run, _nuget = deployment
    assert run("MINGW64_NT", "x86_64", "libz3.dll").returncode == 0
    deploy = sub / ".deploy"
    before = {p: p.read_bytes() for p in deploy.rglob("*") if p.is_file()}
    calls = sub.parent / "calls.log"
    calls.unlink()

    result = run("Linux", "x86_64", "libz3.so", force="0", corrupt="1")
    assert result.returncode != 0 and "CRC" in result.stderr
    assert not (deploy / "libz3.so").exists()

    result = run("Linux", "x86_64", "libz3.so", force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert (deploy / "libz3.so").read_text() == "wheel"
    assert {p: p.read_bytes() for p in before} == before
    assert "dotnet" not in calls.read_text()


def test_both_wrapper_variants_are_deployed(deployment):
    """Racine pour .NET 10 (carnets), net8.0/ pour .NET 9 (MyIA.AI.Shared).

    Le script ne copiait que la variante net8.0, à la racine, et supprimait
    celle que MyIA.AI.Shared référence.
    """
    sub, run, _nuget = deployment
    assert run("Linux", "x86_64", "libz3.so").returncode == 0
    deploy = sub / ".deploy"
    assert "net10.0" in (deploy / "Z3.Linq.dll").read_text()
    assert "net8.0" in (deploy / "net8.0/Z3.Linq.dll").read_text()
    # Fichier suivi par le dépôt du fork : une reconstruction sous Linux le garde.
    assert (deploy / "libz3.dll").read_text().strip() == "win"

    (deploy / "net8.0/Z3.Linq.dll").unlink()
    result = run("Linux", "x86_64", "libz3.so", force="0")
    assert result.returncode == 0 and "already complete" not in result.stdout
    assert (deploy / "net8.0/Z3.Linq.dll").exists()


# --- Microsoft.Z3 absent de nuget.org : paquet pris dans la publication GitHub ---------

def _installer(sub: Path, version: str, digest: str) -> None:
    path = sub / "scripts/Install-Z3Package.ps1"
    path.parent.mkdir()
    path.write_text(f"    [string] $Version = '{version}',\n"
                    f"    [string] $ExpectedHash = '{digest}',\n")


def test_unpublished_package_is_downloaded_into_the_feed(deployment):
    sub, run, nuget = deployment
    managed = nuget / f"microsoft.z3/{Z3_PIN}/lib/netstandard2.0/Microsoft.Z3.dll"
    managed.unlink()
    _installer(sub, Z3_PIN, hashlib.sha256(b"package").hexdigest().upper())
    result = run("Linux", "x86_64", "libz3.so")
    assert result.returncode == 0, result.stdout + result.stderr
    assert [p.name for p in (sub / "_z3-feed").iterdir()] == [f"Microsoft.Z3.{Z3_PIN}.nupkg"]
    calls = (sub.parent / "calls.log").read_text()
    assert f"curl https://github.com/Z3Prover/z3/releases/download/z3-{Z3_PIN}/" in calls
    assert (sub / ".deploy/Microsoft.Z3.dll").read_text() == "managed"


@pytest.mark.parametrize("version,digest,message", [
    (Z3_PIN, "0" * 64, "SHA-256 mismatch"),
    ("5.1.0", "0" * 64, "no SHA-256"),
])
def test_unverified_package_is_refused(deployment, version, digest, message):
    """Empreinte différente, ou empreinte d'une autre version : rien n'est installé."""
    sub, run, nuget = deployment
    (nuget / f"microsoft.z3/{Z3_PIN}/lib/netstandard2.0/Microsoft.Z3.dll").unlink()
    _installer(sub, version, digest)
    result = run("Linux", "x86_64", "libz3.so")
    assert result.returncode != 0 and message in result.stdout
    assert not list(sub.glob("_z3-feed/*"))
    assert not (sub / ".deploy").exists()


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
    assert "verification incomplete" in result.stdout
    assert "Microsoft.Z3.dll" in result.stdout.split("Non verifie :")[1]
    assert "conformes" not in result.stdout


# --- attribut Version écrit à la ligne suivante --------------------------------------

def test_version_on_a_following_line_is_read(deployment):
    sub, run, _nuget = deployment
    (sub / "solutions/Directory.Packages.props").write_text(
        f'<PackageVersion Include="Microsoft.Z3"\n    Version="{Z3_PIN}" />\n'
        f'<PackageVersion\n    Include="MiaPlaza.ExpressionUtils"\n    Version="{EXPR_PIN}" />\n'
    )
    result = run("MINGW64_NT", "x86_64", "libz3.dll")
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"Pinned deps: Microsoft.Z3 {Z3_PIN}, MiaPlaza.ExpressionUtils {EXPR_PIN}" in result.stdout


# --- fraîcheur de la bibliothèque native ---------------------------------------------

@pytest.mark.parametrize("os_name,lib", [("Linux", "libz3.so"), ("Darwin", "libz3.dylib")])
@pytest.mark.parametrize("stale,shown", [("old-wheel", "5.1.0"), ("truncated", "illisible")])
def test_stale_native_library_is_replaced_without_rebuilding(deployment, os_name, lib, stale, shown):
    sub, run, _nuget = deployment
    assert run(os_name, "x86_64", lib).returncode == 0
    (sub / ".deploy" / lib).write_text(stale)
    calls = sub.parent / "calls.log"
    calls.unlink()
    result = run(os_name, "x86_64", lib, force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"is stale (version {shown}, pinned {Z3_PIN})" in result.stdout
    assert (sub / ".deploy" / lib).read_text() == "wheel"
    assert "dotnet" not in calls.read_text()


def _windows_native(nuget: Path) -> None:
    """Le solveur natif du paquet NuGet, identique à la sortie de compilation."""
    path = nuget / f"microsoft.z3/{Z3_PIN}/runtimes/win-x64/native/libz3.dll"
    path.parent.mkdir(parents=True)
    path.write_text("win\n", newline="\n")


def test_stale_windows_native_library_forces_a_rebuild(deployment):
    sub, run, nuget = deployment
    _windows_native(nuget)
    assert run("MINGW64_NT", "x86_64", "libz3.dll").returncode == 0
    (sub / ".deploy/libz3.dll").write_text("old", newline="\n")
    result = run("MINGW64_NT", "x86_64", "libz3.dll", force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert f"libz3.dll: livree != microsoft.z3 {Z3_PIN}" in result.stdout
    assert (sub / ".deploy/libz3.dll").read_text() == "win\n"
    result = run("MINGW64_NT", "x86_64", "libz3.dll", force="0")
    assert "already complete" in result.stdout and "libz3.dll" not in result.stdout


def test_native_version_code_reads_a_real_library():
    """Le code Python du script, sur une vraie bibliothèque Z3 (paquet z3-solver)."""
    z3 = pytest.importorskip("z3")
    libraries = [p for p in Path(z3.__file__).parent.rglob("*")
                 if p.name in ("libz3.dll", "libz3.so", "libz3.dylib")]
    if not libraries:
        pytest.skip("le paquet z3 installé ne porte pas sa bibliothèque")
    source = SCRIPT.read_text(encoding="utf-8")
    code = re.search(r"NATIVE_VERSION_PY='(.*?)'", source, re.S).group(1)
    result = subprocess.run([sys.executable, "-c", code, str(libraries[0])],
                            encoding="utf-8", capture_output=True, check=True)
    assert result.stdout.strip() == z3.get_version_string()


# --- commit attendu du sous-module ---------------------------------------------------

def _git(directory: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=test", "-c", "user.email=test@invalid",
                    "-c", "commit.gpgsign=false", "-C", str(directory), *args],
                   check=True, capture_output=True)


def _as_submodule(sub: Path) -> None:
    """Enregistre le sous-module simulé comme gitlink d'un dépôt parent."""
    _git(sub, "init", "-q")
    _git(sub, "add", "solutions")
    _git(sub, "commit", "-qm", "fork")
    _git(sub.parent, "init", "-q")
    _git(sub.parent, "add", "sub")


def test_submodule_at_the_expected_commit_is_fully_verified(deployment):
    sub, run, _nuget = deployment
    _as_submodule(sub)
    assert run("Linux", "x86_64", "libz3.so").returncode == 0
    result = run("Linux", "x86_64", "libz3.so", force="0")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "versions conformes aux pins, sous-module au commit attendu" in result.stdout


def test_submodule_at_another_commit_is_refused(deployment):
    sub, run, _nuget = deployment
    _as_submodule(sub)
    assert run("Linux", "x86_64", "libz3.so").returncode == 0
    _git(sub, "commit", "-qm", "autre", "--allow-empty")
    calls = sub.parent / "calls.log"
    calls.unlink()

    result = run("Linux", "x86_64", "libz3.so", force="0")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "le depot attend" in result.stdout and "submodule update --init -- \"sub\"" in result.stdout
    assert "already complete" not in result.stdout
    assert not calls.exists()

    result = run("Linux", "x86_64", "libz3.so", force="1")
    assert result.returncode == 0, result.stdout + result.stderr
    assert "WARNING: construction depuis le commit" in result.stdout
