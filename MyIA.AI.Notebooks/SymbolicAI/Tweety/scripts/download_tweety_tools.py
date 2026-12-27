#!/usr/bin/env python3
"""
Script de téléchargement autonome pour les dépendances TweetyProject.

Ce script télécharge automatiquement :
- Les JARs TweetyProject depuis Maven Central
- Les fichiers de ressources (exemples .txt, .aba, .aspic)
- Clingo (ASP solver) pour Windows/Linux
- SPASS (modal logic prover) pour Linux uniquement
- JDK Zulu 17 portable
- Les bibliothèques natives SAT (Minisat, Lingeling, Picosat)

Usage:
    python download_tweety_tools.py [--all] [--jars] [--resources] [--clingo] [--jdk] [--native-sat]
    python download_tweety_tools.py --help

Note: EProver doit être installé manuellement depuis https://eprover.org/
"""

import argparse
import os
import pathlib
import platform
import re
import shutil
import sys
import tarfile
import time
import urllib.request
import zipfile
from typing import Dict, List, Optional


def _ensure_unicode_marks_printable() -> None:
    """Garantit que les marques ✓/✗ du resume peuvent s'ecrire sur stdout.

    Sous Windows, un stdout redirige vers un pipe utilise l'encodage ANSI
    (cp1252) : le resume final leve alors ``UnicodeEncodeError``, le processus
    meurt avant de l'imprimer et l'appelant ne recoit qu'un traceback. On
    bascule sur UTF-8, qui est l'encodage du projet (carnets, sorties Jupyter),
    uniquement lorsque l'encodage courant ne sait pas representer ces marques.
    """
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is None:
            continue
        encoding = getattr(stream, "encoding", None) or "utf-8"
        try:
            "✓".encode(encoding)
        except (UnicodeEncodeError, LookupError):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (ValueError, OSError):
                pass


_ensure_unicode_marks_printable()

try:
    from tqdm.auto import tqdm
    HAS_TQDM = True
except ImportError:
    HAS_TQDM = False
    print("Warning: tqdm not installed, progress bars will be disabled")
    print("Install with: pip install tqdm")

try:
    import requests
    HAS_REQUESTS = True
except ImportError:
    HAS_REQUESTS = False
    print("Warning: requests not installed, falling back to urllib")
    print("Install with: pip install requests")


# ============================================================================
# CONFIGURATION
# ============================================================================

TWEETY_VERSION = "1.30"  # Version TweetyProject à télécharger

# URLs de téléchargement
TWEETY_MAVEN_BASE = "https://repo1.maven.org/maven2/org/tweetyproject/"
TWEETY_GITHUB_RAW = "https://raw.githubusercontent.com/TweetyProjectTeam/TweetyProject/main/"

CLINGO_VERSION = "5.4.0"
CLINGO_RELEASES = "https://github.com/potassco/clingo/releases/download"

SPASS_URL = "https://www.spass-prover.org/download/binaries/"

JDK_URLS = {
    "Windows": "https://cdn.azul.com/zulu/bin/zulu17.50.19-ca-jdk17.0.11-win_x64.zip",
    "Linux": "https://cdn.azul.com/zulu/bin/zulu17.50.19-ca-jdk17.0.11-linux_x64.tar.gz",
    "Darwin": "https://cdn.azul.com/zulu/bin/zulu17.50.19-ca-jdk17.0.11-macosx_aarch64.tar.gz",
}

# Modules Tweety requis (tous les notebooks)
REQUIRED_MODULES = [
    "arg.adf", "arg.aba", "arg.bipolar", "arg.aspic", "arg.dung", "arg.weighted",
    "arg.social", "arg.setaf", "arg.rankings", "arg.prob", "arg.extended",
    "arg.delp", "arg.deductive", "arg.caf",
    "beliefdynamics", "agents.dialogues", "action", "preferences",
    "logics.pl", "logics.fol", "logics.ml", "logics.dl", "logics.cl",
    "logics.qbf", "logics.pcl", "logics.rcl", "logics.rpcl", "logics.mln", "logics.bpm",
    "logics.commons",
    "lp.asp", "math", "commons", "graphs", "agents"
]

# Dependances externes (non-Tweety) requises par certains modules
EXTERNAL_DEPENDENCIES = {
    "org.ow2.sat4j.core-2.3.5.jar":
        "https://repo1.maven.org/maven2/org/ow2/sat4j/org.ow2.sat4j.core/2.3.5/org.ow2.sat4j.core-2.3.5.jar",
    "args4j-2.33.jar":
        "https://repo1.maven.org/maven2/args4j/args4j/2.33/args4j-2.33.jar",
    # Required by tweety-math ApacheCommonsSimplex (org.apache.commons.math.optimization)
    # Note: commons-math 2.x uses group org.apache.commons, artifact commons-math (NOT commons-math3)
    "commons-math-2.2.jar":
        "https://repo1.maven.org/maven2/org/apache/commons/commons-math/2.2/commons-math-2.2.jar",
}

# Modules dont le dernier segment collide avec un module de premier niveau :
# ils recoivent un nom local prefixe (logics.commons -> logics-commons-<v>.jar).
COLLISION_MODULES = {"logics.commons"}

# Modules conditionnels par version
if TWEETY_VERSION >= "1.29":
    REQUIRED_MODULES.append("arg.eaf")
if TWEETY_VERSION >= "1.30":
    REQUIRED_MODULES.append("causal")
    REQUIRED_MODULES.append("arg.explanations")
    REQUIRED_MODULES.append("comparator")

REQUIRED_MODULES = sorted(set(REQUIRED_MODULES))

# Fichiers de ressources à télécharger
RESOURCE_FILES = {
    # DeLP Files
    "birds.txt": "org-tweetyproject-arg-delp/src/main/resources/birds.txt",
    "birds2.txt": "org-tweetyproject-arg-delp/src/main/resources/birds2.txt",
    "nixon.txt": "org-tweetyproject-arg-delp/src/main/resources/nixon.txt",
    "counterarg.txt": "org-tweetyproject-arg-delp/src/main/resources/counterarg.txt",
    # ABA Files
    "example1.aba": "org-tweetyproject-arg-aba/src/main/resources/example1.aba",
    "example2.aba": "org-tweetyproject-arg-aba/src/main/resources/example2.aba",
    "example5.aba": "org-tweetyproject-arg-aba/src/main/resources/example5.aba",
    "smp_fol.aba": "org-tweetyproject-arg-aba/src/main/resources/smp_fol.aba",
    # ASPIC Files
    "ex1.aspic": "org-tweetyproject-arg-aspic/src/main/resources/ex1.aspic",
    "ex5_fol.aspic": "org-tweetyproject-arg-aspic/src/main/resources/ex5_fol.aspic",
    # Propositional Logic
    "examplebeliefbase.proplogic": "org-tweetyproject-logics-pl/src/main/resources/examplebeliefbase.proplogic",
    "examplebeliefbase_multiple.proplogic": "org-tweetyproject-logics-pl/src/main/resources/examplebeliefbase_multiple.proplogic",
    "examplebeliefbase_xor.proplogic": "org-tweetyproject-logics-pl/src/main/resources/examplebeliefbase_xor.proplogic",
    "dimacs_ex4.cnf": "org-tweetyproject-logics-pl/src/main/resources/dimacs_ex4.cnf",
    # Description Logic
    "examplebeliefbase.dlogic": "org-tweetyproject-logics-dl/src/main/resources/examplebeliefbase.dlogic",
    # First Order Logic
    "examplebeliefbase2.fologic": "org-tweetyproject-logics-fol/src/main/resources/examplebeliefbase2.fologic",
    # Modal Logic
    "examplebeliefbase.mlogic": "org-tweetyproject-logics-ml/src/main/resources/examplebeliefbase.mlogic",
    "examplebeliefbase2.mlogic": "org-tweetyproject-logics-ml/src/main/resources/examplebeliefbase2.mlogic",
    # QBF
    "tweety-example.qbf": "org-tweetyproject-logics-qbf/src/main/resources/tweety-example.qbf",
    "qdimacs-example1.qdimacs": "org-tweetyproject-logics-qbf/src/main/resources/qdimacs-example1.qdimacs",
    "qcir-example1.qcir": "org-tweetyproject-logics-qbf/src/main/resources/qcir-example1.qcir",
    "qcir-example2-sat.qcir": "org-tweetyproject-logics-qbf/src/main/resources/qcir-example2-sat.qcir",
}


# ============================================================================
# FONCTIONS UTILITAIRES
# ============================================================================

def get_script_dir() -> pathlib.Path:
    """Retourne le répertoire du script (ou le répertoire courant si exécuté depuis un notebook)."""
    try:
        return pathlib.Path(__file__).parent.resolve()
    except NameError:
        # Exécuté depuis un notebook ou un REPL — chercher le bon répertoire Tweety
        cwd = pathlib.Path.cwd()
        # Si CWD est la racine du repo ou un parent, chercher le sous-répertoire Tweety
        candidate = cwd / "MyIA.AI.Notebooks" / "SymbolicAI" / "Tweety" / "scripts"
        if candidate.is_dir():
            return candidate
        # Si CWD est déjà dans l'arborescence Tweety, utiliser le scripts/ le plus proche
        for parent in [cwd, *cwd.parents]:
            scripts_dir = parent / "scripts" / "download_tweety_tools.py"
            if scripts_dir.exists():
                return scripts_dir.parent
        # Dernier recours : CWD (comportement historique)
        return cwd


def display_path(p) -> str:
    """Chemin affiché relativisé à la racine du dépôt (forme ``<repo>...``).

    Les chemins absolus de la machine qui exécute ne doivent pas entrer dans
    les sorties committées (MACHINE_PATH du ratchet output-failure) : on
    affiche donc le chemin relatif au root, préfixé ``<repo>``. Hors du dépôt,
    le chemin absolu est affiché tel quel (information locale, jamais committée).
    """
    try:
        p = pathlib.Path(p).resolve()
    except (TypeError, ValueError):
        return str(p)
    for parent in [get_script_dir(), *get_script_dir().parents]:
        if (parent / ".git").exists():
            try:
                return "<repo>" + str(p.relative_to(parent))
            except ValueError:
                break
    return str(p)


# Maven Central répond « 429 Too Many Requests » lorsqu'un poste enchaîne les
# requêtes : on attend puis on réessaie au lieu d'abandonner le fichier.
RETRY_DELAYS_S = (5, 15, 45)


def _http_status(error: Exception) -> Optional[int]:
    """Code HTTP porté par une erreur ``requests`` ou ``urllib``, sinon None."""
    response = getattr(error, "response", None)
    if response is not None:
        return getattr(response, "status_code", None)
    return getattr(error, "code", None)


def download_with_progress(url: str, dest: pathlib.Path, desc: str = "Downloading") -> bool:
    """Télécharge un fichier avec barre de progression.

    Le contenu est écrit dans ``<nom>.part`` puis renommé : un téléchargement
    interrompu ne laisse pas de fichier tronqué que la relance croirait complet.
    """
    part = dest.with_name(dest.name + ".part")
    fetch = download_with_requests if HAS_REQUESTS else download_with_urllib
    for delay in (*RETRY_DELAYS_S, None):
        try:
            fetch(url, part, desc)
            part.replace(dest)
            print(f"  Saved to: {display_path(dest)}")
            return True
        except Exception as e:
            part.unlink(missing_ok=True)
            if _http_status(e) == 429 and delay is not None:
                print(f"  429 Too Many Requests, nouvel essai dans {delay} s")
                time.sleep(delay)
                continue
            print(f"  ERROR: {e}")
            return False
    return False


def download_with_urllib(url: str, dest: pathlib.Path, desc: str) -> bool:
    """Télécharge avec urllib.request (fallback)."""
    print(f"  Downloading: {url}")
    urllib.request.urlretrieve(url, dest)
    return True


def download_with_requests(url: str, dest: pathlib.Path, desc: str) -> bool:
    """Télécharge avec requests (avec barre de progression si tqdm disponible)."""
    response = requests.get(url, stream=True)
    response.raise_for_status()
    total_size = int(response.headers.get('content-length', 0))

    dest.parent.mkdir(parents=True, exist_ok=True)

    with open(dest, 'wb') as f:
        if HAS_TQDM and total_size > 0:
            with tqdm(total=total_size, unit='B', unit_scale=True, desc=desc) as pbar:
                for chunk in response.iter_content(chunk_size=8192):
                    if chunk:
                        f.write(chunk)
                        pbar.update(len(chunk))
        else:
            print(f"  Downloading: {url}")
            for chunk in response.iter_content(chunk_size=8192):
                if chunk:
                    f.write(chunk)

    return True


def local_jar_name(module_name: str, version: str) -> str:
    """Nom du fichier JAR local d'un module pour une version donnée.

    Source unique : ``download_jar`` écrit ce nom et ``expected_jar_names``
    le prédit, les deux ne peuvent donc pas diverger.
    """
    if module_name in COLLISION_MODULES:
        return f"{module_name.replace('.', '-')}-{version}.jar"
    # Maven artifact name: use last segment only (arg.dung -> dung)
    return f"{module_name.split('.')[-1]}-{version}.jar"


def download_jar(module_name: str, dest_dir: pathlib.Path, version: str) -> bool:
    """Télécharge un JAR Tweety depuis Maven Central."""
    # Maven artifact path: dots become slashes in the URL path
    maven_path = module_name.replace('.', '/')
    # Maven artifact name: use last segment only (arg.dung -> dung)
    artifact_name = module_name.split('.')[-1]

    jar_name = local_jar_name(module_name, version)

    # v1.28 and earlier: -with-dependencies.jar
    # v1.29+: plain .jar (no fat jar published). La forme publiée est essayée en
    # premier : deux requêtes vouées au 404 par module suffisent à déclencher la
    # limitation de débit de Maven Central.
    base = f"{TWEETY_MAVEN_BASE}{maven_path}/{version}/"
    plain = f"{artifact_name}-{version}.jar"
    fat = [f"org.tweetyproject.{module_name}-{version}-with-dependencies.jar",
           f"{artifact_name}-{version}-with-dependencies.jar"]
    parsed = tuple(int(x) for x in version.split(".")[:2])
    names = [plain, *fat] if parsed >= (1, 29) else [*fat, plain]
    candidates = [(name, base + name) for name in names]

    local_path = dest_dir / jar_name
    if local_path.exists():
        print(f"  Already exists: {jar_name}")
        return True

    for _, url in candidates:
        if download_with_progress(url, local_path, desc=f"{module_name}"):
            print(f"  Downloaded: {jar_name}")
            return True

    print(f"  Failed: {module_name}")
    return False


# Forme d'un nom de JAR Tweety local : un prefixe (<module>, <groupe>-<module>, ou
# le groupId Maven org.tweetyproject.<module>), la version, puis l'ancien suffixe
# fat-jar publie jusqu'en 1.28.
_TWEETY_JAR_RE = re.compile(
    r"^(?P<stem>[a-z][a-z0-9.-]*)-(?P<version>\d+\.\d+(?:\.\d+)?)"
    r"(?:-with-dependencies)?\.jar$"
)


def expected_jar_names(version: str) -> set:
    """Noms de JAR attendus dans ``libs/`` pour cette version."""
    names = set(EXTERNAL_DEPENDENCIES)
    names.update(local_jar_name(module, version) for module in REQUIRED_MODULES)
    return names


def superseded_tweety_jars(lib_dir: pathlib.Path, version: str) -> List[pathlib.Path]:
    """JARs Tweety d'une génération ANTÉRIEURE restés dans ``lib_dir``.

    ``download_jar`` sort tôt dès que ``local_path.exists()``, et le nom local
    embarque la version : changer ``TWEETY_VERSION`` ne nettoie donc jamais la
    génération précédente. Or ``tweety_init`` construit le classpath avec
    ``lib_dir.glob("*.jar")`` — les deux générations montent sur la JVM, et les
    anciens fat-JARs portent la quasi-totalité des classes de la version
    courante, à la merci de l'ordre de résolution du classpath.

    Seuls les artefacts Tweety sont candidats : les dépendances externes
    (``EXTERNAL_DEPENDENCIES``) sont versionnées indépendamment du projet et
    restent en place.
    """
    expected = expected_jar_names(version)
    stems = set()
    for module in REQUIRED_MODULES:
        stems.add(module.split('.')[-1])
        stems.add(module.replace('.', '-'))

    stale = []
    for jar in sorted(lib_dir.glob("*.jar")):
        if jar.name in expected:
            continue
        match = _TWEETY_JAR_RE.match(jar.name)
        if match is None or match.group("version") == version:
            continue
        stem = match.group("stem")
        if stem.startswith("org.tweetyproject.") or stem in stems:
            stale.append(jar)
    return stale


# ============================================================================
# TÉLÉCHARGEMENT JARs TWEETY
# ============================================================================

def download_tweety_jars(lib_dir: Optional[pathlib.Path] = None,
                         keep_old_generations: bool = False) -> bool:
    """Télécharge tous les JARs TweetyProject requis.

    ``keep_old_generations`` conserve les JARs Tweety des versions antérieures ;
    par défaut ils sont retirés, faute de quoi ils restent sur le classpath à
    côté de la version courante.
    """
    print("\n" + "=" * 70)
    print("DOWNLOADING TWEETYPROJECT JARS")
    print("=" * 70)

    if lib_dir is None:
        lib_dir = get_script_dir().parent / "libs"

    lib_dir.mkdir(exist_ok=True)
    print(f"Target directory: {display_path(lib_dir)}")
    print(f"Tweety version: {TWEETY_VERSION}")
    print(f"Required modules: {len(REQUIRED_MODULES)}")

    stale = superseded_tweety_jars(lib_dir, TWEETY_VERSION)
    if stale:
        freed_mb = sum(jar.stat().st_size for jar in stale) / 1e6
        print(f"\nSuperseded Tweety generations: {len(stale)} JAR(s), {freed_mb:.1f} MB")
        for jar in stale:
            if keep_old_generations:
                print(f"  kept: {jar.name}")
            else:
                print(f"  removing: {jar.name}")
                jar.unlink()
        if not keep_old_generations:
            print("  -> pass --keep-old-generations to retain them")

    success_count = 0
    failed_modules = []

    for module in REQUIRED_MODULES:
        if download_jar(module, lib_dir, TWEETY_VERSION):
            success_count += 1
        else:
            failed_modules.append(module)

    print(f"\nSuccessfully downloaded: {success_count}/{len(REQUIRED_MODULES)} JARs")

    if failed_modules:
        print(f"Failed modules: {', '.join(failed_modules)}")
        print("  -> relancer la même commande : les JAR déjà présents sont conservés")

    # External dependencies (non-Tweety)
    if EXTERNAL_DEPENDENCIES:
        print(f"\nExternal dependencies: {len(EXTERNAL_DEPENDENCIES)}")
        ext_ok = 0
        for jar_name, url in EXTERNAL_DEPENDENCIES.items():
            dest = lib_dir / jar_name
            if dest.exists():
                print(f"  Already exists: {jar_name}")
                ext_ok += 1
            elif download_with_progress(url, dest, desc=jar_name):
                print(f"  Downloaded: {jar_name}")
                ext_ok += 1
            else:
                print(f"  Failed: {jar_name}")
        if ext_ok < len(EXTERNAL_DEPENDENCIES):
            return False

    return not failed_modules


# ============================================================================
# TÉLÉCHARGEMENT RESSOURCES
# ============================================================================

def download_resource_files(resource_dir: Optional[pathlib.Path] = None) -> bool:
    """Télécharge les fichiers de ressources depuis GitHub."""
    print("\n" + "=" * 70)
    print("DOWNLOADING RESOURCE FILES")
    print("=" * 70)

    if resource_dir is None:
        resource_dir = get_script_dir().parent / "resources"

    resource_dir.mkdir(exist_ok=True)
    print(f"Target directory: {display_path(resource_dir)}")
    print(f"Files to download: {len(RESOURCE_FILES)}")

    success_count = 0
    failed_files = []

    for local_name, github_path in RESOURCE_FILES.items():
        dest = resource_dir / local_name
        url = TWEETY_GITHUB_RAW + github_path

        if dest.exists():
            print(f"  ✓ Already exists: {local_name}")
            success_count += 1
            continue

        if download_with_progress(url, dest, desc=local_name):
            success_count += 1
        else:
            failed_files.append(local_name)

    print(f"\n✓ Successfully downloaded: {success_count}/{len(RESOURCE_FILES)} files")

    if failed_files:
        print(f"✗ Failed files: {', '.join(failed_files)}")
        return False

    return True


# ============================================================================
# TÉLÉCHARGEMENT CLINGO
# ============================================================================

def download_clingo(ext_tools_dir: Optional[pathlib.Path] = None) -> bool:
    """Télécharge Clingo (ASP solver) pour Windows ou Linux."""
    print("\n" + "=" * 70)
    print("DOWNLOADING CLINGO (ASP SOLVER)")
    print("=" * 70)

    system = platform.system()

    if ext_tools_dir is None:
        ext_tools_dir = get_script_dir().parent / "ext_tools"

    clingo_dir = ext_tools_dir / "clingo"
    clingo_dir.mkdir(parents=True, exist_ok=True)

    exe_name = "clingo.exe" if system == "Windows" else "clingo"
    clingo_exe = clingo_dir / exe_name

    # Vérifier si déjà installé
    if clingo_exe.exists():
        print(f"  ✓ Already exists: {display_path(clingo_exe)}")
        return True

    # Vérifier dans le PATH
    if shutil.which("clingo") or shutil.which("clingo.exe"):
        print(f"  ✓ Found in system PATH")
        return True

    print(f"Target directory: {display_path(clingo_dir)}")
    print(f"Clingo version: {CLINGO_VERSION}")

    if system == "Windows":
        url = f"{CLINGO_RELEASES}/v{CLINGO_VERSION}/clingo-{CLINGO_VERSION}-win64.zip"
        archive = clingo_dir / "clingo.zip"

        if not download_with_progress(url, archive, desc="Clingo"):
            print_clingo_manual_route(url, clingo_exe)
            return False

        # Extraire
        print("  Extracting...")
        with zipfile.ZipFile(archive, 'r') as zip_ref:
            zip_ref.extractall(clingo_dir)

        # Trouver et déplacer l'exécutable
        for exe in clingo_dir.rglob("clingo.exe"):
            shutil.move(str(exe), str(clingo_exe))
            break

        # Nettoyer
        archive.unlink(missing_ok=True)
        for d in clingo_dir.glob("clingo-*"):
            if d.is_dir():
                shutil.rmtree(d, ignore_errors=True)

        print(f"  ✓ Installed: {display_path(clingo_exe)}")
        return True

    elif system == "Linux":
        url = f"{CLINGO_RELEASES}/v{CLINGO_VERSION}/clingo-{CLINGO_VERSION}-linux-x86_64.tar.gz"
        archive = clingo_dir / "clingo.tar.gz"

        if not download_with_progress(url, archive, desc="Clingo"):
            print_clingo_manual_route(url, clingo_exe)
            return False

        # Extraire
        print("  Extracting...")
        with tarfile.open(archive, 'r:gz') as tar_ref:
            tar_ref.extractall(clingo_dir)

        # Trouver et déplacer l'exécutable
        for exe in clingo_dir.rglob("clingo"):
            shutil.move(str(exe), str(clingo_exe))
            os.chmod(clingo_exe, 0o755)
            break

        # Nettoyer
        archive.unlink(missing_ok=True)
        for d in clingo_dir.glob("clingo-*"):
            if d.is_dir():
                shutil.rmtree(d, ignore_errors=True)

        print(f"  ✓ Installed: {display_path(clingo_exe)}")
        return True

    else:
        print(f"  ! Automatic download not available for {system}")
        print(f"    Install manually from: https://potassco.org/")
        return False


def print_clingo_manual_route(url: str, clingo_exe: pathlib.Path) -> None:
    """Dit quoi faire quand la release GitHub de Clingo est inaccessible."""
    print("  ! Clingo n'a pas été installé ; le reste du téléchargement continue.")
    print(f"    Télécharger {url}")
    print(f"    et placer le binaire dans {display_path(clingo_exe)},")
    print("    ou installer clingo avec le gestionnaire de paquets du système")
    print("    (il est détecté sur le PATH).")


# ============================================================================
# TÉLÉCHARGEMENT SPASS
# ============================================================================

def download_spass(ext_tools_dir: Optional[pathlib.Path] = None) -> bool:
    """Télécharge SPASS pour Linux uniquement (Windows nécessite installation manuelle)."""
    print("\n" + "=" * 70)
    print("DOWNLOADING SPASS (MODAL LOGIC PROVER)")
    print("=" * 70)

    system = platform.system()

    if ext_tools_dir is None:
        ext_tools_dir = get_script_dir().parent / "ext_tools"

    spass_dir = ext_tools_dir / "spass"
    spass_dir.mkdir(parents=True, exist_ok=True)

    if system == "Windows":
        print("  ! SPASS for Windows requires manual installation")
        print("    The installer (spass30windows.exe) cannot be automated")
        print()
        print("    Manual installation steps:")
        print("    1. Download from: https://www.spass-prover.org/download/binaries/")
        print("    2. Run the installer")
        print("    3. Copy SPASS.exe to: {}".format(spass_dir))
        print("    4. Copy SPASS-3.0/ folder to: {}".format(spass_dir))
        print()
        print("    Alternatively, use the binary already included in the repository")
        print("    if you have cloned it from version control.")

        # If SPASS.exe is already present, set RunAsInvoker to avoid UAC elevation (error 740)
        spass_exe = spass_dir / "SPASS.exe"
        if spass_exe.exists():
            try:
                import winreg
                reg_path = r"Software\Microsoft\Windows NT\CurrentVersion\AppCompatFlags\Layers"
                with winreg.OpenKey(winreg.HKEY_CURRENT_USER, reg_path, 0,
                                    winreg.KEY_SET_VALUE) as key:
                    winreg.SetValueEx(key, str(spass_exe.resolve()), 0,
                                      winreg.REG_SZ, "~ RunAsInvoker")
                print(f"  ✓ RunAsInvoker flag set for {display_path(spass_exe)}")
            except Exception as e:
                print(f"  ! Could not set RunAsInvoker flag: {e}")
                print("    Run manually in PowerShell (no elevation needed):")
                print(f'    Set-ItemProperty -Path "HKCU:\\Software\\Microsoft\\Windows NT\\CurrentVersion\\AppCompatFlags\\Layers" -Name "{display_path(spass_exe.resolve())}" -Value "~ RunAsInvoker"')
        return False

    elif system == "Linux":
        arch = "64" if platform.architecture()[0] == "64bit" else "32"
        url = f"{SPASS_URL}spass35pclinux{arch}.tgz"
        archive = spass_dir / "spass.tgz"

        if not download_with_progress(url, archive, desc="SPASS"):
            return False

        # Extraire
        print("  Extracting...")
        with tarfile.open(archive, 'r:gz') as tar_ref:
            tar_ref.extractall(spass_dir)

        archive.unlink(missing_ok=True)

        # L'archive range le binaire dans SPASS-3.5/ : le remonter dans spass/,
        # l'emplacement que ``tweety_init`` et les carnets sondent.
        for exe in spass_dir.glob("SPASS-*/SPASS"):
            shutil.copy2(exe, spass_dir / "SPASS")
            break
        if not (spass_dir / "SPASS").is_file():
            print(f"  ! Binaire SPASS introuvable dans {display_path(spass_dir)}")
            return False
        os.chmod(spass_dir / "SPASS", 0o755)

        print(f"  ✓ Installed: {display_path(spass_dir / 'SPASS')}")
        return True

    else:
        print(f"  ! SPASS not available for {system}")
        return False


# ============================================================================
# TÉLÉCHARGEMENT JDK PORTABLE
# ============================================================================

def download_jdk(jdk_dir: Optional[pathlib.Path] = None) -> bool:
    """Télécharge le JDK Zulu 17 portable."""
    print("\n" + "=" * 70)
    print("DOWNLOADING ZULU JDK 17 PORTABLE")
    print("=" * 70)

    system = platform.system()

    if jdk_dir is None:
        jdk_dir = get_script_dir().parent / "jdk-17-portable"

    jdk_dir.mkdir(exist_ok=True)

    if system not in JDK_URLS:
        print(f"  ! JDK download not available for {system}")
        return False

    url = JDK_URLS[system]
    ext = ".zip" if system == "Windows" else ".tar.gz"
    archive = jdk_dir / f"zulu-jdk17{ext}"

    print(f"Target directory: {display_path(jdk_dir)}")
    print(f"System: {system}")

    if not download_with_progress(url, archive, desc="Zulu JDK 17"):
        return False

    # Extraire
    print("  Extracting (this may take a while)...")

    if system == "Windows":
        with zipfile.ZipFile(archive, 'r') as zip_ref:
            zip_ref.extractall(jdk_dir)
    else:
        with tarfile.open(archive, 'r:gz') as tar_ref:
            tar_ref.extractall(jdk_dir)

    archive.unlink(missing_ok=True)

    # Trouver le dossier JDK extrait
    zulu_dirs = list(jdk_dir.glob("zulu*"))
    if zulu_dirs:
        print(f"  ✓ Installed: {display_path(zulu_dirs[0])}")
        return True

    print("  ! JDK directory not found after extraction")
    return False


# ============================================================================
# TÉLÉCHARGEMENT SAT NATIVE LIBS
# ============================================================================

def download_native_sat_libs(native_dir: Optional[pathlib.Path] = None) -> bool:
    """
    Télécharge les bibliothèques natives SAT pour Tweety.

    Note: Ces bibliothèques sont généralement incluses dans le dépôt.
    Cette fonction télécharge depuis TweetyProject si absentes.
    """
    print("\n" + "=" * 70)
    print("DOWNLOADING NATIVE SAT LIBRARIES")
    print("=" * 70)

    if native_dir is None:
        # Les natives sont versionnées dans SymbolicAI/libs/native, que
        # ``tweety_init`` utilise tant que Tweety/libs/native n'existe pas. Créer
        # ce dernier vide masquerait les bibliothèques versionnées.
        shared = get_script_dir().parent.parent / "libs" / "native"
        if any(shared.glob("*.so")) or any(shared.glob("*.dll")):
            print(f"  ✓ Already provided by the repository: {display_path(shared)}")
            return True
        native_dir = get_script_dir().parent / "libs" / "native"

    native_dir.mkdir(parents=True, exist_ok=True)

    print(f"Target directory: {display_path(native_dir)}")
    print("      This function downloads from GitHub if missing.")

    # Les bibliothèques natives sont dans le dépôt TweetyProject
    base_url = "https://raw.githubusercontent.com/TweetyProjectTeam/TweetyProject/main/"

    # Fichiers à télécharger (Windows DLLs)
    dlls = {
        "lingeling.dll": "org.tweetyproject.logics.pl.sat/src/main/resources/native/windows/lingeling.dll",
        "minisat.dll": "org.tweetyproject.logics.pl.sat/src/main/resources/native/windows/minisat.dll",
        "picosat.dll": "org.tweetyproject.logics.pl.sat/src/main/resources/native/windows/picosat.dll",
    }

    success_count = 0

    for dll_name, github_path in dlls.items():
        dest = native_dir / dll_name

        if dest.exists():
            print(f"  ✓ Already exists: {dll_name}")
            success_count += 1
            continue

        url = base_url + github_path
        if download_with_progress(url, dest, desc=dll_name):
            success_count += 1

    print(f"\n✓ Downloaded: {success_count}/{len(dlls)} libraries")
    return success_count == len(dlls)


# ============================================================================
# FONCTION PRINCIPALE
# ============================================================================

def main():
    parser = argparse.ArgumentParser(
        description="Download TweetyProject dependencies",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
  # Download everything
  python download_tweety_tools.py --all

  # Download only JARs
  python download_tweety_tools.py --jars

  # Download JARs and resources
  python download_tweety_tools.py --jars --resources

  # Download external tools (Clingo, SPASS for Linux)
  python download_tweety_tools.py --clingo --spass

  # Download JDK
  python download_tweety_tools.py --jdk
        """
    )

    parser.add_argument("--all", action="store_true", help="Download all dependencies")
    parser.add_argument("--jars", action="store_true", help="Download TweetyProject JARs")
    parser.add_argument("--resources", action="store_true", help="Download resource files")
    parser.add_argument("--clingo", action="store_true", help="Download Clingo ASP solver")
    parser.add_argument("--spass", action="store_true", help="Download SPASS (Linux only)")
    parser.add_argument("--jdk", action="store_true", help="Download Zulu JDK 17")
    parser.add_argument("--native-sat", action="store_true", help="Download native SAT libraries")
    parser.add_argument("--lib-dir", type=str, default=None,
                        help="Target directory for JARs (default: Tweety/libs/)")
    parser.add_argument("--version", type=str, default=None,
                        help="Tweety version to download (default: 1.30)")
    parser.add_argument("--no-interactive", action="store_true", help="Disable progress bars")
    parser.add_argument("--keep-old-generations", action="store_true",
                        help="Keep Tweety JARs from previous versions in the lib dir")

    args = parser.parse_args()

    # Override version if specified
    global TWEETY_VERSION
    if args.version:
        TWEETY_VERSION = args.version

    # Resolve lib directory
    lib_dir = pathlib.Path(args.lib_dir) if args.lib_dir else None

    # Si aucun argument spécifié, afficher l'aide
    if not any(vars(args).values()):
        parser.print_help()
        return 0

    # Désactiver tqdm si demandé
    if args.no_interactive:
        global HAS_TQDM
        HAS_TQDM = False

    sections = [
        ("JARs", args.jars,
         lambda: download_tweety_jars(lib_dir, args.keep_old_generations)),
        ("Resources", args.resources, download_resource_files),
        ("Clingo", args.clingo, download_clingo),
        ("SPASS", args.spass, download_spass),
        ("JDK", args.jdk, download_jdk),
        ("Native SAT", args.native_sat, download_native_sat_libs),
    ]

    results = []

    # Exécuter les téléchargements demandés ; l'échec de l'un n'interrompt pas
    # les suivants.
    for name, requested, run in sections:
        if not (args.all or requested):
            continue
        try:
            results.append((name, run()))
        except Exception as e:
            print(f"  ERROR ({name}): {type(e).__name__}: {e}")
            results.append((name, False))

    # Résumé
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)

    for name, success in results:
        status = "✓ SUCCESS" if success else "✗ FAILED"
        print(f"{name:20s}: {status}")

    all_success = all(r[1] for r in results)

    if all_success:
        print("\n✓ All downloads completed successfully!")
        return 0
    else:
        print("\n✗ Some downloads failed. Please check the errors above.")
        return 1


if __name__ == "__main__":
    sys.exit(main())
