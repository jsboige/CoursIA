#!/usr/bin/env bash
# Z3.Linq Fork Build Script for CoursIA SymbolicAI Notebooks (Linux/macOS)
#
# Cross-platform twin of z3-build-deploy.ps1. Builds the Z3.Linq wrapper fork
# (int[][] / ExtractCollection / CollectionHandling support) and gathers all
# DLLs the SMT/Z3 notebooks need into the submodule's .deploy/ directory.
#
# Why: the fork carries int[][] support absent from public endjin NuGet
# (Z3.Linq 2.0.1). Publishing a forked NuGet is not an option (not the
# package-id owner), so we build the thin wrapper locally. This compiles
# ONLY the wrapper csproj, then copies Microsoft.Z3.dll + ExpressionUtils.dll
# from the NuGet cache alongside it.
#
# Result: a fresh checkout with --recurse-submodules + .NET SDK runs every
# SolveursSMT/Z3-Linq2Z3 notebook self-contained.
#
# Linux, macOS : le .deploy/ livré par le fork est complet, sauf la bibliothèque
# native, qui n'y est que pour Windows (libz3.dll) ; .NET lève sinon
# DllNotFoundException 'libz3'. Le script ajoute alors libz3.so ou libz3.dylib,
# pris dans la wheel officielle z3-solver de la MÊME version que Microsoft.Z3
# (#17654), sans rien recompiler. Cette wheel fonctionne sur des Linux plus
# anciens que le natif du paquet NuGet (glibc 2.27 contre 2.38 pour la 5.3.2).
#
# Decision: ai-01 [DECISION COORD] 2026-06-13, option (b) refined.
# See: MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3/Linq2Z3-05-Nested-Arrays-2D-CSharp.ipynb (cell 1)

set -euo pipefail

# Resolve submodule dir relative to this script (3 levels up from scripts/environment/).
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SUBMODULE_DIR="${1:-$SCRIPT_DIR/../../MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3.Linq}"
CONFIGURATION="${2:-Release}"
FORCE="${Z3_FORCE:-0}"

SUBMODULE_DIR="$(cd "$SUBMODULE_DIR" && pwd)"
CSPROJ="$SUBMODULE_DIR/solutions/Z3.Linq/Z3.Linq.csproj"
DEPLOY_DIR="$SUBMODULE_DIR/.deploy"

echo "=== Z3.Linq Fork Build for CoursIA SymbolicAI ==="
echo ""

# --- locate submodule + wrapper csproj -------------------------------------------------
if [[ ! -f "$CSPROJ" ]]; then
    echo "ERROR: Z3.Linq.csproj not found at: $CSPROJ"
    echo "Did you clone with --recurse-submodules? Run:"
    echo "  git submodule update --init --recursive"
    exit 1
fi
echo "Submodule : $SUBMODULE_DIR"
echo "Wrapper   : $CSPROJ"
echo "Output    : $DEPLOY_DIR"
echo ""

# --- dotnet SDK precondition (installable everywhere, rule F) -------------------------
if ! command -v dotnet >/dev/null 2>&1; then
    echo "ERROR: dotnet SDK not found on PATH."
    echo "Install .NET 10.0+ SDK from https://dotnet.microsoft.com/download"
    exit 1
fi

# --- pins : source de verite = solutions/Directory.Packages.props ---------------------
# La solution du fork utilise la gestion centralisee des versions de packages :
# le csproj ne porte AUCUN attribut Version, les pins vivent dans
# solutions/Directory.Packages.props. Lire le csproj echoue donc sur tout
# checkout reel (le script sortait 1 : « PackageReference version not found »).
# Les pins sont lus dans le props ; le csproj n'est plus qu'un repli pour les
# sous-modules anterieurs a la gestion centralisee.
PROPS_FILE="$SUBMODULE_DIR/solutions/Directory.Packages.props"
read_pin() {  # <PackageId> -> version epinglee (vide si absente)
    [[ -f "$PROPS_FILE" ]] || return 0
    # Un element XML peut s'ecrire sur plusieurs lignes : les recoller avant de
    # les isoler, sans quoi un `Version=` a la ligne suivante n'est pas vu.
    tr '\r\n\t' '   ' < "$PROPS_FILE" \
        | grep -o '<PackageVersion [^>]*>' \
        | grep -E "Include *= *\"$1\"" \
        | sed -n 's/.* Version *= *"\([0-9][0-9.]*\)".*/\1/p' | head -1 || true
}
read_csproj_version() {  # <PackageId> -> version du PackageReference (repli)
    sed -n "s/.*Include=\"$1\" Version=\"\([0-9][0-9.]*\)\".*/\1/p" "$CSPROJ" | head -1
}
Z3_VERSION="$(read_pin 'Microsoft\.Z3')"
[[ -n "$Z3_VERSION" ]] || Z3_VERSION="$(read_csproj_version 'Microsoft\.Z3')"
if [[ -z "$Z3_VERSION" ]]; then
    echo "ERROR: no Microsoft.Z3 version pin found in $PROPS_FILE (nor in $CSPROJ)"
    exit 1
fi
EXPR_UTILS_VERSION="$(read_pin 'MiaPlaza\.ExpressionUtils')"
[[ -n "$EXPR_UTILS_VERSION" ]] || EXPR_UTILS_VERSION="$(read_csproj_version 'MiaPlaza\.ExpressionUtils')"
if [[ -z "$EXPR_UTILS_VERSION" ]]; then
    echo "ERROR: no MiaPlaza.ExpressionUtils version pin found in $PROPS_FILE (nor in $CSPROJ)"
    exit 1
fi
echo "  Pinned deps: Microsoft.Z3 $Z3_VERSION, MiaPlaza.ExpressionUtils $EXPR_UTILS_VERSION"

# --- idempotency check -----------------------------------------------------------------
# Native solver per OS, and the Z3 version pinned by the solution (the managed
# Microsoft.Z3.dll and the native library must come from the same release).
OS="$(uname -s)"
ARCH="$(uname -m)"
case "$OS" in
    Linux) NATIVE_LIB="libz3.so" ;;
    Darwin)
        NATIVE_LIB="libz3.dylib"
        case "$ARCH" in
            x86_64|arm64) ;;
            *) echo "ERROR: unsupported macOS architecture: $ARCH"; exit 1 ;;
        esac ;;
    *) NATIVE_LIB="libz3.dll" ;;
esac
# Deux variantes du wrapper (#32168) : la racine pour .NET 10 (carnets), net8.0/
# pour .NET 9 (MyIA.AI.Shared).
managed_dlls=("Z3.Linq.dll" "net8.0/Z3.Linq.dll" "Microsoft.Z3.dll" "ExpressionUtils.dll")

# Managed dependencies are resolved from the versions the solution PINS, never
# from hardcoded ones: the props pin MiaPlaza.ExpressionUtils 1.3.1 and
# Microsoft.Z3 5.3.2, while this script used to copy 1.2.0 / the csproj's
# (absent) version -- a silent downgrade of the .deploy artifacts.
NUGET_ROOT="${NUGET_PACKAGES:-$HOME/.nuget/packages}"
Z3_MANAGED="$NUGET_ROOT/microsoft.z3/$Z3_VERSION/lib/netstandard2.0/Microsoft.Z3.dll"
EXPR_UTILS="$NUGET_ROOT/miaplaza.expressionutils/$EXPR_UTILS_VERSION/lib/netstandard2.0/ExpressionUtils.dll"

STAGE_DIR=""
WHEEL_DIR=""
cleanup() {
    [[ -z "$STAGE_DIR" ]] || rm -rf "$STAGE_DIR"
    [[ -z "$WHEEL_DIR" ]] || rm -rf "$WHEEL_DIR"
}
trap cleanup EXIT

# Linux et macOS : bibliothèque native de la wheel z3-solver de même version que
# Microsoft.Z3. pip choisit lui-même la wheel qui convient à la machine : ses
# étiquettes de plateforme changent d'une version de Z3 à l'autre.
fetch_native() {  # <fichier de destination>
    WHEEL_DIR="$(mktemp -d)"
    echo "Fetching $NATIVE_LIB from z3-solver==$Z3_VERSION.0..."
    if ! python3 -m pip download "z3-solver==$Z3_VERSION.0" --no-deps --only-binary=:all: \
            -d "$WHEEL_DIR" -q; then
        echo "ERROR: could not download z3-solver==$Z3_VERSION.0 for $OS $ARCH (python3 -m pip required)."
        exit 1
    fi
    python3 - "$WHEEL_DIR" "$WHEEL_DIR/$NATIVE_LIB" "$NATIVE_LIB" <<'PY'
import glob
import sys
import zipfile

wheels = glob.glob(sys.argv[1] + "/z3_solver-*.whl")
if len(wheels) != 1:
    sys.exit("ERROR: expected exactly one z3-solver wheel")
with zipfile.ZipFile(wheels[0]) as zf:
    members = [n for n in zf.namelist() if n.endswith("/" + sys.argv[3])]
    if len(members) != 1:
        sys.exit("ERROR: expected exactly one native library in wheel")
    member = members[0]
    with open(sys.argv[2], "wb") as out:
        out.write(zf.read(member))
PY
    mv "$WHEEL_DIR/$NATIVE_LIB" "$1"
}

# --- commit attendu du sous-module -----------------------------------------------------
# Celui que le depot parent enregistre dans son index, donc celui que restaure
# `git submodule update`. Indeterminable hors d'un sous-module git.
EXPECTED_COMMIT=""
ACTUAL_COMMIT=""
SUB_PATH=""
SUPER_DIR="$(git -C "$SUBMODULE_DIR" rev-parse --show-superproject-working-tree 2>/dev/null || true)"
if [[ -n "$SUPER_DIR" ]]; then
    SUB_PATH="$(git -C "$SUBMODULE_DIR" rev-parse --show-toplevel)"
    SUB_PATH="${SUB_PATH#"$SUPER_DIR"/}"
    EXPECTED_COMMIT="$(git -C "$SUPER_DIR" ls-files -s -- "$SUB_PATH" | awk '$1 == "160000" {print $2}')"
    ACTUAL_COMMIT="$(git -C "$SUBMODULE_DIR" rev-parse HEAD)"
fi
commit_differs() { [[ -n "$EXPECTED_COMMIT" && "$ACTUAL_COMMIT" != "$EXPECTED_COMMIT" ]]; }

# Version demandee a la bibliotheque elle-meme (Linux et macOS : le binaire vient
# d'une wheel, il n'y a pas de fichier du cache NuGet auquel le comparer).
NATIVE_VERSION_PY='
import ctypes, sys
parts = [ctypes.c_uint() for _ in range(4)]
ctypes.CDLL(sys.argv[1]).Z3_get_version(*map(ctypes.byref, parts))
print(".".join(str(p.value) for p in parts[:3]))
'

if [[ -d "$DEPLOY_DIR" && "$FORCE" != "1" ]]; then
    # Reconstruire depuis un autre commit ne reparerait rien : on refuse.
    if commit_differs; then
        echo "ERROR: le sous-module est au commit $ACTUAL_COMMIT, le depot attend $EXPECTED_COMMIT."
        echo "  Lancer : git -C \"$SUPER_DIR\" submodule update --init -- \"$SUB_PATH\""
        echo "  ou Z3_FORCE=1 pour construire depuis le commit present."
        exit 1
    fi
    missing=()
    for d in "${managed_dlls[@]}"; do
        [[ -s "$DEPLOY_DIR/$d" ]] || missing+=("$d")
    done
    # Sous Windows, libz3.dll vient de la compilation : son absence impose de la refaire.
    if [[ "$NATIVE_LIB" == "libz3.dll" && ! -s "$DEPLOY_DIR/libz3.dll" ]]; then
        missing+=("libz3.dll")
    fi
    if [[ ${#missing[@]} -eq 0 ]]; then
        # La PRESENCE ne prouve pas la FRAICHEUR : un .deploy/ construit avant
        # le correctif des pins (dependances managees downgradees) passe le
        # controle de presence sans etre repare. Les dependances livrees sont
        # donc comparees aux pins ; au premier ecart, l'arbre est reconstruit.
        drift=()
        unverified=()
        [[ -n "$EXPECTED_COMMIT" ]] || unverified+=("commit du sous-module (aucun depot parent)")
        check_pinned() {  # <nom DLL managee> <paquet> <version pinnee>
            local deployed="$DEPLOY_DIR/$1"
            local pinned="$NUGET_ROOT/$2/$3/lib/netstandard2.0/$1"
            if [[ ! -f "$pinned" ]]; then
                # Paquet absent du cache local : la version livree ne peut pas
                # etre verifiee ici. On ne reconstruit pas sur une hypothese,
                # on le dit.
                echo "WARNING: $2 $3 absent du cache NuGet ($pinned) : version livree non verifiee."
                unverified+=("$1")
                return
            fi
            cmp -s "$deployed" "$pinned" || drift+=("$1: livree != $2 $3")
        }
        check_pinned "Microsoft.Z3.dll" "microsoft.z3" "$Z3_VERSION"
        check_pinned "ExpressionUtils.dll" "miaplaza.expressionutils" "$EXPR_UTILS_VERSION"
        native_stale=""
        if [[ "$NATIVE_LIB" == "libz3.dll" ]]; then
            # Windows : .deploy/ porte le binaire du paquet NuGet, a l'octet pres.
            found=0
            match=0
            for packaged in "$NUGET_ROOT/microsoft.z3/$Z3_VERSION"/runtimes/win-*/native/libz3.dll; do
                [[ -f "$packaged" ]] || continue
                found=1
                if cmp -s "$DEPLOY_DIR/libz3.dll" "$packaged"; then match=1; fi
            done
            if [[ $found -eq 0 ]]; then
                echo "WARNING: libz3.dll de Microsoft.Z3 $Z3_VERSION absente du cache NuGet : version livree non verifiee."
                unverified+=("libz3.dll")
            elif [[ $match -eq 0 ]]; then
                drift+=("libz3.dll: livree != microsoft.z3 $Z3_VERSION")
            fi
        elif [[ -s "$DEPLOY_DIR/$NATIVE_LIB" ]]; then
            if command -v python3 >/dev/null 2>&1; then
                native_version="$(python3 -c "$NATIVE_VERSION_PY" "$DEPLOY_DIR/$NATIVE_LIB" 2>/dev/null || true)"
                [[ "$native_version" == "$Z3_VERSION" ]] || native_stale="${native_version:-illisible}"
            else
                echo "WARNING: python3 absent : version de $NATIVE_LIB non verifiee."
                unverified+=("$NATIVE_LIB")
            fi
        fi
        if [[ ${#drift[@]} -eq 0 ]]; then
            if [[ ! -s "$DEPLOY_DIR/$NATIVE_LIB" ]]; then
                fetch_native "$DEPLOY_DIR/$NATIVE_LIB"
                echo "$NATIVE_LIB added to .deploy/ (nothing else was missing)."
                exit 0
            fi
            if [[ -n "$native_stale" ]]; then
                echo "$NATIVE_LIB is stale (version $native_stale, pinned $Z3_VERSION): replacing it."
                fetch_native "$DEPLOY_DIR/$NATIVE_LIB"
                exit 0
            fi
            if [[ ${#unverified[@]} -eq 0 ]]; then
                echo ".deploy/ already complete (versions conformes aux pins, sous-module au commit attendu). Set Z3_FORCE=1 to rebuild."
            else
                echo ".deploy/ already complete, verification incomplete. Non verifie : $(IFS=';'; echo "${unverified[*]}"). Set Z3_FORCE=1 to rebuild."
            fi
            exit 0
        fi
        echo ".deploy/ is present but stale: ${drift[*]}"
        echo "  -> rebuilding so the delivered dependencies match the pins."
    fi
fi

# --- Microsoft.Z3 package ---------------------------------------------------------------
# nuget.org s'arrête à Microsoft.Z3 4.12.2 : les versions suivantes ne sont publiées
# que sur GitHub. Le fork les attend dans son dossier _z3-feed (voir son NuGet.config),
# que remplit son scripts/Install-Z3Package.ps1. Même téléchargement et même contrôle
# ici, sans PowerShell ; version et empreinte se lisent dans ce script du fork.
sha256_of() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi \
        | cut -d' ' -f1 | tr 'a-f' 'A-F'
}
Z3_INSTALLER="$SUBMODULE_DIR/scripts/Install-Z3Package.ps1"
Z3_PACKAGE="$SUBMODULE_DIR/_z3-feed/Microsoft.Z3.$Z3_VERSION.nupkg"
if [[ -f "$Z3_INSTALLER" && ! -f "$Z3_PACKAGE" && ! -f "$Z3_MANAGED" ]]; then
    installer_version="$(sed -n "s/.*\$Version = '\([0-9.]*\)'.*/\1/p" "$Z3_INSTALLER" | head -1)"
    expected_hash="$(sed -n "s/.*\$ExpectedHash = '\([0-9A-Fa-f]*\)'.*/\1/p" "$Z3_INSTALLER" | head -1 | tr 'a-f' 'A-F')"
    if [[ "$installer_version" != "$Z3_VERSION" || -z "$expected_hash" ]]; then
        echo "ERROR: $Z3_INSTALLER gives no SHA-256 for Microsoft.Z3 $Z3_VERSION (version found: ${installer_version:-none})."
        exit 1
    fi
    package_url="https://github.com/Z3Prover/z3/releases/download/z3-$Z3_VERSION/Microsoft.Z3.$Z3_VERSION.nupkg"
    echo "Downloading $package_url"
    mkdir -p "$(dirname "$Z3_PACKAGE")"
    if ! curl -fsSL --retry 3 -o "$Z3_PACKAGE.download" "$package_url"; then
        rm -f "$Z3_PACKAGE.download"
        echo "ERROR: could not download $package_url"
        exit 1
    fi
    actual_hash="$(sha256_of "$Z3_PACKAGE.download")"
    if [[ "$actual_hash" != "$expected_hash" ]]; then
        rm -f "$Z3_PACKAGE.download"
        echo "ERROR: SHA-256 mismatch for Microsoft.Z3 $Z3_VERSION: expected $expected_hash, got $actual_hash."
        exit 1
    fi
    mv "$Z3_PACKAGE.download" "$Z3_PACKAGE"
fi

# --- build the wrapper csproj ----------------------------------------------------------
if commit_differs; then
    echo "WARNING: construction depuis le commit $ACTUAL_COMMIT, le depot attend $EXPECTED_COMMIT."
fi
echo "Building Z3.Linq wrapper ($CONFIGURATION)..."
if ! dotnet build "$CSPROJ" -c "$CONFIGURATION" --nologo; then
    echo "ERROR: dotnet build failed."
    exit 1
fi

BUILD_OUT="$SUBMODULE_DIR/solutions/Z3.Linq/bin/$CONFIGURATION"
BUILT_WRAPPER="$BUILD_OUT/net10.0/Z3.Linq.dll"
for tfm in net10.0 net8.0; do
    if [[ ! -f "$BUILD_OUT/$tfm/Z3.Linq.dll" ]]; then
        echo "ERROR: build succeeded but Z3.Linq.dll not found at $BUILD_OUT/$tfm"
        exit 1
    fi
done

# Sanity: confirm the fork feature (CollectionHandling) is in the built DLL.
if ! grep -qa "CollectionHandling" "$BUILT_WRAPPER"; then
    echo "WARNING: built Z3.Linq.dll lacks CollectionHandling — is the submodule at the fork commit?"
    echo "  Expected commit 096a6383 (MyIntelligenceAgency/Z3.Linq int[][] fork)."
else
    echo "  CollectionHandling present (fork feature OK)."
fi

# --- prepare .deploy/ ------------------------------------------------------------------
STAGE_DIR="$(mktemp -d "$SUBMODULE_DIR/.deploy-stage.XXXXXX")"

# 1. wrapper (two variants) + Windows native solver from local build output.
#    libz3.dll est suivi par le dépôt du fork : la garder sur tous les systèmes.
mkdir "$STAGE_DIR/net8.0"
cp "$BUILT_WRAPPER" "$STAGE_DIR/"
cp "$BUILD_OUT/net8.0/Z3.Linq.dll" "$STAGE_DIR/net8.0/"
cp "$BUILD_OUT/net8.0/libz3.dll" "$STAGE_DIR/"

# 2. managed dependencies from the NuGet package cache.
#    dotnet build of a library does not copy managed deps into bin/ (resolved at
#    runtime via deps.json), but #r path-loads in a notebook need them on disk.
#    The versions come from the solution's pins (see above).
if [[ ! -d "$NUGET_ROOT" ]]; then
    echo "ERROR: NuGet package cache not found at $NUGET_ROOT"
    echo "  (run the build once to restore packages, or set NUGET_PACKAGES)"
    exit 1
fi

# Les chemins se parcourent tels quels : pas de separateur ':' arbitraire,
# qui couperait un chemin Windows au deux-points du lecteur (C:).
for src in "$Z3_MANAGED" "$EXPR_UTILS"; do
    name="$(basename "$src")"
    if [[ -f "$src" ]]; then
        cp "$src" "$STAGE_DIR/$name"
    else
        echo "ERROR: dependency not found in NuGet cache: $src"
        echo "  Run: dotnet restore $CSPROJ  (then re-run this script)"
        exit 1
    fi
done

# 3. bibliothèque native de Linux ou de macOS.
if [[ "$NATIVE_LIB" != "libz3.dll" ]]; then
    fetch_native "$STAGE_DIR/$NATIVE_LIB"
fi

# --- verify ----------------------------------------------------------------------------
echo ""
echo "=== .deploy/ contents ==="
for d in "${managed_dlls[@]}" "$NATIVE_LIB"; do
    if [[ -s "$STAGE_DIR/$d" ]]; then
        size=$(( $(stat -f%z "$STAGE_DIR/$d" 2>/dev/null || stat -c%s "$STAGE_DIR/$d" 2>/dev/null) / 1024 ))
        printf "  %-22s %6d KB\n" "$d" "$size"
    else
        echo "FAILED: missing $d"; exit 1
    fi
done

# Publier le répertoire vérifié ; conserver le précédent si le remplacement échoue.
BACKUP_DIR=""
if [[ -e "$DEPLOY_DIR" ]]; then
    BACKUP_DIR="$(mktemp -d "$SUBMODULE_DIR/.deploy-backup.XXXXXX")"
    rmdir "$BACKUP_DIR"
    mv "$DEPLOY_DIR" "$BACKUP_DIR"
fi
if ! mv "$STAGE_DIR" "$DEPLOY_DIR"; then
    if [[ -n "$BACKUP_DIR" ]]; then
        mv "$BACKUP_DIR" "$DEPLOY_DIR" || echo "ERROR: restore previous deployment from $BACKUP_DIR"
    fi
    echo "ERROR: could not publish deployment."
    exit 1
fi
STAGE_DIR=""
[[ -z "$BACKUP_DIR" ]] || rm -rf "$BACKUP_DIR"

echo ""
echo "=== Z3.Linq fork build complete ==="
echo ".deploy/ ready at: $DEPLOY_DIR"
echo ""
echo "Notebook cell 1 should now resolve:"
echo '  #r "../Z3.Linq/.deploy/Microsoft.Z3.dll"'
echo '  #r "../Z3.Linq/.deploy/Z3.Linq.dll"'
echo '  #r "../Z3.Linq/.deploy/ExpressionUtils.dll"'
exit 0
