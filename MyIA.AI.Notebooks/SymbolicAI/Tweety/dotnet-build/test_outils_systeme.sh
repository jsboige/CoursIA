#!/usr/bin/env bash
# Vérifie outils_systeme.sh sans télécharger ni compiler quoi que ce soit.
set -euo pipefail

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# shellcheck source=outils_systeme.sh
source "$SCRIPT_DIR/outils_systeme.sh"

TEMP_ROOT=$(mktemp -d)
trap 'rm -rf "$TEMP_ROOT"' EXIT

verifier() { # libellé, attendu, obtenu
    [ "$2" = "$3" ] || {
        printf 'ECHEC : %s\n  attendu : %s\n  obtenu  : %s\n' "$1" "$2" "$3" >&2
        exit 1
    }
}

fausse_commande() { # chemin, corps
    mkdir -p "$(dirname "$1")"
    printf '#!/bin/sh\n%s\n' "$2" > "$1"
    chmod +x "$1"
}

# --- Commande Python : le nom présent, et seulement s'il s'exécute ---
unset PYTHON
fausse_commande "$TEMP_ROOT/unix/python3" 'exit 0'
fausse_commande "$TEMP_ROOT/windows/python3" 'exit 9'
fausse_commande "$TEMP_ROOT/windows/python" 'exit 0'
mkdir -p "$TEMP_ROOT/vide"
verifier 'python3 seul (Linux, macOS)' python3 \
    "$(PATH="$TEMP_ROOT/unix"; coursia_resolve_python)"
verifier 'python3 inerte, python valide (Windows)' python \
    "$(PATH="$TEMP_ROOT/windows"; coursia_resolve_python)"
verifier 'variable PYTHON prioritaire' "$TEMP_ROOT/windows/python" \
    "$(PATH="$TEMP_ROOT/unix"; PYTHON="$TEMP_ROOT/windows/python"; coursia_resolve_python)"
if (PATH="$TEMP_ROOT/vide"; coursia_resolve_python) >/dev/null 2>&1; then
    printf 'ECHEC : absence de Python acceptée\n' >&2
    exit 1
fi

# --- Séparateur de classpath : celui du JDK, pas celui du shell ---
fausse_commande "$TEMP_ROOT/jdk-windows/bin/javac.exe" 'exit 0'
fausse_commande "$TEMP_ROOT/jdk-unix/bin/javac" 'exit 0'
verifier 'JDK Windows' ';' "$(coursia_classpath_separator "$TEMP_ROOT/jdk-windows")"
verifier 'JDK Linux ou macOS' ':' "$(coursia_classpath_separator "$TEMP_ROOT/jdk-unix")"

# --- Chemin natif : inchangé hors de Git Bash ---
fausse_commande "$TEMP_ROOT/gitbash/cygpath" "printf 'C:\\\\lib\\\\a.jar'"
verifier 'sans cygpath' '/lib/a b.jar' "$(PATH="$TEMP_ROOT/vide"; coursia_native_path '/lib/a b.jar')"
verifier 'avec cygpath' 'C:\lib\a.jar' "$(PATH="$TEMP_ROOT/gitbash"; coursia_native_path /lib/a.jar)"

# --- Dossier du cache IKVM : TMP sous Git Bash, TMPDIR ailleurs ---
verifier 'cache hors de Git Bash' /tmp/ikvm/cache/1 \
    "$(PATH="$TEMP_ROOT/vide"; unset TMPDIR; coursia_ikvm_cache)"
verifier 'cache avec TMPDIR (macOS)' /var/x/ikvm/cache/1 \
    "$(PATH="$TEMP_ROOT/vide"; TMPDIR=/var/x; coursia_ikvm_cache)"
verifier 'cache sous Git Bash' /c/tmp/ikvm/cache/1 \
    "$(PATH="$TEMP_ROOT/gitbash"; TMP=/c/tmp; coursia_ikvm_cache)"

# --- Modification sur place, dont les deux formes d'insertion des recettes ---
printf 'import a;\nfin\n' > "$TEMP_ROOT/A.java"
coursia_sed_sur_place 's/^import a;$/&\
import b;/' "$TEMP_ROOT/A.java"
coursia_sed_sur_place '1s|^|// en-tete\
|' "$TEMP_ROOT/A.java"
verifier 'insertions par sed' '// en-tete
import a;
import b;
fin' "$(cat "$TEMP_ROOT/A.java")"

# --- Les recettes passent par ces fonctions ---
for motif in 'sed -i' '^[[:space:]]*TMPDIR=' '^[[:space:]]*python ' 'cygpath' '\$CP;'; do
    if grep -n -e "$motif" "$SCRIPT_DIR"/rebuild-*.sh; then
        printf 'ECHEC : « %s » employé directement dans une recette\n' "$motif" >&2
        exit 1
    fi
done

printf 'OK : commande Python, classpath, chemins, cache IKVM, sed et recettes\n'
