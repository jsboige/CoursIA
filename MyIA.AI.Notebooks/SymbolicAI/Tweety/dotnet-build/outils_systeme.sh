#!/usr/bin/env bash
# Différences entre systèmes, communes aux recettes rebuild-*.sh de ce dossier.
#
# Les recettes tournent sous Git Bash (Windows), GNU/Linux et macOS. Quatre
# choses y diffèrent : le nom de la commande Python, le séparateur de classpath
# attendu par javac, la notation des chemins et l'option -i de sed.

# Les recettes 5shades, 7a, causal et dialogues emploient des tableaux
# associatifs ; le bash livré avec macOS est une version 3.2 qui les refuse.
coursia_exiger_bash4() {
    if [ "${BASH_VERSINFO[0]}" -lt 4 ]; then
        printf 'bash 4 ou plus est requis (version actuelle : %s). Sous macOS : brew install bash\n' \
            "$BASH_VERSION" >&2
        return 1
    fi
}

# Nom d'une commande Python 3 qui s'exécute vraiment : Ubuntu et macOS ne
# fournissent que « python3 », Windows que « python » (son « python3 » peut être
# un raccourci vers le magasin d'applications, qui ne lance rien).
coursia_resolve_python() {
    local candidat

    for candidat in ${PYTHON:+"$PYTHON"} python3 python; do
        if "$candidat" -c 'import sys; sys.exit(sys.version_info[0] != 3)' >/dev/null 2>&1; then
            printf '%s\n' "$candidat"
            return 0
        fi
    done
    printf 'Python 3 introuvable : installez-le ou renseignez la variable PYTHON.\n' >&2
    return 1
}

# Séparateur de classpath du JDK retenu : « ; » pour un JDK Windows, « : » sinon.
coursia_classpath_separator() {
    if [ -x "$1/bin/javac.exe" ]; then
        printf ';\n'
    else
        printf ':\n'
    fi
}

# Chemin lisible par un programme natif (Python) : converti sous Git Bash seulement.
coursia_native_path() {
    if command -v cygpath >/dev/null 2>&1; then
        cygpath -w "$1"
    else
        printf '%s\n' "$1"
    fi
}

# Modification sur place : « sed -i » ne s'écrit pas pareil pour GNU et pour BSD (macOS).
coursia_sed_sur_place() {
    local expression=$1 fichier=$2

    sed "$expression" "$fichier" > "$fichier.tmp" && mv "$fichier.tmp" "$fichier"
}

# Cache MSBuild d'IKVM, sous le dossier temporaire que .NET utilise sur ce système.
coursia_ikvm_cache() {
    if command -v cygpath >/dev/null 2>&1; then
        printf '%s/ikvm/cache/1\n' "${TMP:-/tmp}"
    else
        printf '%s/ikvm/cache/1\n' "${TMPDIR:-/tmp}"
    fi
}
