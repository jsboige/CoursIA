#!/usr/bin/env bash
# =============================================================================
# Prépare les workspaces des ateliers Roo Code (Linux / macOS).
# Compagnon de prepare-workspaces.ps1 (même comportement, sans pwsh).
#
# Usage: ./Scripts/prepare-workspaces.sh --user-name NOM [--workshop ATELIER]
#   --user-name NOM     Nom de l'utilisateur (obligatoire)
#   --workshop ATELIER  Un seul atelier, par exemple 01-decouverte (défaut : tous)
#   --help              Affiche cette aide
#
# Relancer le script remplace les dossiers d'atelier déjà préparés, sans confirmation.
# Compatible bash 3.2.
# =============================================================================

set -euo pipefail

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
BASE_DEMOS="$(dirname -- "$SCRIPT_DIR")"
WORKSPACES_BASE="$BASE_DEMOS/workspaces"

usage() { sed -n '3,12s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"; }
die() { echo "Erreur: $*" >&2; exit 1; }

USER_NAME=""
WORKSHOP=""
while [ $# -gt 0 ]; do
    case "$1" in
        --user-name) [ $# -ge 2 ] || die "--user-name attend une valeur."; USER_NAME="$2"; shift 2 ;;
        --workshop)  [ $# -ge 2 ] || die "--workshop attend une valeur."; WORKSHOP="$2"; shift 2 ;;
        --help|-h)   usage; exit 0 ;;
        *)           die "Argument inconnu: $1 (voir --help)." ;;
    esac
done

# Le script supprime des dossiers sous ce nom : refuser tout ce qui sort de workspaces/
case "$USER_NAME" in
    "")   die "Le nom d'utilisateur est obligatoire (--user-name)." ;;
    .|..) die "Le nom d'utilisateur '$USER_NAME' est invalide." ;;
    *\\*|*/*|*:*|*\**|*\?*|*\"*|*\<*|*\>*|*\|*)
          die "Le nom d'utilisateur contient des caracteres invalides." ;;
esac

USER_WORKSPACE="$WORKSPACES_BASE/$USER_NAME"

# Comparaisons insensibles à la casse, comme PowerShell
shopt -s nocasematch

# Supprime un dossier d'atelier du workspace de l'utilisateur
remove_from_workspace() {
    rm -rf -- "${WORKSPACES_BASE:?}/${USER_NAME:?}/${1:?}"
}

echo "Préparation de l'environnement de travail pour l'utilisateur: $USER_NAME"

if [ ! -e "$USER_WORKSPACE" ]; then
    mkdir -p "$USER_WORKSPACE"
    echo "Répertoire utilisateur créé : $USER_WORKSPACE"
elif [ -n "$WORKSHOP" ]; then
    echo "AVERTISSEMENT: Le répertoire utilisateur $USER_WORKSPACE existe déjà. L'atelier '$WORKSHOP' existant sera écrasé." >&2
    for dir in "$USER_WORKSPACE"/*; do
        [ -d "$dir" ] || continue
        name="$(basename -- "$dir")"
        if [[ "$name" == *$WORKSHOP* ]]; then
            remove_from_workspace "$name"
            echo "Contenu existant de l'atelier $name supprimé dans $USER_WORKSPACE."
        fi
    done
else
    echo "AVERTISSEMENT: Le répertoire utilisateur $USER_WORKSPACE existe déjà. Les workspaces des démos existants seront écrasés." >&2
    for dir in "$USER_WORKSPACE"/*; do
        [ -d "$dir" ] || continue
        name="$(basename -- "$dir")"
        if [[ "$name" == 0*-* || "$name" == demo-* ]]; then
            remove_from_workspace "$name"
            echo "Contenu existant de la démo $name supprimé dans $USER_WORKSPACE."
        fi
    done
fi

if [ -n "$WORKSHOP" ]; then
    echo "Recherche de l'atelier spécifique : $WORKSHOP"
else
    echo "Recherche de tous les ateliers"
fi

# Dossiers 0X-* et demo-* (hors dossiers cachés et hors workspaces/)
while IFS= read -r -d '' rel; do
    rel="${rel#./}"
    name="${rel##*/}"
    [[ "$name" == [0-9][0-9]-* || "$name" == demo-* ]] || continue
    [[ "/$rel" != *workspaces* ]] || continue
    if [ -n "$WORKSHOP" ]; then
        [[ "/$rel" == *$WORKSHOP* ]] || continue
    fi

    for item in "$BASE_DEMOS/$rel"/*; do
        [ -e "$item" ] || continue
        item_name="${item##*/}"
        [[ "$item_name" == README.md || "$item_name" == docs || "$item_name" == ressources ]] || continue

        destination="$USER_WORKSPACE/$rel"
        mkdir -p "$destination"
        echo "Copie de $item_name vers $destination/$item_name"
        if [ -d "$item" ]; then
            mkdir -p "$destination/$item_name"
            cp -R "$item/." "$destination/$item_name/"
        else
            cp "$item" "$destination/$item_name"
        fi
    done
done < <(cd -- "$BASE_DEMOS" && find . -name '.?*' -prune -o -type d -print0)

if [ -n "$WORKSHOP" ]; then
    echo "Préparation de l'atelier '$WORKSHOP' terminée pour $USER_NAME."
else
    echo "Préparation de tous les workspaces terminée pour $USER_NAME."
fi
