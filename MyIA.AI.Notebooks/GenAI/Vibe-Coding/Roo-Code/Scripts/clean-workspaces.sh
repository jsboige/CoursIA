#!/usr/bin/env bash
# =============================================================================
# Nettoie les workspaces des ateliers Roo Code (Linux / macOS).
# Compagnon de clean-workspaces.ps1 (même comportement, sans pwsh).
#
# Usage: ./Scripts/clean-workspaces.sh [--user-name NOM] [--workshop ATELIER]
#   --user-name NOM     Supprime ce workspace, sans confirmation (défaut : tous, avec confirmation)
#   --workshop ATELIER  Avec --user-name : nettoie ce seul dossier du workspace.
#                       Ses fichiers générés (.html, .css, .js, .json, .txt, .log) et
#                       tous ses sous-dossiers sauf docs/ et ressources/ sont supprimés.
#   --help              Affiche cette aide
#
# Compatible bash 3.2.
# =============================================================================

set -euo pipefail

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
BASE_DEMOS="$(dirname -- "$SCRIPT_DIR")"
WORKSPACES_BASE="$BASE_DEMOS/workspaces"

usage() { sed -n '3,13s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"; }
die() { echo "Erreur: $*" >&2; exit 1; }

USER_NAME=""
HAS_USER=0
WORKSHOP=""
HAS_WORKSHOP=0
while [ $# -gt 0 ]; do
    case "$1" in
        --user-name) [ $# -ge 2 ] || die "--user-name attend une valeur."; USER_NAME="$2"; HAS_USER=1; shift 2 ;;
        --workshop)  [ $# -ge 2 ] || die "--workshop attend une valeur."; WORKSHOP="$2"; HAS_WORKSHOP=1; shift 2 ;;
        --help|-h)   usage; exit 0 ;;
        *)           die "Argument inconnu: $1 (voir --help)." ;;
    esac
done

# Un nom vide ne doit jamais retomber sur la suppression de tous les workspaces
if [ "$HAS_USER" -eq 1 ]; then
    case "$USER_NAME" in
        "")   die "Le nom d'utilisateur est vide." ;;
        .|..) die "Le nom d'utilisateur '$USER_NAME' est invalide." ;;
        *\\*|*/*|*:*|*\**|*\?*|*\"*|*\<*|*\>*|*\|*)
              die "Le nom d'utilisateur contient des caracteres invalides." ;;
    esac
fi
# L'atelier peut être un chemin (01-decouverte/demo-2-vision), mais reste dans le workspace
if [ "$HAS_WORKSHOP" -eq 1 ]; then
    case "/$WORKSHOP/" in
        //*|*/./*|*/../*) die "Le nom d'atelier '$WORKSHOP' est invalide." ;;
    esac
fi

list_content() {
    find "$1" -mindepth 1 -name '.?*' -prune -o -mindepth 1 -print | sed 's/^/  - /'
}

if [ "$HAS_USER" -eq 1 ]; then
    USER_PATH="$WORKSPACES_BASE/$USER_NAME"
    if [ "$HAS_WORKSHOP" -eq 1 ]; then
        WORKSHOP_PATH="$USER_PATH/$WORKSHOP"
        if [ ! -d "$WORKSHOP_PATH" ]; then
            echo "AVERTISSEMENT: L'atelier '$WORKSHOP' n'existe pas : $WORKSHOP_PATH" >&2
            exit 0
        fi
        echo "Nettoyage de l'atelier '$WORKSHOP' pour l'utilisateur '$USER_NAME'"
        echo "Contenu avant nettoyage :"
        list_content "$WORKSHOP_PATH"

        # Fichiers générés
        shopt -s nocasematch
        for file in "$WORKSHOP_PATH"/*; do
            [ -f "$file" ] || continue
            name="${file##*/}"
            case "$name" in
                *.html|*.css|*.js|*.json|*.txt|*.log)
                    echo "Suppression de : $name"
                    rm -f -- "${WORKSHOP_PATH:?}/${name:?}"
                    echo "  -> Supprimé avec succès" ;;
            esac
        done

        # Dossiers générés (sauf docs/ et ressources/)
        for folder in "$WORKSHOP_PATH"/*; do
            [ -d "$folder" ] || continue
            name="${folder##*/}"
            case "$name" in
                docs|ressources) ;;
                *)
                    echo "Suppression du dossier : $name"
                    rm -rf -- "${WORKSHOP_PATH:?}/${name:?}"
                    echo "  -> Dossier supprimé avec succès" ;;
            esac
        done

        for sub in docs ressources; do
            if [ -f "$WORKSHOP_PATH/$sub/desktop.ini" ]; then
                echo "Suppression de desktop.ini dans $sub"
                rm -f -- "${WORKSHOP_PATH:?}/${sub:?}/desktop.ini"
                echo "  -> desktop.ini supprimé"
            fi
        done

        echo "Contenu après nettoyage :"
        list_content "$WORKSHOP_PATH"
        echo "Nettoyage de l'atelier '$WORKSHOP' terminé."
    elif [ -d "$USER_PATH" ]; then
        echo "Suppression du workspace utilisateur : $USER_NAME"
        rm -rf -- "${WORKSPACES_BASE:?}/${USER_NAME:?}"
        echo "Workspace supprimé."
    else
        echo "AVERTISSEMENT: Le workspace n'existe pas : $USER_PATH" >&2
    fi
else
    echo "ATTENTION: Suppression de TOUS les workspaces sous $WORKSPACES_BASE."
    printf '%s: ' "Confirmez-vous ? (oui/non)"
    confirm=""
    read -r confirm || true
    shopt -s nocasematch
    if [[ "$confirm" == "oui" ]]; then
        echo "Suppression de tous les workspaces..."
        for ws in "$WORKSPACES_BASE"/*; do
            [ -d "$ws" ] || continue
            name="${ws##*/}"
            echo "Suppression du répertoire $name"
            rm -rf -- "${WORKSPACES_BASE:?}/${name:?}"
        done
        echo "Tous les workspaces supprimés."
    else
        echo "Opération annulée."
    fi
fi
