#!/usr/bin/env bash
# =============================================================================
# Nettoie les workspaces des ateliers Claude Code (Linux / macOS).
# Compagnon de clean-workspaces.ps1 (même comportement, sans pwsh).
#
# Usage: ./Scripts/clean-workspaces.sh [--user-name NOM] [--force] [--list]
#   --user-name NOM  Supprime ce seul workspace (défaut : tous)
#   --force          Supprime sans demander de confirmation
#   --list           Liste les workspaces sans rien supprimer
#   --help           Affiche cette aide
#
# Compatible bash 3.2.
# =============================================================================

set -euo pipefail

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ATELIERS_ROOT="$(dirname -- "$SCRIPT_DIR")"
WORKSPACES_DIR="$ATELIERS_ROOT/workspaces"

usage() { sed -n '3,12s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"; }
die() { echo "Erreur: $*" >&2; exit 1; }

USER_NAME=""
HAS_USER=0
FORCE=0
LIST=0
while [ $# -gt 0 ]; do
    case "$1" in
        --user-name) [ $# -ge 2 ] || die "--user-name attend une valeur."; USER_NAME="$2"; HAS_USER=1; shift 2 ;;
        --force)     FORCE=1; shift ;;
        --list)      LIST=1; shift ;;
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

# Taille cumulée des fichiers non cachés
folder_size() {
    local bytes
    bytes="$(cd -- "$1" && find . -name '.?*' -prune -o -type f -exec cat {} + | wc -c)"
    LC_ALL=C awk -v s="$bytes" 'BEGIN {
        s += 0
        if (s > 1073741824)   printf "%.2f GB", s / 1073741824
        else if (s > 1048576) printf "%.2f MB", s / 1048576
        else if (s > 1024)    printf "%.2f KB", s / 1024
        else                  printf "%d bytes", s
    }'
}

# Date de création (stat GNU puis BSD) ; date de modification si GNU ne la connaît pas
folder_date() {
    local d
    if d="$(stat -c '%w' "$1" 2>/dev/null)"; then
        if [ "$d" = "-" ]; then d="$(stat -c '%y' "$1")"; fi
        echo "${d:0:16}"
    else
        stat -f '%SB' -t '%Y-%m-%d %H:%M' "$1"
    fi
}

ask() {
    printf '%s: ' "$1"
    REPLY=""
    read -r REPLY || true
}

if [ ! -d "$WORKSPACES_DIR" ]; then
    echo "Aucun workspace trouve. Le dossier n'existe pas."
    exit 0
fi

WORKSPACES=()
for ws in "$WORKSPACES_DIR"/*; do
    if [ -d "$ws" ]; then WORKSPACES+=("$ws"); fi
done

if [ "${#WORKSPACES[@]}" -eq 0 ]; then
    echo "Aucun workspace a nettoyer."
    exit 0
fi

if [ "$LIST" -eq 1 ]; then
    printf '\n=== Workspaces existants ===\n'
    printf 'Emplacement: %s\n\n' "$WORKSPACES_DIR"
    for ws in "${WORKSPACES[@]}"; do
        basename -- "$ws"
        echo "  Cree le: $(folder_date "$ws")"
        echo "  Taille: $(folder_size "$ws")"
    done
    printf '\nTotal: %s workspace(s)\n' "${#WORKSPACES[@]}"
    exit 0
fi

if [ "$HAS_USER" -eq 1 ]; then
    USER_WORKSPACE="$WORKSPACES_DIR/$USER_NAME"
    if [ ! -d "$USER_WORKSPACE" ]; then
        echo "Workspace non trouve pour l'utilisateur: $USER_NAME"
        exit 1
    fi
    size="$(folder_size "$USER_WORKSPACE")"
    if [ "$FORCE" -eq 0 ]; then
        printf '\nWorkspace a supprimer: %s (%s)\n' "$USER_NAME" "$size"
        ask "Confirmer la suppression? (O/N)"
        case "$REPLY" in
            [OoYy]*) ;;
            *) echo "Operation annulee."; exit 0 ;;
        esac
    fi
    echo "Suppression du workspace: $USER_NAME..."
    rm -rf -- "${WORKSPACES_DIR:?}/${USER_NAME:?}"
    echo "Workspace supprime avec succes."
    exit 0
fi

printf '\n=== Nettoyage des workspaces ===\n'
echo "Workspaces trouves: ${#WORKSPACES[@]}"
for ws in "${WORKSPACES[@]}"; do
    echo "  - $(basename -- "$ws") ($(folder_size "$ws"))"
done

if [ "$FORCE" -eq 0 ]; then
    printf '\nATTENTION: Cette operation va supprimer TOUS les workspaces!\n'
    ask "Etes-vous sur de vouloir continuer? (O/N)"
    case "$REPLY" in
        [OoYy]*) ;;
        *) echo "Operation annulee."; exit 0 ;;
    esac
    # Double confirmation pour la suppression totale (insensible à la casse)
    ask "Tapez 'SUPPRIMER' pour confirmer"
    if [ "$(printf '%s' "$REPLY" | tr '[:lower:]' '[:upper:]')" != "SUPPRIMER" ]; then
        echo "Operation annulee."
        exit 0
    fi
fi

deleted=0
for ws in "${WORKSPACES[@]}"; do
    name="$(basename -- "$ws")"
    echo "Suppression: $name..."
    if rm -rf -- "${WORKSPACES_DIR:?}/${name:?}"; then
        deleted=$((deleted + 1))
    else
        echo "Erreur lors de la suppression de $name"
    fi
done

printf '\n=== Nettoyage termine ===\n'
echo "Workspaces supprimes: $deleted / ${#WORKSPACES[@]}"
