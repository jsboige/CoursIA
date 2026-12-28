#!/usr/bin/env bash
# =============================================================================
# Prépare les workspaces des ateliers Claude Code (Linux / macOS).
# Compagnon de prepare-workspaces.ps1 (même comportement, sans pwsh).
#
# Usage: ./Scripts/prepare-workspaces.sh --user-name NOM [--workshop ATELIER] [--force]
#   --user-name NOM     Nom de l'utilisateur (obligatoire)
#   --workshop ATELIER  Un seul atelier, par exemple 01-decouverte (défaut : tous)
#   --force             Écrase le workspace existant sans confirmation
#   --help              Affiche cette aide
#
# Compatible bash 3.2.
# =============================================================================

set -euo pipefail

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ATELIERS_ROOT="$(dirname -- "$SCRIPT_DIR")"
WORKSPACES_DIR="$ATELIERS_ROOT/workspaces"

WORKSHOPS=(
    "01-decouverte"
    "02-orchestration-taches"
    "03-assistant-developpeur"
    "04-creation-code"
    "05-automatisation-avancee"
)

usage() { sed -n '3,12s/^# \{0,1\}//p' "${BASH_SOURCE[0]}"; }
die() { echo "Erreur: $*" >&2; exit 1; }

USER_NAME=""
WORKSHOP=""
FORCE=0
while [ $# -gt 0 ]; do
    case "$1" in
        --user-name) [ $# -ge 2 ] || die "--user-name attend une valeur."; USER_NAME="$2"; shift 2 ;;
        --workshop)  [ $# -ge 2 ] || die "--workshop attend une valeur."; WORKSHOP="$2"; shift 2 ;;
        --force)     FORCE=1; shift ;;
        --help|-h)   usage; exit 0 ;;
        *)           die "Argument inconnu: $1 (voir --help)." ;;
    esac
done

# Le script supprime le dossier de ce nom : refuser tout ce qui sort de workspaces/
case "$USER_NAME" in
    "")   die "Le nom d'utilisateur est obligatoire (--user-name)." ;;
    .|..) die "Le nom d'utilisateur '$USER_NAME' est invalide." ;;
    *\\*|*/*|*:*|*\**|*\?*|*\"*|*\<*|*\>*|*\|*)
          die "Le nom d'utilisateur contient des caracteres invalides." ;;
esac

# Copie les ressources d'un atelier ; retourne 1 si l'atelier n'existe pas
copy_workshop_resources() {
    local name="$1" destination="$2"
    local source="$ATELIERS_ROOT/$name"
    local dest="$destination/$name"
    local demo demo_name demo_dest

    if [ ! -e "$source" ]; then
        echo "Atelier non trouve: $name"
        return 1
    fi
    mkdir -p "$dest"

    if [ -f "$source/README.md" ]; then cp "$source/README.md" "$dest/"; fi
    if [ -f "$source/taches-demo.md" ]; then cp "$source/taches-demo.md" "$dest/"; fi

    for demo in "$source"/demo-*; do
        [ -d "$demo" ] || continue
        demo_name="$(basename -- "$demo")"
        demo_dest="$dest/$demo_name"
        mkdir -p "$demo_dest"
        if [ -f "$demo/README.md" ]; then cp "$demo/README.md" "$demo_dest/"; fi
        if [ -e "$demo/ressources" ]; then cp -R "$demo/ressources" "$demo_dest/"; fi
        # Dossier de travail de l'utilisateur
        mkdir -p "$demo_dest/travail"
        echo "  - $demo_name"
    done
    return 0
}

mkdir -p "$WORKSPACES_DIR"
USER_WORKSPACE="$WORKSPACES_DIR/$USER_NAME"

if [ -e "$USER_WORKSPACE" ]; then
    if [ "$FORCE" -eq 0 ]; then
        printf '%s: ' "Le workspace pour '$USER_NAME' existe deja. Voulez-vous l'ecraser? (O/N)"
        response=""
        read -r response || true
        case "$response" in
            [OoYy]*) ;;
            *) echo "Operation annulee."; exit 0 ;;
        esac
    fi
    rm -rf -- "${WORKSPACES_DIR:?}/${USER_NAME:?}"
fi

mkdir -p "$USER_WORKSPACE"

printf '\n=== Preparation du workspace Claude Code ===\n'
echo "Utilisateur: $USER_NAME"
printf 'Destination: %s\n\n' "$USER_WORKSPACE"

if [ -n "$WORKSHOP" ]; then
    TO_PREPARE=("$WORKSHOP")
else
    TO_PREPARE=("${WORKSHOPS[@]}")
fi

success=0
for ws in "${TO_PREPARE[@]}"; do
    echo "Preparation de l'atelier: $ws"
    if copy_workshop_resources "$ws" "$USER_WORKSPACE"; then
        success=$((success + 1))
    fi
done

# Liste des ateliers au format exact de la version PowerShell
# (chaque élément finit par un saut de ligne, les éléments sont séparés par une espace)
liste=""
for ws in "${TO_PREPARE[@]}"; do
    if [ -n "$liste" ]; then liste="$liste "; fi
    liste="$liste- $ws"$'\n'
done

# Pas de saut de ligne final, comme la version PowerShell.
# read et non $(cat <<FIN) : bash 3.2 bute sur les apostrophes du texte.
IFS= read -r -d '' claude_md <<FIN || true
# Workspace Claude Code - $USER_NAME

## Informations

- Utilisateur: $USER_NAME
- Date de creation: $(date '+%Y-%m-%d %H:%M')

## Structure

Ce workspace contient les ateliers Claude Code suivants:

$liste

## Instructions

1. Ouvrez ce dossier dans VS Code
2. Suivez les instructions de chaque atelier dans l'ordre
3. Utilisez le dossier 'travail' de chaque demo pour vos exercices

## Notes personnelles

[Ajoutez vos notes ici pendant la formation]
FIN
printf '%s' "${claude_md%$'\n'}" > "$USER_WORKSPACE/CLAUDE.md"

IFS= read -r -d '' gitignore <<'FIN' || true
# Fichiers temporaires
*.tmp
*.temp
*.log

# Environnements Python
venv/
.venv/
__pycache__/
*.pyc

# IDE
.vscode/
.idea/

# Secrets
.env
.env.local
.claude/settings.local.json
FIN
printf '%s' "${gitignore%$'\n'}" > "$USER_WORKSPACE/.gitignore"

printf '\n=== Preparation terminee ===\n'
echo "Ateliers prepares: $success / ${#TO_PREPARE[@]}"
echo "Workspace: $USER_WORKSPACE"
printf '\nPour commencer, ouvrez ce dossier dans VS Code:\n'
echo "  code \"$USER_WORKSPACE\""
