#!/bin/bash
#
# Organisateur de Fichiers - Script Bash pour organiser vos fichiers
#
# Description:
#   Ce script vous aide à organiser vos fichiers (photos, documents, etc.) en les triant
#   selon différents critères (date, type, nom) et en les déplaçant dans des dossiers appropriés.
#   Il peut également générer un rapport des opérations effectuées.
#
# Auteur: Roo Code Assistant
# Date: Mai 2025
# Version: 2.0
#
# Utilisation:
#   ./exemple-script.sh -s "/chemin/source" -d "/chemin/destination" -c "date" -r true -m false
#
# Options:
#   -s, --source         Dossier source contenant les fichiers à organiser
#   -d, --destination    Dossier destination où organiser les fichiers
#   -c, --critere        Critère d'organisation: date, type, nom (défaut: date)
#   -r, --rapport        Générer un rapport: true ou false (défaut: true)
#   -m, --simulation     Mode simulation (ne déplace pas réellement les fichiers): true ou false (défaut: false)
#   -h, --help           Afficher cette aide

# Sortir en cas d'erreur
set -e

# Configuration par défaut
SOURCE_FOLDER=""
DESTINATION_FOLDER=""
ORGANISATION_CRITERE="date"
GENERER_RAPPORT=true
MODE_SIMULATION=false

# Obtenir le répertoire du script
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LOG_FILE="${SCRIPT_DIR}/OrganisationFichiers_$(date +"%Y%m%d_%H%M%S").log"
RAPPORT_FILE="${SCRIPT_DIR}/Rapport_Organisation_$(date +"%Y%m%d_%H%M%S").html"

# Couleurs pour la console
COLOR_RESET="\033[0m"
COLOR_INFO="\033[36m"    # Cyan
COLOR_SUCCESS="\033[32m" # Vert
COLOR_WARNING="\033[33m" # Jaune
COLOR_ERROR="\033[31m"   # Rouge

# Fonction pour afficher l'aide
show_help() {
    echo "Organisateur de Fichiers - Script Bash pour organiser vos fichiers"
    echo
    echo "Utilisation:"
    echo "  $0 -s \"/chemin/source\" -d \"/chemin/destination\" -c \"date\" -r true -m false"
    echo
    echo "Options:"
    echo "  -s, --source         Dossier source contenant les fichiers à organiser"
    echo "  -d, --destination    Dossier destination où organiser les fichiers"
    echo "  -c, --critere        Critère d'organisation: date, type, nom (défaut: date)"
    echo "  -r, --rapport        Générer un rapport: true ou false (défaut: true)"
    echo "  -m, --simulation     Mode simulation (ne déplace pas réellement les fichiers): true ou false (défaut: false)"
    echo "  -h, --help           Afficher cette aide"
    echo
    exit 0
}

# Fonction pour écrire dans le journal
write_log() {
    local message="$1"
    local level="${2:-INFO}"
    
    timestamp=$(date "+%Y-%m-%d %H:%M:%S")
    log_entry="[$timestamp] [$level] $message"
    
    # Afficher dans la console avec couleur, sur la sortie d'erreur : la sortie standard
    # des fonctions porte leur résultat, que l'appelant récupère par $(...)
    case "$level" in
        "INFO")
            echo -e "${COLOR_INFO}${log_entry}${COLOR_RESET}"
            ;;
        "SUCCESS")
            echo -e "${COLOR_SUCCESS}${log_entry}${COLOR_RESET}"
            ;;
        "WARNING")
            echo -e "${COLOR_WARNING}${log_entry}${COLOR_RESET}"
            ;;
        "ERROR")
            echo -e "${COLOR_ERROR}${log_entry}${COLOR_RESET}"
            ;;
        *)
            echo "$log_entry"
            ;;
    esac >&2
    
    # Écrire dans le fichier journal
    echo "$log_entry" >> "$LOG_FILE"
}

# Fonction pour demander un dossier à l'utilisateur (utilise zenity si disponible, sinon demande en ligne de commande)
get_folder_from_user() {
    local message="$1"
    local default_path="${2:-}"
    local selected_path=""
    
    if command -v zenity &> /dev/null; then
        # Interface graphique avec zenity
        selected_path=$(zenity --file-selection --directory --title="$message" --filename="$default_path" 2>/dev/null)
        if [ $? -ne 0 ]; then
            return 1
        fi
    elif command -v dialog &> /dev/null; then
        # Interface semi-graphique avec dialog
        tempfile=$(mktemp)
        dialog --title "$message" --dselect "$default_path" 20 70 2>"$tempfile" >/dev/tty
        if [ $? -ne 0 ]; then
            rm -f "$tempfile"
            return 1
        fi
        selected_path=$(cat "$tempfile")
        rm -f "$tempfile"
    else
        # Interface en ligne de commande
        echo "$message" >&2
        if [ -n "$default_path" ]; then
            echo "Appuyez sur Entrée pour utiliser: $default_path" >&2
        fi
        # (pas de « read -i » : le bash 3.2 de macOS ne le connaît pas)
        read -e -p "Chemin: " selected_path
        selected_path="${selected_path:-$default_path}"
        if [ -z "$selected_path" ]; then
            return 1
        fi
    fi
    
    echo "$selected_path"
    return 0
}

# Fonction pour vérifier et créer un répertoire
ensure_directory() {
    local dir_path="$1"
    
    if [ ! -d "$dir_path" ]; then
        write_log "Création du répertoire: $dir_path"
        if [ "$MODE_SIMULATION" = false ]; then
            mkdir -p "$dir_path"
        fi
        return 0
    else
        write_log "Le répertoire existe déjà: $dir_path"
        return 1
    fi
}

# Fonction pour obtenir l'extension d'un fichier sans le point
get_file_extension_without_dot() {
    local filename="$1"
    local extension="${filename##*.}"
    
    if [ "$extension" = "$filename" ]; then
        echo ""
    else
        echo "$extension" | tr '[:upper:]' '[:lower:]'
    fi
}

# Fonction pour obtenir le type de fichier à partir de l'extension
get_file_type() {
    local extension="$1"
    
    # Définir les extensions par type
    local image_extensions=("jpg" "jpeg" "png" "gif" "bmp" "tiff" "webp" "heic")
    local document_extensions=("pdf" "doc" "docx" "xls" "xlsx" "ppt" "pptx" "txt" "rtf" "odt")
    local video_extensions=("mp4" "avi" "mov" "wmv" "mkv" "flv" "webm")
    local audio_extensions=("mp3" "wav" "ogg" "flac" "aac" "wma")
    local archive_extensions=("zip" "rar" "7z" "tar" "gz")
    
    # Vérifier le type
    for ext in "${image_extensions[@]}"; do
        if [ "$extension" = "$ext" ]; then
            echo "Images"
            return
        fi
    done
    
    for ext in "${document_extensions[@]}"; do
        if [ "$extension" = "$ext" ]; then
            echo "Documents"
            return
        fi
    done
    
    for ext in "${video_extensions[@]}"; do
        if [ "$extension" = "$ext" ]; then
            echo "Videos"
            return
        fi
    done
    
    for ext in "${audio_extensions[@]}"; do
        if [ "$extension" = "$ext" ]; then
            echo "Audio"
            return
        fi
    done
    
    for ext in "${archive_extensions[@]}"; do
        if [ "$extension" = "$ext" ]; then
            echo "Archives"
            return
        fi
    done
    
    echo "Autres"
}

# Date de modification d'un fichier, au format de `date`. L'horodatage se lit par stat :
# sur les anciens macOS, `date -r` attend des secondes et non un fichier.
format_file_date() {
    local epoch
    if epoch=$(stat -c %Y "$1" 2>/dev/null); then
        date -d "@$epoch" "$2"                  # GNU (Linux, Git bash)
    else
        date -r "$(stat -f %m "$1")" "$2"       # BSD (macOS)
    fi
}

# Fonction pour organiser les fichiers
organize_files() {
    local source_path="$1"
    local destination_path="$2"
    local critere="$3"
    
    # Vérifier que les chemins existent
    if [ ! -d "$source_path" ]; then
        write_log "Le dossier source n'existe pas: $source_path" "ERROR"
        return 1
    fi
    
    ensure_directory "$destination_path"
    
    # Récupérer tous les fichiers du dossier source (y compris les sous-dossiers)
    local all_files=$(find "$source_path" -type f | sort)
    local total_files=$(printf '%s' "$all_files" | grep -c '')
    
    if [ "$total_files" -eq 0 ]; then
        write_log "Aucun fichier trouvé dans le dossier source." "WARNING"
        return 1
    fi
    
    write_log "Début de l'organisation de $total_files fichiers selon le critère: $critere"
    
    # Statistiques pour le rapport
    local processed_files=0
    local skipped_files=0
    
    # Fichier temporaire pour les statistiques : une ligne « rubrique<TAB>valeur » par
    # fichier, comptées par le rapport (le bash 3.2 de macOS n'a pas de tableaux associatifs)
    local stats_file=$(mktemp)
    
    # Traiter chaque fichier
    while IFS= read -r file; do
        local filename=$(basename "$file")
        local extension=$(get_file_extension_without_dot "$filename")
        local file_type=$(get_file_type "$extension")
        local file_date=$(format_file_date "$file" "+%Y-%m-%d")
        local year=$(format_file_date "$file" "+%Y")
        local month=$(format_file_date "$file" "+%m - %B")
        local first_letter=$(echo "${filename:0:1}" | tr '[:lower:]' '[:upper:]')
        
        # Déterminer le dossier de destination selon le critère
        local destination_subfolder=""
        
        case "$critere" in
            "date")
                destination_subfolder="$destination_path/$year/$month"
                
                # Mettre à jour les statistiques
                printf 'YEAR\t%s\nMONTH_%s\t%s\n' "$year" "$year" "$month" >> "$stats_file"
                ;;
            "type")
                destination_subfolder="$destination_path/$file_type"
                
                # Mettre à jour les statistiques
                printf 'TYPE\t%s\n' "$file_type" >> "$stats_file"
                ;;
            "nom")
                destination_subfolder="$destination_path/$first_letter"
                
                # Mettre à jour les statistiques
                printf 'NAME\t%s\n' "$first_letter" >> "$stats_file"
                ;;
        esac
        
        # Créer le dossier de destination s'il n'existe pas
        ensure_directory "$destination_subfolder"
        
        # Chemin complet du fichier de destination
        local destination_filepath="$destination_subfolder/$filename"
        
        # Vérifier si le fichier existe déjà à destination
        if [ -f "$destination_filepath" ]; then
            local filename_only="${filename%.*}"
            local new_filename="${filename_only} ($(date +%Y%m%d_%H%M%S)).$extension"
            destination_filepath="$destination_subfolder/$new_filename"
            write_log "Le fichier existe déjà, renommage en: $new_filename" "WARNING"
        fi
        
        # Copier le fichier
        write_log "Déplacement du fichier: $filename vers $destination_subfolder"
        if [ "$MODE_SIMULATION" = false ]; then
            if cp "$file" "$destination_filepath"; then
                processed_files=$((processed_files + 1))
            else
                write_log "Erreur lors du déplacement du fichier $filename" "ERROR"
                skipped_files=$((skipped_files + 1))
            fi
        else
            processed_files=$((processed_files + 1))
        fi
        
    done <<< "$all_files"
    
    write_log "Organisation terminée. $processed_files fichiers traités, $skipped_files fichiers ignorés." "SUCCESS"
    
    # Ajouter les totaux
    printf 'TOTAL_FILES\t%s\nPROCESSED_FILES\t%s\nSKIPPED_FILES\t%s\n' \
        "$total_files" "$processed_files" "$skipped_files" >> "$stats_file"
    
    echo "$stats_file"
    return 0
}

# Fonction pour lire les valeurs d'une rubrique du fichier de statistiques
stats_values() {
    awk -F'\t' -v rubrique="$2" '$1 == rubrique { print $2 }' "$1"
}

# Fonction pour compter les valeurs d'une rubrique : une ligne « nombre<TAB>valeur » par valeur
stats_counts() {
    stats_values "$1" "$2" | sort | uniq -c | sed -E $'s/^ *([0-9]+) /\\1\t/'
}

# Fonction pour calculer un pourcentage avec une décimale
percentage_of() {
    local tenths=$(( ($1 * 1000 + $2 / 2) / $2 ))
    echo "$((tenths / 10)).$((tenths % 10))"
}

# Fonction pour générer un rapport HTML
generate_report() {
    local stats_file="$1"
    local source_path="$2"
    local destination_path="$3"
    local critere="$4"
    
    local report_date=$(date "+%d/%m/%Y %H:%M:%S")
    
    # Lire les totaux
    local TOTAL_FILES=$(stats_values "$stats_file" "TOTAL_FILES")
    local PROCESSED_FILES=$(stats_values "$stats_file" "PROCESSED_FILES")
    local SKIPPED_FILES=$(stats_values "$stats_file" "SKIPPED_FILES")
    local count type year month letter percentage
    
    # Créer le contenu HTML
    cat > "$RAPPORT_FILE" << EOF
<!DOCTYPE html>
<html lang="fr">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Rapport d'Organisation de Fichiers</title>
    <style>
        body {
            font-family: Arial, sans-serif;
            line-height: 1.6;
            margin: 0;
            padding: 20px;
            color: #333;
        }
        h1, h2, h3 {
            color: #2c3e50;
        }
        .container {
            max-width: 1000px;
            margin: 0 auto;
            background: #f9f9f9;
            padding: 20px;
            border-radius: 5px;
            box-shadow: 0 0 10px rgba(0,0,0,0.1);
        }
        .summary {
            background: #e8f4fc;
            padding: 15px;
            border-radius: 5px;
            margin-bottom: 20px;
        }
        .success {
            color: #27ae60;
            font-weight: bold;
        }
        .warning {
            color: #f39c12;
            font-weight: bold;
        }
        table {
            width: 100%;
            border-collapse: collapse;
            margin-bottom: 20px;
        }
        th, td {
            padding: 10px;
            border: 1px solid #ddd;
            text-align: left;
        }
        th {
            background-color: #f2f2f2;
        }
        tr:nth-child(even) {
            background-color: #f9f9f9;
        }
        .chart {
            margin-top: 20px;
            margin-bottom: 40px;
        }
        .bar {
            height: 25px;
            background-color: #3498db;
            margin-bottom: 5px;
            border-radius: 3px;
        }
        .bar-label {
            display: flex;
            justify-content: space-between;
            margin-bottom: 15px;
        }
    </style>
</head>
<body>
    <div class="container">
        <h1>Rapport d'Organisation de Fichiers</h1>
        <p>Rapport généré le: $report_date</p>
        
        <div class="summary">
            <h2>Résumé</h2>
            <p>Dossier source: <strong>$source_path</strong></p>
            <p>Dossier destination: <strong>$destination_path</strong></p>
            <p>Critère d'organisation: <strong>$critere</strong></p>
            <p>Fichiers traités: <span class="success">$PROCESSED_FILES</span> sur $TOTAL_FILES</p>
            <p>Fichiers ignorés: <span class="warning">$SKIPPED_FILES</span></p>
        </div>
EOF
    
    # Ajouter les détails selon le critère
    case "$critere" in
        "type")
            cat >> "$RAPPORT_FILE" << EOF
        <h2>Organisation par Type de Fichier</h2>
        <table>
            <tr>
                <th>Type de Fichier</th>
                <th>Nombre de Fichiers</th>
            </tr>
EOF
            
            # Parcourir tous les types
            while IFS=$'\t' read -r count type; do
                percentage=$(percentage_of "$count" "$TOTAL_FILES")
                
                cat >> "$RAPPORT_FILE" << EOF
            <tr>
                <td>$type</td>
                <td>$count ($percentage%)</td>
            </tr>
EOF
            done < <(stats_counts "$stats_file" "TYPE")
            
            cat >> "$RAPPORT_FILE" << EOF
        </table>
        
        <div class="chart">
            <h3>Répartition graphique</h3>
EOF
            
            while IFS=$'\t' read -r count type; do
                percentage=$(percentage_of "$count" "$TOTAL_FILES")
                
                cat >> "$RAPPORT_FILE" << EOF
            <div class="bar-label">
                <span>$type</span>
                <span>$count ($percentage%)</span>
            </div>
            <div class="bar" style="width: ${percentage}%;"></div>
EOF
            done < <(stats_counts "$stats_file" "TYPE")
            
            cat >> "$RAPPORT_FILE" << EOF
        </div>
EOF
            ;;
            
        "date")
            cat >> "$RAPPORT_FILE" << EOF
        <h2>Organisation par Date</h2>
EOF
            
            # Parcourir toutes les années
            while IFS=$'\t' read -r count year; do
                cat >> "$RAPPORT_FILE" << EOF
        <h3>$year</h3>
        <table>
            <tr>
                <th>Mois</th>
                <th>Nombre de Fichiers</th>
            </tr>
EOF
                
                # Parcourir tous les mois de cette année
                while IFS=$'\t' read -r count month; do
                    cat >> "$RAPPORT_FILE" << EOF
            <tr>
                <td>$month</td>
                <td>$count</td>
            </tr>
EOF
                done < <(stats_counts "$stats_file" "MONTH_$year")
                
                cat >> "$RAPPORT_FILE" << EOF
        </table>
EOF
            done < <(stats_counts "$stats_file" "YEAR")
            ;;
            
        "nom")
            cat >> "$RAPPORT_FILE" << EOF
        <h2>Organisation par Nom</h2>
        <table>
            <tr>
                <th>Première Lettre</th>
                <th>Nombre de Fichiers</th>
            </tr>
EOF
            
            # Parcourir toutes les lettres
            while IFS=$'\t' read -r count letter; do
                cat >> "$RAPPORT_FILE" << EOF
            <tr>
                <td>$letter</td>
                <td>$count</td>
            </tr>
EOF
            done < <(stats_counts "$stats_file" "NAME")
            
            cat >> "$RAPPORT_FILE" << EOF
        </table>
EOF
            ;;
    esac
    
    # Fermer le HTML
    cat >> "$RAPPORT_FILE" << EOF
    </div>
</body>
</html>
EOF
    
    write_log "Rapport généré: $RAPPORT_FILE" "SUCCESS"
    
    # Supprimer le fichier temporaire de statistiques
    rm -f "$stats_file"
    
    echo "$RAPPORT_FILE"
}

# Fonction pour ouvrir un fichier avec le programme par défaut
open_file() {
    local file_path="$1"
    
    if [ ! -f "$file_path" ]; then
        write_log "Le fichier n'existe pas: $file_path" "ERROR"
        return 1
    fi
    
    # Détecter le système d'exploitation et ouvrir le fichier
    case "$(uname)" in
        "Darwin") # macOS
            open "$file_path"
            ;;
        "Linux")
            if command -v xdg-open &> /dev/null; then
                xdg-open "$file_path"
            elif command -v gnome-open &> /dev/null; then
                gnome-open "$file_path"
            else
                write_log "Impossible d'ouvrir le fichier automatiquement. Chemin: $file_path" "WARNING"
                return 1
            fi
            ;;
        *)
            write_log "Système d'exploitation non pris en charge pour l'ouverture automatique de fichiers" "WARNING"
            return 1
            ;;
    esac
    
    return 0
}

# Fonction principale
main() {
    write_log "Démarrage de l'Organisateur de Fichiers"
    
    # Si les dossiers ne sont pas spécifiés, demander à l'utilisateur
    if [ -z "$SOURCE_FOLDER" ] || [ ! -d "$SOURCE_FOLDER" ]; then
        write_log "Dossier source non spécifié ou invalide, demande à l'utilisateur"
        SOURCE_FOLDER=$(get_folder_from_user "Sélectionnez le dossier contenant les fichiers à organiser") || true
        
        if [ -z "$SOURCE_FOLDER" ]; then
            write_log "Aucun dossier source sélectionné, arrêt du script" "ERROR"
            return 1
        fi
    fi
    
    if [ -z "$DESTINATION_FOLDER" ]; then
        write_log "Dossier destination non spécifié, demande à l'utilisateur"
        DESTINATION_FOLDER=$(get_folder_from_user "Sélectionnez le dossier où organiser les fichiers" "$SOURCE_FOLDER") || true
        
        if [ -z "$DESTINATION_FOLDER" ]; then
            write_log "Aucun dossier destination sélectionné, arrêt du script" "ERROR"
            return 1
        fi
    fi
    
    # Afficher les informations de configuration
    write_log "Configuration:"
    write_log "  - Dossier source: $SOURCE_FOLDER"
    write_log "  - Dossier destination: $DESTINATION_FOLDER"
    write_log "  - Critère d'organisation: $ORGANISATION_CRITERE"
    write_log "  - Générer rapport: $GENERER_RAPPORT"
    write_log "  - Mode simulation: $MODE_SIMULATION"
    
    if [ "$MODE_SIMULATION" = true ]; then
        write_log "Mode simulation activé - Aucun fichier ne sera réellement déplacé" "WARNING"
    fi
    
    # Organiser les fichiers et vérifier si l'organisation a réussi
    if ! stats_file=$(organize_files "$SOURCE_FOLDER" "$DESTINATION_FOLDER" "$ORGANISATION_CRITERE"); then
        write_log "Échec de l'organisation des fichiers" "ERROR"
        return 1
    fi
    
    # Générer le rapport si demandé
    if [ "$GENERER_RAPPORT" = true ] && [ -f "$stats_file" ]; then
        report_path=$(generate_report "$stats_file" "$SOURCE_FOLDER" "$DESTINATION_FOLDER" "$ORGANISATION_CRITERE")
        
        # Ouvrir le rapport dans le navigateur par défaut
        if [ "$MODE_SIMULATION" = false ] && [ -f "$report_path" ]; then
            write_log "Ouverture du rapport dans le navigateur"
            open_file "$report_path" || true
        fi
    fi
    
    write_log "Script terminé avec succès" "SUCCESS"
    return 0
}

# Analyser les arguments de la ligne de commande
while [[ $# -gt 0 ]]; do
    case "$1" in
        -s|--source)
            SOURCE_FOLDER="$2"
            shift 2
            ;;
        -d|--destination)
            DESTINATION_FOLDER="$2"
            shift 2
            ;;
        -c|--critere)
            if [[ "$2" =~ ^(date|type|nom)$ ]]; then
                ORGANISATION_CRITERE="$2"
            else
                write_log "Critère invalide: $2. Utilisation de la valeur par défaut: date" "WARNING"
            fi
            shift 2
            ;;
        -r|--rapport)
            if [[ "$2" =~ ^(true|false)$ ]]; then
                GENERER_RAPPORT="$2"
            else
                write_log "Valeur invalide pour --rapport: $2. Utilisation de la valeur par défaut: true" "WARNING"
            fi
            shift 2
            ;;
        -m|--simulation)
            if [[ "$2" =~ ^(true|false)$ ]]; then
                MODE_SIMULATION="$2"
            else
                write_log "Valeur invalide pour --simulation: $2. Utilisation de la valeur par défaut: false" "WARNING"
            fi
            shift 2
            ;;
        -h|--help)
            show_help
            ;;
        *)
            write_log "Option inconnue: $1" "WARNING"
            shift
            ;;
    esac
done

# Gestion des erreurs
trap 'write_log "Erreur à la ligne $LINENO: $BASH_COMMAND" "ERROR"; exit 1' ERR

# Exécution du script
main
exit $?