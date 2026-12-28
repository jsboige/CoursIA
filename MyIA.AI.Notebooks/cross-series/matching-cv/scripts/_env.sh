# shellcheck shell=bash
# Fichier: _env.sh
# Description: Lecture du fichier .env, commune aux scripts .sh. A charger avec "source".
# Compatible bash 3.2 (macOS).

# Retire les espaces (et le retour chariot) au début et à la fin de $1.
trim() {
    local s="$1"
    s="${s#"${s%%[![:space:]]*}"}"
    printf '%s' "${s%"${s##*[![:space:]]}"}"
}

# Exporte les lignes CLE=valeur du fichier $1.
# La valeur peut contenir des espaces et être entre guillemets.
# Un commentaire en fin de ligne (espace puis #) est ignoré, comme avec python-dotenv.
load_env_file() {
    local line key value
    while IFS= read -r line || [ -n "$line" ]; do
        line="$(trim "$line")"
        case "$line" in
            ""|\#*) continue ;;
            *=*) ;;
            *) continue ;;
        esac
        key="$(trim "${line%%=*}")"
        key="${key#export }"
        value="$(trim "${line#*=}")"
        case "$value" in
            \"*\"*) value="${value#\"}"; value="${value%%\"*}" ;;
            \'*\'*) value="${value#\'}"; value="${value%%\'*}" ;;
            *) value="$(trim "${value%%[[:space:]]#*}")" ;;
        esac
        case "$key" in
            ""|[0-9]*|*[!A-Za-z0-9_]*)
                echo "AVERTISSEMENT: ligne ignorée dans $1 (nom de variable invalide : $key)" >&2
                continue ;;
        esac
        export "$key=$value"
    done < "$1"
}
