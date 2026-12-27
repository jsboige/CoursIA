#!/bin/bash
# Point d'entree du service whisper-webui.
#
# #31488 : l'amont (jhj0517/Whisper-WebUI) lit et ecrit le meme fichier.
#
#   modules/utils/paths.py :
#     WEBUI_DIR = <racine de l'application>
#     CONFIGS_DIR = WEBUI_DIR/configs
#     DEFAULT_PARAMETERS_CONFIG_PATH = CONFIGS_DIR/default_parameters.yaml
#
#   modules/whisper/base_transcription_pipeline.py (cache_parameters) :
#     cached_params = load_yaml(DEFAULT_PARAMETERS_CONFIG_PATH)
#     save_yaml(cached_yaml, DEFAULT_PARAMETERS_CONFIG_PATH)
#
# Ce couple lecture/ecriture fait du fichier de defauts le support de deux
# etats : les valeurs de reference et l'etat de la derniere execution. Monte
# en bind sur le chemin que l'amont ecrit, il etait donc le receptacle de
# l'ecriture -- et le fichier du depot se recouvrait de l'etat de la
# derniere execution : `max_new_tokens: null` devenait `max_new_tokens: 3`,
# c'est-a-dire une limite de trois jetons neufs par tronc de trente secondes
# appliquee a tous les utilisateurs suivants.
#
# Le correctif : le dossier des configs du depot devient une REFERENCE en
# lecture seule, montee ailleurs ; le chemin que l'amont ecrit devient un
# volume nomme, dont ce script amorce le premier demarrage.
#
# Amorcage : Docker pre-alimente un volume nomme neuf avec le contenu de
# l'image (les defauts de l'amont). L'absence du marqueur dit donc
# "jamais amorce", pas "volume vide" : on amorce au premier demarrage, puis
# l'etat de l'utilisateur est conserve d'un redemarrage a l'autre.
#
# Exception : les reglages de RESET_KEYS reprennent la valeur de la reference
# a chaque demarrage. L'application construit l'interface avec ce fichier au
# lancement : une limite laissee par une execution (max_new_tokens: 3) ne doit
# pas devenir le defaut des utilisateurs suivants.
set -euo pipefail

REFERENCE_DIR="${WHISPER_REFERENCE_DIR:-/Whisper-WebUI/reference}"
RUNTIME_DIR="${WHISPER_RUNTIME_DIR:-/Whisper-WebUI/configs}"
MARKER="${RUNTIME_DIR}/.reference-amorce"

# Les fichiers que l'amont lit depuis CONFIGS_DIR.
SEED_FILES="default_parameters.yaml translation.yaml"

# La reference qui a servi a amorcer le volume de runtime.
SEED_FILE="default_parameters.yaml"

# Reglages (section:cle de SEED_FILE) remis a leur valeur versionnee.
RESET_KEYS="whisper:max_new_tokens"

mkdir -p "${RUNTIME_DIR}"

amorce() {
    local file sha
    for file in ${SEED_FILES}; do
        if [ ! -f "${REFERENCE_DIR}/${file}" ]; then
            echo "whisper-webui: reference absente (${REFERENCE_DIR}/${file})" >&2
            return 2
        fi
        cp "${REFERENCE_DIR}/${file}" "${RUNTIME_DIR}/${file}"
    done
    sha=$(sha256sum "${REFERENCE_DIR}/${SEED_FILE}" | cut -d' ' -f1)
    printf '%s\n' "${sha}" > "${MARKER}"
    echo "whisper-webui: volume de runtime amorce depuis la reference (${sha})"
}

if [ -f "${MARKER}" ]; then
    recorded=$(cat "${MARKER}")
    current=$(sha256sum "${REFERENCE_DIR}/${SEED_FILE}" 2>/dev/null | cut -d' ' -f1 || true)
    if [ "${recorded}" != "${current}" ]; then
        echo "whisper-webui: la reference a change depuis l'amorcage (${recorded} -> ${current})" >&2
        echo "whisper-webui: l'etat de runtime est conserve ; pour reprendre la reference, retirer le volume (docker compose down -v)" >&2
    else
        echo "whisper-webui: volume de runtime deja amorce (etat conserve)"
    fi
else
    amorce
fi

# Remplace, dans le fichier de runtime, la seule ligne de chaque reglage de
# RESET_KEYS par celle de la reference ; les autres lignes sont conservees.
reinitialise() {
    local reference="${REFERENCE_DIR}/${SEED_FILE}"
    local runtime="${RUNTIME_DIR}/${SEED_FILE}"
    local entry
    if [ ! -s "${reference}" ] || [ ! -f "${runtime}" ]; then
        echo "whisper-webui: reglages non reinitialises (reference ou etat absent)" >&2
        return 0
    fi
    for entry in ${RESET_KEYS}; do
        awk -v section="${entry%%:*}" -v key="${entry#*:}" '
            { line = $0; sub(/\r$/, "", line) }
            line ~ /^[^ #]/ { inside = (line == section ":") }
            inside && index(line, "  " key ":") == 1 {
                if (NR == FNR) { wanted = line; next }
                if (wanted != "") { print wanted; next }
            }
            NR != FNR { print }
        ' "${reference}" "${runtime}" > "${runtime}.tmp"
        mv "${runtime}.tmp" "${runtime}"
    done
    echo "whisper-webui: reglages remis a la valeur de la reference (${RESET_KEYS})"
}

reinitialise

if [ "$#" -eq 0 ]; then
    set -- python app.py
fi

echo "whisper-webui: lancement de l'application"
exec "$@"
