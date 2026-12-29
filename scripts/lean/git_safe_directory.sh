#!/usr/bin/env bash
# Declaration des depots reellement vises par un lancement WSL (#35443).
#
# `safe.directory` doit nommer la RACINE d'un depot : mesure WSL du
# 29/12 (git 2.43.0), un sous-repertoire ne suffit pas -- `git rev-parse
# --show-toplevel` echoue encore ("detected dubious ownership"). Un joker
# (`*`) accordait la confiance a TOUT depot monte sur la machine, y
# compris ceux d'un autre projet ou d'un autre compte.
#
# On declare donc les depots REELLEMENT vises :
#   - l'ancetre le plus proche du repertoire de travail qui porte un
#     `.git` : c'est le depot qui contient le projet lance ;
#   - les depots des paquets Lake sous `<repertoire>/.lake/packages` :
#     Mathlib et ses dependances sont des clones Git a part entiere, et
#     un `.git` y est un FICHIER (sa racine est le repertoire qui le
#     contient).
#
# Le parcours se fait SANS `git` : `git rev-parse` echoue justement quand
# la propriete est douteuse, c'est le probleme que l'on contourne.
#
# PERIMETRE ASSUME : les sous-modules du depot principal et les autres
# depots imbriques ne sont pas declares. Ils ne sont touches par aucune
# etape de ce lancement, et les declarer exigerait de les enumerer
# tous -- ce que `*` faisait, et que ce correctif retire.
#
# Les paires `GIT_CONFIG_KEY_n` / `GIT_CONFIG_VALUE_n` sont NUMEROTEES
# A PARTIR DE 0 : git 2.43.0 refuse la configuration d'environnement
# dont le premier indice n'est pas 0 ("missing config key
# GIT_CONFIG_KEY_0").
#
# Usage : `. git_safe_directory.sh` puis
#         `coursia_git_safe_directory [repertoire_de_depart]`
#         (defaut : le repertoire courant).
#
# Ce fichier est lu par `scripts/lean/lean_exec.py` (il y est INLINE
# dans la commande WSL) et source par
# `scripts/lean/setup_shared_mathlib.sh` : une seule source pour les
# deux appelants.

coursia_git_safe_directory() {
    local start="${1:-$PWD}"
    local dir git_entry sub packages n=0

    # 1. Le depot qui contient le repertoire de travail.
    dir="$start"
    while [ "$dir" != "/" ] && [ ! -e "$dir/.git" ]; do
        dir="$(dirname "$dir")"
    done
    if [ -e "$dir/.git" ]; then
        n=1
        export GIT_CONFIG_KEY_0=safe.directory
        export GIT_CONFIG_VALUE_0="$dir"
    fi

    # 2. Les clones Git des dependances Lake, sous le projet lance.
    packages="$start/.lake/packages"
    if [ -d "$packages" ]; then
        while IFS= read -r git_entry; do
            [ -z "$git_entry" ] && continue
            sub="$(dirname "$git_entry")"
            [ "$sub" = "$dir" ] && continue
            n=$((n + 1))
            export "GIT_CONFIG_KEY_$((n - 1))=safe.directory"
            export "GIT_CONFIG_VALUE_$((n - 1))=$sub"
        done <<EOF
$(find "$packages" -maxdepth 2 -name .git 2>/dev/null || true)
EOF
    fi

    if [ "$n" -gt 0 ]; then
        export GIT_CONFIG_COUNT="$n"
    fi
    return 0
}
