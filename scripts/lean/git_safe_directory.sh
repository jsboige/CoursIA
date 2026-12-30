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
#   - les depots des paquets Lake sous `<projet>/.lake/packages` :
#     Mathlib et ses dependances sont des clones Git a part entiere, et
#     un `.git` y est un FICHIER (sa racine est le repertoire qui le
#     contient).
#
# Trois corrections apportees apres la revue (#35443) :
#   1. les paquets sont cherches a CHAQUE niveau entre le repertoire de
#      depart et la racine trouvee, pas seulement au niveau de depart :
#      le projet Lake lance est souvent un sous-repertoire du depot
#      (CoursIA), et ses paquets sont sous SON `.lake/packages` ;
#   2. la recherche suit les liens symboliques (`find -L`) : le depot
#      Mathlib est precisement celui que le script de cache pose comme
#      lien vers le cache partage ;
#   3. c'est la RACINE REELLE du paquet qui est declaree (resolue par
#      `readlink -f`) : Git compare le chemin resolu, pas le chemin du
#      lien.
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
    local dir git_entry sub real packages level n=0
    local real_dir="" declares=""

    # 1. Le depot qui contient le repertoire de travail.
    dir="$start"
    while [ "$dir" != "/" ] && [ ! -e "$dir/.git" ]; do
        dir="$(dirname "$dir")"
    done
    if [ -e "$dir/.git" ]; then
        n=1
        export GIT_CONFIG_KEY_0=safe.directory
        export GIT_CONFIG_VALUE_0="$dir"
        real_dir="$(readlink -f "$dir" 2>/dev/null || printf '%s' "$dir")"
    fi

    # 2. Les clones Git des dependances Lake.
    #    Les paquets vivent sous `<projet Lake>/.lake/packages`. Le
    #    projet lance peut etre un sous-repertoire du depot (CoursIA) :
    #    on cherche donc `.lake/packages` a chaque niveau entre le point
    #    de depart et la racine trouvee.
    level="$start"
    while [ "$level" != "/" ]; do
        packages="$level/.lake/packages"
        if [ -d "$packages" ]; then
            while IFS= read -r git_entry; do
                [ -z "$git_entry" ] && continue
                sub="$(dirname "$git_entry")"
                # Un paquet pose par lien symbolique (cache Mathlib
                # partage) : Git compare la racine REELLE, pas le chemin
                # du lien. On declare donc la cible resolue.
                real="$(readlink -f "$sub" 2>/dev/null || printf '%s' "$sub")"
                [ -z "$real" ] && real="$sub"
                [ -n "$real_dir" ] && [ "$real" = "$real_dir" ] && continue
                case "|$declares|" in *"|$real|"*) continue ;; esac
                declares="${declares}${real}|"
                n=$((n + 1))
                export "GIT_CONFIG_KEY_$((n - 1))=safe.directory"
                export "GIT_CONFIG_VALUE_$((n - 1))=$real"
            done <<EOF
$(find -L "$packages" -maxdepth 2 -name .git 2>/dev/null || true)
EOF
        fi
        [ "$level" = "$dir" ] && break
        level="$(dirname "$level")"
    done

    if [ "$n" -gt 0 ]; then
        export GIT_CONFIG_COUNT="$n"
    fi
    return 0
}
