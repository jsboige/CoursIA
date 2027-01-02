#!/bin/sh
# CoursIA — installation de Lean 4 A LA DEMANDE dans un Codespace (#27547).
#
# L'image `ghcr.io/jsboige/coursia-learning:codespaces` (etage `codespaces` du
# Dockerfile) ne porte pas la chaine Lean : c'est elle qui faisait deborder le
# disque de la machine gratuite (mesure du 2026-12-30). Ce script l'installe
# dans le volume /workspaces (ou il restait 26 Go libres le 30/12), avec le
# meme appariement que l'image complete :
#   - toolchain epinglee leanprover/lean4:v4.33.0 (celle des lakes du depot) ;
#   - REPL v4.33.0 compile CONTRE cette toolchain ;
#   - fourche lean4_jupyter v0.0.3-launch-errors ;
#   - wrapper canonique du depot (lean4-kernel-wrapper.py), qui refuse de
#     demarrer si REPL et toolchain ne sont pas apparies (garde #18511).
#
# Usage (depuis la racine du depot, dans le Codespace) :
#   sh docker-configurations/notebook-runner/coursia_lean_install.sh
#
# Variables : COURSIA_LEAN_HOME (defaut /workspaces/.coursia-lean) choisit le
# dossier d'installation ; il doit etre sur le volume /workspaces, pas sur le
# disque de l'image.
set -eu

LEAN_HOME="${COURSIA_LEAN_HOME:-/workspaces/.coursia-lean}"
ELAN_INIT_REF=v4.4.0
LEAN_TOOLCHAIN=leanprover/lean4:v4.33.0
REPL_TAG=v4.33.0
LEAN4_JUPYTER_SPEC="lean4_jupyter @ git+https://github.com/jsboige/lean4_jupyter.git@v0.0.3-launch-errors"

# Le wrapper canonique est dans le depot (le Codespace a le depot monte) :
# il n'est ni recopie ni reecrit ici.
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)"
WRAPPER_SRC="$REPO_ROOT/MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py"
if [ ! -f "$WRAPPER_SRC" ]; then
    echo "wrapper introuvable : $WRAPPER_SRC" >&2
    echo "lancez ce script depuis le depot CoursIA : sh docker-configurations/notebook-runner/coursia_lean_install.sh" >&2
    exit 1
fi

# Place necessaire : la toolchain + le REPL + le venv pesent ~3,5 Go, et la
# compilation du REPL passe par un clone temporaire (~2 Go). Garde simple :
# refuser sous 6 Gio libres sur le volume, avec un message qui dit pourquoi.
LIBRE_KO="$(df -Pk "$(dirname -- "$LEAN_HOME")" 2>/dev/null | awk 'NR==2 {print $4}')"
if [ -n "${LIBRE_KO:-}" ] && [ "$LIBRE_KO" -lt $((6 * 1024 * 1024)) ]; then
    echo "place insuffisante sous $LEAN_HOME : ${LIBRE_KO} Kio libres, il faut au moins 6 Gio" >&2
    exit 1
fi

mkdir -p "$LEAN_HOME/elan" "$LEAN_HOME/anchor"
export ELAN_HOME="$LEAN_HOME/elan"

echo "== 1/5 elan + toolchain $LEAN_TOOLCHAIN dans $LEAN_HOME/elan"
if [ ! -x "$LEAN_HOME/elan/bin/elan" ]; then
    curl -sL "https://raw.githubusercontent.com/leanprover/elan/${ELAN_INIT_REF}/elan-init.sh" \
        | sh -s -- -y --no-modify-path --default-toolchain "$LEAN_TOOLCHAIN"
fi
PATH="$LEAN_HOME/elan/bin:$PATH"
export PATH

echo "== 2/5 venv du noyau (ipykernel, pyyaml, lean4_jupyter)"
python3 -m venv "$LEAN_HOME/venv"
"$LEAN_HOME/venv/bin/pip" install --no-cache-dir --quiet --upgrade pip
"$LEAN_HOME/venv/bin/pip" install --no-cache-dir --quiet ipykernel pyyaml "$LEAN4_JUPYTER_SPEC"

echo "== 3/5 REPL $REPL_TAG compile contre la toolchain"
if [ ! -x "$LEAN_HOME/elan/bin/repl" ]; then
    git clone --depth 1 --branch "$REPL_TAG" https://github.com/leanprover-community/repl.git "$LEAN_HOME/repl"
    printf '%s\n' "$LEAN_TOOLCHAIN" > "$LEAN_HOME/repl/lean-toolchain"
    ( cd "$LEAN_HOME/repl" && lake build )
    install -m 0755 "$LEAN_HOME/repl/.lake/build/bin/repl" "$LEAN_HOME/elan/bin/repl"
    rm -rf "$LEAN_HOME/repl"
fi

echo "== 4/5 wrapper, ancrage et lanceur"
install -m 0644 "$WRAPPER_SRC" "$LEAN_HOME/lean4-kernel-wrapper.py"
printf '%s\n' "$LEAN_TOOLCHAIN" > "$LEAN_HOME/anchor/lean-toolchain"
cat > "$LEAN_HOME/lean4-kernel-launch.sh" <<EOF
#!/bin/sh
cd "$LEAN_HOME/anchor"
exec "$LEAN_HOME/venv/bin/python3" "$LEAN_HOME/lean4-kernel-wrapper.py" "\$@"
EOF
chmod +x "$LEAN_HOME/lean4-kernel-launch.sh"

echo "== 5/5 kernelspec lean4"
KS="$(mktemp -d)"
cat > "$KS/kernel.json" <<EOF
{
  "argv": [
    "$LEAN_HOME/lean4-kernel-launch.sh",
    "-f", "{connection_file}"
  ],
  "env": {
    "ELAN_HOME": "$LEAN_HOME/elan",
    "LEAN4_VENV": "$LEAN_HOME/venv"
  },
  "display_name": "Lean 4",
  "language": "lean4"
}
EOF
jupyter kernelspec install --user --name lean4 "$KS"
rm -rf "$KS"

# Menage : sources de la toolchain, bytecode du venv, cache pip (memes retraits
# que l'image complete, mesures le 2026-12-24).
rm -rf "$LEAN_HOME/elan/toolchains"/*/src
find "$LEAN_HOME/venv" -name __pycache__ -type d -prune -exec rm -rf '{}' +
rm -rf /root/.cache/pip

echo "Lean 4 est installe a la demande : le noyau lean4 est pret dans JupyterLab (rechargez la page)."
