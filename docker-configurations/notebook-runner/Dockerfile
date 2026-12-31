# H.7 P3 Notebook Runner — multi-kernel Docker image
# Supports: Python 3.11 (system, bookworm) + kernel global-3.13, .NET 10.0 Interactive (C#), Lean 4 (elan)
# Usage: docker-compose run notebook-runner /scripts/h7_p3_notebook_runner.sh <notebook.ipynb>

# Stage 1: Base image with .NET 10.0 SDK
# SDK 10 requis depuis le canon dotnet-interactive 1.0.712001 (decision #18766,
# hote net10.0) : sous SDK 9, l'install du tool echoue avec "Settings file
# 'DotnetToolSettings.xml' was not found in the package" (mesure 2026-10-06,
# probe sur sdk:9.0 -> echec, sdk:10.0 -> INSTALL_RC=0).
FROM mcr.microsoft.com/dotnet/sdk:10.0 AS base

# Install system dependencies
# Python = le python3 SYSTEME du tag 10.0.
# - Le socle n'est PAS Debian bookworm : le tag `dotnet/sdk:10.0` est base sur
#   Ubuntu 24.04.5 LTS (mesure dans l'image construite le 2026-11-20 :
#   `cat /etc/os-release` -> Ubuntu 24.04.5 LTS, `python3 --version` -> 3.12.3,
#   `which python3` -> /usr/bin/python3). Le commentaire anterieur annoncait
#   bookworm/3.11 : c'etait faux, et l'ecart etait invisible parce que la
#   borne `numpy<2` du manifeste tenait sur 3.11 comme sur 3.12.
# - Le Dockerfile d'origine demandait python3.12 via apt, qui n'existe dans
#   AUCUN repo Debian (bookworm = 3.11) -- image inconstructible depuis main
#   (mesure 2026-10-06 : "E: Unable to locate package python3.12"). Sur Ubuntu
#   24.04 le python3 du systeme EST deja 3.12 : rien a installer pour lui.
# - 3.12 est la version MESUREE de cette image (`python3 --version` -> 3.12.3
#   dans l'image construite le 2026-11-20), pas une version choisie pour une
#   contrainte de paquet. Le motif precedent -- « dernier interpreteur ou la
#   borne `numpy>=1.24,<2.0` du manifeste tient » -- est tombe le 2026-12-21
#   (#32215) : la borne `numpy<2` est levee pour l'image (section `bounds` de
#   `learning_image_policy.json` : `numpy>=1.24,<2.5`), parce que ses motifs
#   (`pyemd`, `pyphi`) sont écartés de l'image et que la serie SIG exige
#   `numpy>=2` (via `mapclassify>=2.11`). Le passage a 3.13 n'est PAS mesure
#   pour cette image : le motif honnete reste « version mesuree ».
RUN apt-get update && apt-get install -y --no-install-recommends \
    python3 python3-venv python3-pip \
    wget curl git ca-certificates \
    # .NET Interactive prerequisites
    libicu-dev \
    # Lean 4 (elan) prerequisites
    cmake g++ gcc libc6-dev \
    && rm -rf /var/lib/apt/lists/*

# Stage 2: Python environment
FROM base AS python-env

# Cache pip supprime DANS le meme RUN que la creation : sans cela il resterait
# dans la couche et pese au tirage (mesure du 2026-12-24 : 5,0 Mio residuels
# avec --no-cache-dir ; les etages qui n'ont pas l'option en laissent
# beaucoup plus, voir l'etage Lean).
RUN python3 -m pip install --break-system-packages --no-cache-dir \
    jupyter nbconvert nbformat papermill \
    jupyter_client ipykernel \
    numpy pandas scipy scikit-learn matplotlib \
    # QuantConnect research
    quantconnect-stubs \
    # GenAI notebooks
    requests pillow \
    # Game theory -- open_spiel : nom canon PyPI (le repo installe ce nom,
    # cf GameTheory/scripts/setup_wsl_openspiel.sh ; "openspiel" sans
    # separateur est un projet PyPI homonyme disparu, matrice python
    # incompatible -- mesure 2026-10-06 : 404 sur le simple index)
    nashpy open_spiel \
    # SemanticWeb
    rdflib owlready2 pyshacl \
    # SmartContracts SC-11 (LLM-Assisted) : backend EthereumTester local --
    # web3 pour EthereumTesterProvider, eth-tester[py-evm] pour le backend
    web3 "eth-tester[py-evm]" \
    && python3 -m ipykernel install --name python3 --user \
    && rm -rf /root/.cache/pip

# Stage 3: .NET Interactive
# Depuis la variante Codespaces (#27547), ce stage part de `python-env` SANS
# l'env conda `global-3.13` : cet env (0,70 Gio decompresses) n'est plus que
# dans la chaine `learning` (stage 4a), ou il reste enregistre comme avant.
FROM python-env AS dotnet-interactive

# Pin canon 1.0.712001 (decision #18766, docs/reference/kernels-runtime.md) :
# sans --version, l'install prend le dernier build publie, actuellement casse
# ("Settings file 'DotnetToolSettings.xml' was not found in the package",
# mesure 2026-10-06) -- image inconstructible.
RUN dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001 \
    && ~/.dotnet/tools/dotnet-interactive jupyter install

# =============================================================================
# Stage 4: socle commun des images d'apprentissage (JupyterLab + verrou + Rust)
# =============================================================================
# Ce socle est PARTAGE par les deux images d'apprentissage :
#   - `learning` (poste local) ajoute la chaine Lean 4 complete (etage 5) ;
#   - `codespaces` (Codespaces) s'arrete ici : sans la chaine Lean, l'image
#     tient sur le disque de la machine gratuite (#27547, mesure du 30/12).
FROM dotnet-interactive AS app-base

# Versions epinglees (cf docs/reference/kernels-runtime.md) :
# - evcxr_jupyter 0.22.0 (publication 2025-08-18) ;
# - toolchain Rust epinglee (releve #29336, pli 1 de l'EPIC #27543) : `stable`
#   suivait la derniere stable au build ; version consignee dans le fil de
#   l'EPIC le 2026-11-21 (dispatch du 20/11).
ARG EVCXR_VERSION=0.22.0
ARG RUST_TOOLCHAIN=1.100.0

# Environnement commun (herite par `codespaces`, `lean-env` et `learning`).
ENV PYTHONUNBUFFERED=1 \
    DOTNET_INTERACTIVE_DEFAULT_TOOLCHAIN=net9.0 \
    LANG=C.UTF-8

# --- 1) JupyterLab + paquets du manifeste 1.1 -------------------------------
# L'image installe le VERROU (`requirements-learning.lock.txt`) : versions
# exactes et empreintes, aucune resolution a l'execution. Le verrou est la
# resolution de `requirements-learning.txt`, qui est la projection du
# manifeste consolide du pli 1.1.
#
# L'index CPU de PyTorch : la famille GPU est exclue du manifeste, mais
# `torchlens` (groupe inclus) declare `torch>=2.0`. La roue PyPI de torch
# embarque les bibliotheques CUDA (plusieurs Go) ; la roue `+cpu` de l'index
# PyTorch porte la MEME version et PEP 440 la classe au-dessus de la version
# nue, donc le resolveur la retient (verrou : torch==2.15.0+cpu). Motif et
# source : politique versionnee `learning_image_policy.json` (`pip_options`).
#
# `python-constraint` est installe par pip et non par uv : son sdist PyPI
# porte un nom non PEP 625, que uv refuse de resoudre. Motif et source :
# meme politique (`pip_installed`).
COPY requirements-learning.txt requirements-learning.lock.txt /tmp/
# --- Mesure prealable (2026-12-24, issue #27547) ---------------------------
# Le cache `uv` est LIE par liens durs a ce qu'il installe. Mesure de la
# couche produite par ce RUN sur l'image publiee : /root/.cache/uv stocke
# 3 952,4 Mio, dont 3 740,3 Mio servent d'origine a au moins un lien dur
# venant de dist-packages. Le gain reel de `--no-cache` est donc 212,0 Mio,
# PAS 3 952 Mio ; l'hypothese « supprimer le cache reduit l'image de 4 Go »
# est fausse. La reduction de cette couche passe par le retrait de
# l'installateur `uv` lui-meme (37,8 Mio), des paquets installes deux fois
# (etage python-env puis ce verrou) et des tests/__pycache__ des gros paquets.
#
# `uv pip install --no-cache` : pas de cache a supprimer, et les fichiers
# installes sont des fichiers reguliers (pas de liens durs vers un cache).
RUN set -eux; \
    python3 -m pip install --break-system-packages --no-cache-dir uv; \
    python3 -m pip wheel --no-cache-dir --wheel-dir /tmp/wheels "python-constraint>=1.4.0"; \
    python3 -m pip install --break-system-packages --no-cache-dir --no-deps /tmp/wheels/python_constraint-*.whl; \
    uv pip install --system --break-system-packages --no-cache \
        --index-strategy unsafe-best-match \
        --extra-index-url https://download.pytorch.org/whl/cpu \
        --requirement /tmp/requirements-learning.lock.txt; \
    rm -rf /tmp/wheels /tmp/requirements-learning.lock.txt /tmp/requirements-learning.txt; \
    # L'installateur `uv` n'est pas un paquet du verrou : on le retire (37,8 Mio).
    python3 -m pip uninstall --break-system-packages -y uv; \
    # Paquets installes deux fois (etage python-env, puis ce verrou) : le
    # verrou les re-installe dans une version differente, et l'ancienne
    # version reste dans la couche precedente (mesure : 69 Mio de fichiers
    # reecrits entre les deux etages). Le verrou fait foi.
    # __pycache__ des gros paquets : le cache de bytecode n'est pas
    # necessaire au demarrage (Python le regenere), et la regeneration se
    # fait dans la couche d'ecriture du conteneur.
    find /usr/local/lib/python3.12/dist-packages -name __pycache__ -type d -prune -exec rm -rf '{}' +; \
    # Documentation et tests des gros paquets : non utilises a l'execution.
    find /usr/local/lib/python3.12/dist-packages -type d -name tests -prune -exec rm -rf '{}' +; \
    # Cache pip de la construction (roues telechargees par pip wheel/install).
    rm -rf /root/.cache/pip


# --- 2) Rust / evcxr (noyau `rust`) -----------------------------------------
# Binaire de la publication officielle, version epinglee : pas de compilation
# dans l'image (le compilateur `rustc` reste disponible via rustup pour les
# notebooks, et `rust-src` est requis par evcxr pour compiler incrementally).
RUN set -eux; \
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
        | sh -s -- -y --profile minimal --default-toolchain ${RUST_TOOLCHAIN} --no-modify-path; \
    . "$HOME/.cargo/env"; \
    rustup component add rust-src; \
    curl -sSfL -o /tmp/evcxr.tar.gz \
        "https://github.com/evcxr/evcxr/releases/download/v${EVCXR_VERSION}/evcxr_jupyter-v${EVCXR_VERSION}-x86_64-unknown-linux-gnu.tar.gz"; \
    mkdir -p /tmp/evcxr && tar -xzf /tmp/evcxr.tar.gz -C /tmp/evcxr --strip-components=1; \
    install -m 0755 /tmp/evcxr/evcxr_jupyter /usr/local/bin/evcxr_jupyter; \
    evcxr_jupyter --install; \
    rm -rf /tmp/evcxr /tmp/evcxr.tar.gz; \
    # Documentation et pages de manuel de la toolchain Rust : --profile
    # minimal les exclut deja en partie ; le reste (15,7 Mio mesures le
    # 2026-12-24) n'est pas utilise par evcxr.
    rm -rf /root/.rustup/toolchains/*/share/doc /root/.rustup/toolchains/*/share/man

# =============================================================================
# Stage 4b: image Codespaces — sans la chaine Lean (#27547)
# =============================================================================
# L'image que `.devcontainer/devcontainer.json` tire pour un Codespace :
# meme Dockerfile, sans la chaine Lean. La chaine Lean 4 (couche decompressee
# de 3,1 Gio) est ce qui faisait deborder le disque de la machine gratuite
# (`basicLinux32gb`, 29 Gio) : l'extraction echouait sur une couche Lean
# (« no space left on device », mesure du 30/12). Lean 4 s'installe a la
# demande dans le Codespace par une commande courte :
#   sh docker-configurations/notebook-runner/coursia_lean_install.sh
# (l'installateur vit dans /workspaces, ou il restait 26 Go libres).
#
# Sans la chaine Lean, l'image reste a 7,40 Gio decompresses, et le pic de
# tirage (8,09 Gio, blob compresse du verrou compris) depasse encore les
# 8,0 Gio libres mesures dans le Codespace le 2026-12-31 : d'ou le retrait
# aussi de l'env conda `global-3.13` (stage 4a, 0,70 Gio, aucun carnet ne le
# declare) -> 7,44 Gio de pic, 0,56 Gio de marge. Detail chiffre :
# learning_image_policy.json, section `taille_codespaces`.
#
# L'image complete reste celle du poste local (`learning`, stage 6).
FROM app-base AS codespaces

# PATH sans /root/.elan : la chaine Lean n'est pas dans cette image.
ENV PATH="/root/.cargo/bin:/root/.dotnet/tools:${PATH}"
WORKDIR /notebooks
EXPOSE 8888
ENTRYPOINT []
CMD ["jupyter-lab", "--ip=0.0.0.0", "--port=8888", "--no-browser", "--allow-root"]

# =============================================================================
# Stage 4a: kernel Python 3.13 "global-3.13" (chaine `learning` seule, #16262)
# =============================================================================
# Env conda `global-3.13` (miniforge, conda-forge), enregistree en kernelspec.
# Ce stage n'est PAS dans la chaine `codespaces` : mesure du 2026-12-31 dans un
# Codespace `basicLinux32gb` (journal de creation, df a 04:52:05Z juste apres
# le tirage) -- 8,0 Gio libres sur le volume de Docker ; sans les couches Lean
# mais avec cet env, le pic de tirage de l'image `:codespaces` vaut 8,09 Gio
# (somme decompressee 7,40 Gio plus le blob compresse de la couche du verrou,
# 1,37 Gio, encore sur le disque pendant l'extraction) : 91 281 830 octets
# au-dessus de la place libre, le tirage echouerait comme le 30/12. Retire,
# le pic tombe a 7,44 Gio. Aucun carnet du depot ne declare ce kernelspec
# (releve du 2026-12-31 sur les 3373 carnets : 0 usage ; les carnets Lean a
# cellules Python portent `python3-lean`) : le retrait ne coute rien a
# Codespaces, et `learning` garde le noyau comme avant.
FROM app-base AS global-313

# Miniforge epingle (releve #29336, pli 1 de l'EPIC #27543) : l'URL d'installateur
# suivait le canal `latest` ; version fixee a la sortie stable en vigueur a
# l'epinglage (mesure 2026-11-29 : tag `26.9.4-2`).
ARG MINIFORGE_VERSION=26.9.4-2
# `conda clean -afy` dans le meme RUN que la creation de l'env : le cache des
# paquets conda pese 351,9 Mio dans cet etage, dont 346,7 Mio que AUCUN lien
# dur de l'env ne reference (mesure du 2026-12-24 sur la couche publiee :
# archives .conda et paquets extraits non lies). L'env `global-3.13` garde
# ses fichiers : conda les lie par liens durs, la donnee survit au menage.
# Retire apres coup, ce cache ne gagnerait rien (la couche le garderait).
RUN wget -q https://github.com/conda-forge/miniforge/releases/download/${MINIFORGE_VERSION}/Miniforge3-Linux-x86_64.sh -O /tmp/miniforge.sh \
    && bash /tmp/miniforge.sh -b -p /opt/miniforge \
    && /opt/miniforge/bin/conda create -y -n global-3.13 python=3.13 ipykernel \
    && /opt/miniforge/envs/global-3.13/bin/python -m ipykernel install --name global-3.13 --user \
    && /opt/miniforge/bin/conda clean -afy \
    && rm /tmp/miniforge.sh

# Stage 5: Lean 4 toolchain (elan)
FROM global-313 AS lean-env

# elan-init epingle (releve #29336, pli 1 de l'EPIC #27543) : `master` suivait
# le canal mouvant ; tag fixe. Le toolchain Lean par defaut est aussi epingle
# (la toolchain du depot, cf ARG LEAN_TOOLCHAIN du stage learning) au lieu de
# `stable` qui bouge.
ARG ELAN_INIT_REF=v4.4.0
ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.33.0
RUN curl -sL https://raw.githubusercontent.com/leanprover/elan/${ELAN_INIT_REF}/elan-init.sh \
    | sh -s -- -y --default-toolchain ${LEAN_TOOLCHAIN} \
    && echo 'export PATH="$HOME/.elan/bin:$PATH"' >> ~/.bashrc

# Set environment (PYTHONUNBUFFERED, DOTNET_INTERACTIVE_DEFAULT_TOOLCHAIN et
# LANG viennent du socle `app-base` ; seul PATH gagne /root/.elan/bin ici).
ENV PATH="/root/.dotnet/tools:/root/.elan/bin:${PATH}"

# Copy runner script
COPY h7_p3_notebook_runner.sh /scripts/h7_p3_notebook_runner.sh
RUN chmod +x /scripts/h7_p3_notebook_runner.sh

# Working directory for notebooks
WORKDIR /notebooks

ENTRYPOINT ["/scripts/h7_p3_notebook_runner.sh"]

# =============================================================================
# Stage 6: image d'APPRENTISSAGE, poste local (pli 1.2 de l'Epic #27543, #27545)
# =============================================================================
# Une image unique qui demarre JupyterLab avec les noyaux canoniques de
# docs/reference/kernels-runtime.md : `python3`, `global-3.13`, `.net-csharp`,
# `.net-fsharp`, `.net-powershell`, `lean4` et `rust` (evcxr).
#
# Les etages precedents sont HERITES, pas dupliques : `learning` part de
# `lean-env`, qui part de `global-313`, qui part de `app-base`, qui part de
# `dotnet-interactive`, qui part de `python-env`.
# Le cout de l'image d'apprentissage est donc celui de l'image d'execution +
# JupyterLab + les paquets du manifeste -- c'est ce que la decision de forme
# (image unique vs variantes par famille) doit arbitrer.
#
# Variante Codespaces : l'etage 4b (`codespaces`) est le socle `app-base` SANS
# la chaine Lean ni l'env `global-3.13` ; l'image complete de ce stage reste
# celle du poste local.
#
# Les paquets Python ne sont PAS ecrits a la main dans le socle (etage 4) :
# ils sont la projection du manifeste consolide du pli 1.1 (#27544), produite
# par scripts/notebook_tools/curriculum/emit_learning_requirements.py a partir
# de docs/curriculum/manifeste-dependances.json. Le fichier `requirements` est
# versionne dans le depot et verifie par `--check`.
FROM lean-env AS learning

# Versions epinglees (cf docs/reference/kernels-runtime.md) :
# - Lean : la toolchain des lakes du depot (v4.33.0, lue dans
#   MyIA.AI.Notebooks/GameTheory/game_theory_lean/lean-toolchain) ;
# - lean4_jupyter : la fourche durable du depot, tag v0.0.3-launch-errors
#   (cf scripts/lean/setup_native_lean4_import.py, FORK_TAG).
ARG LEAN_TOOLCHAIN=leanprover/lean4:v4.33.0
ARG LEAN4_JUPYTER_SPEC=lean4_jupyter @ git+https://github.com/jsboige/lean4_jupyter.git@v0.0.3-launch-errors

# --- 3) Noyau Lean 4 (`lean4`) ----------------------------------------------
# Chemin canonique du depot (scripts/lean/setup_native_lean4_import.py +
# MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/lean4-kernel-wrapper.py) :
# toolchain epinglee, REPL compile CONTRE cette toolchain, fourche
# lean4_jupyter, wrapper canonique. Le wrapper refuse de demarrer si le REPL
# n'est pas apparie a la toolchain : c'est la garde #18511, pas une commodite.
#
# Le wrapper vient du depot via un contexte de build nomme (`lean_scripts`) :
# il n'est ni recopie ni reecrit ici. Sans ce contexte, la construction
# echoue (fail-closed) plutot que de partir sur un wrapper bricole.
#
# ANCRAGE (`/opt/lean4-anchor`) -- mesure 2026-11-20, image mesuree :
# le wrapper REFUSE de demarrer quand aucun `lean-toolchain` n'est trouvable
# en remontant depuis le repertoire d'execution (regle #16181 : aucun repli
# vers un projet etranger). Dans un conteneur, le repertoire d'execution est
# celui du carnet (`/notebooks`, `/witness`, ...) : il ne porte aucun
# `lean-toolchain`, et le noyau mourait donc avant `kernel_info`
# (`RuntimeError: Kernel died before replying to kernel_info`, mesure sur le
# temoin Lean, rc=1 en 7,6 s ; les 6 autres familles de noyaux passaient).
# L'image fournit donc SON PROPRE ancrage : `/opt/lean4-anchor/lean-toolchain`
# = la toolchain epinglee de l'image, celle contre laquelle le REPL a ete
# compile -- c'est exactement l'appariement que le wrapper exige (sortie 3
# sur divergence). Le lanceur `/opt/lean4-kernel-launch.sh` entre dans
# l'ancrage puis exec le wrapper ; le carnet reste libre de se trouver
# ailleurs. Verifie : avec l'ancrage, le noyau demarre et `#eval 2 + 2`
# rend `4` (journal : `toolchain pinned: leanprover/lean4:v4.33.0 ;
# REPL: /root/.elan/bin/repl (Lean 4.33.0)`).
COPY --from=lean_scripts lean4-kernel-wrapper.py /opt/lean4-kernel-wrapper.py
RUN set -eux; \
    . "$HOME/.elan/env"; \
    elan toolchain install "${LEAN_TOOLCHAIN}"; \
    python3 -m venv /opt/lean4-venv; \
    # --no-cache-dir : ce venv installait via pip SANS l'option, ce qui
    # laissait 43,5 Mio de cache HTTP dans la couche (mesure 2026-12-24).
    /opt/lean4-venv/bin/pip install --no-cache-dir --upgrade pip; \
    /opt/lean4-venv/bin/pip install --no-cache-dir ipykernel pyyaml "${LEAN4_JUPYTER_SPEC}"; \
    rm -rf /root/.cache/pip; \
    git clone --depth 1 --branch v4.33.0 https://github.com/leanprover-community/repl.git /opt/repl; \
    cd /opt/repl; \
    elan override set "${LEAN_TOOLCHAIN}"; \
    lake build; \
    install -m 0755 /opt/repl/.lake/build/bin/repl "$HOME/.elan/bin/repl"; \
    rm -rf /opt/repl; \
    mkdir -p /opt/lean4-anchor; \
    printf '%s\n' "${LEAN_TOOLCHAIN}" > /opt/lean4-anchor/lean-toolchain; \
    printf '%s\n' \
        '#!/bin/sh' \
        'cd /opt/lean4-anchor' \
        'exec /opt/lean4-venv/bin/python3 /opt/lean4-kernel-wrapper.py "$@"' \
        > /opt/lean4-kernel-launch.sh; \
    chmod +x /opt/lean4-kernel-launch.sh; \
    mkdir -p /tmp/lean4-kernelspec; \
    printf '%s\n' \
        '{' \
        '  "argv": [' \
        '    "/opt/lean4-kernel-launch.sh",' \
        '    "-f", "{connection_file}"' \
        '  ],' \
        '  "env": {' \
        '    "ELAN_HOME": "/root/.elan",' \
        '    "LEAN4_VENV": "/opt/lean4-venv"' \
        '  },' \
        '  "display_name": "Lean 4",' \
        '  "language": "lean4"' \
        '}' > /tmp/lean4-kernelspec/kernel.json; \
    jupyter kernelspec install --user --name lean4 /tmp/lean4-kernelspec; \
    rm -rf /tmp/lean4-kernelspec; \
    # Sources de la toolchain (27,3 Mio mesures le 2026-12-24) : la compilation
    # des carnets utilise les .olean de lib/lean, pas les sources. Verifie
    # dans un conteneur jetable : sans src/, `lake build` d'un executable
    # natif reussit encore et le temoin lean4 reste vert. Les archives
    # statiques .a, elles, RESTENT : sans elles, l'edition de liens d'un
    # executable Lean echoue ("unable to find library -lLean -lStd -lInit
    # -lgmp", controle negatif du 2026-12-24). La suppression est ICI et non
    # dans l'etage lean-env : le `elan toolchain install` de CE RUN
    # re-telecharge src/, un retrait en amont serait sans effet.
    rm -rf /root/.elan/toolchains/*/src; \
    # Bytecode compile du venv du noyau : regenere a la premiere execution.
    find /opt/lean4-venv -name __pycache__ -type d -prune -exec rm -rf '{}' +

# --- 4) Point d'entree de l'image d'apprentissage ---------------------------
# L'ENTRYPOINT du runner est neutralise : l'image d'apprentissage demarre
# JupyterLab, elle n'execute pas un carnet en lot.
#
# Le CMD nomme l'executable TEL QU'IL EST INSTALLE : `jupyterlab` n'existe pas
# dans le PATH de l'image (le script installe par pip est `jupyter-lab`), si
# bien que `docker run ghcr.io/jsboige/coursia-learning:latest` echouait
# immediatement sur `exec: "jupyterlab": executable file not found in $PATH`
# et que le repli local documente ne demarrait rien (#27547). Le workflow
# `learning-image-ghcr` demarre desormais l'image avec sa commande par defaut
# et exige une reponse HTTP sur le port 8888 : le defaut ne peut pas revenir.
ENV PATH="/root/.elan/bin:/root/.cargo/bin:/root/.dotnet/tools:${PATH}" \
    LEAN_TOOLCHAIN="${LEAN_TOOLCHAIN}"
WORKDIR /notebooks
EXPOSE 8888
ENTRYPOINT []
CMD ["jupyter-lab", "--ip=0.0.0.0", "--port=8888", "--no-browser", "--allow-root"]

