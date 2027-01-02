# Setup macOS / Linux — équivalents cross-OS du cluster CoursIA

> REFERENCE — vivante — dernière révision 2027-01-02

Le dépôt CoursIA a été développé sous Windows (WSL pour Lean/GameTheory). Un contributeur macOS ou Linux peut exécuter la majorité des notebooks sans modification — les kernels .NET Interactive, Python et Lean 4 sont cross-OS. Ce document donne les **équivalents Mac/Linux** des instructions d'installation Windows (`winget`/`choco`/`Set-ExecutionPolicy`) référencées dans [kernels-runtime.md](kernels-runtime.md), [env-python-reparation.md](env-python-reparation.md) et les READMEs de séries.

Pour les commandes spécifiques aux machines du cluster (paths `C:\Users\MYIA\...`, envs Conda dédiés, GPU topology), cf [kernels-runtime.md](kernels-runtime.md) — ce document-ci couvre le **setup d'un poste contributeur Mac/Linux**.

> **Règle FR-first** : ce document est en français (documentation primaire du dépôt). Le contenu d'installation original Windows est préservé dans les READMEs et `kernels-runtime.md`.

## .NET 9.0 + .NET Interactive (notebooks C#/F#)

Le SDK .NET et `dotnet-interactive` sont cross-OS : les notebooks `.net-csharp` s'exécutent à l'identique.

```bash
# Linux : script officiel Microsoft (installation dans ~/.dotnet, sans sudo).
# Les dépôts d'Ubuntu 24.04 LTS ne fournissent que dotnet-sdk-8.0 :
# `sudo apt install dotnet-sdk-9.0` y échoue (« Couldn't find any package »).
curl -sSL https://dot.net/v1/dotnet-install.sh -o dotnet-install.sh
bash dotnet-install.sh --channel 9.0
bash dotnet-install.sh --channel 10.0   # requis par `dotnet restore dotnet/MyIA.CoursIA.sln` (projets net10.0)
export DOTNET_ROOT="$HOME/.dotnet"
export PATH="$DOTNET_ROOT:$DOTNET_ROOT/tools:$PATH"   # à reporter dans ~/.bashrc
# macOS : Homebrew Cask
brew install --cask dotnet-sdk

# dotnet-interactive (même commande que Windows, cross-OS)
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install

# Vérification
dotnet interactive --version   # 1.0.712001 (canon, cf kernels-runtime.md)
jupyter kernelspec list | grep ".net"   # .net-csharp, .net-fsharp
```

La version canon **1.0.712001** s'applique cross-OS ([décision #18766](https://github.com/jsboige/CoursIA/issues/18766), [kernels-runtime.md](kernels-runtime.md)). Ce build tourne sur .NET 10 (`tools/net10.0` dans le paquet de l'outil) : le canal 10.0 installé ci-dessus est donc nécessaire, pas seulement pour `dotnet restore`. La casse de `#!import` autrefois constatée sur une machine sous ce build n'a été reproduite nulle part ailleurs, ni sous Linux (Ubuntu 24.04, `#!import` exécuté sous les deux versions, [#17654](https://github.com/jsboige/CoursIA/issues/17654)).

**Bibliothèques natives des paquets NuGet.** Une partie des paquets appelle du code compilé, livré par système et par processeur. Pour la plupart des carnets C#, rien n'est à installer : le paquet apporte ce qu'il faut, ou un chargeur du dépôt retrouve la bibliothèque dans un Python de la machine (`Z3NativeLoader.cs`, `PythonNetLoader.cs`). Restent ceux-ci :

| Carnet | Paquet | Linux x64 (Ubuntu 24.04) | macOS |
|---|---|---|---|
| ML-05 | `Microsoft.ML.TimeSeries` (`ForecastBySsa`) | `sudo apt install libomp-dev` | Apple Silicon : pas pris en charge, suivre le jumeau Python ; Intel : non vérifié |
| ML-03, ML-04, App-18 C#, exercice 5 de ML-10 | `LightGBM`, amené par `Microsoft.ML.AutoML` (ML-10 ne le référence pas : ajouter `#r "nuget: Microsoft.ML.LightGbm, 5.0.0"`) | `sudo apt install libgomp1` | Apple Silicon : pas de version, suivre le jumeau Python ; Intel : `brew install libomp` |
| App-09 | `Emgu.CV` | commande ci-dessous | macOS 15 au moins ; Intel : `brew install libavif` en plus |
| ceux qui appellent Python (`PythonNetLoader.cs`) | `pythonnet` | avec le Python du système : `sudo apt install libpython3.12` ; avec Conda ou uv : rien | rien |
| ceux qui chargent `TorchSharp-cpu` 0.107.0 | `TorchSharp` | rien | Apple Silicon : macOS 15 au moins, et probablement `brew install libomp` (non vérifié) ; Intel : pas de version |

Pour App-09, la bibliothèque d'Emgu CV est compilée pour Ubuntu 24.04 et s'appuie sur FFmpeg, GStreamer, GTK et GeoTIFF :

```bash
sudo apt install libgeotiff5 liblapack3 libopenjp2-7 libgstreamer-plugins-base1.0-0 libavformat60 libswscale7 libgtk-3-0t64
```

Quand il manque une dépendance, .NET annonce `Unable to load shared library` et désigne la bibliothèque du paquet, qui est pourtant bien là. `ldd` nomme la vraie absente :

```bash
ldd ~/.nuget/packages/emgu.cv.runtime.mini.ubuntu-x64/4.12.0.5764/runtimes/ubuntu-x64/native/libcvextern.so | grep 'not found'
```

Sous Linux ARM64, les deux paquets ML.NET et `TorchSharp` n'ont pas de version ; Emgu CV en a une (`Emgu.CV.runtime.mini.debian-arm64`), que le carnet ne charge pas. La colonne Linux a été mesurée sous Ubuntu 24.04 en exécutant ces carnets ; la colonne macOS se lit dans les bibliothèques des paquets (processeur, version minimale, dépendances), aucun Mac n'a servi à la vérifier. ML-04 et App-18 figurent à la ligne `LightGBM` d'après le code qu'ils exécutent (AutoML essaie cet entraîneur), sans avoir fait partie de cette mesure.

Le Python d'Ubuntu et de Debian fonctionne sans sa bibliothèque partagée : ni `python3` ni `python3-venv` ne l'installent, un environnement virtuel non plus. Le numéro de `libpython3.12` est celui que donne `python3 --version`.

## Python 3.10+ + Conda

```bash
# macOS (Intel/Apple Silicon) et Linux : Miniforge (Conda + conda-forge par défaut)
curl -L -o miniforge.sh https://github.com/conda-forge/miniforge/releases/latest/download/Miniforge3-$(uname)-$(uname -m).sh
bash miniforge.sh -b -p $HOME/miniforge3
eval "$($HOME/miniforge3/bin/conda shell.bash hook)"

# Création d'un env dédié (équivalent de coursia-ml-training sur ai-01)
conda create -n coursia python=3.11 -y
conda activate coursia
pip install jupyter ipykernel papermill numpy scipy pandas scikit-learn matplotlib
```

Dans cet environnement, le noyau s'appelle `python3`. Si un carnet en demande un autre (`NoSuchKernel`), voir [kernels-runtime.md](kernels-runtime.md#le-carnet-demande-un-noyau-que-vous-navez-pas-nosuchkernel).

Sur Mac, préférer **Miniforge** à Miniconda : les wheels conda-forge sont natives Apple Silicon (`arm64`), évitant les traductions Rosetta.

## Rust (notebooks `*-Rust.ipynb`)

Le noyau est **evcxr**, version épinglée 0.22.0 ; il s'enregistre sous le nom `rust`, celui que déclarent les carnets. Il compile chaque cellule : un compilateur C doit rester installé, sinon la cellule la plus simple échoue sur ``linker `cc` not found``.

```bash
# Compilateur C
sudo apt install build-essential      # Linux (Debian/Ubuntu)
xcode-select --install                # macOS

# Toolchain Rust (version de la flotte), puis le composant dont evcxr a besoin
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain 1.100.0
. "$HOME/.cargo/env"
rustup component add rust-src

# Le noyau (environ 8 minutes de compilation), puis son enregistrement
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install
jupyter kernelspec list               # doit afficher rust
```

Sous Linux x86_64, le binaire publié évite la compilation :

```bash
curl -sSfL -o evcxr.tar.gz https://github.com/evcxr/evcxr/releases/download/v0.22.0/evcxr_jupyter-v0.22.0-x86_64-unknown-linux-gnu.tar.gz
tar -xzf evcxr.tar.gz --strip-components=1 -C "$HOME/.cargo/bin" --wildcards '*/evcxr_jupyter'
evcxr_jupyter --install
```

**Bibliothèques natives.** La plupart des carnets n'en demandent aucune. Les autres se reconnaissent à leur ligne `:dep` :

| Ligne `:dep` du carnet | À installer (Ubuntu 24.04) |
|---|---|
| `z3 = "0.23.0"` ou `"0.24.0"`, sans option | la bibliothèque Z3 et deux variables, voir ci-dessous |
| `z3 = { …, features = ["gh-release"] }` | rien de plus : la compilation télécharge Z3 (70 Mo) |
| `highs` | `sudo apt install cmake libclang-dev` ; la première compilation prend environ 4 minutes |
| `cp_sat` | OR-Tools C++ 9.15 et deux variables, voir ci-dessous |
| `plotters` sans `default-features = false` | `sudo apt install pkg-config libfontconfig1-dev` |
| `j4rs` (Tweety en Rust) | `sudo apt install openjdk-21-jdk`, puis `export JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64` : `java` dans le `PATH` ne suffit pas. Les archives de Tweety se posent par `python MyIA.AI.Notebooks/SymbolicAI/Tweety/scripts/download_tweety_tools.py --jars`, depuis la racine du dépôt |

Sans la bibliothèque Z3, evcxr n'affiche que `linking with cc failed`, sans la nommer. Le paquet `libz3-dev` d'Ubuntu 24.04 fournit Z3 4.8.12, plus ancien que le minimum annoncé par la crate (4.13.3) : les carnets s'exécutent, mais certains rendent une autre solution que celle qui est publiée. L'archive de Z3 5.3.3, la version de la plupart des sorties publiées, évite cet écart. Lancer Jupyter ou l'outil d'exécution depuis le terminal où ces variables sont posées :

```bash
mkdir -p "$HOME/.local/opt/ortools"

# Z3 : dans l'archive Linux, libz3.so est rangée dans bin/
curl -sSfL -o z3.zip https://github.com/Z3Prover/z3/releases/download/z3-5.3.3/z3-5.3.3-x64-glibc-2.39.zip
unzip -q z3.zip -d "$HOME/.local/opt"
export LIBRARY_PATH="$HOME/.local/opt/z3-5.3.3-x64-glibc-2.39/bin${LIBRARY_PATH:+:$LIBRARY_PATH}"
export LD_LIBRARY_PATH="$HOME/.local/opt/z3-5.3.3-x64-glibc-2.39/bin${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# OR-Tools
curl -sSfL https://github.com/google/or-tools/releases/download/v9.15/or-tools_amd64_ubuntu-24.04_cpp_v9.15.6755.tar.gz | tar -xz --strip-components=1 -C "$HOME/.local/opt/ortools"
export ORTOOLS_PREFIX="$HOME/.local/opt/ortools"
export LD_LIBRARY_PATH="$ORTOOLS_PREFIX/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
```

Mesuré sous Ubuntu 24.04 : installation du noyau par les deux voies, les huit carnets qui utilisent Z3 sans option, un carnet HiGHS, deux carnets OR-Tools, le carnet `j4rs`. Le téléchargement de `gh-release` n'a pas pu être vérifié (l'accès réseau de la machine de mesure le refusait), et rien n'a été mesuré sur Mac, où `brew install z3` et `brew install or-tools` fournissent les bibliothèques.

Papermill ne sait pas passer de paramètres à un carnet Rust ; le détail (commandes `:dep`, `:cache`, `:sccache`, pièges d'evcxr) est dans [kernels-runtime.md](kernels-runtime.md#rust-notebooks-rust-via-evcxr).

## Lean 4 (notebooks SymbolicAI/Lean)

Lean 4 s'installe via `elan` (cross-OS), équivalent de `rustup` pour Lean. **Pas besoin de WSL sur Mac/Linux** (WSL n'est qu'un contournement Windows).

Le script canonique est le même que sous WSL. Il pose elan, la toolchain épinglée par les lakes du dépôt (lue dans `game_theory_lean/lean-toolchain`) et celle de l'ancre de série des carnets Lean hors lake (`SymbolicAI/Lean/lean-toolchain`), un REPL apparié à chacune (`~/.elan/bin/repl-<version>`, celui de la toolchain des lakes restant aussi installé sous le nom par défaut `repl`), le venv `~/.lean4-venv` avec `lean4_jupyter` et le wrapper `~/.lean4-kernel-wrapper.py`. Hors WSL, il enregistre aussi le kernel Jupyter :

```bash
bash MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh
# setup_lean4_native.sh reste un alias de compatibilité sur macOS/Linux.
source "${ELAN_HOME:-$HOME/.elan}/env"  # ou relancer le shell
jupyter kernelspec list        # doit afficher lean4-wsl
```

Ce script construit deux REPL : celui de Lean 4.33.0, la version de la plupart des projets, et celui de l'ancre de série, Lean 4.35.0. Les carnets de `SymbolicAI/Lean` rangés hors d'un projet (Lean-02 à Lean-05, Lean-14b, Lean-16b, GOL-03) et quelques projets épinglent Lean 4.35.0 : sans le REPL de cette version, le noyau refuse de démarrer et affiche `REPL/toolchain divergence`. Un projet épinglé à une autre version (4.33.1, 4.32.1, 4.33.0-rc1 et 4.35.0-rc3 le sont aussi dans le dépôt) demande le REPL de cette version. La commande qui le construit a été mesurée à 3,4 Go et moins d'une minute sous Linux pour `v4.35.0` :

```bash
python scripts/lean/setup_native_lean4_import.py build-repl v4.33.1
```

Le kernel s'appelle `lean4-wsl` sur toutes les plateformes, parce que c'est le nom que déclarent les notebooks Lean ; son nom d'affichage est « Lean 4 ». Son `language=lean4` et son `argv` pointent vers le wrapper Python Lean, pas vers `ipykernel`. Le wrapper démarre le REPL depuis la racine du lake (répertoire qui contient `lakefile.lean` ou `lakefile.toml`) : un notebook compagnon rangé hors de son lake s'exécute avec `--cwd <lake>`, et un lake qui dépend de Mathlib demande `lake exe cache get` dans ce lake avant la première exécution. Il épingle la toolchain du `lean-toolchain` le plus proche (celui du lake, sinon l'ancre de série) et lance le REPL apparié `~/.elan/bin/repl-<version>` ; sans binaire de cette version, il refuse de démarrer plutôt que d'en lancer un autre.

Les variables `ELAN_HOME`, `LEAN4_VENV`, `LEAN4_REPL_DIR` et `LEAN4_WRAPPER_PATH` permettent de placer les artefacts ailleurs sans modifier `HOME`; le kernelspec transmet `ELAN_HOME` et `LEAN4_VENV` au wrapper. Limite mesurée : le fork `lean4_jupyter` garde des chemins `~/.elan` codés en dur dans son lanceur. Avec un `ELAN_HOME` distinct, `kernel_info` répond mais une cellule `#eval 2 + 2` échoue sur une sortie REPL vide (`JSONDecodeError`), alors que l'appel direct au REPL rend `4`. Ces préfixes personnalisés ne valent donc pas validation d'exécution complète tant que le lanceur n'est pas corrigé séparément.

```bash
python scripts/notebook_tools/notebook_tools.py execute <notebook.ipynb> --cwd <lake>
```

Le lake à passer à `--cwd` se lit dans [lean-notebook-lake-map.md](lean-notebook-lake-map.md) : une table générée par `scripts/lean/notebook_lake_map.py`, notebook par notebook, depuis les kernelspecs et les lakefiles suivis. Elle signale aussi les notebooks qui n'importent aucun module d'un lake et ceux qui, à kernel non Lean, appellent un lake depuis leur code.

Les notebooks qui n'importent aucun module d'un lake se répartissent en deux cas. Ceux de `SymbolicAI/Lean` démarrent depuis leur propre dossier, sans `--cwd`. Ceux de `GameTheory` et de `Probas` (par exemple `GameTheory-02b` ou `DecInfer-07b`) n'ont aucun fichier `lean-toolchain` au-dessus d'eux et le kernel refuse de démarrer : passer `--cwd MyIA.AI.Notebooks/GameTheory/lean_game_defs`. Ce lake n'a aucune dépendance, le notebook s'exécute en une dizaine de secondes, alors qu'un lake Mathlib commencerait par télécharger Mathlib et dépasserait le délai de démarrage du kernel.

Les carnets `Lean-07`, `Lean-07b`, `Lean-08`, `Lean-10-LeanDojo`, `SL-04` et `SL-06` (versions Python) déclarent le noyau `python3-wsl`, qui porte ce nom aussi hors de Windows. Sous Linux et macOS, le script ci-dessous prépare le venv `~/.python3-wsl-venv` et enregistre ce noyau sans toucher au noyau `python3` ; il n'installe pas les outils que certains de ces carnets demandent en plus : `lean-interact` (Lean-07, 07b, 08 et 10), `lean-dojo` (Lean-10), SWI-Prolog et les moteurs ILP (SL-04 et SL-06), ni les clés API.

```bash
bash MyIA.AI.Notebooks/SymbolicAI/Lean/scripts/setup_wsl_python.sh
jupyter kernelspec list        # doit afficher python3-wsl
```

> **Portée de la vérification ([#17654](https://github.com/jsboige/CoursIA/issues/17654), D1).** Noyau Lean : chaîne mesurée sous Linux (Ubuntu 24.04) sur un lake sans Mathlib : installation, enregistrement du kernel, démarrage et exécution de cellules Lean. Les lakes Mathlib n'ont pas été mesurés hors de la flotte, et quelques notebooks déclarent des kernels propres à une machine de la flotte (`lean4-wsl-conway`, `lean4-wsl-perc`, `lean4-wsl-groth16200`) qui n'existent pas ailleurs.

## OpenSpiel (carnets GameTheory 13 et 17)

Les carnets `GameTheory-13-ImperfectInfo-CFR-Python` et `GameTheory-17-MultiAgent-RL-Python` utilisent OpenSpiel. Sous Linux et macOS, il s'installe par pip, sans WSL : le script ci-dessous crée l'environnement `~/.gametheory-venv` et enregistre le kernel Jupyter.

```bash
bash MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_openspiel.sh
```

Le kernel s'appelle `gametheory-wsl` sur toutes les plateformes, suffixe `-wsl` compris, parce que c'est le nom que déclarent les carnets. Pour vérifier que la liste affichée le contient :

```bash
~/.gametheory-venv/bin/python -m jupyter kernelspec list
```

## Packages système courants

Les READMEs de séries donnent parfois l'installation Windows-only (`winget`/`choco`). Équivalents :

| Package | Windows | macOS | Linux (Debian/Ubuntu) |
|---------|---------|-------|-----------------------|
| **FFmpeg** | `winget install FFmpeg` | `brew install ffmpeg` | `sudo apt install ffmpeg` |
| **Graphviz** | `choco install graphviz` | `brew install graphviz` | `sudo apt install graphviz` |
| **JDK 11+** (HermiT/OWLReady2) | `winget install EclipseAdoptium.Temurin.11.JDK` | `brew install --cask temurin@11` | `sudo apt install openjdk-17-jdk` |
| **SWI-Prolog** | `winget install SWI-Prolog` | `brew install swi-prolog` | `sudo apt install swi-prolog` |

Vérifier la disponibilité d'un formula : `brew info <pkg>` (Mac), `apt-cache show <pkg>` (Linux).

## Noyaux propres à une série

Un carnet déclare le **nom** de son noyau. La plupart déclarent `python3`, `.net-csharp`, `rust` ou `lean4-wsl`, dont l'installation est décrite plus haut. Les autres noms désignent un environnement de la flotte : sur un poste neuf, `jupyter kernelspec list` ne les affiche pas, et l'exécution s'arrête sur `NoSuchKernel`. Pour lire le nom déclaré par un carnet :

```bash
python3 -c "import json,sys; print(json.load(open(sys.argv[1], encoding='utf-8'))['metadata']['kernelspec']['name'])" <notebook.ipynb>
```

**Noms qu'un script du dépôt enregistre** (Linux et macOS) :

| Noyau | Carnets | Commande, depuis la racine du dépôt |
|---|---|---|
| `pyphi` | `IIT/` | `bash MyIA.AI.Notebooks/IIT/scripts/setup_pyphi_env.sh` |
| `coursia-argumentanalysis` | `SymbolicAI/ArgumentAnalysis/` | `bash MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/scripts/setup_argumentanalysis_env.sh` |
| `smartcontracts` | `SymbolicAI/SmartContracts/` | `bash MyIA.AI.Notebooks/SymbolicAI/SmartContracts/scripts/setup.sh` (installe aussi Foundry, demande `sudo`) |

**Autres noms Python** (`coursia-ml-training`, `python3-lean`, `ict-py313`, `arviz110`…) : aucun script ne les crée. Deux voies.

```bash
# 1. Essayer le noyau courant : suffit quand les paquets de la série y sont installés.
python scripts/notebook_tools/notebook_tools.py execute <notebook.ipynb> --kernel python3

# 2. Créer un environnement et l'enregistrer sous le nom que le carnet déclare.
python3 -m venv ~/venvs/<nom>
~/venvs/<nom>/bin/python -m pip install ipykernel -r <requirements.txt de la série>
python scripts/notebook_tools/register_python_kernelspec.py <nom> ~/venvs/<nom>/bin/python
```

L'enregistrement refuse un interpréteur placé dans un dossier temporaire et sauvegarde la définition qu'il remplace.

**Noyaux Lean d'une machine** (`lean4-wsl-perc`, `lean4-wsl-linear`, `lean4-wsl-conway`, `lean4-wsl-groth16200`) : ils désignent le noyau `lean4-wsl` attaché à un projet Lean. Ailleurs, nommer les deux dans la commande ; le projet se lit dans [lean-notebook-lake-map.md](lean-notebook-lake-map.md) :

```bash
cd MyIA.AI.Notebooks/Probas/Applications/Percolation/percolation_lean
lake exe cache get && lake build      # une fois : télécharge Mathlib (environ 7 Go)
cd -
python scripts/notebook_tools/notebook_tools.py execute MyIA.AI.Notebooks/Probas/Applications/Percolation/Percolation-02-Noyau-Fini-Lean.ipynb --kernel lean4-wsl --cwd MyIA.AI.Notebooks/Probas/Applications/Percolation/percolation_lean
```

Mesuré sous Ubuntu 24.04 sur Percolation-02 et sur Lean-08b (projet `grothendieck_lean`) : mêmes sorties que celles publiées.

Ne pas réécrire le nom dans le carnet : il est commun à toutes les machines. Les versions de Python et de paquets de chaque environnement de la flotte se lisent dans [kernels-runtime.md](kernels-runtime.md) ; plusieurs demandent un GPU NVIDIA (`gsplat310`, `py310-gpu`, `mert2-gpu`, `dia-tts`, `coursia-genai-audio`), et n'ont pas d'équivalent sur Mac.

## PowerShell vs Bash

Le dépôt fournit des compagnons `.sh` à côté des `.ps1` pour les scripts d'environnement et de tooling :

- `scripts/environment/setup_environment.{ps1,sh}` — setup complet (cf [#10644](https://github.com/jsboige/CoursIA/issues/10644))
- `scripts/environment/audit_environment.{ps1,sh}` — diagnostic env
- `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/launchers/launch_*.{ps1,sh}` — launchers training GPU (cf [#10647](https://github.com/jsboige/CoursIA/issues/10647))

Sur Mac/Linux, utiliser le `.sh`. Les scripts `.ps1` peuvent aussi s'exécuter via PowerShell Core (`pwsh`, installable `brew install --cask powershell`), mais le `.sh` natif est préféré (pas de prérequis `pwsh`).

Les instructions `Set-ExecutionPolicy` des READMEs Windows n'ont **pas d'équivalent** sur Mac/Linux (pas de politique d'exécution de scripts) — un contributeur Mac/Linux les ignore.

## GPU / CUDA (notebooks training & GenAI)

- **Linux NVIDIA** : installer le CUDA Toolkit (12.x) via le dépôt NVIDIA ou le runfile officiel. `nvidia-smi` et `torch.cuda.is_available()` fonctionnent comme sous Windows.
- **macOS Apple Silicon** : pas de CUDA. PyTorch utilise le backend **MPS** (`device="mps"`). Les notebooks training assume généralement `cuda` ; un contributeur Mac doit adapter `model.to("cuda")` → `model.to("mps")` et certains kernels CUDA-specific (triton, bitsandbytes) ne sont pas disponibles — ces notebooks sont `[GPU-Linux/Windows]` uniquement.
- Les launchers `.sh` (cf [#10647](https://github.com/jsboige/CoursIA/issues/10647)) gèrent la détection `nvidia-smi` cross-OS.

## Réparation d'env Python

Les modes d'échec Python diffèrent de Windows (pas de DLL locking, pas d'UAC, pas de Defender quarantine). Cf [env-python-reparation.md](env-python-reparation.md) pour les symptômes Windows ; sur Mac/Linux :

```bash
# Processus lockant un fichier (au lieu de Get-Process)
lsof +D ~/.local/lib/python3.11/site-packages/<pkg>

# Python réellement invoqué (au lieu de where.exe python)
which -a python python3
python -c "import sys; print(sys.executable)"

# Multi-Python confusion : toujours pip via le binaire explicite
python3 -m pip install --force-reinstall <pkg>
```

## Vérification rapide (Mac/Linux)

```bash
dotnet --list-sdks
dotnet interactive --version
jupyter kernelspec list   # .net-csharp, python3, lean4-wsl, rust
lean --version
python3 --version
conda env list
```

## Voir aussi

- [kernels-runtime.md](kernels-runtime.md) — Inventaire kernels par machine du cluster (Windows-centric)
- [env-python-reparation.md](env-python-reparation.md) — Réparation env Python (Windows-centric)
- EPIC [#10643](https://github.com/jsboige/CoursIA/issues/10643) — Support multiplateforme Linux/macOS
