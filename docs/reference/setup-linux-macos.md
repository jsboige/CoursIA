# Setup macOS / Linux — équivalents cross-OS du cluster CoursIA

> REFERENCE — vivante — dernière révision 2026-12-14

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

## Python 3.10+ + Conda

```bash
# macOS (Intel/Apple Silicon) et Linux : Miniforge (Conda + conda-forge par défaut)
curl -L -o miniforge.sh https://github.com/conda-forge/miniforge/releases/latest/download/Miniforge3-$(uname)-$(uname -m).sh
bash miniforge.sh -b -p $HOME/miniforge3
eval "$($HOME/miniforge3/bin/conda shell.bash hook)"

# Création d'un env dédié (équivalent de coursia-ml-training sur ai-01)
conda create -n coursia python=3.11 -y
conda activate coursia
pip install numpy scipy pandas scikit-learn matplotlib papermill
```

Sur Mac, préférer **Miniforge** à Miniconda : les wheels conda-forge sont natives Apple Silicon (`arm64`), évitant les traductions Rosetta.

## Lean 4 (notebooks SymbolicAI/Lean)

Lean 4 s'installe via `elan` (cross-OS), équivalent de `rustup` pour Lean. **Pas besoin de WSL sur Mac/Linux** (WSL n'est qu'un contournement Windows).

Le script canonique est le même que sous WSL. Il pose elan, deux REPL, le venv `~/.lean4-venv` avec `lean4_jupyter` et le wrapper `~/.lean4-kernel-wrapper.py`. Hors WSL, il enregistre aussi le kernel Jupyter :

```bash
bash MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh
# setup_lean4_native.sh reste un alias de compatibilité sur macOS/Linux.
source "${ELAN_HOME:-$HOME/.elan}/env"  # ou relancer le shell
jupyter kernelspec list        # doit afficher lean4-wsl
```

Le REPL est le programme auquel le kernel envoie les cellules. Il ne sait lire que les fichiers compilés par sa propre version de Lean, il en faut donc un par version utilisée :

| REPL dans `~/.elan/bin/` | Version lue dans | Sert à |
|--------------------------|------------------|--------|
| `repl` | `GameTheory/game_theory_lean/lean-toolchain` | la plupart des lakes du dépôt |
| `repl-<version>` | `SymbolicAI/Lean/lean-toolchain` | les notebooks de `SymbolicAI/Lean` sans lake, et les lakes de cette version |

Quelques lakes suivent une autre version. Le kernel refuse alors de démarrer et son message donne la commande qui compile le REPL manquant, par exemple `python scripts/lean/setup_native_lean4_import.py build-repl v4.33.1`.

Le kernel s'appelle `lean4-wsl` sur toutes les plateformes, parce que c'est le nom que déclarent les notebooks Lean ; son nom d'affichage est « Lean 4 ». Son `language=lean4` et son `argv` pointent vers le wrapper Python Lean, pas vers `ipykernel`. Le wrapper démarre le REPL depuis la racine du lake (répertoire qui contient `lakefile.lean` ou `lakefile.toml`) : un notebook compagnon rangé hors de son lake s'exécute avec `--cwd <lake>`, et un lake qui dépend de Mathlib demande `lake exe cache get` dans ce lake avant la première exécution.

Les variables `ELAN_HOME`, `LEAN4_VENV`, `LEAN4_REPL_DIR` et `LEAN4_WRAPPER_PATH` permettent de placer les artefacts ailleurs sans modifier `HOME`; le kernelspec transmet `ELAN_HOME` et `LEAN4_VENV` au wrapper. Limite mesurée : le fork `lean4_jupyter` garde des chemins `~/.elan` codés en dur dans son lanceur. Avec un `ELAN_HOME` distinct, `kernel_info` répond mais une cellule `#eval 2 + 2` échoue sur une sortie REPL vide (`JSONDecodeError`), alors que l'appel direct au REPL rend `4`. Ces préfixes personnalisés ne valent donc pas validation d'exécution complète tant que le lanceur n'est pas corrigé séparément.

```bash
python scripts/notebook_tools/notebook_tools.py execute <notebook.ipynb> --cwd <lake>
```

Le lake à passer à `--cwd` se lit dans [lean-notebook-lake-map.md](lean-notebook-lake-map.md) : une table générée par `scripts/lean/notebook_lake_map.py`, notebook par notebook, depuis les kernelspecs et les lakefiles suivis. Elle signale aussi les notebooks qui n'importent aucun module d'un lake et ceux qui, à kernel non Lean, appellent un lake depuis leur code.

Les notebooks qui n'importent aucun module d'un lake se répartissent en deux cas. Ceux de `SymbolicAI/Lean` démarrent depuis leur propre dossier, sans `--cwd`. Ceux de `GameTheory` et de `Probas` (par exemple `GameTheory-02b` ou `DecInfer-07b`) n'ont aucun fichier `lean-toolchain` au-dessus d'eux et le kernel refuse de démarrer : passer `--cwd MyIA.AI.Notebooks/GameTheory/lean_game_defs`. Ce lake n'a aucune dépendance, le notebook s'exécute en une dizaine de secondes, alors qu'un lake Mathlib commencerait par télécharger Mathlib et dépasserait le délai de démarrage du kernel.

> **Portée de la vérification ([#17654](https://github.com/jsboige/CoursIA/issues/17654), D1).** Chaîne mesurée sous Linux (Ubuntu 24.04) sur un lake sans Mathlib : installation, enregistrement du kernel, démarrage et exécution de cellules Lean. Les lakes Mathlib n'ont pas été mesurés hors de la flotte, et quelques notebooks déclarent des kernels propres à une machine de la flotte (`lean4-wsl-conway`, `lean4-wsl-perc`, `lean4-wsl-groth16200`) qui n'existent pas ailleurs.

## Packages système courants

Les READMEs de séries donnent parfois l'installation Windows-only (`winget`/`choco`). Équivalents :

| Package | Windows | macOS | Linux (Debian/Ubuntu) |
|---------|---------|-------|-----------------------|
| **FFmpeg** | `winget install FFmpeg` | `brew install ffmpeg` | `sudo apt install ffmpeg` |
| **Graphviz** | `choco install graphviz` | `brew install graphviz` | `sudo apt install graphviz` |
| **JDK 11+** (HermiT/OWLReady2) | `winget install EclipseAdoptium.Temurin.11.JDK` | `brew install --cask temurin@11` | `sudo apt install openjdk-17-jdk` |
| **SWI-Prolog** | `winget install SWI-Prolog` | `brew install swi-prolog` | `sudo apt install swi-prolog` |

Vérifier la disponibilité d'un formula : `brew info <pkg>` (Mac), `apt-cache show <pkg>` (Linux).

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
jupyter kernelspec list   # .net-csharp, python3, lean4-wsl
lean --version
python3 --version
conda env list
```

## Voir aussi

- [kernels-runtime.md](kernels-runtime.md) — Inventaire kernels par machine du cluster (Windows-centric)
- [env-python-reparation.md](env-python-reparation.md) — Réparation env Python (Windows-centric)
- EPIC [#10643](https://github.com/jsboige/CoursIA/issues/10643) — Support multiplateforme Linux/macOS
