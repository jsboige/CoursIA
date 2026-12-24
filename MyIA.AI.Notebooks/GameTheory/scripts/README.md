# Scripts GameTheory

Ce répertoire contient les scripts de configuration et de validation des kernels utilisés par la série GameTheory : kernel Python WSL pour les notebooks OpenSpiel/CFR (`GameTheory-13`, `GameTheory-17`), et kernel Lean 4 `lean4-wsl` (dans WSL sous Windows, natif sous Linux et macOS) pour les notebooks Lean natifs (`-02b`, `-04b`, `-05b`, `-08b`, `-11b`, `-15b`, `SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean`).

## Scripts disponibles

### Configuration Lean 4 — native (macOS / Linux)

| Script | Description | Usage |
|--------|-------------|-------|
| `setup_wsl_lean4.sh` | Installation canonique : elan, un REPL pour les lakes, un second pour les notebooks de `SymbolicAI/Lean` sans lake, et le kernel `lean4-wsl`, sous Linux/macOS natif ou WSL | `bash scripts/setup_wsl_lean4.sh` |
| `setup_lean4_native.sh` | Façade de compatibilité vers l'installation canonique native | `bash scripts/setup_lean4_native.sh` |
| `setup_lean4_native.sh --check` | Vérifie sans modifier l'installation, dont les deux REPL, `language=lean4` et le wrapper du kernelspec `lean4-wsl` | `bash scripts/setup_lean4_native.sh --check` |

### Configuration Lean 4 — WSL (Windows)

| Script | Description | Usage |
|--------|-------------|-------|
| `setup_wsl_lean4.sh` | Configure elan, Lean 4, les deux REPL et lean4_jupyter dans WSL | `bash scripts/setup_wsl_lean4.sh` (dans WSL) |
| `setup_lean4_kernel.ps1` | Crée le kernel Jupyter "Lean 4 (WSL)" sur Windows | `.\scripts\setup_lean4_kernel.ps1` (PowerShell) |

### Configuration OpenSpiel (WSL)

| Script | Description | Usage |
|--------|-------------|-------|
| `setup_wsl_openspiel.sh` | Configure OpenSpiel pour les notebooks CFR, sous Linux, macOS ou WSL ; hors WSL, enregistre aussi le kernel `gametheory-wsl` | `bash scripts/setup_wsl_openspiel.sh` |
| `setup_wsl_kernel.ps1` | Sous Windows, crée le kernel Python (GameTheory WSL) | `.\scripts\setup_wsl_kernel.ps1` (PowerShell) |

### Validation

| Script | Description | Usage |
|--------|-------------|-------|
| `validate_lean_setup.py` | Validation de l'environnement Lean | `python scripts/validate_lean_setup.py` |
| | Validation WSL | `python scripts/validate_lean_setup.py --wsl` |

> La validation inclut désormais la détection de la régression wrapper kernel.json (issue #1618) : `~/.lean4-kernel-wrapper.py` v5 vs ancien bash. Logique centralisée dans `scripts/lean/lean_kernel_check.py`, partagée avec `scripts/lean/setup_lean4_all.py` et le validateur SymbolicAI/Lean.

## Installation complète

### Étape 0 : Python standard (notebooks 1-12, 14-16)

```bash
pip install -r MyIA.AI.Notebooks/GameTheory/requirements.txt
# open_spiel echoue sur Windows - c'est normal, les notebooks Python natifs n'en ont pas besoin
```

### Étape 1a-native : Configuration Lean 4 native (macOS / Linux)

```bash
# Script canonique, directement sur macOS ou Linux (pas de WSL necessaire)
cd MyIA.AI.Notebooks/GameTheory/scripts
bash setup_wsl_lean4.sh

# Alias historique, équivalent à la commande ci-dessus
bash setup_lean4_native.sh

# Verification
bash setup_lean4_native.sh --check
```

Puis redémarrez VSCode et sélectionnez le kernel **"Lean 4"** (`lean4-wsl`). Ce kernelspec démarre le wrapper Lean du dépôt ; `setup_lean4_native.sh` ne crée pas de kernel IPython nommé `lean4`.

Les scripts acceptent `ELAN_HOME`, `LEAN4_VENV`, `LEAN4_REPL_DIR` et `LEAN4_WRAPPER_PATH` pour placer leurs artefacts ailleurs sans modifier `HOME`; le kernelspec transmet `ELAN_HOME` et `LEAN4_VENV` au wrapper. Limite mesurée : le fork `lean4_jupyter` installé par ce script conserve des chemins `~/.elan` codés en dur dans son lanceur. Avec un `ELAN_HOME` distinct, `kernel_info` répond mais `#eval 2 + 2` échoue sur une sortie REPL vide (`JSONDecodeError`), alors que le REPL appelé directement rend `4`. Ces préfixes personnalisés ne constituent donc pas une validation d'exécution complète tant que ce lanceur n'est pas corrigé séparément.

### Étape 1a-wsl : Configuration WSL OpenSpiel (GT-13, GT-17) — Windows uniquement

Sous Linux et macOS, lancez seulement `bash setup_wsl_openspiel.sh` depuis ce répertoire : le script enregistre lui-même le kernel `gametheory-wsl`. Les deux blocs ci-dessous concernent Windows.

```bash
# Dans WSL Ubuntu
cd /mnt/d/CoursIA/MyIA.AI.Notebooks/GameTheory/scripts
bash setup_wsl_openspiel.sh
```

```powershell
# PowerShell Windows
cd D:\CoursIA\MyIA.AI.Notebooks\GameTheory\scripts
.\setup_wsl_kernel.ps1
```

### Étape 1b : Configuration WSL Lean 4 (notebooks b) — Windows uniquement

```bash
# Dans WSL Ubuntu
cd /mnt/d/CoursIA/MyIA.AI.Notebooks/GameTheory/scripts
bash setup_wsl_lean4.sh
```

```powershell
# PowerShell Windows
cd D:\CoursIA\MyIA.AI.Notebooks\GameTheory\scripts
.\setup_lean4_kernel.ps1
```

### Étape 2 : Validation

```bash
# Windows, ou Linux/macOS natif (la validation suit la plateforme)
python scripts/validate_lean_setup.py

# WSL
python scripts/validate_lean_setup.py --wsl
```

### Étape 3 : Redémarrer VSCode

Fermer et rouvrir complètement VSCode pour que les nouveaux kernels soient détectés.

## Architecture des kernels

Les notebooks Lean natifs sont suffixés `-b` (kernel Lean 4) ; les notebooks Python miroirs sont suffixés `-c` quand un parallèle Python existe.

Dans ce tableau, « Windows » et « WSL » décrivent un poste Windows. Sous Linux et macOS, les notebooks Lean utilisent le kernel natif `lean4-wsl`. Pour GT-13 et GT-17, `open_spiel` s'installe par `pip` (Étape 0), et le kernel déclaré `gametheory-wsl` se remplace par un kernel Python local.

| Notebook | Kernel | Description |
|----------|--------|-------------|
| `GameTheory-1` à `GameTheory-12`, `-14`, `-16` | Python (Windows) | Notebooks Python classiques (Nashpy, sympy, networkx) |
| `GameTheory-02b-Lean-Definitions-Lean` | **Lean 4 (WSL)** | Définitions formelles, cellules Lean natives |
| `GameTheory-04b-Lean-NashExistence-Lean` | **Lean 4 (WSL)** | Existence d'un équilibre de Nash, cellules Lean natives |
| `GameTheory-04c-NashExistence-Python` | Python (Windows) | Miroir numérique (sympy, scipy) |
| `GameTheory-08b-Lean-CombinatorialGames-Lean` | **Lean 4 (WSL)** | PGame mathlib, cellules Lean natives |
| `GameTheory-08c-CombinatorialGames-Python` | Python (Windows) | Miroir Sprague-Grundy en Python |
| `GameTheory-11b-Lean-BayesianGamesExt-Lean` | **Lean 4 (WSL)** | Jeux bayésiens, enchère de Vickrey, valeur de l'information |
| `GameTheory-13-ImperfectInfo-CFR-Python` | Python (WSL) | OpenSpiel CFR (WSL requis : pas de wheel Windows) |
| `GameTheory-15-CooperativeGames-Python` | Python (Windows) | Solutions coopératives (Shapley, core, nucleolus) |
| `GameTheory-15b-Lean-CooperativeGames-Lean` | **Lean 4 (WSL)** | Formalisation Shapley (Lean 4) |
| `Coalitions-07-Core-LP-Nucleole-Python` | Python (Windows) | Miroir Python du calcul Shapley |
| `GameTheory-17-MultiAgent-RL-Python` | Python (WSL) | OpenSpiel multi-agent RL (idem GT-13, WSL requis) |
| `SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean` | **Lean 4 (WSL)** | Arrow, Sen, électeur médian |

## Troubleshooting

### Kernel ne démarre pas

```bash
# Verifier les logs du wrapper (Windows ; ailleurs : cat ~/.lean4-wrapper.log)
wsl -d Ubuntu -- cat ~/.lean4-wrapper.log
```

### Le kernel Lean s'arrête au démarrage

Jupyter affiche seulement `Kernel died before replying to kernel_info`. La cause est écrite dans la sortie d'erreur du kernel et dans `~/.lean4-wrapper.log`. Deux messages reviennent :

- **`REPL/toolchain divergence`** : le REPL installé n'a pas la version de Lean du notebook. Relancer `setup_wsl_lean4.sh`, qui en installe deux, ou compiler la version nommée par le message, depuis la racine du dépôt :

  ```bash
  python scripts/lean/setup_native_lean4_import.py build-repl v4.35.0
  ```

- **`no lean-toolchain found from execution directory`** : le notebook est rangé dans un dossier où rien n'indique la version de Lean. Les notebooks `b` de ce dossier qui n'importent aucun lake (`02b`, `04b`, `08b`, `11b`, `15b`) s'exécutent depuis le lake `lean_game_defs`, qui n'a aucune dépendance à télécharger :

  ```bash
  python scripts/notebook_tools/notebook_tools.py execute MyIA.AI.Notebooks/GameTheory/GameTheory-02b-Lean-Definitions-Lean.ipynb --cwd MyIA.AI.Notebooks/GameTheory/lean_game_defs
  ```

  `05b` importe le lake `minimax_lean`, qui dépend de Mathlib : compiler ce lake d'abord (`lake exe cache get`, puis `lake build`) et le passer à `--cwd`. La [table des notebooks et des lakes](../../../docs/reference/lean-notebook-lake-map.md) donne le lake de chaque notebook.

### lean4_jupyter non installé

```bash
# Dans WSL, ou directement sous Linux/macOS
bash scripts/setup_wsl_lean4.sh
```

Le paquet `lean4_jupyter` publié sur PyPI ne fonctionne pas avec ces notebooks : le script installe la version corrigée que le dépôt épingle.

### Connection file manquant

Ceci peut arriver si VSCode passe des chemins Windows malformés. Le wrapper gère ce cas automatiquement. Si le problème persiste :

1. Redémarrer VSCode complètement
2. Vérifier que WSL Ubuntu est bien installé : `wsl -l -v`
3. Vérifier le chemin du wrapper : `wsl -d Ubuntu -- ls -la ~/.lean4-kernel-wrapper.py`

## Dépendances

### Lean 4 (via elan)
- Lean 4, aux versions des fichiers `lean-toolchain` du dépôt (elan les télécharge à la demande)
- Lake (fourni avec Lean)
- Un REPL par version de Lean utilisée (pour lean4_jupyter)

### Python (dans WSL)
- lean4_jupyter
- ipykernel
- pyyaml

### Python (Windows)
- nashpy
- numpy
- sympy (pour calculs Shapley)
- matplotlib
- networkx
