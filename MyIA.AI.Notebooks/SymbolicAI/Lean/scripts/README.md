# Scripts Lean

Ce répertoire contient les scripts de configuration, validation et maintenance pour les notebooks Lean.

## Structure

```
scripts/
├── validate_lean_setup.py   # Validation environnement (Windows/WSL)
├── verify_lean.py           # Verification complete des notebooks
├── notebook_utils.py        # Utilitaires notebooks (list, format, info)
├── demo_manager.py          # Gestion des DEMOs Lean-9
├── lean4-kernel-wrapper.py  # Wrapper du kernel lean4-wsl
├── setup_wsl_python.sh      # Setup Python WSL
├── tests/                   # Tests unitaires
│   ├── test_leandojo_basic.py
│   ├── test_leandojo_repos.py
│   └── test_wsl_lean4_jupyter.py
└── archive/                 # Scripts temporaires archives (32 scripts)
```

## Scripts Principaux

### validate_lean_setup.py

Validation rapide de l'environnement Lean.

```bash
# Validation Windows
python scripts/validate_lean_setup.py

# Validation WSL
python scripts/validate_lean_setup.py --wsl
```

**Vérifie** : Python, elan, Lean 4, Lake, packages (lean4-jupyter, openai, anthropic), kernels Jupyter, .env, lean_runner.py

### verify_lean.py

Vérification complète avec exécution de notebooks.

```bash
# Verification rapide (structure uniquement)
python scripts/verify_lean.py --quick

# Verification environnement
python scripts/verify_lean.py --check-env

# Execution via Papermill
python scripts/verify_lean.py --execute

# Execution cellule par cellule
python scripts/verify_lean.py --cell-by-cell

# Notebooks Python uniquement
python scripts/verify_lean.py --python-only

# Notebook specifique
python scripts/verify_lean.py --notebook Lean-7
```

### notebook_utils.py

Utilitaires pour manipuler les notebooks Jupyter.

```bash
# Lister les cellules
python scripts/notebook_utils.py list ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb

# Formater le markdown (ajoute lignes vides)
python scripts/notebook_utils.py format ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb

# Apercu sans modification
python scripts/notebook_utils.py format ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb --dry-run

# Informations notebook
python scripts/notebook_utils.py info ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb

# Obtenir le source d'une cellule
python scripts/notebook_utils.py get-source ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb 39

# Obtenir l'output d'une cellule
python scripts/notebook_utils.py get-output ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb 39
```

### demo_manager.py

Gestion centralisée des démonstrations Lean-9.

```bash
# Afficher la configuration actuelle
python scripts/demo_manager.py show

# Mettre a jour le notebook avec les DEMOs
python scripts/demo_manager.py update

# Apercu sans modification
python scripts/demo_manager.py update --dry-run

# Echanger deux demos (ex: DEMO_2 <-> DEMO_3)
python scripts/demo_manager.py reorder 2 3
```

**Pour modifier les DEMOs** : Éditer `DEFAULT_DEMOS` dans `demo_manager.py`, puis exécuter `update`.

### setup_wsl_python.sh

Sous Windows, configure l'environnement Python dans WSL pour les notebooks 7-9. Sous Linux et macOS, Lean-01 installe ces paquets par `pip`.

```bash
bash scripts/setup_wsl_python.sh
```

**Installe** : venv Python, ipykernel, python-dotenv, openai, anthropic, semantic-kernel

### lean4-kernel-wrapper.py

Wrapper du kernel `lean4-wsl` (via WSL sous Windows, natif sous Linux et macOS). Utilisé automatiquement par Jupyter.

## Utilisation Typique

### Première Installation

```bash
# 1. Ouvrir et executer Lean-01-Setup-Lean-Python.ipynb (toutes les cellules)

# 2. Valider l'installation Windows
python scripts/validate_lean_setup.py

# 3. Sous Windows, si notebooks 7-9 necessaires, configurer WSL
bash scripts/setup_wsl_python.sh

# 4. Sous Windows, valider l'installation WSL
python scripts/validate_lean_setup.py --wsl
```

### Vérification Quotidienne

```bash
# Verifier que tout est OK avant de lancer les notebooks
python scripts/validate_lean_setup.py
```

### Modification des DEMOs

```bash
# 1. Editer DEFAULT_DEMOS dans demo_manager.py
# 2. Verifier les changements
python scripts/demo_manager.py show

# 3. Appliquer au notebook
python scripts/demo_manager.py update
```

### Formatage Markdown

```bash
# Corriger le formatage (lignes vides manquantes)
python scripts/notebook_utils.py format ../Lean-09-SK-Multi-Agents-Lean-Python.ipynb
```

## Tests Unitaires

```bash
# Executer tous les tests
python -m pytest scripts/tests/

# Test specifique
python -m pytest scripts/tests/test_leandojo_basic.py
```

## Archive

Le dossier `archive/` contient 32 scripts temporaires utilisés pendant le développement :

- `fix_*.py` - Corrections ponctuelles
- `update_demos_*.py` - Anciennes versions de demo_manager
- `test_*.py` - Tests ponctuels
- Autres scripts one-shot

Ces scripts sont conservés pour référence mais ne sont plus nécessaires.

## Structure du Projet

```
MyIA.AI.Notebooks/SymbolicAI/Lean/
├── Lean-01-Setup-Lean-Python.ipynb              # Installation
├── Lean-02-Dependent-Types-Lean.ipynb    # Types dependants
├── Lean-03-Propositions-Proofs-Lean.ipynb # Logique propositionnelle
├── Lean-04-Quantifiers-Lean.ipynb        # Quantificateurs
├── Lean-05-Tactics-Lean.ipynb            # Tactiques
├── Lean-06-Mathlib-Essentials-Lean.ipynb # Mathlib4
├── Lean-07-LLM-Integration-Lean-Python.ipynb    # Windows : Python WSL requis
├── Lean-08-Agentic-Proving-Python.ipynb    # Windows : Python WSL requis
├── Lean-09-SK-Multi-Agents-Lean-Python.ipynb    # Windows : Python WSL requis
├── lean_runner.py                  # Backend Python pour Lean
├── .env                            # Configuration API
└── scripts/                        # CE RÉPERTOIRE
```

## Dépendances Python

### Windows (kernel Python standard)

- `lean4-jupyter` - Kernel Jupyter pour Lean
- `python-dotenv` - Chargement .env
- `openai` - API OpenAI (notebooks 7-9)
- `anthropic` - API Claude (notebooks 7-9, optionnel)

### WSL (kernel Python 3 WSL)

- Installées dans `~/.python3-wsl-venv/`
- `ipykernel` - Kernel Jupyter
- `python-dotenv` - Chargement .env
- `openai` - API OpenAI
- `anthropic` - API Claude

## Validation Attendue

Sortie normale de `validate_lean_setup.py` :

```text
OK Python 3.13
OK elan: elan 4.1.2
OK Lean 4: Lean (version 4.27.0, ...)
OK Lake: lake 4.27.0
OK lean4-jupyter: 0.0.2
OK python-dotenv: 1.0.0
OK openai: 1.109.1
OK anthropic: 0.x.x
OK Kernel Jupyter: lean4
OK Kernel Jupyter: python3-wsl
OK .env: Present avec 3/3 cles
OK lean_runner.py: OK (51186 bytes)

Tous les composants OK (12/12)
```

## Troubleshooting

### anthropic non installé

```bash
pip install anthropic
```

### Venv WSL corrompu

```bash
rm -rf ~/.python3-wsl-venv
bash scripts/setup_wsl_python.sh
```

### Kernel Python 3 (WSL) ne démarre pas

```bash
# Verifier les logs wrapper
wsl cat ~/.python3-wrapper.log

# Reinstaller le kernel
python scripts/validate_lean_setup.py
```

### .env non chargé dans notebooks 7-9

```bash
wsl ~/.python3-wsl-venv/bin/python3 -c "import dotenv; print(dotenv.__version__)"
```

## Maintenance

Avant chaque commit :

```bash
# 1. Valider l'environnement
python scripts/validate_lean_setup.py

# 2. Verifier la structure des notebooks
python scripts/verify_lean.py --quick

# 3. Executer les tests
python -m pytest scripts/tests/
```
