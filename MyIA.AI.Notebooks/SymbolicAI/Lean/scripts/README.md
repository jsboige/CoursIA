# Scripts Lean

Ce répertoire contient les scripts de configuration, de validation et de maintenance des notebooks Lean.

**Toutes les commandes de ce document se lancent depuis le dossier de la série**, `MyIA.AI.Notebooks/SymbolicAI/Lean/` (le dossier parent de celui-ci) :

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Lean
```

Elles s'écrivent avec `python` : utilisez l'interpréteur où sont installés `jupyter`, `papermill` et les paquets de la série.

## Structure

```
scripts/
├── validate_lean_setup.py   # Validation de l'environnement (Windows, WSL, Linux, macOS)
├── verify_lean.py           # Vérification des notebooks de la série
├── notebook_utils.py        # Utilitaires notebooks (list, format, info)
├── demo_manager.py          # Démonstrations du notebook Lean-09
├── lean4-kernel-wrapper.py  # Source de référence du wrapper du noyau Lean 4
├── setup_wsl_python.sh      # Environnement Python WSL (Windows)
├── tests/                   # Tests
└── _archive/                # Anciens scripts à usage unique
```

## Scripts principaux

### validate_lean_setup.py

Validation rapide de l'environnement Lean. Le script choisit la liste des composants selon le système.

```bash
python scripts/validate_lean_setup.py
```

| Système | Ce qui est vérifié |
|---------|--------------------|
| Linux, macOS | Python, elan, Lean, Lake, REPL, `lean4_jupyter` dans l'interpréteur du noyau, `python-dotenv`, `openai`, `anthropic`, noyaux `lean4-wsl` et `python3`, wrapper, `.env`, `lean_runner.py` |
| Windows | Python, elan, Lean, Lake (ou installation dans WSL), `lean4-jupyter`, `python-dotenv`, `openai`, `anthropic`, noyaux `lean4` et `python3-wsl`, wrapper, `.env`, `lean_runner.py` |

Sous Windows, la partie installée dans WSL se vérifie depuis WSL, dans le même dossier :

```bash
python3 scripts/validate_lean_setup.py --wsl
```

Sous Linux ou macOS, `--wsl` n'a pas d'objet : la validation habituelle est lancée à la place.

Le code de retour vaut 0 si tous les composants sont présents, 1 sinon. Sur un clone neuf, `.env` manque : copiez `.env.example` vers `.env` et renseignez vos clés.

Un noyau est reconnu par son nom exact, sans tenir compte de la casse. Un autre noyau qui commence par le même nom ne compte pas : `python3-wsl` et `python3-lean` ne remplacent pas `python3`, que la validation Linux et macOS contrôle. Les variantes connues de la série sont nommées dans le script : les noyaux `lean4-wsl-<projet>` (`lean4-wsl-conway`, `lean4-wsl-groth16200`, `lean4-wsl-linear`, `lean4-wsl-perc`, etc.) valent pour `lean4-wsl`, et sous Windows `lean4` accepte le noyau `lean4-wsl` et ses variantes.

### verify_lean.py

Vérification des notebooks `Lean-*.ipynb` du dossier de la série (les sous-dossiers ne sont pas parcourus).

```bash
# Structure de tous les notebooks, sans exécution
python scripts/verify_lean.py --quick

# Même chose, avec l'état de l'installation Lean
python scripts/verify_lean.py --check-env

# Un ou plusieurs notebooks choisis
python scripts/verify_lean.py --notebook Lean-7
python scripts/verify_lean.py --notebook Lean-7,Lean-8

# Seulement les notebooks qui déclarent un noyau Python
python scripts/verify_lean.py --quick --python-only

# Exécuter un notebook avec Papermill
python scripts/verify_lean.py --execute --notebook Lean-02

# Exécuter un notebook cellule par cellule
python scripts/verify_lean.py --cell-by-cell --notebook Lean-02
```

Le code de retour vaut 1 si une exécution échoue. Une erreur Lean ordinaire (preuve fausse, nom inconnu) s'affiche comme une sortie et n'est pas comptée comme un échec : lisez les sorties.

`Lean-7` désigne `Lean-07-...` seulement : pour `Lean-07b-...`, écrivez `Lean-7b`.

L'exécution utilise le noyau que le notebook déclare. Si ce noyau Python n'existe pas sur la machine (`python3-wsl`, `python3-lean`), `python3` le remplace. Les copies exécutées vont dans le dossier temporaire du système : le dépôt n'est pas modifié par le script.

Sans `--notebook`, `--execute` et `--cell-by-cell` lancent toute la série : c'est long, plusieurs noyaux sont nécessaires (Lean, Python, .NET, Rust) et certains notebooks appellent un modèle de langage payant si `.env` contient une clé.

### notebook_utils.py

Utilitaires pour lire et mettre en forme un notebook. Le chemin du notebook est relatif au dossier courant.

```bash
# Lister les cellules
python scripts/notebook_utils.py list Lean-09-SK-Multi-Agents-Lean-Python.ipynb

# Informations sur le notebook
python scripts/notebook_utils.py info Lean-09-SK-Multi-Agents-Lean-Python.ipynb

# Source d'une cellule (numéro donné par list)
python scripts/notebook_utils.py get-source Lean-09-SK-Multi-Agents-Lean-Python.ipynb 43

# Sortie d'une cellule
python scripts/notebook_utils.py get-output Lean-09-SK-Multi-Agents-Lean-Python.ipynb 43

# Voir les cellules markdown que format changerait
python scripts/notebook_utils.py format Lean-09-SK-Multi-Agents-Lean-Python.ipynb --dry-run

# Appliquer : cette commande MODIFIE le notebook
python scripts/notebook_utils.py format Lean-09-SK-Multi-Agents-Lean-Python.ipynb
```

`format` ajoute les lignes vides manquantes autour des titres et des blocs de code, et réduit les lignes vides doublées. Il ne touche pas au contenu des blocs de code. Relisez la liste donnée par `--dry-run` avant d'appliquer. Les textes générés par `demo_manager.py` sont déjà à la forme que `format` laisse.

### demo_manager.py

Les quatre démonstrations de `Lean-09-SK-Multi-Agents-Lean-Python.ipynb` sont décrites dans `DEFAULT_DEMOS`. Le script gère dix cellules du notebook, repérées par leur identifiant.

```bash
# Afficher la configuration
python scripts/demo_manager.py show

# Lister les cellules dont le texte diffère de la configuration
python scripts/demo_manager.py update --dry-run

# Réécrire ces cellules : cette commande MODIFIE le notebook s'il y en a
python scripts/demo_manager.py update

# Aperçu d'un échange de deux démonstrations (rien n'est écrit)
python scripts/demo_manager.py reorder 2 3
```

Sur le notebook du dépôt, `update --dry-run` n'annonce aucune cellule à réécrire. Les lignes vides relèvent de `format` : `update` ne réécrit pas une cellule markdown que `format` ramène au texte de sa définition. Après `format`, `update --dry-run` n'annonce donc rien non plus. Une annonce différente signifie que le notebook a été corrigé à la main : reportez la correction dans `demo_manager.py` avant de lancer `update`, sinon elle serait écrasée. Après un `update` qui change une cellule de code, ré-exécutez le notebook.

### setup_wsl_python.sh

Sous Windows, crée dans WSL l'environnement Python `~/.python3-wsl-venv` des notebooks qui déclarent le noyau `python3-wsl`. Sous Linux et macOS, Lean-01 installe ces paquets par `pip`.

```bash
bash scripts/setup_wsl_python.sh
```

**Installe** : `python-dotenv`, `openai`, `anthropic`, `matplotlib`, `ipykernel`, `semantic-kernel`. Le script tourne aussi sous Linux, mais il n'enregistre aucun noyau Jupyter : sous Linux ou macOS, installez plutôt ces paquets dans votre environnement et choisissez le noyau `python3`.

### lean4-kernel-wrapper.py

Wrapper qui lance le noyau Lean 4 dans le bon projet Lake (via WSL sous Windows, natif sous Linux et macOS). Jupyter l'utilise à travers le noyau `lean4-wsl`, dont le nom est le même sur toutes les plateformes.

## Utilisation typique

### Première installation

Sous Linux ou macOS (détails : [setup-linux-macos.md](../../../../docs/reference/setup-linux-macos.md)) :

```bash
bash ../../GameTheory/scripts/setup_wsl_lean4.sh
pip install python-dotenv openai anthropic ipykernel
cp -n .env.example .env
python scripts/validate_lean_setup.py
```

Sous Windows, ouvrez et exécutez `Lean-01-Setup-Lean-Python.ipynb`, puis :

```bash
python scripts/validate_lean_setup.py
```

Pour les notebooks qui utilisent WSL, depuis WSL :

```bash
bash scripts/setup_wsl_python.sh
python3 scripts/validate_lean_setup.py --wsl
```

### Avant de commiter un notebook

```bash
python scripts/validate_lean_setup.py
python scripts/verify_lean.py --quick
```

## Tests

Les tests suivants n'ont besoin ni de LeanDojo ni de WSL (`pip install pytest`) :

```bash
python -m pytest scripts/tests/test_verify_lean.py scripts/tests/test_demo_manager.py scripts/tests/test_notebook_utils.py scripts/tests/test_count_sorry.py scripts/tests/test_lean_notebook_utils.py scripts/tests/test_lean_runner.py scripts/tests/test_lean_runner_wsl.py
```

Les fichiers `test_leandojo_*.py` demandent LeanDojo (et un jeton GitHub), et `test_wsl_lean4_jupyter.py` demande WSL. Lancer tout le dossier `scripts/tests/` sans ces outils fait donc échouer les tests LeanDojo.

## Archive

Le dossier [`_archive/`](_archive/README.md) contient 38 scripts à usage unique écrits pendant la mise au point des notebooks :

- 15 `fix_*.py` : corrections ponctuelles
- 10 `update_*.py` : anciennes mises à jour, dont les essais qui ont précédé `demo_manager.py`
- 2 `test_*.py` : essais ponctuels
- 11 autres scripts (ajout, analyse, réorganisation, validation)

Ils sont conservés pour référence. Ne les lancez pas sur les notebooks actuels.

## Structure de la série

```
MyIA.AI.Notebooks/SymbolicAI/Lean/
├── Lean-*.ipynb        # Notebooks de la série (liste : ../README.md)
├── lean_runner.py      # Backend Python pour Lean
├── lean-toolchain      # Version de Lean des notebooks sans projet Lake
├── .env.example        # Modèle de configuration (à copier vers .env)
└── scripts/            # CE RÉPERTOIRE
```

La version de Lean se lit dans les fichiers `lean-toolchain` ; elan la télécharge à la demande.

## Sortie attendue

Fin de `validate_lean_setup.py` sous Linux, sur un clone neuf où Lean est installé mais où `.env` n'a pas encore été créé (les versions varient) :

```text
OK Python 3.13
OK elan: elan 4.5.0 (...)
OK Lean 4: Lean (version 4.35.0, ...)
OK Lake: Lake version 5.0.0-src+... (Lean version 4.35.0)
OK REPL Lean: ~/.elan/bin/repl
OK lean4_jupyter (interpreteur du noyau: ~/.lean4-venv/bin/python3)
OK python-dotenv: unknown
OK openai: 3.74.1
OK anthropic: 2.24.0
OK Kernel Jupyter: lean4-wsl
OK Kernel Jupyter: python3
OK kernel.json (lean4-wsl): wrapper Python v5 correct
X .env: Fichier manquant (...)
OK lean_runner.py: OK (...)

! Composants OK: 13/14
```

Une fois `.env` renseigné, la dernière ligne devient `Tous les composants OK (14/14)`.

## Dépannage

### Un paquet Python manque

```bash
pip install python-dotenv openai anthropic ipykernel
```

### Environnement Python WSL abîmé (Windows, depuis WSL)

```bash
rm -rf ~/.python3-wsl-venv
bash scripts/setup_wsl_python.sh
```

### Le noyau Python 3 (WSL) ne démarre pas (Windows)

```bash
# Le noyau est-il enregistré ?
python -m jupyter kernelspec list

# python-dotenv est-il installé dans WSL ?
wsl ~/.python3-wsl-venv/bin/python3 -c "import dotenv; print('ok')"
```
