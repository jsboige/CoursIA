# Scripts Lean — du diagnostic à la première cellule exécutée

[↑ Série Lean](../README.md) · [Installation](../Lean-01-Setup-Lean-Python.ipynb) · [Démonstrations multi-agents](../Lean-09-SK-Multi-Agents-Lean-Python.ipynb)

Une cellule affiche le résultat d’une démonstration. Que se passera-t-il si on la relance ? Dans Lean-09, on peut lire le nom du modèle utilisé lors d’un essai précédent, retrouver le commutateur qui autorise les appels réels et vérifier quel noyau demande le carnet. **Ces trois renseignements sont accessibles avant de démarrer Jupyter.** Ils permettent de choisir la prochaine opération en connaissance de cause.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer un carnet**, commencez par [lire Lean-09](#lire-lean-09). Il suffit de Python et du fichier enregistré.
- **Pour préparer un cours**, vérifiez [le poste et le noyau](#le-poste-et-le-noyau), puis [le périmètre de l’exécution](#du-contrôle-à-lexécution).
- **Pour modifier une démonstration**, comparez [les cellules du gestionnaire](#les-cellules-du-gestionnaire) à celles du carnet ouvert. Deux textes diffèrent aujourd’hui : lancer `update` sans les reporter effacerait des retouches.

## Parcours principal — De la découverte à l’expérimentation

Toutes les commandes de ce document se lancent depuis [le dossier de la série](../README.md), `MyIA.AI.Notebooks/SymbolicAI/Lean/`, un niveau au-dessus de `scripts/`. Utilisez l’interpréteur Python où sont installés `jupyter`, `papermill` et les paquets de la série.

| Étape | Outil | Ce qu'on y apprend | Effet |
|---|---|---|---|
| 01 | [notebook_utils.py](notebook_utils.py) | Distinguer une source, une sortie enregistrée et les métadonnées du noyau. | Lecture, sauf formatage demandé. |
| 02 | [validate_lean_setup.py](validate_lean_setup.py) | Localiser un défaut d’installation sous Windows, WSL, Linux ou macOS. | Lance des commandes et importe des modules. |
| 03 | [verify_lean.py](verify_lean.py) | Séparer la validation de la structure du rejeu des cellules. | Peut lancer des noyaux et produire des fichiers. |
| 04 | [setup_wsl_python.sh](setup_wsl_python.sh) | Préparer l’environnement Python des carnets qui déclarent le noyau `python3-wsl`. | Installe ou met à jour des paquets ; hors WSL, enregistre aussi le noyau. |
| 05 | [lean4-kernel-wrapper.py](lean4-kernel-wrapper.py) | Relier la version de Lean du projet au processus interactif qui sert Jupyter. | Démarre le noyau, écrit un journal et peut créer un lien de compatibilité. |
| 06 | [demo_manager.py](demo_manager.py) | Comparer les démonstrations prévues par le script à celles du carnet. | La commande `update` réécrit les cellules dont le texte diffère. |

### Lire Lean-09

Dans les exemples Bash, la variable `nb` désigne le carnet situé dans le dossier de la série.

```bash
nb=Lean-09-SK-Multi-Agents-Lean-Python.ipynb
python scripts/notebook_utils.py info "$nb"
python scripts/notebook_utils.py list "$nb"
python scripts/notebook_utils.py get-source "$nb" 39
python scripts/notebook_utils.py get-output "$nb" 39
python scripts/notebook_utils.py get-output "$nb" 43
```

Les indices commencent à zéro. Repérez la cellule de configuration dans la liste avant de reprendre l’indice 39. Sa source contient `USE_LLM_MODE`. Sa sortie donne le mode annoncé lors d’une exécution antérieure. La cellule 43 porte la première démonstration : sa sortie nomme le fournisseur et le modèle retenus ce jour-là. Le noyau indiqué par `info`, ici `python3-lean`, est celui que le fichier demande. Sa présence sur votre poste reste à vérifier.

Une sortie vide mérite un coup d’œil au carnet lui-même. `get-output` extrait les flux de texte et le texte brut des résultats d’évaluation. Une image affichée par la cellule peut donc lui échapper.

## Installation et prérequis

### Le poste et le noyau

Sous Windows, ouvrez et exécutez le [carnet de configuration](../Lean-01-Setup-Lean-Python.ipynb), puis lancez le diagnostic.

```powershell
python scripts/validate_lean_setup.py
jupyter kernelspec list
```

Sous Linux ou macOS, la première installation demande la chaîne Lean, les paquets Python et un fichier `.env`. Le [guide Linux et macOS](../../../../docs/reference/setup-linux-macos.md) donne le détail.

```bash
bash ../../GameTheory/scripts/setup_wsl_lean4.sh
pip install python-dotenv openai anthropic ipykernel
cp -n .env.example .env
python scripts/validate_lean_setup.py
```

Le validateur choisit la liste des composants selon le système.

| Système | Ce qui est vérifié |
|---|---|
| Linux, macOS | Python, elan, Lean, Lake, REPL, `lean4_jupyter` dans l’interpréteur du noyau, `python-dotenv`, `openai`, `anthropic`, noyaux `lean4-wsl` et `python3`, wrapper, `.env`, [lean_runner.py](../lean_runner.py) |
| Windows | Python, elan, Lean, Lake (ou installation dans WSL), `lean4-jupyter`, `python-dotenv`, `openai`, `anthropic`, noyaux `lean4` et `python3-wsl`, wrapper, `.env`, `lean_runner.py` |

Lisez les avertissements au-dessus du bilan. Le code de retour vaut 0 si tous les composants sont présents, 1 sinon. Sur un clone neuf, `.env` manque : copiez `.env.example` vers `.env` et renseignez vos clés. Sous Linux, avec Lean installé mais sans ce fichier, le bilan se termine par `Composants OK: 13/14` ; une fois `.env` renseigné, il devient `Tous les composants OK (14/14)`.

Un noyau est reconnu par son nom exact, sans tenir compte de la casse. `python3-wsl` et `python3-lean` ne remplacent donc pas `python3`, que la validation Linux et macOS contrôle. Les variantes `lean4-wsl-<projet>` nommées dans le script, comme `lean4-wsl-conway` ou `lean4-wsl-linear`, valent pour `lean4-wsl`. Sous Windows, `lean4` accepte aussi `lean4-wsl` et ses variantes.

Quand le noyau `lean4-wsl` délègue à WSL, la chaîne Lean se vérifie côté Linux. Si le [contrôle commun du noyau](../../../../scripts/lean/lean_kernel_check.py) est introuvable, le validateur peut aussi sauter ce contrôle en le signalant.

Dans un terminal WSL, depuis le même dossier du dépôt, commencez par le diagnostic. Si les dépendances Python manquent, le script d’installation crée ou réutilise `~/.python3-wsl-venv` et installe `python-dotenv`, `openai`, `anthropic`, `matplotlib`, `ipykernel` et `semantic-kernel`.

```bash
python3 scripts/validate_lean_setup.py --wsl
# Si le diagnostic signale un environnement Python à préparer
bash scripts/setup_wsl_python.sh
python3 scripts/validate_lean_setup.py --wsl
```

Sous Linux ou macOS, `--wsl` n’a pas d’objet : la validation habituelle est lancée à la place. Le carnet Lean-01 y installe aussi les paquets de la série par `pip`, et `setup_wsl_python.sh` enregistre le noyau `python3-wsl` sur son environnement. Sous WSL, le script n’enregistre aucun noyau : la déclaration auprès du Jupyter qui ouvrira le carnet reste une étape distincte.

Jupyter passe par le noyau `lean4-wsl`, dont le nom est le même sur toutes les plateformes. Son wrapper, dont [lean4-kernel-wrapper.py](lean4-kernel-wrapper.py) est la source de référence, démarre Lean 4 dans le bon projet Lake, via WSL sous Windows, en natif sous Linux et macOS. La version de Lean se lit dans les fichiers `lean-toolchain` ; elan la télécharge à la demande. Si le noyau **Lean** échoue au démarrage, cherchez dans `~/.lean4-wrapper.log` le répertoire retenu, le fichier `lean-toolchain` et la version du REPL, le processus qui reçoit les commandes Lean. Un même poste peut héberger plusieurs projets qui demandent des versions différentes.

## Approfondissements — Licence et master

### Du contrôle à l’exécution

```bash
python scripts/verify_lean.py --quick
python scripts/verify_lean.py --check-env
python scripts/verify_lean.py --quick --python-only
```

Le premier passage examine les carnets `Lean-*.ipynb` du dossier de la série, sans parcourir les sous-dossiers, et les fichiers d’appui. Le deuxième interroge aussi l’environnement. Le troisième garde les seuls carnets qui déclarent un noyau Python. **Un contrôle de structure entièrement vert ne dit pas que les cellules s’exécutent.**

Pour exécuter un carnet, choisissez une des deux méthodes après lecture de ses cellules. Les filtres `--notebook` et `--python-only` restreignent le contrôle de structure comme l’exécution. `--notebook` accepte une liste séparée par des virgules, par exemple `Lean-7,Lean-8`. `Lean-7` désigne `Lean-07` seulement : pour `Lean-07b`, écrivez `Lean-7b`.

```bash
python scripts/verify_lean.py --cell-by-cell --notebook Lean-02 --verbose
python scripts/verify_lean.py --execute --notebook Lean-02
```

La première commande passe par `jupyter_client` et plafonne l’attente par cellule à 60 secondes. La seconde appelle Papermill et range la copie exécutée dans le dossier temporaire du système : le script ne modifie pas le dépôt. Le noyau utilisé est celui que le carnet déclare ; si un noyau Python déclaré, comme `python3-wsl` ou `python3-lean`, manque sur la machine, `python3` le remplace. Dans les deux cas, le code lancé garde ses effets habituels.

Le code de retour vaut 1 si le contrôle relève un carnet en erreur ou manquant, ou si une exécution échoue. Une erreur Lean ordinaire (preuve fausse, nom inconnu) s’affiche comme une sortie et n’est pas comptée comme un échec : lisez les sorties.

Sans `--notebook`, `--execute` et `--cell-by-cell` lancent toute la série. C’est long, plusieurs noyaux sont nécessaires (Lean, Python, .NET, Rust) et certains carnets appellent un modèle de langage payant si `.env` contient une clé. En élargissant la sélection aux carnets d’agents, examinez les appels réseau, les identifiants nécessaires et le coût éventuel du modèle.

### Les cellules du gestionnaire

```bash
python scripts/demo_manager.py show
python scripts/demo_manager.py update --dry-run
python scripts/demo_manager.py reorder 2 3
python scripts/notebook_utils.py format "$nb" --dry-run
```

Le premier aperçu décrit `DEFAULT_DEMOS`, les quatre démonstrations de Lean-09. Le deuxième liste les cellules dont le texte diffère de cette configuration : le script gère dix cellules du carnet, qu’il retrouve par leur identifiant. Le troisième montre l’échange de deux démonstrations sans rien écrire. Pour garder cet ordre, modifiez `DEFAULT_DEMOS`, puis lancez `update`.

Sur le carnet du dépôt, `update --dry-run` annonce aujourd’hui deux cellules, `demo1_md` (indice 42) et `demo2_md` (indice 44). Leur paragraphe « Lecture de la sortie » a été récrit dans le carnet sans être reporté dans `demo_manager.py`. **Reportez-le avant de lancer `update`**, sinon la retouche serait écrasée. Après un `update` qui change une cellule de code, ré-exécutez le carnet.

Le dernier aperçu concerne un autre type d’écriture. `format` ajoute les lignes vides manquantes autour des titres et des blocs de code, réduit les lignes vides doublées et laisse intact le contenu de ces blocs. Il réenregistre le fichier quand on retire `--dry-run`. Essayez-le sur une copie et comparez les sources avant de reporter les changements. Les textes générés par `demo_manager.py` sont déjà à la forme que `format` laisse, et `update` ne réécrit pas une cellule Markdown que `format` ramène au texte de sa définition.

## Pour aller plus loin — Recherche

### Reproduire un échec

Pour rendre un diagnostic utile à un autre poste, relevez le nom du noyau demandé, celui du noyau réellement lancé, la version de Lean et la première cellule en échec. Confrontez sa source à la dernière sortie enregistrée. Un changement de version et un déplacement de cellule peuvent laisser exactement la même ancienne sortie à l’écran.

Les suites ci-dessous ne demandent ni LeanDojo ni WSL. Elles couvrent notamment la sélection des carnets, la découverte du projet, le gestionnaire, les utilitaires de carnet, le compte des `sorry` et le lanceur Lean. Installez `pytest` au besoin (`pip install pytest`).

```bash
python -m pytest -q scripts/tests/test_verify_lean.py scripts/tests/test_demo_manager.py scripts/tests/test_notebook_utils.py scripts/tests/test_count_sorry.py scripts/tests/test_lean_notebook_utils.py scripts/tests/test_lean_runner.py scripts/tests/test_lean_runner_wsl.py
```

Les fichiers `test_leandojo_*.py` demandent LeanDojo (et un jeton GitHub), et `test_wsl_lean4_jupyter.py` demande WSL.

## Ressources — Tous niveaux

- [Tests du vérificateur](tests/test_verify_lean.py) et [tests des utilitaires multiplateformes](tests/test_lean_notebook_utils.py), ces derniers consacrés au module [lean_notebook_utils.py](../lean_notebook_utils.py).
- [Tests d’intégration](tests/), notamment pour LeanDojo et Jupyter sous WSL, à choisir selon le poste disponible.
- [Archive des interventions sur Lean-08 et Lean-09](_archive/README.md). Les anciens correctifs documentent une structure passée des carnets. Ils sont conservés pour référence : ne les lancez pas sur les carnets actuels.
