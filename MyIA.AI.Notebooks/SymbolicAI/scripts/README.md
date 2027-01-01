# Outils SymbolicAI — lire un carnet et préparer son solveur

[↑ IA symbolique](../README.md) · [Cours Tweety](../Tweety/README.md)

Un carnet figure dans le rapport avec son titre, son noyau et ses sections. Pourra-t-on y résoudre un programme logique ? À ce stade, on sait que le fichier se laisse lire. Pour que le calcul aboutisse, il faudra encore que le noyau puisse appeler le bon exécutable. Les deux scripts de ce répertoire interviennent à ces moments différents du parcours.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour trouver une expérience, commencez par [le rapport](#du-titre-au-carnet). Si vous avez déjà ouvert un atelier de programmation par ensembles réponses et qu’il attend Clingo, passez à [la vérification du solveur](#retrouver-le-solveur-depuis-le-carnet).

## Parcours principal — Licence

Lancez les commandes depuis ce dossier avec Python 3. Les deux utilitaires emploient la bibliothèque standard.

| Question | Script | Ce qu'on y apprend |
|---|---|---|
| Où se trouve le passage qui m’intéresse ? | [`extract_notebook_content.py`](extract_notebook_content.py) | Retrouver un carnet à partir de ses métadonnées et de ses titres Markdown. |
| Comment rendre Clingo accessible à l’atelier ? | [`install_clingo.py`](install_clingo.py) | Distinguer le téléchargement de l’exécutable sous Windows des indications d’installation sous Linux et macOS. |

## Approfondissements — Pratique

### Du titre au carnet

```bash
python extract_notebook_content.py
```

Le script part de son dossier parent, `SymbolicAI/`. Il écrit sur la sortie standard un rapport par répertoire puis des tableaux Markdown. Vous pouvez les lire dans le terminal ou les rediriger vers un fichier de travail pour préparer la mise à jour des README de séries. Sous Windows, la redirection vers un fichier demande la variable d’environnement `PYTHONUTF8=1` : le rapport contient un caractère que l’encodage par défaut ne sait pas écrire. Les carnets restent fermés à l’exécution et les README du cours restent inchangés.

Imaginez un fichier `exemple.ipynb` contenant une cellule Markdown avec `# Grille`, `## Indices` et `## Vérification`, puis une cellule de code. Dans le rapport détaillé, cherchez le titre « Grille », le nom du noyau et la répartition des cellules. Dans le tableau, vous lirez le nom de fichier sans extension, suivi de la valeur 2 et des rubriques « Indices, Vérification ». Pour connaître le résultat de la vérification, il faut ouvrir le carnet.

Essayez avec [le Sudoku de Z3](../SolveursSMT/Z3/Z3-02-Sudoku-Python.ipynb). Le début du sommaire conduit aux grilles de départ. Le [service HTTP](../SolveursSMT/Z3/gateway/README.md) se trouve plus loin dans le même carnet. Le tableau n’affiche que les trois premières sections et abrège leur texte au-delà de 50 caractères. Le rapport en détaille jusqu’à dix. La fonction `extract_cell_preview` est disponible pour examiner une cellule séparément. Le programme principal ne l’appelle pas.

Si un carnet manque, examinez son chemin complet. Le parcours écarte les points de contrôle `.ipynb_checkpoints` et tout chemin contenant `archive`, sans distinction de casse pour ce dernier mot. Un dossier appelé `archives-en-cours` suffit à soustraire ses fichiers au rapport. Si une entrée s’affiche sans titre ni cellule, vérifiez aussi que le fichier contient du JSON lisible.

### Retrouver le solveur depuis le carnet

Clingo, un solveur ASP (*Answer Set Programming*) de la suite Potassco, calcule les ensembles réponses d’un programme logique. Les carnets Tweety le sollicitent par `ClingoSolver`. Les carnets C# 04 et 06 d’[ApprentissageSymbolique](../../ML/ApprentissageSymbolique/README.md) lancent `clingo` en ligne de commande. Avant de suivre l’un de ces ateliers, vérifiez ce que son environnement peut lancer.

```bash
python install_clingo.py --help
```

**Sous Windows**, `python install_clingo.py` vise par défaut `SymbolicAI/ext_tools/clingo`, quel que soit le dossier de lancement. C’est un des emplacements où les carnets le cherchent. L’option `--target-dir` permet d’en choisir un autre. Le script réutilise `clingo.exe` s’il existe, sauf avec `--force` qui demande sa réinstallation. Il télécharge sinon l’archive Windows 64 bits de [Clingo 5.4.0](https://github.com/potassco/clingo/releases/tag/v5.4.0) et en extrait l’exécutable. Il ne vérifie pas d’empreinte du fichier. Contrôlez la provenance du binaire avant de le lancer.

```powershell
python install_clingo.py
..\ext_tools\clingo\clingo.exe --version
```

**Sous Linux et macOS**, rien n’est téléchargé. `python install_clingo.py` affiche les commandes `conda`, `pip`, `apt-get install gringo`, `dnf` et `brew`, puis s’arrête. Sa réussite signifie que les instructions ont été affichées. Après installation par le gestionnaire de votre environnement, vérifiez `clingo --version`. Avec `pip`, seul le module Python est installé, et `python -m clingo --version` teste cette autre voie d’accès. Un carnet qui appelle un exécutable par son nom doit encore le trouver sur son propre `PATH` ou par le chemin configuré.

Dans l’atelier, comparez le dossier annoncé par le script au réglage `EXTERNAL_TOOLS['CLINGO']`, puis faites résoudre un petit programme dont vous savez prévoir la réponse. Si une cellule requiert `gringo` séparément, examinez l’appel à `GringoGrounder`. La disponibilité de Clingo, qui intègre la préparation du programme, ne garantit pas celle d’une commande distincte de ce nom.

## Contrôles locaux

```bash
python -m pytest -q tests/test_extract_notebook_content.py
```

La [suite de tests](tests/test_extract_notebook_content.py) utilise des carnets temporaires pour contrôler l’extraction, le filtrage et les deux formats de restitution. Elle couvre aussi les aperçus et les erreurs de lecture. L’installation et le lancement du solveur se vérifient séparément sur le poste du cours.
