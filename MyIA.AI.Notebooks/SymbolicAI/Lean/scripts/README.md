# Scripts Lean — du diagnostic à la première cellule exécutée

[↑ Série Lean](../README.md) · [Installation](../Lean-01-Setup-Lean-Python.ipynb) · [Démonstrations multi-agents](../Lean-09-SK-Multi-Agents-Lean-Python.ipynb)

Une cellule affiche le résultat d’une démonstration. Que se passera-t-il si on la relance ? Dans Lean-09, on peut lire le nom du modèle utilisé lors d’un essai précédent, retrouver le commutateur qui autorise les appels réels et vérifier quel noyau demande le carnet. **Ces trois renseignements sont accessibles avant de démarrer Jupyter.** Ils permettent de choisir la prochaine opération en connaissance de cause.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour explorer un carnet**, commencez par [lire Lean-09](#lire-lean-09). Il suffit de Python et du fichier enregistré.
- **Pour préparer un cours**, vérifiez [le poste et le noyau](#le-poste-et-le-noyau), puis [le périmètre de l’exécution](#du-contrôle-à-lexécution).
- **Pour modifier une démonstration**, comparez [les indices du gestionnaire](#les-indices-du-gestionnaire) à la structure du carnet ouvert. Le décalage actuel rend l’écriture automatique dangereuse.

## Parcours principal — De la découverte à l’expérimentation

| Étape | Outil | Ce qu'on y apprend | Effet |
|---|---|---|---|
| 01 | [notebook_utils.py](notebook_utils.py) | Distinguer une source, une sortie enregistrée et les métadonnées du noyau. | Lecture, sauf formatage demandé. |
| 02 | [validate_lean_setup.py](validate_lean_setup.py) | Localiser un défaut d’installation côté Windows ou WSL. | Lance des commandes et importe des modules. |
| 03 | [verify_lean.py](verify_lean.py) | Séparer la validation de la structure du rejeu des cellules. | Peut lancer des noyaux et produire des fichiers. |
| 04 | [setup_wsl_python.sh](setup_wsl_python.sh) | Identifier l’interpréteur Python et les dépendances disponibles sous WSL. | Installe ou met à jour des paquets. |
| 05 | [lean4-kernel-wrapper.py](lean4-kernel-wrapper.py) | Relier la version de Lean du projet au processus interactif qui sert Jupyter. | Démarre le noyau, écrit un journal et peut créer un lien de compatibilité. |
| 06 | [demo_manager.py](demo_manager.py) | Comparer les démonstrations prévues par le script à celles du carnet. | La commande `update` remplace des sources à des positions fixes. |

### Lire Lean-09

Placez-vous dans [le répertoire Lean](../README.md), un niveau au-dessus de `scripts/`. Dans les exemples Bash, la variable `nb` désigne le fichier situé dans ce même répertoire.

```bash
nb=Lean-09-SK-Multi-Agents-Lean-Python.ipynb
python scripts/notebook_utils.py info "$nb"
python scripts/notebook_utils.py list "$nb"
python scripts/notebook_utils.py get-source "$nb" 39
python scripts/notebook_utils.py get-output "$nb" 39
```

Les indices commencent à zéro. Repérez la cellule de configuration dans la liste avant de reprendre l’indice 39. Sa source contient `USE_LLM_MODE`. Sa sortie donne le mode annoncé lors d’une exécution antérieure. Le noyau indiqué par `info`, ici `python3-lean`, est celui que le fichier demande. Sa présence sur votre poste reste à vérifier.

Une sortie vide mérite un coup d’œil au carnet lui-même. `get-output` extrait les flux de texte et le texte brut des résultats d’évaluation. Une image affichée par la cellule peut donc lui échapper.

## Installation et prérequis

### Le poste et le noyau

Après le [carnet de configuration](../Lean-01-Setup-Lean-Python.ipynb), lancez le diagnostic dans l’environnement que vous souhaitez examiner. Sous Windows, commencez par les commandes suivantes.

```powershell
python scripts/validate_lean_setup.py
jupyter kernelspec list
```

Le validateur interroge notamment Elan, Lean, Lake, les paquets Python, les noyaux, la configuration locale et [lean_runner.py](../lean_runner.py). Lisez les avertissements au-dessus du bilan. Quand le noyau `lean4-wsl` délègue à WSL, la chaîne Lean se vérifie côté Linux. Si le [contrôle commun du noyau](../../../../scripts/lean/lean_kernel_check.py) est introuvable, le validateur peut aussi sauter ce contrôle en le signalant.

Dans un terminal WSL, depuis le même dossier du dépôt, commencez par le diagnostic. Si les dépendances Python manquent, le script d’installation crée ou réutilise `~/.python3-wsl-venv` et télécharge les paquets, dont `ipykernel` et Semantic Kernel.

```bash
python3 scripts/validate_lean_setup.py --wsl
# Si le diagnostic signale un environnement Python à préparer
bash scripts/setup_wsl_python.sh
python3 scripts/validate_lean_setup.py --wsl
```

L’enregistrement du noyau auprès du Jupyter qui ouvrira le carnet reste une étape distincte. Si le noyau **Lean** échoue au démarrage, cherchez dans `~/.lean4-wrapper.log` le répertoire retenu, le fichier `lean-toolchain` et la version du REPL, le processus qui reçoit les commandes Lean. Un même poste peut héberger plusieurs projets qui demandent des versions différentes.

## Approfondissements — Licence et master

### Du contrôle à l’exécution

```bash
python scripts/verify_lean.py --quick
python scripts/verify_lean.py --check-env
```

Le premier passage examine les carnets attendus et les fichiers d’appui. Le second interroge aussi l’environnement. Ouvrez la liste `LEAN_NOTEBOOKS` du [vérificateur](verify_lean.py) avant d’interpréter son rapport. Elle va de Lean-01 à Lean-08. **Un rapport entièrement vert laisse donc la question de Lean-09 ouverte.**

Pour exécuter un carnet de cette liste, choisissez une des deux méthodes après lecture de ses cellules. Les filtres `--notebook` et `--python-only` sélectionnent ce qui s’exécute. Le contrôle structurel conserve son périmètre initial.

```bash
python scripts/verify_lean.py --cell-by-cell --notebook Lean-02 --verbose
python scripts/verify_lean.py --execute --notebook Lean-02
```

La première commande passe par `jupyter_client` et plafonne l’attente par cellule à 60 secondes. La seconde appelle Papermill et vise `output/executed_Lean-02-Dependent-Types-Lean.ipynb`. Dans les deux cas, le code lancé garde ses effets habituels. En élargissant la sélection aux carnets d’agents, examinez les appels réseau, les identifiants nécessaires et le coût éventuel du modèle.

### Les indices du gestionnaire

```bash
python scripts/demo_manager.py show
python scripts/demo_manager.py update --dry-run
python scripts/notebook_utils.py format "$nb" --dry-run
```

Le premier aperçu décrit `DEFAULT_DEMOS`. Le suivant énumère les positions que le gestionnaire compte remplacer. Confrontez ces annonces à la liste obtenue plus haut.

| Indice | Contenu de Lean-09 | Source prévue par le gestionnaire |
|---|---|---|
| 35 | Cellule de code d’orchestration | Introduction en Markdown |
| 39 | Choix du mode d’exécution | Code de la première démonstration |
| 47 | Code de la troisième démonstration | Comparaison des résultats |

**Conservez `--dry-run` sur ce carnet.** Le gestionnaire écrit aux indices prévus sans réconcilier les titres ni les types de cellules. Un essai sur copie laisse notamment du Markdown dans une cellule de code. Quant à `reorder 2 3`, il échange les démonstrations en mémoire pour l’affichage. Un nouvel appel du programme recharge les valeurs de `DEFAULT_DEMOS`.

Le dernier aperçu concerne un autre type d’écriture. `format` ajuste les blancs du Markdown et réenregistre le fichier quand on retire `--dry-run`. Essayez-le sur une copie et comparez les sources avant de reporter les changements.

## Pour aller plus loin — Recherche

### Reproduire un échec

Pour rendre un diagnostic utile à un autre poste, relevez le nom du noyau demandé, celui du noyau réellement lancé, la version de Lean et la première cellule en échec. Confrontez sa source à la dernière sortie enregistrée. Un changement de version et un déplacement de cellule peuvent laisser exactement la même ancienne sortie à l’écran.

Deux suites ciblées permettent d’examiner la sélection des carnets et la découverte du projet sans démarrer Lean. Elles demandent `pytest`.

```bash
python -m pytest -q scripts/tests/test_verify_lean.py scripts/tests/test_lean_notebook_utils.py
```

## Ressources — Tous niveaux

- [Tests du vérificateur](tests/test_verify_lean.py) et [tests des utilitaires multiplateformes](tests/test_lean_notebook_utils.py), ces derniers consacrés au module [lean_notebook_utils.py](../lean_notebook_utils.py).
- [Tests d’intégration](tests/), notamment pour LeanDojo et Jupyter sous WSL, à choisir selon le poste disponible.
- [Archive des interventions sur Lean-08 et Lean-09](_archive/README.md). Les anciens correctifs documentent une structure passée des carnets. Les rejouer risquerait de réintroduire les décalages que l’on vient de mesurer.
