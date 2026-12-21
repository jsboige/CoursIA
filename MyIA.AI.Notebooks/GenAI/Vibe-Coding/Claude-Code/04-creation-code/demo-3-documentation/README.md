# Documentation — Quel écart-type promet votre exemple ?

[← Tests automatisés](../demo-2-tests-automatises/README.md) · [Création de code](../README.md) · [Automatisation avancée →](../../05-automatisation-avancee/README.md)

Deux mesures, 1 et 3. Vous demandez leur écart-type à deux programmes. L’un affiche 1, l’autre 1,41. Avant d’ouvrir un rapport de bug, vous cherchez quelle convention chaque programme a retenue. La documentation du premier vous apprend que la clé `std_dev` contient… l’écart-type.

Voici une bonne raison de rouvrir une docstring pourtant claire, structurée et accompagnée d’un exemple qui réussit. Pendant **40 minutes**, vous allez apprendre à demander à Claude Code une documentation qui aide le lecteur à choisir, à reproduire un résultat et à interpréter un écart.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour essayer l’exemple**, suivez [l’installation](#installation--les-fichiers-du-petit-projet) et le [parcours](#parcours-principal--découverte).
- **Pour présenter votre propre projet**, partez de [la première commande](#approfondissements--du-premier-essai-au-guide) et faites-la exécuter par quelqu’un d’autre.
- **Pour entretenir la documentation**, choisissez [ce qui doit être rejoué](#pour-aller-plus-loin--recherche) lorsque le code change.

## Parcours principal — Découverte

| Étape | Question du lecteur | Ce qu'on y apprend |
|---|---|---|
| Docstrings · 10 min | Pourquoi ce nombre ? | Retrouver dans le calcul une convention qui mérite une phrase |
| README · 15 min | Puis-je reproduire le résultat chez moi ? | Donner un point de départ précis et une sortie reconnaissable |
| Référence d’API · 10 min | Quelles données puis-je envoyer et que vais-je recevoir ? | Rattacher chaque exemple à une opération existante |
| Guide utilisateur · 5 min | Que faire si j’obtiens une autre valeur ? | Transformer une difficulté observée en aide au diagnostic |

### Ce que démontre déjà la docstring

Ouvrez [`utils.py`](../../notebooks/examples/sample_project/utils.py). Dans la docstring de `calculate_statistics`, les rubriques `Args`, `Returns`, `Raises` et `Example` séparent les entrées, le résultat, les erreurs et l’essai. Voici les deux instructions que l’outil `doctest` peut y reconnaître.

```pycon
>>> stats = calculate_statistics([1, 2, 3, 4, 5])
>>> stats["mean"]
3.0
```

En lançant `python -m doctest -v utils.py`, vous verrez deux vérifications réussies. La première instruction crée le dictionnaire sans rien afficher, la seconde en extrait la moyenne. La médiane, le minimum, le maximum, l’effectif et l’écart-type figurent aussi dans le dictionnaire. Modifiez mentalement la formule de l’écart-type. Laquelle de ces deux instructions pourrait déceler le changement ?

### Choisir deux valeurs qui départagent les conventions

Dans la fonction, la variance est la somme des carrés des écarts à la moyenne, divisée par le nombre de valeurs. Pour 1 et 3, la moyenne vaut 2 et les deux carrés valent 1. Diviser leur somme par 2 donne une variance de 1. Diviser par le nombre de valeurs diminué de un donnerait 2, puis environ 1,41 après extraction de la racine carrée.

Essayez donc d’ajouter ceci à la docstring de votre copie, sous le premier exemple, avec la même indentation.

```pycon
>>> calculate_statistics([1, 3])["std_dev"]
1.0
```

Relancez `doctest`. Vous disposez maintenant d’une phrase et d’un exemple qui se contrôlent mutuellement. « La fonction calcule l’écart-type de population. Elle arrondit la moyenne et l’écart-type à deux décimales. » Une liste vide provoque une `ValueError`. Vérifiez ce dernier point dans les [tests du projet](../../notebooks/examples/sample_project/tests/test_utils.py).

### Faire relire un autre cas limite

Demandez à Claude Code une intervention dont vous pourrez vérifier les limites dans la différence entre les fichiers.

> Lis `utils.py` et `tests/test_utils.py`. Propose uniquement une nouvelle docstring pour `normalize_data`. Garde le style des fonctions voisines. Précise le résultat sur une liste vide et sur une série constante. Donne un exemple exécutable pour chaque cas. Indique séparément les lignes de code qui justifient tes choix.

La formule habituelle soustrait le minimum et divise par l’étendue. Sur une série constante, cette dernière vaut zéro. Dans ce projet, toutes les valeurs prennent alors la position médiane de l’intervalle de sortie.

```pycon
>>> normalize_data([7, 7, 7])
[0.5, 0.5, 0.5]
>>> normalize_data([])
[]
```

Le choix de 0,5 est propre à ce module. Une documentation qui se contenterait de promettre des nombres entre 0 et 1 vous laisserait encore deviner la réponse.

## Installation — Les fichiers du petit projet

Travaillez sur une copie de [`sample_project`](../../notebooks/examples/sample_project/), dans le dossier contenant `utils.py` et `tests/`. Utilisez Python dans un environnement virtuel activé. La première commande emploie la bibliothèque standard. Installez ensuite pytest pour comparer les exemples à la suite de tests.

```bash
python -m doctest -v utils.py
python -m pip install pytest
python -m pytest -q tests/
```

Sur la copie initiale, les 13 tests réussissent. Ce projet de statistiques est distinct de celui qui valide les adresses dans [l’atelier précédent](../demo-2-tests-automatises/README.md). Vous pouvez mener toute la vérification à la main ou utiliser [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) pour préparer les propositions.

## Approfondissements — Du premier essai au guide

### La première commande d’un README

Pour la [tâche 6](../taches-demo.md), visez un démarrage en moins de cinq lignes. Après avoir indiqué le répertoire et les prérequis, proposez une action qui livre déjà un résultat utile.

```bash
python -c 'from utils import calculate_statistics as stats; print(stats([1, 3])["std_dev"])'
```

Sous Bash, la sortie attendue est `1.0`. Demandez à un lecteur de refaire cet essai depuis une copie neuve. S’il cherche à installer un paquet alors que vous distribuez un fichier, reprenez l’introduction. Pour [BookTracker](../demo-1-generation-projet/README.md), précisez où se trouve le projet local et dans quel répertoire naît la bibliothèque. N’annoncez une distribution publique, une licence ou un badge de tests qu’après avoir retrouvé la publication, le fichier ou le contrôle correspondant.

### De la commande locale au contrat HTTP

La tâche 7 suppose que vous disposiez d’une API. Si vous avez réalisé l’API de recettes de la tâche 2, choisissez une route dont vous avez testé la réponse. Relevez la méthode HTTP, le chemin, les paramètres de requête, le corps éventuel, le statut et le contenu retourné. Comparez une requête valide et une entrée refusée. Pour chaque exemple, le lecteur doit pouvoir reconnaître le résultat attendu.

Reportez ces observations dans une description OpenAPI 3 et inspectez le rendu dans Swagger UI. Comparez ensuite le schéma aux réponses des tests. Le rendu peut être impeccable alors qu’un paramètre obligatoire manque à l’appel. Si votre projet se limite à une interface en ligne de commande, documentez plutôt ses arguments, ses options et ses codes de retour.

### Partir d’un écart observé

Pour le guide utilisateur, reprenez la question des deux écarts-types. Donnez le jeu de valeurs, le calcul et la convention à vérifier dans l’autre outil. L’explication tient en quelques lignes de FAQ. Réservez les instructions de contribution à `CONTRIBUTING.md` et les changements de comportement entre versions à `CHANGELOG.md`, si votre projet tient ces fichiers à jour.

## Pour aller plus loin — Recherche

Pour la tâche 8, gardez le style de docstring du projet, que les rubriques suivent la convention de ce module, le format NumPy ou les champs Sphinx. Des outils comme pydocstyle et markdownlint repèrent des écarts de présentation. Sphinx, MkDocs ou pdoc permettent de relire une documentation publiée. Quelle vérification ajouter à l’intégration continue pour qu’un changement de dénominateur déclenche aussi une alerte ? Essayez sur votre copie avant et après l’ajout de l’exemple à deux valeurs.

## Ressources — Tous niveaux

- [Tâches 6 à 8](../taches-demo.md) pour retrouver les livrables et les critères de relecture.
- [Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) pour examiner les outils accordés à un rédacteur qui peut lire les fichiers du projet.
- [Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) pour compléter l’exercice de génération de docstrings et y intégrer vos propres vérifications.
