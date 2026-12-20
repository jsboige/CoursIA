# Claude Code en ligne de commande — de la première réponse à la revue de code

[← Claude Code](../README.md) · [Vibe-Coding](../../README.md) · [Projet d'exemple](examples/sample_project/)

Peut-on calculer l'écart-type plus vite en ne parcourant les données qu'une fois ? La suggestion paraît raisonnable. Dans le projet que vous allez examiner, une formule proposée pour gagner une passe donne pourtant un écart-type nul à trois nombres différents. Avant de modifier le code, il a suffi de trouver les trois bons nombres.

Une revue assistée se prépare dès la première question. Quelle réponse le programme appelant attend-il ? De quels fichiers dispose l'assistant ? De quelle conversation se souvient-il ? Et quel test pourrait démentir sa recommandation ? Les carnets reprennent ces questions dans un petit projet de statistiques que l'on peut lire en entier.

Il suffit de connaître les fonctions Python, de savoir lancer une commande dans un terminal et de pouvoir lire un objet JSON. Les sorties enregistrées permettent de commencer sans service externe. Les appels réels demandent une installation de la CLI et un accès configuré au modèle choisi.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les numéros suivent la construction d'une revue. Pour en examiner seulement le résultat, ouvrez le témoin numérique du rang 04.

- **Découvrir** — demandez une réponse courte, puis contrôlez sa forme.
- **Approfondir** — faites varier la conversation et les fichiers disponibles en gardant la question fixe.
- **Chercher** — éprouvez une recommandation et décidez à quelles conditions vous automatiseriez son contrôle.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Premiers appels](Vibe-01-Claude-CLI-Bases-Python.ipynb) | Distinguer une commande qui aboutit d'une réponse que Python peut exploiter. | Prise en main | [Le format attendu](#autour-de-01) |
| 02 | [Sessions](Vibe-02-Claude-CLI-Sessions-Python.ipynb) | Reprendre le fil d'une discussion et reconnaître une reprise incertaine. | Prise en main | [La mémoire](#autour-de-02) |
| 03 | [Fichiers et contexte](Vibe-03-Claude-CLI-References-Python.ipynb) | Choisir entre quelques lignes, un fichier et le projet complet. | Développement | [Les pièces à fournir](#autour-de-03) |
| 04 | [Agents et rôles](Vibe-04-Claude-CLI-Agents-Python.ipynb) | Faire relire une optimisation et construire un cas qui la met à l'épreuve. | Revue de code | [Le contre-exemple](#autour-de-04) |
| 05 | [Automatisation](Vibe-05-Claude-CLI-Automatisation-Python.ipynb) | Enchaîner les demandes et réserver à chaque contrôle une décision précise. | Intégration continue | [Les tests](#autour-de-05) |

## Approfondissements — Licence avancée

### Autour de 01

« La capitale australienne est Canberra. » Cinq mots si on les sépare par les espaces. La première consigne de longueur se vérifie en une ligne de Python. Pour une réponse structurée, le carnet distingue le format dans lequel la CLI rend le résultat et le document demandé au modèle. On peut parfaitement décoder le premier et trouver un objet incomplet dans le second.

Pour éprouver la relance, le carnet fournit délibérément un objet JSON tronqué. Le décodage échoue et le programme transmet le diagnostic au modèle. Cette fois, la réponse livre un objet avec une clé `frameworks`. Que devrait-il contenir pour que le programme puisse en faire un tableau ? Le contrôle du schéma fait partie des exercices. Conservez l'erreur initiale pour distinguer, au moment du bilan, une réussite immédiate d'une réussite après correction.

### Autour de 02

La commande `claude -p` permet de poser une question sans rester dans une interface interactive. Le carnet poursuit une discussion sur trois tours avec l'option de continuation `-c`. Relisez la deuxième question seule. Plus elle dépend d'un choix fait au premier tour, plus sa réponse vous renseigne sur le contexte effectivement repris.

La trace montre aussi les limites de cette démonstration. La commande de liste des sessions est déclarée inconnue. La tentative de bifurcation atteint son délai de 60 secondes. Pour reproduire une expérience sur deux variantes, consignez le point de départ commun et vérifiez chaque reprise avant d'interpréter les différences de réponse.

### Autour de 03

Commencez par [le programme principal](examples/sample_project/main.py). Que promet-il à la personne qui lit le rapport ? Le calcul lui-même se trouve dans [les utilitaires](examples/sample_project/utils.py). Enfin, [les tests du projet](examples/sample_project/tests/test_utils.py) précisent comment traiter une liste vide, un élément isolé ou une médiane entre deux observations.

Le carnet introduit les références avec `@` et les plages de lignes. Observez aussi les cellules Python qui ouvrent directement les fichiers et composent le texte envoyé. Vous pouvez ainsi retrouver ce que la demande contient déjà. Comparez la proposition de consignes obtenue à [l'exemple de fichier de projet](examples/CLAUDE.md) avant de décider quelles règles conserver d'une session à l'autre.

### Autour de 04

Une lecture consacrée aux performances suggère de remplacer le calcul en deux passes par la différence entre la moyenne des carrés et le carré de la moyenne. Sur papier, l'identité est exacte. Prenez maintenant un milliard, un milliard plus un et un milliard plus deux. Les écarts à la moyenne valent −1, 0 et 1. L'écart-type de population vaut donc la racine de deux tiers, soit environ 0,8165.

Dans la trace, la soustraction des deux grands nombres arrondis donne zéro. Le calcul centré en deux passes et la mise à jour progressive de Welford retrouvent 0,8165. Une seule passe reste possible. C'est le choix de la formule qui décide ici de la précision. Le projet arrondit ensuite le résultat à deux décimales pour le rapport.

Le carnet distingue aussi exploration, planification et rédaction de tests. Comparez les consignes spécialisées aux traces d'exécution disponibles. Un avis rédigé depuis un rôle particulier ne suffit pas à établir qu'un sous-agent distinct l'a produit. L'exemple parallèle reste désactivé. Dans la copie temporaire, une exécution indépendante rapporte 19 tests réussis. Le code prévoit un fichier de repli, d'où l'intérêt de vérifier quel fichier a été exécuté.

### Autour de 05

La revue automatisée recense les fichiers, prépare une demande et recueille un avis. Les exemples de fonctions déclenchées autour d'une action, appelées *hooks*, se lisent séparément. L'une contrôle la forme d'un message, une autre cherche le fichier de test associé au module. Dans le petit répertoire temporaire du carnet, un fichier de test vide suffit à obtenir un avis favorable sur la présence des tests. Pour vérifier le calcul d'écart-type, il faut encore exécuter une assertion sur une valeur attendue.

## Installation — tous niveaux

Ouvrez Jupyter dans ce répertoire avec un noyau Python 3, `ipykernel` et, pour les tests locaux, `pytest`. Les chemins relatifs supposent que le noyau voit les répertoires `helpers` et `examples`. Vous pouvez commencer par le mini-projet seul.

```bash
python -m pytest -q examples/sample_project/tests
```

Pour une simulation, les rangs 01 et 02 transmettent leur variable `SIMULATION_MODE` au [module de commande](helpers/claude_cli.py). Choisissez `True` avant de lancer leur configuration. Les carnets suivants importent les fonctions du module sans reprendre ce réglage. Dans un noyau neuf, le module démarre en mode réel. Pour une lecture sans appel externe, limitez-vous aux sorties enregistrées ou aux calculs locaux.

Pour les appels réels, suivez le [guide d'installation](../docs/INSTALLATION-CLAUDE-CODE.md). Vérifiez `claude --version` dans l'environnement du noyau, puis l'état de la connexion. Gardez les valeurs d'accès hors des sorties. Un appel qui dépasse son délai, une commande inconnue et une autorisation manquante demandent des diagnostics différents. Les relances consomment aussi du temps et du quota.

Réservez les écritures à une copie du mini-projet. En mode non interactif, une action qui attend une approbation peut rester inexécutée. Vérifiez les fichiers produits et le résultat des tests. Avant de comparer deux essais, relevez aussi les consignes de projet et les extensions actives dans chaque session.

### Réponses qui décrivent votre propre configuration Claude Code

Si l'assistant commence à décrire des outils ou un espace de travail absents du mini-projet, fermez le noyau et lancez Jupyter depuis un terminal extérieur à la session de l'assistant. Travaillez dans un répertoire dédié, avec un environnement limité aux réglages nécessaires. Vérifiez le répertoire courant et les chemins des exemples.

Pour établir un point de comparaison, utilisez le mode sûr de la CLI si votre version le propose. Il écarte aussi le contexte de projet que le rang 03 invite à étudier. Reprenez donc la même question en réintroduisant uniquement les consignes prévues pour cet exercice. Examinez les sorties avant de les enregistrer ou de partager le carnet.

## Pour aller plus loin — Recherche

Une revue spécialisée trouve-t-elle davantage d'erreurs qu'une demande unique ? Gardez la même version du projet, le même modèle et un budget comparable. Préparez des cas de référence avec des défauts connus et des fonctions correctes. Comptez à part les défauts retrouvés, les alertes injustifiées et les modifications qui font échouer un test jusque-là réussi. Le contre-exemple numérique du rang 04 donne un premier cas où la qualité du conseil se mesure indépendamment de la fluidité de l'explication.

## Ressources — tous niveaux

- [Aide-mémoire](../docs/CHEAT-SHEET.md) et [documentation de Claude Code](https://code.claude.com/docs/) — retrouver les options proposées par la version utilisée.
- [Tests du module de commande](helpers/test_claude_cli.py) — examiner les réponses simulées et la gestion des erreurs.
- [Claudish](../../Claudish/README.md) — suivre la demande une fois qu'elle quitte le client.
