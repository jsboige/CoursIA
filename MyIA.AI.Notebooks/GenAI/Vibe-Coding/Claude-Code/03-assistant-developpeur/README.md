# Atelier 03 — Relire une modification avec un assistant

[← Orchestration des tâches](../02-orchestration-taches/README.md) · [Claude Code](../README.md) · [Création de code →](../04-creation-code/README.md)

« J’ai corrigé la sauvegarde. » Pour accepter cette phrase dans l’historique d’un projet, que voudriez-vous voir ? Un fichier JSON apparaît bien sur le disque. Encore faut-il l’ouvrir, retrouver la tâche que vous aviez confiée au programme et pouvoir lui ajouter une voisine sans changer son identité.

Le [gestionnaire de tâches fourni](demo-2-debug-refactor/ressources/projet-buggy/app.py) donne à cette question une réponse surprenante. Il peut créer un fichier illisible. Et si on lui donne à lire un fichier parfaitement valide, il peut oublier une partie de son contenu. C’est en séparant ces deux expériences que vous apprendrez à **définir ce qu’une modification doit garantir**, puis à rendre cette garantie visible dans la revue.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous débutez avec Git.** Faites d’abord la revue d’une calculatrice. Vous apprendrez à choisir la version exacte du fichier sur laquelle demander un avis.
- **Vous cherchez une panne.** Préparez [une copie](#installation--une-copie-pour-les-essais) et partez des étiquettes. Il suffit de quelques appels en mémoire pour reproduire le premier défaut.
- **Vous conduisez la revue.** Réservez environ trois heures, exercices compris. Confrontez les priorités proposées par deux lecteurs après [l’essai de sauvegarde](#une-tâche-retrouvée).

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Commits et revue](demo-1-commit-review/README.md) · 45 min | Distinguer une modification en cours de la version qui entrera dans l’historique. | Découverte | [Ce que le relecteur voit](#ce-que-le-relecteur-voit) |
| 02 | [Débogage et refactorisation](demo-2-debug-refactor/README.md) · 50 min | Réduire une anomalie à un exemple reproductible puis protéger le comportement choisi par un test. | Licence | [Deux tâches liées](#deux-tâches-liées) |
| 03 | [Analyse de code](demo-3-analyse-code/README.md) · 40 min | Relier la structure du programme au risque encouru par la personne qui l’utilise. | Licence et recherche | [Une tâche retrouvée](#une-tâche-retrouvée) |

## Approfondissements — Licence et recherche

### Ce que le relecteur voit

Vous venez de créer `calculatrice.py`. La commande `git diff` ne montre rien. Vous ajoutez le fichier à l’index. La même commande ne montre toujours rien. Pourtant, le contenu du prochain commit a changé. Retrouvez le fichier dans `git status --short` puis lisez `git diff --cached`. Après une nouvelle retouche, comparez les deux différences.

Faites préciser à l’assistant quelle version il examine. Demandez-lui de choisir un appel ordinaire et un cas limite pour la fonction de moyenne. Quand la liste est vide, le calcul déclenche une division par zéro. Quelle réponse l’application devrait-elle donner ? Convenez de la règle et placez le test qui la manifeste dans la même révision que la correction.

### Deux tâches liées

Dans `app.py`, créez deux tâches sans fournir de liste d’étiquettes. Ajoutez `urgent` à la première. La seconde porte maintenant la même étiquette. Comparez les listes avec `is`. Ce qui ressemblait à deux résultats identiques vient d’une seule liste, déjà créée au moment où le constructeur la reçoit comme valeur par défaut.

> Propose un test qui échoue sur cette version. Explique ensuite ce que devrait faire le constructeur si l’appelant lui confiait sa propre liste.

Faire naître une liste à chaque construction traite le cas par défaut. La seconde question engage un autre choix, celui de partager ou de copier une liste reçue. Gardez cette décision dans la revue. Elle vous permettra de relire une future réorganisation du constructeur sans avoir à retrouver la conversation.

### Une tâche retrouvée

Suivez maintenant une tâche jusqu’au disque. `Task.to_dict` conserve des dates Python. `save_to_file` ouvre le fichier en écriture avant que `json.dump` ne rencontre la date qu’il ne sait pas encoder. Au moment où l’exception apparaît, le fichier peut déjà avoir perdu son contenu précédent.

Pour examiner la lecture séparément, préparez un JSON valide avec une tâche terminée, un identifiant connu et deux dates distinctes. Après chargement, le statut est repris, mais l’identifiant et la date d’achèvement valent `None`. Que se passe-t-il si vous ajoutez une autre tâche ? Votre essai de sauvegarde peut désormais exiger qu’un échec préserve le fichier précédent et qu’une réussite permette de poursuivre le travail.

## Installation — Une copie pour les essais

Après les ateliers de [découverte](../01-decouverte/README.md) et d’[orchestration](../02-orchestration-taches/README.md), préparez Git avec une identité locale, Python 3 et un dépôt d’exercice. Copiez [`app.py`](demo-2-debug-refactor/ressources/projet-buggy/app.py) dans un dossier vide. Lancez `python app.py` depuis ce dossier. Le programme ouvre `tasks.json` en écriture dans le répertoire courant. N’y placez aucune donnée à conserver.

Pour la partie assistée, ouvrez [Claude Code](../docs/INSTALLATION-CLAUDE-CODE.md) sur des exemples fictifs. Vérifiez avec `/help` la disponibilité et la portée de `/review` et `/commit`. Si vous travaillez le titre, demandez une proposition sans exécution. Le [carnet Vibe-05](../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) montre un message proposé. `git show -1` permet de retrouver la dernière révision effectivement enregistrée.

## Pour aller plus loin — Recherche

Rédigez le `quality-report.md` demandé dans les [exercices](taches-demo.md). Comparez la boucle de recherche, dont la complexité dépend du mode de comptage, et la courte méthode de sauvegarde. Pour chaque constat, donnez l’emplacement, le mode de mesure, la conséquence possible et un essai qui vous ferait revoir votre priorité. Quelle intervention passerait en tête si les données étaient jetables et les filtres utilisés en permanence ?

## Ressources — Tous niveaux

La [documentation de Git](https://git-scm.com/book/en/v2) détaille les comparaisons. Si le projet emploie [Conventional Commits](https://www.conventionalcommits.org/), distinguez une correction (`fix`), un changement de structure à comportement constant (`refactor`) et un ajout de tests (`test`). Dans [l’atelier 04](../04-creation-code/README.md), vous déciderez des vérifications avant de faire écrire le programme.
