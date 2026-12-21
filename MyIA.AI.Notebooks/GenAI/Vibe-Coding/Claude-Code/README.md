# Claude Code — Qui écrit le prochain test ?

[↑ Vibe Coding](../README.md) · [Ouvrir les carnets](notebooks/README.md) · [Ateliers Roo Code](../Roo-Code/README.md)

« Les tests passent. » C’est la dernière ligne du compte rendu que votre binôme vous a laissé avant de partir. Il a même joint le rapport de couverture. Toutes les instructions du module ont été exécutées. Demain, vous devez montrer comment le formulaire écarte les adresses incorrectes. Vous avez juste le temps de faire un essai. Quelle adresse allez-vous taper ?

Appelez directement `validate_email("a@b.")` dans les [utilitaires du projet](01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py). La fonction accepte l’adresse. Si vous aviez convenu de refuser un domaine terminé par un point, vous pouvez ajouter un test qui fera apparaître l’écart. La suite aura désormais un échec et le taux de couverture des instructions restera à 100 %.

Claude Code peut vous aider à retrouver la fonction responsable, à proposer des exemples, à modifier le programme et à relancer les tests. À mesure que vous lui confiez ces gestes, une décision prend de l’importance. **Qui choisit l’exemple qui pourrait contredire la solution proposée ?** Vous allez apprendre à garder cette question ouverte jusque dans une revue menée par plusieurs agents.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, commencez par [une conversation à reprendre](01-decouverte/README.md). Vous aurez besoin d’une liste de nombres et d’une idée précise de l’ordre dans lequel vous voulez les retrouver.
- **Pour travailler sans accès à un modèle**, ouvrez les [carnets Jupyter](notebooks/README.md). Leurs sorties enregistrées permettent de suivre une commande, une lecture de fichier et une recommandation que le calcul vient démentir.
- **Pour préparer une séance de développement**, faites [le détour par le formulaire](#le-test-qui-ne-change-rien-au-rapport) avant de construire une petite bibliothèque en ligne de commande. Décidez ce qu’un lecteur devra retrouver demain.
- **Pour étudier la délégation**, confiez [la même question à deux lecteurs](#un-second-avis-sur-le-calcul). Donnez-leur le programme et gardez le résultat de référence le temps de recueillir leurs avis.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Découverte](01-decouverte/README.md) | Distinguer ce que la conversation conserve, ce que les fichiers montrent et ce que le projet doit préciser. | Découverte | [Retrouver un échange](notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) |
| 02 | [Orchestration des tâches](02-orchestration-taches/README.md) | Faire dessiner les dépendances d’un programme, puis transformer une question en plan de vérification. | Découverte | [Les chemins de lecture](#le-test-qui-ne-change-rien-au-rapport) |
| 03 | [Assistant développeur](03-assistant-developpeur/README.md) | Choisir la version à relire et reproduire ce qu’un utilisateur risque de perdre. | Licence | [Une sauvegarde interrompue](#ce-qui-reste-après-la-fermeture) |
| 04 | [Création de code](04-creation-code/README.md) | Écrire une commande, un test et une notice qui donnent le même sens à « livre enregistré ». | Licence | [Retrouver la bibliothèque](#ce-qui-reste-après-la-fermeture) |
| 05 | [Automatisation avancée](05-automatisation-avancee/README.md) | Donner un périmètre à une consigne réutilisable et observer ce qui se produit quand un outil répond. | Licence et recherche | [Une consultation réussie](#la-question-du-bibliothécaire) |
| 06 | [Carnets de la ligne de commande](notebooks/README.md) | Examiner ce que Python transmet au programme `claude`, reçoit en retour et peut vérifier seul. | Licence | [Une recommandation à éprouver](#un-second-avis-sur-le-calcul) |

Les ateliers se prêtent à un travail en binôme sur plusieurs séances. Prévoyez une première séance pour la prise en main et l’enquête, une séance pour la revue, une autre pour la construction, puis une demi-journée pour l’automatisation. Les carnets se lisent en parallèle. Ils permettent de s’arrêter à un instant du dialogue et de reprendre le travail avec les pièces dont l’assistant disposait alors.

## Approfondissements — Licence et recherche

### Le test qui ne change rien au rapport

Ouvrez le [projet des fiches utilisateur](01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md). Avant de lancer quoi que ce soit, faites deux dessins. Sur le premier, partez de `tests/test_utils.py`. Sur le second, partez de `src/main.py`. Suivez chaque import jusqu’à sa définition.

Les tests accèdent directement aux utilitaires. Le programme, lui, a aussi besoin de `models.user`, absent du dossier fourni. Dans une copie vierge, les tests peuvent donc réussir alors que la démonstration s’arrête avant l’affichage de la première fiche. Confiez la même enquête à un agent Explore. Pour chaque flèche du dessin, demandez-lui quel fichier il a ouvert et quelle ligne il a lue. Comment représente-t-il le module qu’il n’a pas trouvé ?

Revenez à `validate_email` dans les [utilitaires](01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py). L’atelier sur les tests propose de compléter la suite en deux temps.

| Adresse à essayer | Ce que vous apprenez sur le programme fourni |
|---|---|
| `a@b@c.d` | Le découpage donne trop de morceaux. Le test de refus exerce la dernière instruction restée de côté. |
| `a@b.` | Le domaine contient bien un point. La fonction accepte l’adresse. En exigeant un refus, vous obtenez un test en échec avec une couverture des instructions de `src.utils` toujours égale à 100 %. |
| `a@b.c` | Cette adresse sert de témoin pour la règle de l’exercice. La correction doit continuer à l’accepter. |

Donnez à Claude les exemples et la règle choisie. Demandez un plan limité au validateur, puis comparez-le au dessin des dépendances. Quelle partie du problème de demain restera entière après cette correction ?

### Ce qui reste après la fermeture

Dans le [gestionnaire de tâches](03-assistant-developpeur/demo-2-debug-refactor/ressources/projet-buggy/app.py), la sauvegarde ouvre `tasks.json` en écriture avant de rencontrer une date que le convertisseur JSON ne sait pas représenter. **Faites cet essai dans un dossier vide**, avec une copie du programme. Ouvrez ensuite le fichier produit. Quelle garantie demanderiez-vous pour la prochaine tentative si ce fichier contenait déjà votre travail de la veille ?

Pour relire une correction avec Git, comparez `git diff` et `git diff --cached`. Indiquez à l’assistant si vous lui confiez la relecture des changements encore en cours ou de ceux que vous avez sélectionnés pour le prochain commit. Retrouvez ensuite la révision enregistrée avec `git show -1`.

Vous pouvez maintenant écrire le début du cahier des charges de [BookTracker](04-creation-code/README.md), l’application à construire pendant l’atelier. Ajoutez *Le Phare*, fermez le terminal, puis cherchez le livre depuis deux dossiers différents. Si vous avez choisi une base SQLite par répertoire, quelle liste doit s’afficher dans chacun ? Remettez votre notice à un autre groupe et notez le premier endroit où il a besoin de votre aide.

### Un second avis sur le calcul

Les carnets offrent une autre façon d’examiner une modification. Dans [Vibe-01](notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb), Python peut décoder l’enveloppe JSON rendue par la commande et échouer en lisant le document qu’elle contient. Dans [Vibe-03](notebooks/Vibe-03-Claude-CLI-References-Python.ipynb), cherchez à quel endroit un extrait du projet est tronqué. Pour juger de la réponse, il faut pouvoir reconstituer la demande effectivement transmise.

Si la réponse décrit vos propres serveurs MCP ou le répertoire de travail de l’assistant alors que vous lui demandez d’examiner BookTracker, contrôlez d’abord ce que la session a hérité. Le [diagnostic des carnets](notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) propose de repartir d’un terminal extérieur à cette session, puis de réintroduire les consignes utiles une à une. Le mode sûr peut aussi écarter les consignes que l’on cherche précisément à étudier dans le 03. Il ne garantit pas une exécution hors ligne.

Dans [Vibe-04](notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb), une proposition vise à calculer un écart-type en un seul passage. Un lecteur peut vérifier l’identité algébrique, un autre chercher des valeurs sur lesquelles les arrondis interviennent. Donnez au second les nombres 0, 1 et 2, puis ajoutez un milliard à chacun. L’écart-type de population doit rester proche de 0,8165. Dans la sortie conservée, la soustraction de deux grands nombres arrondis donne zéro. La méthode de Welford retrouve la dispersion en un seul passage.

Plus loin, le carnet rapporte une suite de tests réussie. Retrouvez le nom de la fonction testée, `normalize_data`. Lequel des essais précédents garderiez-vous pour vérifier le calcul de dispersion ? Le même assistant peut aussi jouer plusieurs rôles à la demande. Pour établir qu’une partie du travail a été déléguée, retrouvez dans l’activité de la session l’appel au sous-agent et la mission transmise.

### La question du bibliothécaire

Le dernier atelier vous propose de créer un catalogue fictif distinct de la base de BookTracker. Un outil accessible par MCP (*Model Context Protocol*) répond aux demandes de pagination. Un *hook*, une action associée à un événement, signale les consultations réussies. Cherchez *La Jetée*. L’outil répond « Titre inconnu » et l’avis peut tout de même annoncer « Catalogue consulté ».

Dans [Vibe-05](notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), un contrôle simulé repère le fichier de test associé à un module. Un fichier vide suffit. Mettez ces deux expériences côte à côte. Quelle propriété chacun des contrôles établit-il ? Quelle décision seriez-vous prêt à lui confier ?

## Installation — Du premier essai au projet partagé

### Choisir son environnement

Pour les ateliers, préparez un terminal, Git et un environnement Python isolé. Le [guide d’installation](docs/INSTALLATION-CLAUDE-CODE.md) détaille la voie native, l’alternative npm qui nécessite Node.js et l’extension pour VS Code. Dans un nouveau terminal, vérifiez `claude --version` et `claude --help`. Si le programme installé sous Linux est introuvable, regardez si `~/.local/bin` figure dans le `PATH`. Dans une session ouverte avec `claude`, consultez `/help` et `/status`.

Les appels réels nécessitent un modèle accessible. Si vous choisissez [OpenRouter](docs/OPENROUTER_SETUP.md), le guide décrit une connexion directe à `https://openrouter.ai/api`. Vérifiez la destination et le coût des appels, gardez les clés hors du projet et des sorties partagées. Sur Colab, la [matrice de préparation](docs/COLAB-PREFLIGHT-MATRICE.md) aide à distinguer installation, accès au service et essai sur serveur simulé.

### Préserver ses essais

Copiez les ressources de la démonstration choisie dans un répertoire neuf. Pour une séance collective, le [script PowerShell de préparation](Scripts/prepare-workspaces.ps1) crée un espace sous `Claude-Code/workspaces/`. Si vous acceptez de remplacer un espace existant, le script supprime tout le répertoire de cet utilisateur avant de sélectionner les ateliers à copier, même avec `-Workshop`. Gardez une copie indépendante de vos travaux. L’option `-List` du [script de nettoyage](Scripts/clean-workspaces.ps1) permet de consulter les espaces présents.

Pour les carnets, ouvrez Jupyter dans `notebooks/` avec un noyau Python qui voit `helpers/` et `examples/`. Les premiers carnets, Vibe-01 et Vibe-02, transmettent leur réglage de simulation au [module de commande](notebooks/helpers/claude_cli.py). Les suivants ne le font pas. Dans un noyau neuf, le module démarre en mode réel. Le mode sûr de Claude Code limite les personnalisations actives et peut écarter des consignes utiles à l’exercice. Il ne garantit pas une exécution hors ligne. Pour lire sans appel externe, restez sur les sorties enregistrées.

## Pour aller plus loin — Recherche

Reprenez le formulaire. Donnez à un groupe la règle et le programme. Confiez à un second groupe la rédaction des tests à partir de la seule règle, avant toute lecture de la solution. Gardez à part quelques adresses que personne n’a vues. À temps de travail comparable, quelles erreurs chaque groupe retrouve-t-il ? Quels comportements valides a-t-il rendus impossibles ?

Recommencez sur un problème de votre choix en inversant les rôles. Si le résultat change, quelle part attribueriez-vous à l’indépendance des deux lectures et quelle part à l’expérience acquise entre les séances ?

## Ressources — Tous niveaux

- [Introduction à Claude Code](docs/INTRO-CLAUDE-CODE.md) et [mémento des commandes](docs/CHEAT-SHEET.md)
- [Compétences, délégation et outils](docs/CONCEPTS-AVANCES.md)
- [Référence de la ligne de commande](https://code.claude.com/docs/en/cli-reference)
- [Suivre une requête à travers Claudish](../Claudish/README.md)
- [Comparer les traces de travail dans Roo Code](../Roo-Code/README.md). Le [comparatif Claude Code et Roo Code](../docs/COMPARAISON-CLAUDE-ROO.md) aide à retrouver les réglages du fournisseur, de la mémoire, des serveurs MCP et des permissions dans les deux interfaces. Vérifiez les capacités indiquées pour vos versions.
