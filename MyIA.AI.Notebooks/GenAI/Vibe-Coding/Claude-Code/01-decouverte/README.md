# Découvrir Claude Code — Reprendre une conversation, reprendre un projet

[↑ Claude Code](../README.md) · [Orchestration de tâches →](../02-orchestration-taches/README.md)

« Et si je veux éliminer les doublons ? » Au milieu d’une conversation, la question est limpide. Sur une feuille laissée à la personne qui partagera votre poste demain, elle est presque inutilisable. De quels doublons parlez-vous ? Dans quel ordre faudra-t-il rendre les éléments restants ?

Vous pourriez laisser toute la conversation à votre binôme. Il lui faudrait alors retrouver, parmi vos hésitations et les solutions essayées, le moment où vous avez décidé de conserver l’ordre d’apparition. Ce qui vous a aidé à réfléchir aujourd’hui n’est pas toujours ce qui l’aidera à commencer demain.

Cet atelier propose deux façons de reprendre le travail avec Claude Code. Vous retrouverez d’abord le fil de votre propre dialogue. Vous préparerez ensuite un projet que quelqu’un d’autre pourra ouvrir sans avoir assisté à cette conversation. La difficulté consiste à choisir **ce qui doit rester dans l’échange, ce que les fichiers permettent de retrouver et ce qui mérite de devenir une consigne**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir sans installation**, lisez les sorties des [carnets sur la ligne de commande](#une-question-à-la-fois) et cherchez ce qui permet de reconnaître une conversation reprise.
- **Pour essayer dans un terminal**, suivez la [préparation](#installation--du-terminal-au-projet) puis les démonstrations dans l’ordre. Comptez environ trois quarts d’heure pour chacune si votre accès au modèle est prêt.
- **Pour animer une séance**, gardez du temps pour [échanger les dossiers](#le-test-du-lendemain). Votre binôme devra pouvoir rendre compte de ce qui fonctionne avant de proposer une modification.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Première session](demo-1-premiere-session/README.md) | Comparer une question isolée, un dialogue et sa reprise en gardant les mêmes données. | Découverte | [Retrouver un exemple](#une-question-à-la-fois) |
| 02 | [Références et contexte](demo-2-references-contexte/README.md) | Désigner les fichiers utiles avec `@` puis essayer une consigne de projet dans une nouvelle conversation. | Découverte | [Préparer une passation](#le-test-du-lendemain) |

## Approfondissements — Licence et recherche

### Une question à la fois

Imaginez une liste de numéros de tickets dans leur ordre d’arrivée. Une double saisie a fait apparaître le ticket 31 à deux endroits de la liste. Sur le tableau d’affichage, vous voulez conserver le premier appel de chaque numéro. Pour la liste `[31, 12, 31, 7]`, écrivez le résultat attendu avant d’ouvrir le terminal.

Commencez par demander comment représenter en Python des éléments ordonnés qui peuvent se répéter. Dans la conversation, donnez la liste, précisez que le premier appel de chaque numéro doit garder sa place, puis quittez la session. Revenez dans le même dossier avec `claude -c` et demandez « Et si je veux éliminer les doublons ? Reprends le même exemple et donne le code Python. » La réponse reprend-elle vos numéros ? Le code proposé donne-t-il `[31, 12, 7]` ? Si vous aviez pris `[7, 12, 31, 31]`, quel défaut auriez-vous laissé passer avec une solution qui trie les numéros ?

Le [carnet Vibe-01](../notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) montre ce que renvoie une requête ponctuelle. Le [carnet Vibe-02](../notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) conserve des reprises de dialogue sur les collections Python. Comparez les exemples de ces carnets avec votre essai. Dans votre journal `mes-premieres-questions.md`, gardez la question, le passage utile de la réponse et la vérification qui vous a permis de continuer. Complétez-le avec les [questions proposées](demo-1-premiere-session/ressources/exemples-questions.md).

### Le test du lendemain

Changez de terrain. Le [projet Python](demo-2-references-contexte/ressources/projet-exemple/README.md) doit afficher des fiches utilisateur. Votre binôme vous dit que les tests passent. Demandez à Claude de lire `@tests/test_utils.py` et de préciser quelle partie de la démonstration ces tests exercent. Ajoutez `@src/main.py`. Quel renseignement vous manquait pour prédire le démarrage du programme ?

Dans le projet fourni, les utilitaires réussissent leurs tests. Le programme s’arrête au chargement de `models.user`, absent du dossier. Vous connaissez maintenant un détail qui risque de disparaître dans la conversation. Comment en tirer une consigne qui restera utile après la réparation de l’import ?

> Quand tu prépares une démonstration, sépare les résultats des tests et ceux du lancement. Indique pour chaque commande si elle a été exécutée et dans quel dossier.

Placez cette règle dans un `CLAUDE.md` à la racine d’une copie du projet. Comparez votre texte au [gabarit](demo-2-references-contexte/ressources/template-claude-md.md) ou au brouillon proposé par `/init`. Confiez la copie à votre binôme avec une mission simple, décider si l’on peut montrer les fiches. À la lecture de sa note, pouvez-vous retrouver les commandes essayées et ce qu’il reste à faire ?

## Installation — Du terminal au projet

Ouvrez un terminal, éventuellement dans VS Code. Le [guide d’installation](../docs/INSTALLATION-CLAUDE-CODE.md) présente la voie native et l’installation par npm. Cette dernière nécessite Node.js. Vérifiez la disponibilité de la commande avec `claude --version` et consultez `claude --help`. Dans la session interactive ouverte avec `claude`, utilisez `/help` et `/status` pour examiner les commandes et la configuration.

Pour dialoguer, il vous faut un accès à un modèle. Si vous utilisez OpenRouter, suivez le [guide de configuration](../docs/OPENROUTER_SETUP.md). Vérifiez la destination et le coût des requêtes. Préservez vos clés et retirez les identifiants de session des extraits partagés.

Pour la seconde démonstration, ouvrez la copie du projet dans un environnement Python isolé. Vous pouvez effectuer les essais des utilitaires et du programme sans solliciter de modèle. Les commandes et les résultats attendus figurent dans la fiche du projet.

## Pour aller plus loin — Recherche

Reprenez les tickets avec une conversation neuve, puis avec la conversation reprise. Conservez le même modèle. Notez séparément le rappel des données, le respect de l’ordre et la validité du code. Pour comparer ensuite deux modèles accessibles depuis votre configuration, donnez à chacun la consigne complète dans une session neuve. Quelle conclusion auriez-vous tirée si l’un des deux avait été seul à disposer de l’échange précédent ?

Dans l’atelier d’orchestration, vous retrouverez ce problème au moment de confier une recherche à un autre agent. Qu’allez-vous lui transmettre pour qu’il puisse vous rapporter une observation que vous saurez vérifier ?

## Ressources — Tous niveaux

- [Mémento des commandes](../docs/CHEAT-SHEET.md)
- [Autres sujets d’exercice](taches-demo.md)
- [Explorer un projet avec un agent](../02-orchestration-taches/demo-1-agent-explore/README.md)
