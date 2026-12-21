# Recherche web — Du conseil trouvé en ligne à l’essai local

[← Mode Plan](../demo-2-agent-plan/README.md) · [Orchestration des tâches](../README.md) · [Assistant développeur →](../../03-assistant-developpeur/README.md)

« Lance les tests avec `python -m pytest`, cela réglera ton erreur d’import. » Le conseil paraît raisonnable. Mais parle-t-on d’un fichier qui existe et que Python ne trouve pas, ou d’un fichier qui manque au projet ?

En une trentaine de minutes, vous allez transformer ce conseil en une affirmation que l’on peut vérifier. **WebSearch** aide à repérer des sources. **WebFetch** permet de consulter une page précise lorsqu’elle est accessible. La dernière étape se joue dans votre copie du projet, là où le conseil est censé produire un effet.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première recherche**, partez de [la question sur les imports](#parcours-principal--découverte).
- **Pour comparer des technologies**, préparez [un cas commun](#approfondissements--comparer-sur-une-même-tâche) avant de chercher des chiffres.
- **Pour remettre une veille**, vérifiez [les conditions d’accès](#installation--préparer-la-recherche) et construisez [votre rapport](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape | Action | Ce qu'on y apprend |
|---|---|---|
| Décrire | Relevez les imports des [tests](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py) et du [programme principal](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py). | `src.utils` et `models.user` désignent deux modules différents. |
| Chercher | Demandez quelle différence la documentation de pytest établit entre `pytest` et `python -m pytest`. | Les mots-clés du problème permettent de remonter du conseil à sa source. |
| Lire | Ouvrez [la page sur le lancement de pytest](https://docs.pytest.org/en/stable/how-to/usage.html) et retrouvez le passage sur `sys.path`. | Le lancement via l’interpréteur ajoute le répertoire courant au chemin de recherche des modules. |
| Essayer | Depuis le [projet d’exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), comparez le résultat des tests et celui du démarrage. | Les tests peuvent importer les utilitaires. Le fichier qui fournirait `models.user` manque toujours à l’application. |

Voici deux demandes à formuler dans une session de Claude Code.

> Recherche la documentation de pytest sur l’invocation avec python -m. Donne le lien officiel, le titre de la section et la version concernée si tu peux la déterminer.

> Lis https://docs.pytest.org/en/stable/how-to/usage.html et relève le changement apporté au chemin de recherche des modules. Qu’est-ce que cette page permet de conclure si le module demandé est absent du dossier ?

Contrôlez vous-même le passage. Dans ce cas, la documentation établit un effet sur la recherche des modules. L’[inventaire des sources](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md) établit l’absence d’un fichier. Les deux observations expliquent pourquoi la commande recommandée est utile pour exécuter les tests et insuffisante pour réparer le démarrage.

## Approfondissements — Comparer sur une même tâche

### Lire une interface dans sa documentation

Imaginez une API FastAPI dont plusieurs routes acceptent les mêmes paramètres de pagination. Recherchez la [documentation des dépendances](https://fastapi.tiangolo.com/tutorial/dependencies/) et retrouvez `Depends`. Faites expliquer le rôle de la fonction partagée, l’endroit où elle est déclarée et ce que reçoit la route.

Demandez trois usages possibles. Pour chacun, distinguez l’exemple effectivement lu dans la documentation de l’adaptation proposée pour votre application. Si l’assistant change la syntaxe des annotations de type, relevez les versions de Python et de FastAPI qu’il suppose.

### Examiner un résultat de performance

Vous hésitez entre SQLAlchemy en mode asynchrone et Tortoise ORM. Fixez la base de données, la requête, le volume de données et le nombre de connexions simultanées. Recherchez ensuite les conditions de mesure publiées avec chaque résultat.

> Trouve une comparaison sur des versions identifiées. Relève le moteur de base de données, le pilote, le nombre de requêtes et la mesure rapportée. Signale les conditions inconnues et les écarts avec notre cas.

Une mesure du débit et une mesure du temps de réponse au 95ᵉ percentile répondent à des questions différentes. Si aucun essai ne permet une comparaison équitable, décrivez celui que vous mèneriez. Vous pouvez déjà choisir selon d’autres besoins vérifiables, comme la prise en charge d’une fonctionnalité requise.

## Installation — Préparer la recherche

Avec [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md), ouvrez `claude` depuis un dossier de démonstration. La disponibilité des outils web dépend de la configuration, des permissions et de l’accès au réseau. Une demande de recherche peut recevoir une réponse sans qu’aucune page ait été consultée. Vérifiez les appels visibles et ouvrez les liens cités.

Si ces outils sont indisponibles, utilisez votre navigateur et les pages proposées ici. Notez les passages lus directement et les pages restées inaccessibles. L’adresse `stable` peut changer de contenu avec une nouvelle version. Relevez le jour de consultation et, si possible, la version précise.

Avant de rechercher une erreur, remplacez les chemins personnels, identifiants, clés et extraits privés par un exemple minimal fictif. Lisez ce que les pages proposent avant de reprendre une commande dans votre environnement.

## Pour aller plus loin — Recherche

Préparez `veille-techno.md` sur une décision à prendre dans un projet Python. Par exemple, quand un même jeu de données sert à plusieurs tests, comment le préparer et l’isoler d’un test à l’autre ? Comparez les [fixtures de pytest](https://docs.pytest.org/en/stable/how-to/fixtures.html) et les mécanismes de préparation de [unittest](https://docs.python.org/3/library/unittest.html).

Menez trois recherches complémentaires. Retrouvez la documentation des deux solutions, puis cherchez un exemple reproductible où deux tests se partagent accidentellement un état. Rédigez le rapport de façon qu’un collègue puisse vérifier votre recommandation.

| Partie | Ce que le lecteur doit pouvoir retrouver |
|---|---|
| Question et contexte | Besoin concret, versions et contrainte à satisfaire. |
| Sources | Liens directs, date de consultation, version ou date de publication lorsqu’elle est connue. |
| Confrontation | Passage qui soutient chaque affirmation, essai effectué, résultat observé et éventuels désaccords. |
| Recommandation | Solution proposée, condition qui ferait changer ce choix et points encore à vérifier. |

## Ressources — Tous niveaux

- Les [tâches de l’atelier](../taches-demo.md) proposent d’autres sujets de veille et un exercice de migration.
- Le [guide de séance](docs/guide-agent.md) fournit une trame de présentation. Remplacez les exemples de sources par les pages que vous avez réellement consultées.
- L’[atelier Assistant développeur](../../03-assistant-developpeur/README.md) applique cette habitude de vérification à la lecture des changements de code.
