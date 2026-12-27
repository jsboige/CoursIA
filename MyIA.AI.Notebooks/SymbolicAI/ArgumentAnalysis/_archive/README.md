# Archives de l’analyse d’arguments — qui décide de la prochaine étape ?

[↑ Analyse d’arguments](../README.md) · [Comparer les orchestrations](../Argumentation-07-Orchestration-Python.ipynb) · [Suivre une exécution](../Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb)

Un lecteur repère un appel à l’expertise. Un autre soupçonne qu’une preuve a été omise. Comment garder leurs observations, établir ce qui découle des prémisses et décider à qui donner la parole ? Les anciens carnets confiaient ces responsabilités à des agents construits successivement dans le même environnement. Pour comprendre une réponse, il fallait parfois remonter jusqu’aux définitions chargées plusieurs carnets auparavant.

Aujourd’hui, on peut examiner séparément l’état partagé, les outils de raisonnement et l’ordre des interventions. Une partie du dialogue historique continue dans la bibliothèque du cours. Le registre permet de **retrouver une capacité à partir du rôle qui la portait**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer par un désaccord observable, ouvrez [les deux lectures d’un même texte](#deux-lectures-dun-même-texte). Pour suivre le déplacement du code, partez du registre puis remontez [de la tâche à sa réponse](#de-la-tâche-à-sa-réponse). Les fichiers retirés conservent leurs sorties historiques. Les essais actuels se font dans les carnets indiqués en troisième colonne.

## Registre

| Carnet archivé | Verdict daté | Successeur dans le cours | Décision |
|---|---|---|---|
| [0 · Initialisation](Argument_Analysis_Agentic-0-init_agent.ipynb) | SUPERSEDED le 2026-09-25 | [État partagé](../argumentation_lib/_shared_state.py), [gestionnaire](../argumentation_lib/_state_manager_plugin.py) et [exécuteur 08b](../Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb) | [Reprise de l’initialisation](https://github.com/jsboige/CoursIA/pull/17765) |
| [1 · Analyse informelle](Argument_Analysis_Agentic-1-informal_agent.ipynb) | SUPERSEDED le 2026-09-25 | [Définitions de l’analyse informelle](../argumentation_lib/_informal_definitions.py) et [détection des sophismes](../Argumentation-02-Fallacies-Detection-Python.ipynb) | [Disposition de la taxonomie](https://github.com/jsboige/CoursIA/pull/17765) |
| [2 · Logique propositionnelle](Argument_Analysis_Agentic-2-pl_agent.ipynb) | SUPERSEDED le 2026-09-25 | [Traitement des formules](../argumentation_lib/_pl_handler.py) et [vérification formelle](../Argumentation-05-Formal-Verification-Python.ipynb) | [Reprise du raisonnement](https://github.com/jsboige/CoursIA/pull/17765) |
| [3 · Orchestration](Argument_Analysis_Agentic-3-orchestration_agent.ipynb) | SUPERSEDED le 2026-09-25 | [`AnalysisRunner`](../argumentation_lib/_runner.py) et [orchestration 07](../Argumentation-07-Orchestration-Python.ipynb) | [Migration de l’exécuteur](https://github.com/jsboige/CoursIA/pull/17765) |

## Approfondissements — Licence et Master

### Deux lectures d’un même texte

Dans le carnet 02 actuel, un détecteur lexical travaille sur une partie de la taxonomie. La section 5 fait parcourir cette taxonomie à un modèle de langage. Sur le texte synthétique, la sortie enregistrée montre quatre sophismes signalés par chacun. On pourrait s’attendre à retrouver les mêmes entrées dans les deux listes. Or la sortie indique **zéro identifiant commun**.

La comparaison porte sur les entrées choisies dans le référentiel. Pour juger la pertinence des détections, il faudrait revenir aux passages cités et justifier chaque classement. Le nombre de détections laisse cette question ouverte. L’ancien exercice qui affiche zéro sous-catégorie est lui aussi à interpréter avec précaution. Il reste à compléter, tandis que le carnet 02 charge une taxonomie de 1 408 entrées organisée autour de sept grandes familles.

### Traduire une phrase, vérifier une formule

L’ancien `PropositionalLogicPlugin` exposait le raisonneur à Semantic Kernel. La partie logique se retrouve dans `_pl_handler.py` et dans les appels directs à Tweety du carnet 05. L’ancienne enveloppe du programme n’a pas été conservée comme telle. Pour un premier contrôle, [l’initialisation de Tweety](../Argumentation-00-Setup-Tweety-Python.ipynb) montre une base dont on déduit `wet` sans déduire sa négation.

Dans la sortie enregistrée du carnet 05, la traduction par modèle de langage est sautée faute de clé. Le raisonneur peut donc être étudié sur les formules fournies, mais cette exécution laisse à vérifier le passage de la prose à la formule. De même, le `False` affiché par une amorce d’exercice dans l’archive 2 ne suffit pas à démontrer une contradiction.

### De la tâche à sa réponse

| Responsabilité historique | Disposition | Ce qu'on y apprend |
|---|---|---|
| Initialiser le responsable de l’analyse et partager les observations | `create_pm_agent` dans [le moteur d’exécution](../argumentation_lib/_runner.py) et le gestionnaire d’état | Suivre une tâche depuis son attribution jusqu’à la réponse qui reprend son identifiant. |
| Choisir le prochain intervenant | [`DelegatingSelectionStrategy`](../argumentation_lib/_delegating_selection.py) reste utilisée en mode conversationnel | Distinguer une désignation au cours de l’échange de l’ordre fixé par un graphe de dépendances. |
| Terminer la conversation | La classe historique `SimpleTerminationStrategy` a laissé place aux mécanismes de Semantic Kernel et au plafonnement des tours | Un dialogue peut s’arrêter alors qu’une demande reste ouverte. |
| Piloter les expériences | Le carnet 08b utilise `argumentation_lib` en remplacement des chargements successifs par `%run` | Examiner séparément le budget annoncé, les traces d’exécution et la validité des réponses. |

L’archive 3 garde la trace d’une exception de papermill. Sa cellule de lancement indique aussi que des définitions manquent. Dans le carnet 07, on peut comparer sur le même texte un graphe qui enchaîne extraction, détection et synthèse, puis une conversation dont la trace conserve des tâches non closes. Le carnet 08b montre, sur une autre exécution, deux tâches dotées chacune d’une réponse. Un tel contrôle établit que les réponses sont rattachées aux demandes. Il reste à en examiner le contenu.

## Provenance

La [décision du 24 septembre 2026](https://github.com/jsboige/CoursIA/issues/17547) s’appuie sur la [reprise de composants dans la bibliothèque locale](https://github.com/jsboige/CoursIA/pull/2856). Le [transfert du 25 septembre](https://github.com/jsboige/CoursIA/pull/17765) a documenté les capacités dans la première cellule de chaque archive et raccordé 08b à la bibliothèque. Le [renommage du 9 novembre](https://github.com/jsboige/CoursIA/pull/25195) explique la présence d’anciens chemins `Argument_Analysis`. Le registre suit la [convention d’archivage](../../../../docs/reference/_archive-convention.md).
