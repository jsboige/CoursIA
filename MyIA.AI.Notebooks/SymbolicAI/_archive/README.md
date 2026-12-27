# Archive de l’IA symbolique — relire les premières expériences avec Tweety

[↑ IA symbolique](../README.md) · [Parcours Tweety](../Tweety/README.md) · [Préparer une séance](../Tweety/Tweety-01-Setup-Python.ipynb)

Le solveur répond « oui ». Reste à lui demander un exemple. Dans le premier cours Tweety, une cellule pose successivement ces deux questions puis vérifie la réponse. La base admet bien une solution. Pourtant, l’exemple affiché échoue au contrôle. Il suffit de trois lettres et d’une feuille de papier pour comprendre pourquoi.

Ce carnet réunissait l’installation, la logique, la révision des croyances et l’argumentation. La série actuelle permet de reprendre chaque expérience séparément. L’archive garde un autre intérêt. En suivant les sorties dans leur ordre d’origine, on apprend à distinguer **ce qu’affirme un résultat, ce que permet de vérifier son témoin et ce qui dépend de la machine**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [vérifier le témoin](#vérifier-le-témoin) sans installer de logiciel. Pour reprendre une manipulation, retrouvez [le chapitre correspondant](#du-premier-cours-aux-carnets-actuels) et utilisez l’environnement de la série actuelle. Le registre conserve le fichier historique pour la lecture.

## Registre

| Carnet archivé | Verdict daté | Successeur | Décision |
|---|---|---|---|
| [Tweety.ipynb](Tweety.ipynb) | OBSOLETE le 2026-01-23, cours réparti par thèmes | [Série Tweety](../Tweety/README.md), à partir de la [configuration de Python et de la JVM](../Tweety/Tweety-01-Setup-Python.ipynb) | [Réorganisation de l’IA symbolique](https://github.com/jsboige/CoursIA/commit/b6a7c0a8d9a4c2731163963d7da4c145cac04431) |

### Repères historiques de la migration

Le monolithe archivé le 23 janvier 2026 réunissait la configuration du JDK, de JPype et des JAR, les logiques propositionnelle, du premier ordre, de description, modale, booléenne quantifiée et conditionnelle, la révision des croyances, ainsi que l'argumentation abstraite, structurée et avancée. Le plan de migration initial répartissait ces thèmes entre sept carnets : configuration, logiques de base, logiques avancées, révision des croyances, argumentation abstraite, argumentation structurée et cadres avancés.

Le registre historique présentait cette séparation comme un moyen de rendre les modules indépendants, de clarifier la navigation, de réduire le temps de chargement et de répartir l'initialisation de la JVM. Il déclarait le contenu du monolithe migré ; le tableau ci-dessous permet de retrouver les thèmes, sans constituer à lui seul une vérification exhaustive de chaque cellule. Le fichier archivé reste utile pour comparer les deux organisations, retrouver du code ancien et comprendre l'évolution de la série.

## Approfondissements — Licence et Master

### Vérifier le témoin

À la cellule 18, dans le second test de raisonnement propositionnel, trois clauses doivent être vraies ensemble. La première impose `a ∨ b`, la deuxième `¬a ∨ c` et la troisième `b ∨ ¬c`. L’interprétation affichée, `[c]`, rend seulement `c` vrai. Elle échoue dès la première clause, puis de nouveau à la troisième. La ligne de vérification renvoie bien `False`.

Essayez maintenant `[b]`. La première et la troisième clauses sont vraies grâce à `b`. La deuxième l’est parce que `a` est faux. Cette fois on tient un témoin de satisfiabilité. Dans le [chapitre 02](../Tweety/Tweety-02-Basic-Logics-Python.ipynb), retrouvez cette même base, puis regardez les deux modèles énumérés pour `a XOR b`. L’énumération porte sur une nouvelle formule. Elle ne sert donc pas de vérification rétroactive du premier exemple.

### Du premier cours aux carnets actuels

| Cellules de l’archive | Ce qu'on y apprend | Où reprendre |
|---|---|---|
| 1–14 | Relier Python à la machine virtuelle Java par JPype et distinguer les archives JAR des exécutables externes. | [01 · Environnement](../Tweety/Tweety-01-Setup-Python.ipynb) |
| 15–26 | Passer d’une valuation à une interprétation du premier ordre, puis changer de langage pour exprimer descriptions, modalités, quantification booléenne et conditionnels. | [02 · Logiques de base](../Tweety/Tweety-02-Basic-Logics-Python.ipynb), [03 · Logiques avancées](../Tweety/Tweety-03-Advanced-Logics-Python.ipynb) et [logiques conditionnelles en C#](../Tweety/Tweety-03-Conditional-Logics-CSharp.ipynb) |
| 27–35 | Isoler une partie minimale incohérente d’une base et étudier les choix qu’impose sa révision. | [04 · Révision des croyances](../Tweety/Tweety-04-Belief-Revision-Python.ipynb) |
| 36–44 | Partir d’arguments et d’attaques pour calculer des extensions. La tentative inverse, apprendre le graphe à partir d’étiquetages, signale une `ClassCastException`. | [05 · Cadres abstraits](../Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb) |
| 45–54 | Construire les arguments à partir de règles ou d’hypothèses avec ASPIC+, DeLP et ABA, puis aborder la déduction et la programmation par ensembles réponses. | [06 · Argumentation structurée](../Tweety/Tweety-06-Structured-Argumentation-Python.ipynb) et [origine de la séparation des chapitres](../Tweety/scripts/_archive/README.md) |
| 55–67 | Remplacer une simple attaque par une condition d’acceptation, introduire soutiens, poids ou attaques collectives. | [07 · Cadres étendus](../Tweety/Tweety-07-Extended-Frameworks-Python.ipynb) |
| 68–71 | Distinguer le rang d’un argument de sa probabilité d’acceptation. | [07b · Classement et probabilités](../Tweety/Tweety-07b-Ranking-Probabilistic-Python.ipynb) |

### Quand l’environnement décide de ce que l’on peut conclure

À la cellule 57, les classes des cadres dialectiques abstraits se chargent, puis le solveur natif échoue à l’initialisation. Le calcul s’arrête avant la construction du cadre. Dans le [07 actuel](../Tweety/Tweety-07-Extended-Frameworks-Python.ipynb), `NativeMinisatSolver` se charge et la sortie donne enfin matière à raisonner. Comme `c` est toujours vrai, `b`, qui exige sa négation, est faux. Dès lors, `a`, qui exige la négation de `b`, est vrai. On retrouve les trois valeurs de l’interprétation fondée affichée.

La cellule 54 documente une autre limite. L’étape séparée d’instanciation par `GringoGrounder` y est écartée pour les versions de Clingo qui intègrent cette opération. Dans les deux cas, la présence d’un outil sur disque ne suffit pas à établir que toute la chaîne s’est exécutée.

Le [09 sur les préférences](../Tweety/Tweety-09-Preferences-Python.ipynb) prolonge le parcours. Lorsqu’un électeur modifie son ordre, deux villes arrivent à égalité avec neuf points chacune selon la règle de Borda. Pour interpréter le nom du vainqueur affiché, il faut aussi connaître le départage. On retrouve, appliqué au vote, le geste du début du cours.

### Provenance des sorties

La révision de classement est horodatée du 22 janvier 2026 à 23 h 34 UTC. Le registre d’origine retient le 23 janvier. Après le [renommage du dossier le 6 août](https://github.com/jsboige/CoursIA/pull/9724), les réexécutions du 30 octobre avec [Tweety 1.28](https://github.com/jsboige/CoursIA/pull/23047) puis [Tweety 1.30](https://github.com/jsboige/CoursIA/pull/23585) ont renouvelé les sorties. Le [changement de chemins de novembre](https://github.com/jsboige/CoursIA/pull/25195) explique d’autres écarts avec le plan initial. Les correspondances ci-dessus décrivent les thèmes repris, selon la [convention d’archivage](../../../docs/reference/_archive-convention.md).
