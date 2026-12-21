# Roslyn — que prouve un avertissement sur du code C# ?

[↑ Vibe-Coding](../README.md) · [↑ GenAI](../../README.md) · [Intégrations .NET](../../Integrations-DotNet/README.md)

Deux appels à `Process.Start` apparaissent dans le même extrait de C#. Une recherche textuelle les trouve tous les deux. L’analyseur du carnet n’en signale qu’un. Pour comprendre cet écart, placez-vous au moment où le compilateur connaît déjà les expressions du programme, avant que la moindre commande ne parte.

Ce point de vue est utile quand un agent propose du code. On peut repérer une opération qui mérite une revue, localiser l’argument en cause et suggérer une autre écriture. Reste à savoir ce que la nouvelle écriture garantit. L’exemple SQL du carnet permet de faire cette dernière vérification.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir Roslyn, [lisez les diagnostics du carnet](#deux-appels-un-avertissement). Pour examiner une règle, [retrouvez le test qui la déclenche](#les-règles-du-projet-c). Pour intégrer l’analyseur, [essayez-le sur un projet témoin](#du-projet-au-compilateur).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Garde-fous pour le code C#](Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb) | Passer d’un nœud de l’arbre syntaxique à un diagnostic localisé, puis examiner le code que propose une action de correction. | Licence | [Relire la correction](#quand-le-diagnostic-disparaît) |

### Deux appels, un avertissement

La cellule de comparaison compte deux occurrences de `Process.Start`. Pour chacune, Roslyn donne accès à l’arbre syntaxique, qui décrit la forme de l’appel, et au modèle sémantique, qui permet ici de poser une question précise. Le compilateur connaît-il la valeur du premier argument ?

`SemanticModel.GetConstantValue` répond positivement pour la chaîne écrite en toutes lettres. L’expression `userCmd`, elle, dépend d’une valeur fournie à l’exécution. Le diagnostic `AGSEC001` pointe sur cet argument. Une constante C# nommée peut elle aussi avoir une valeur connue du compilateur, même quand son nom ressemble à celui d’une variable ordinaire.

| Ligne de l’extrait dans le carnet | Diagnostic affiché | Question à reprendre lors de la revue |
|---|---|---|
| 7 | `AGSEC001` | D’où vient la commande ? |
| 8 | `AGSEC002` | La valeur et le texte de la requête SQL voyagent-ils séparément ? |
| 9 | `AGSEC003` | Quels fichiers l’application a-t-elle le droit de lire ? |

Une valeur constante peut désigner une opération interdite. Une valeur calculée peut déjà avoir fait l’objet d’un contrôle. Pour trancher, il faut remonter à l’origine de la donnée et lire les vérifications qui précèdent son utilisation.

### Quand le diagnostic disparaît

Le carnet transforme une concaténation SQL en chaîne interpolée. Dans les deux écritures, la valeur de `userId` rejoint le texte de la requête avant que celle-ci soit exécutée. Le signe `+` a disparu, et avec lui le motif que cherchait l’analyseur.

Le [correctif SQL du projet](AgentSafetyAnalyzer/SqlConcatCodeFixProvider.cs) illustre la même transformation. **L’interpolation ne paramètre pas la requête.** Pour terminer l’exercice, réservez une place au paramètre dans le texte SQL, puis liez effectivement la valeur à la commande. Vérifiez séparément le texte transmis et les paramètres associés. Un commentaire qui suggère cette liaison laisse le travail à faire.

## Approfondissements — Master et pratique

### Les règles du projet C#

Le carnet affiche Roslyn 4.13 et définit ses classes dans des cellules .NET Interactive. Le [projet autonome](AgentSafetyAnalyzer/AgentSafetyAnalyzer.csproj) cible `netstandard2.0` et référence Roslyn 4.12. Dans [le code de l’analyseur](AgentSafetyAnalyzer/AgentSafetyAnalyzer.cs), partez de `Initialize` pour retrouver le traitement associé à chaque forme syntaxique.

| Règle | Ce qui déclenche l’examen | Limite à vérifier |
|---|---|---|
| `AGSEC001` | Le texte de l’appel contient `Process.Start` et son premier argument est non constant. | Les autres arguments peuvent aussi modifier l’opération. |
| `AGSEC002` | À gauche d’une addition figure un littéral contenant un des mots SQL reconnus. | Même une constante à droite peut déclencher l’alerte. |
| `AGSEC003` | Un nom qui commence par `File.Read`, `File.Write` ou `File.Delete` reçoit un premier argument non constant. | La règle ignore les contrôles du chemin en amont. |
| `AGSEC004` | Un nom de méthode HTTP reconnu par son suffixe reçoit un premier argument non constant. | Le type du récepteur reste à établir. Pour `SendAsync`, l’argument peut être un objet requête. |
| `AGSEC005` | Un littéral de chaîne commence par un préfixe de secret connu. | Un exemple fictif peut suffire. Le diagnostic peut reproduire tout ou partie du littéral. |

Le premier exercice du carnet propose d’ajouter une règle sur les expressions régulières sous l’identifiant `AGSEC004`. Cet identifiant est déjà pris par les appels HTTP dans le projet. Si vous y transposez l’exercice, choisissez un identifiant libre et ajoutez un cas témoin pour chaque règle.

### Une correction à recompiler

Le [second fournisseur de correctifs](AgentSafetyAnalyzer/HardcodedCredentialCodeFixProvider.cs) remplace un littéral reconnu par la lecture d’une variable d’environnement. Vérifiez le nom proposé et le comportement de l’application quand la variable manque. L’expression de repli renvoie alors une chaîne vide.

Essayez aussi une déclaration `const` avec une valeur fictive. Une lecture d’environnement se fait à l’exécution et ne peut pas initialiser une constante C#. Un test qui compare seulement le texte avant et après la transformation laisse passer cette erreur.

N’utilisez que des valeurs factices pour les essais et la publication des journaux. Si un véritable secret a été exposé, il faut le révoquer et le remplacer. Modifier le fichier courant laisse les anciennes copies accessibles.

### Du projet au compilateur

Le [projet de tests](AgentSafetyAnalyzer.Tests/AgentSafetyAnalyzer.Tests.csproj) cible `net8.0`. Les [cas xUnit](AgentSafetyAnalyzer.Tests/AgentSafetyAnalyzerTests.cs) construisent des compilations en mémoire, recueillent les diagnostics et, pour certaines corrections, inspectent le document modifié. Cherchez deux cas qui ne diffèrent que par la nature de l’argument.

Examinez ensuite les tests de `#pragma warning`. Le contrôle local `IsSuppressedByPragma` lit les directives placées en tête du nœud examiné. Il intervient pour les règles `AGSEC001` à `AGSEC004`. Pour connaître l’effet d’une directive sur tout un bloc, vérifiez les avertissements produits par le compilateur avant, pendant et après sa portée.

## Prérequis et exécution

Pour le carnet, utilisez un noyau C# .NET Interactive avec accès aux paquets NuGet. Pour le projet et les tests, prévoyez un SDK compatible et le runtime .NET 8. Depuis le répertoire de ce README, lancez les commandes suivantes.

```bash
dotnet build AgentSafetyAnalyzer/AgentSafetyAnalyzer.csproj
dotnet test AgentSafetyAnalyzer.Tests/AgentSafetyAnalyzer.Tests.csproj
```

Le dernier exercice porte sur l’installation dans un projet consommateur. Le projet fourni autorise l’empaquetage. Pour vérifier le chargement effectif, référencez-le depuis un projet témoin avec `OutputItemType="Analyzer"` et `ReferenceOutputAssembly="false"` sur la référence de projet. Compilez un exemple qui doit produire un avertissement et un témoin qui doit rester silencieux. C’est à cette étape que vous saurez si la règle atteint le code soumis à la revue.
