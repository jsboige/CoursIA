# CSharpRepl — Modifier et rétablir une méthode dans une application .NET en cours d’exécution

[↑ Intégrations .NET](../README.md) · [Retrouver un état avec Orleans →](../Orleans/README.md)

Le [carnet de modification à chaud](CSharpRepl-01-Live-Patching-CSharp.ipynb) utilise CSharpRepl pour interroger et modifier `LiveOrderApp` pendant son exécution. Vous apprenez à remplacer une méthode avec `#replace`, à l’envelopper avec `#wrap`, à examiner les interventions avec `#patches` puis à les retirer avec `#revert`. Le carnet compare ces opérations au débogage avec `pdb` et au rechargement par `%autoreload` dans IPython.

Toutes les demi-secondes, une petite application de commandes recalcule le prix de trois articles à dix euros. La quantité reste la même, le prix unitaire aussi. Pourtant, à partir d'une certaine ligne du journal, le total passe de 30 à 24 euros. Le numéro de ligne, lui, poursuit sa course.

Dans cette expérience, vous intervenez sur la méthode de calcul d'une application locale préparée pour le cours. Si vous connaissez les méthodes statiques en C#, vous pourrez suivre ce qui change dans le code exécuté, ce qui subsiste en mémoire et ce que l'on peut annuler.

## Comment lire ce README — Découverte

Pour [choisir votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture), commencez par le journal de l'application. Si vous pratiquez déjà le débogage, comparez le remplacement d'une méthode et son enveloppement. Pour préparer un exercice, cherchez ensuite comment vérifier le retour au calcul initial.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Observer et modifier une application .NET en cours d'exécution](CSharpRepl-01-Live-Patching-CSharp.ipynb) | Interroger le processus de démonstration, changer le calcul d'une remise et retrouver l'historique des interventions. | Licence | [Que reste-t-il après l'annulation ?](#les-effets-de-lannulation) |

Lisez d'abord [la boucle de LiveOrderApp](csharprepl-demo/Program.cs). La variable `tick` numérote les lignes. Le champ `ComputeCount` compte les passages dans le corps initial de `CalculatePrice`. Ces deux compteurs ont toutes les raisons de progresser ensemble, jusqu'à ce qu'une autre source d'appels entre en jeu.

Le carnet ouvre une console C# dans le contexte de l'application. Demandez-lui le prix de cinq articles à sept euros. Vous obtenez 35, et cet appel peut aussi faire avancer `ComputeCount` sans ajouter de ligne au journal de la boucle. **Observer en appelant une méthode peut déjà changer l'état que l'on veut mesurer.**

## Approfondissements — Licence avancée

### Les effets de l’annulation

Avec `#replace`, le carnet substitue au calcul initial une remise de 20 %. Le journal affiche désormais `price=24,0`. Avec `#wrap`, il ajoute un traitement autour du calcul. La commande `#patches` permet de retrouver les deux interventions dans leur ordre d'application.

La sortie de `#revert all` confirme le retrait des modifications. Pour contrôler le résultat sur le métier, relisez aussi le journal avant de passer à la suite. Vous devriez retrouver le total de 30 euros. Le retrait du code ajouté ne rembobine ni le temps écoulé ni les appels déjà effectués.

La dernière expérience envoie les commandes par l'entrée standard de la console. La remise passe à 15 % et les lignes du journal portent cette fois `25,50`. Les exercices proposent de reprendre la démarche avec un calcul de TVA, une trace des appels et deux relevés du compteur dans la même instance.

## Installation — Pratique

Utilisez le SDK .NET 10 et le noyau C# de .NET Interactive. Installez l'outil avec `dotnet tool install -g csharprepl`. Gardez le carnet dans l'arborescence du dépôt avec [son application compagnon](csharprepl-demo/LiveOrderApp.csproj). La cellule de préparation retrouve la racine à partir de [la solution .NET](../../../../dotnet/MyIA.CoursIA.sln).

Le carnet active le mécanisme d'attachement avec `DOTNET_STARTUP_HOOKS` dans le seul environnement de l'application de démonstration. Vérifiez que l'identifiant affiché correspond à `LiveOrderApp` et terminez par la cellule d'arrêt. Le numéro du processus et la valeur instantanée du compteur varient à chaque essai.

## Pour aller plus loin — Conception

Suivre une exécution pas à pas, recharger un module et changer le comportement d'une méthode déjà chargée répondent à des questions différentes. Avec [Orleans](../Orleans/README.md), posez la question complémentaire. Si le processus lui-même disparaît, où retrouver l'état de la session ?

## Ressources

- [Le calcul du prix et le compteur d'appels](csharprepl-demo/Program.cs)
- [CSharpRepl, documentation et exemples](https://github.com/waf/CSharpRepl)

### Place dans la série .NET

Le carnet exécute l’application compagnon `LiveOrderApp` dans `csharprepl-demo/`. C’est pourquoi il conserve son dossier selon la [règle de rangement des intégrations .NET](../README.md). Il a rejoint cette série depuis `Vibe-Coding/docs/` ([#27237](https://github.com/jsboige/CoursIA/issues/27237)).

Les expériences sont documentées dans [#10802](https://github.com/jsboige/CoursIA/issues/10802), [#10971](https://github.com/jsboige/CoursIA/issues/10971) et la [PR #10806](https://github.com/jsboige/CoursIA/pull/10806).
