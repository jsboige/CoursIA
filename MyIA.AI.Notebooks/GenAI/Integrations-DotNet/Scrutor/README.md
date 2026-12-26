# Scrutor — Découvrir les routes d’une API minimale ASP.NET Core par convention

[↑ Intégrations .NET](../README.md) · [Du routage à un agent Copilot →](../CopilotSDK/README.md)

Scrutor permet d’enregistrer dans le conteneur de services .NET les classes qui répondent à une convention. Le [carnet sur la découverte des routes](Scrutor-01-Endpoints-Par-Convention-CSharp.ipynb) exécute le projet ASP.NET Core `ScrutorLab/`, conservé à ses côtés dans ce dossier. Vous apprendrez comment `Scan()` sélectionne les classes qui implémentent `IEndpoint` et comment chacune déclare ses routes au démarrage.

Ouvrez [le programme de démarrage](ScrutorLab/Program.cs) et cherchez la route `/echo`. Son nom n'y figure nulle part. Pourtant, une fois le serveur lancé, vous pouvez lui envoyer le mot `scrutor` et le recevoir en retour, accompagné de sa longueur. Comment le serveur a-t-il appris à répondre à cette adresse ?

Si vous savez écrire une classe C# et connaissez le principe d’une requête HTTP, vous pouvez suivre le chemin d’une route puis prévoir l’effet d’un changement dans la règle de découverte.

## Comment lire ce README — Découverte

Pour [choisir votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture), partez de la réponse HTTP si vous découvrez ASP.NET Core. Suivez ensuite le contrat `IEndpoint` pour comprendre la convention. Si vous connaissez déjà l'injection de dépendances, passez à l'expérience sur la durée de vie du compteur.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Des routes découvertes par convention](Scrutor-01-Endpoints-Par-Convention-CSharp.ipynb) | Passer d'un enregistrement manuel de services à la découverte de classes, puis vérifier les routes sur un serveur local. | Licence | [Où vit le compteur ?](#la-mémoire-du-compteur) |

Le carnet commence par deux services capables de fournir une citation. Quand on inscrit chaque service à la main, lire la liste des inscriptions suffit pour savoir lesquels seront disponibles. Dans [ScrutorLab](ScrutorLab/), le programme énonce plutôt une règle que vous pouvez examiner en deux temps.

1. **Découvrir les classes.** Dans [`EndpointConvention.cs`](ScrutorLab/EndpointConvention.cs), `ScanEndpoints()` parcourt l'assemblage qui définit `IEndpoint`. Scrutor inscrit les classes qui implémentent cette interface dans le conteneur de services.
2. **Déclarer les routes.** Au démarrage, `MapEndpoints()` demande au conteneur les instances correspondantes. Chacune reçoit le routeur et y inscrit ses propres opérations. C'est donc dans [`EchoEndpoint.Map`](ScrutorLab/Endpoints.cs) que vous trouverez le chemin `/echo` et le traitement du message.

La trace de démarrage donne les noms des classes découvertes. Les requêtes du carnet permettent de vérifier séparément que le serveur répond sur `/health`, que `/catalog` renvoie les identifiants des modèles du [catalogue local](ScrutorLab/CatalogService.cs) et que `POST /echo` compte sept caractères dans `scrutor`. Ces vérifications fonctionnent sans appeler de modèle de langue.

## Approfondissements — Licence

### La mémoire du compteur

Deux lectures successives de `/stats` donnent `1`, puis `2`. Pour expliquer cette petite mémoire, remontez de `StatsEndpoint` à son constructeur, puis à l'inscription explicite de `IStatsService` dans le programme. Le service qui porte le compteur est partagé pendant toute la vie du serveur. La classe qui déclare la route est, elle, résolue une fois au démarrage. La portée créée par `MapEndpoints()` se termine avant la première requête. Si vous avez besoin d'un service propre à chaque requête, faites-le résoudre pendant son traitement. Un service jetable capturé au démarrage pourrait déjà avoir été libéré.

### Que faudrait-il changer pour retirer une route ?

Les exercices proposent d'ajouter une horloge, d'étudier la portée des instances, puis d'exclure `HealthEndpoint` du scan. Avant de recompiler, prédisez quelles lignes vont disparaître de la trace et quelle requête devrait échouer. Confrontez ensuite votre prédiction au serveur relancé. Cette double lecture distingue une classe jamais découverte d'une classe découverte qui aurait déclaré la mauvaise adresse.

## Installation — Pratique

Ouvrez le carnet dans ce dossier avec le noyau C# de .NET Interactive. Le [projet compagnon](ScrutorLab/ScrutorLab.csproj) cible .NET 9 et restaure Scrutor 4.0.0 depuis NuGet. Conservez `ScrutorLab/` à côté du carnet, qui en lit les sources, le compile et choisit le port à partir de la sortie du serveur.

La compilation, le lancement et l'arrêt fonctionnent sous Windows comme sous Linux : le notebook choisit selon le système la recherche de `dotnet` (`where.exe` ou `which`), le nom de l'exécutable du lab et la commande d'arrêt (`taskkill` ou `Process.Kill`). Arrêtez l'hôte avant de reconstruire le projet pour un exercice.

## Pour aller plus loin — Conception

Dans [CopilotSDK](../CopilotSDK/README.md), la même convention installe une route de santé et une route qui sollicite un agent. Elles partagent un mécanisme de découverte, mais la réussite d'une requête sur la première ne renseigne guère sur ce qui se passe derrière la seconde.

## Ressources

- [La convention de découverte et de routage](ScrutorLab/EndpointConvention.cs)
- [Les opérations HTTP du laboratoire](ScrutorLab/Endpoints.cs)
- [Scrutor et les filtres de sélection des classes](https://github.com/khellang/Scrutor)

### Place dans la série .NET

Axe **Scrutor** de la série *The Unexpected AI Stack: C#/.NET*
([EPIC #10473](https://github.com/jsboige/CoursIA/issues/10473)).
