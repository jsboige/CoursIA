# Intégrations .NET — Développer et tester des applications d’IA générative en C#

[↑ IA générative](../README.md) · [Les carnets du cours](../../README.md)

Ce dossier rassemble les intégrations .NET de la série *The Unexpected AI Stack: C#/.NET* ([#10473](https://github.com/jsboige/CoursIA/issues/10473)) consacrées aux applications d’IA générative. Vous apprendrez à publier des routes HTTP en C#, à piloter un agent GitHub Copilot, à orchestrer des services avec Aspire et à conserver des sessions avec Orleans. Deux ateliers permettent d’examiner une application en cours d’exécution avec CSharpRepl et de mesurer le coût de ses requêtes avec Entity Framework Core. Un troisième transforme des documents de cours en Markdown et confronte le rendu à sa source.

Chaque intégration qui n’a pas déjà sa propre série pédagogique ailleurs dans le cours trouve sa place ici. Le [registre des axes](Aspire/distilled-axes-registry.md) relie les expériences aux articles dont elles sont issues. Les ateliers s’adressent aux lecteurs qui savent lire une méthode C# et connaissent le principe d’une requête HTTP.

Dans la console, la réponse d’un agent se compose mot à mot. Dans le navigateur, le même texte arrive en un seul bloc. Pour situer le délai, vous pouvez suivre une phrase depuis le premier événement du SDK jusqu’au premier octet reçu par le client HTTP.

La durée de vie des données se prête à une enquête semblable. Votre collègue ferme son navigateur et retrouve sa conversation le lendemain. Pour savoir où elle a été conservée, choisissez **ce que vous arrêtez entre deux messages**. Un autre client, un nouveau serveur et une nouvelle base de données mettent à l’épreuve trois propriétés différentes de l’application.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découvrir.** Envoyez un mot à la route `/echo` de Scrutor. Remontez de la réponse à la classe qui l’a produite. Vous pourrez faire cette première enquête sans accès à un modèle.
- **Expérimenter.** Comparez les fragments recueillis dans CopilotSDK à ceux qu’un client reçoit dans Aspire. Si vous travaillez hors ligne avec les dépendances déjà installées, le producteur de mots d’Aspire fonctionne seul.
- **Approfondir.** Faites varier la durée de vie du code, du processus et du stockage avec CSharpRepl et Orleans. Pour étudier ce que devient une requête C# avant son arrivée en base, entrez directement par EF Core.

## Parcours principal — Contenu des ateliers

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Scrutor](Scrutor/README.md) | Retrouver la convention qui rend une route accessible et le service qui mémorise un compteur. Suivre `Scan()` dans l’API minimale de `ScrutorLab/`. | Découverte | [La mémoire du compteur](Scrutor/README.md#la-mémoire-du-compteur) |
| 02 | [CopilotSDK](CopilotSDK/README.md) | Suivre les événements d’une session et identifier le code qui autorise ou refuse une opération. Comparer les fragments du SDK et les routes typées de `CopilotAgent.App/`. | Licence | [Le premier octet côté client](CopilotSDK/README.md#le-premier-octet-côté-client) |
| 03 | [Aspire](Aspire/README.md) | Décrire les dépendances d’une application, suivre une requête dans les traces et mesurer le délai perçu par le lecteur. Construire un AppHost typé. Poursuivre avec OpenTelemetry, le flux d’un agent, les tests d’intégration, les analyseurs Roslyn et le choix entre plusieurs connecteurs. | Licence et recherche | [Diffusion HTTP](#diffusion-de-la-réponse-du-sdk-au-navigateur) |
| 04 | [CSharpRepl](CSharpRepl/README.md) | Changer un calcul en cours d’exécution et examiner ce qui subsiste une fois la modification retirée. Comparer `#replace` et `#wrap` dans `csharprepl-demo/`. | Licence | [Les effets de l’annulation](CSharpRepl/README.md#les-effets-de-lannulation) |
| 05 | [Orleans](Orleans/README.md) | Retrouver une conversation par sa clé et éprouver sa persistance en arrêtant les processus qui la servent. Passer d’un acteur en mémoire au silo piloté par Aspire, puis à la persistance Redis et au cluster. | Licence et recherche | [La reprise du dialogue](#persistance-de-la-session-après-un-redémarrage) |
| 06 | [EF Core et les requêtes compilées](EFCore-01-Requetes-Compilees-CSharp.ipynb) | Lire le SQL issu d’une expression C# et mesurer le coût d’une requête répétée sur SQLite. Comparer `EF.CompileQuery`, l’inspection par `ToQueryString()` et le paramétrage de `FromSqlInterpolated`. | Licence avancée | [Du code à la mesure](#le-coût-dune-requête) |
| 07 | [MarkItDown : convertir un document en Markdown](MarkItDown-01-Conversion-Documents-CSharp.ipynb) | Qualifier un dépôt NuGet avant de l’intégrer, convertir des documents de cours en Markdown et **mesurer ce que la conversion perd** : fichier vide, contenu binaire, extension mensongère. | Licence | [Convertir sans perdre de vue ce qui disparaît](#convertir-sans-perdre-de-vue-ce-qui-disparaît) |

## Approfondissements — Licence et recherche

### Diffusion de la réponse du SDK au navigateur

Dans [le laboratoire Scrutor](Scrutor/ScrutorLab/Endpoints.cs), la route `/echo` renvoie le mot `scrutor` et sa longueur. Dans [le service Copilot](CopilotSDK/CopilotAgent.App/Program.cs), le même mécanisme de découverte installe les routes `/health` et `/prompt`. La première répond dans le carnet. Pour comprendre ce que recevra le lecteur sur la seconde, cherchez l’endroit où le programme rend la main au serveur HTTP.

Le SDK émet des fragments. Le service les dispose au format SSE (*Server-Sent Events*) dans un `StringBuilder` et attend la fin de la lecture du canal pour renvoyer le contenu accumulé. À la lecture du code, on peut donc prévoir que le client recevra les lignes au format SSE une fois la génération terminée. L’appel HTTP à `/prompt` reste à essayer.

Pour préparer la mesure, ouvrez [l’expérience de diffusion d’Aspire](Aspire/Aspire-04-Streaming-Agent-CSharp.ipynb). Un programme local émet des mots à intervalles réguliers. Dans la capture, la réponse JSON arrive au bout de 378 ms. Sur la route SSE, on peut lire « un » dès 18 ms, alors que le récapitulatif arrive à 394 ms. **Quelle route choisiriez-vous si vous deviez lire la réponse à voix haute ?** Le classement s’inverse selon que vous chronométrez le début de la lecture ou la fin de l’échange.

Le [banc d’essai Copilot en console](Aspire/Aspire-09-Harness-CopilotSdk-CSharp.ipynb) et [son hébergement sous Aspire](Aspire/Aspire-11-Copilot-Harness-AppHost-CSharp.ipynb) forment une autre paire d’expériences. L’*AppHost* est le programme qui décrit les ressources à lancer et leurs relations. Ici, on retrouve la configuration du service et son catalogue de modèles. Il reste à envoyer une question à [la route `/ask`](Aspire/CopilotHarness.App/Program.cs) pour vérifier le dialogue de bout en bout. Cette route attend que `SendAndWaitAsync` lui rende la réponse avant de la renvoyer en JSON. Pour connaître l’instant où le SDK a reçu le premier fragment, il faudrait aussi horodater ses événements.

### Persistance de la session après un redémarrage

Commencez par un cas où l’on sait que le processus reste vivant. Dans [l’application de commandes](CSharpRepl/csharprepl-demo/Program.cs), une remise fait passer le prix de 30 à 24 euros. Retirer la remise rétablit le calcul initial. Le journal, lui, continue à numéroter les opérations. À quel moment faudrait-il relever le compteur pour savoir combien d’appels votre propre expérience a ajoutés ?

Avec Orleans, la clé de conversation désigne un acteur appelé *grain*. Un processus, le *silo*, l’héberge. Un nouveau client peut retrouver les messages tant que le silo en garde la mémoire. L’expérience décisive consiste à [écrire dans un processus et relire dans un autre](Orleans/Orleans-03-Persistance-Redis-CSharp.ipynb). Le stockage en mémoire rend une session vide. Avec Redis, on retrouve trois tours et 240 jetons.

Dans [l’expérience en cluster](Orleans/Orleans-04-Aspire-Cluster-Redis-CSharp.ipynb), un autre silo peut alors prendre le relais. Recréez aussi le conteneur Redis éphémère du laboratoire et l’historique disparaît. Pour décrire ce qui a survécu à une panne, indiquez quels composants ont redémarré et lesquels ont conservé leurs données.

### Le coût d’une requête

Le carnet EF Core part de travaux de transcription fictifs dans une base SQLite en mémoire. Cherchez d’abord pourquoi `job_007.wav` apparaît en tête du résultat. Le programme retient les travaux terminés de plus de cent secondes, les trie par durée croissante et limite l’affichage. La première durée visible est de 151 secondes.

Lisez ensuite le SQL produit par `ToQueryString()`. Pourquoi le tri est-il descendant ? Vous avez changé de question en changeant de cellule. Cette fois, le programme cherche les travaux en échec. Il affiche la requête sans la lancer. Le compilateur C# vérifie les noms des propriétés du modèle. La traduction par le fournisseur de base de données et la lecture du résultat demandent chacune leur propre contrôle.

Le carnet examine aussi la séparation entre le texte de la requête et la valeur recherchée. Avec `FromSqlInterpolated`, EF Core transforme le nom de fichier fourni dans l’exemple en paramètre lié. On peut ainsi vérifier comment le fournisseur traite une valeur qui contient elle-même des caractères de syntaxe SQL.

Le chronométrage simplifie encore la question. Il ne garde que le seuil de durée. Chaque variante matérialise les résultats avec `ToList()`. L’une construit la requête dans la boucle, l’autre appelle un délégué préparé par `EF.CompileQuery`. Sur trois séries de 200 appels par variante, la médiane passe de 303 994 à 103 664 ticks, soit un rapport de **2,93** en faveur du délégué sur les trente lignes de cet exemple. Le chronomètre inclut la récupération des résultats sur cette petite base locale. Quelle part du temps gagneriez-vous encore si chaque appel devait traverser le réseau ?

### Convertir sans perdre de vue ce qui disparaît

Le carnet MarkItDown prend un fichier de cours et en fait du Markdown. La question n’est pas de savoir si la conversion réussit : elle réussit. La question est de savoir **ce qu’elle a fait du document**.

Le carnet répond en confrontant le rendu à sa source. Un tableau devient une table Markdown, et l’on vérifie que l’en-tête et les valeurs s’y retrouvent. Une fiche JSON devient un bloc de code, et l’on vérifie que la valeur est là. Une page HTML devient un titre, une liste et une table — et l’on vérifie que le titre de la page et le titre du corps sont deux choses distinctes.

Vient ensuite le trio qui compte. Un fichier vide est converti **sans erreur** : la conversion réussit, elle n’a rien rendu. Un contenu binaire est **refusé**, mais le message désigne un convertisseur vidéo pour un fichier qui n’en est pas un. Un fichier dont l’extension ment est rendu **tel quel** : la détection repose sur l’extension, pas sur le contenu.

Le carnet montre aussi ce que la bibliothèque écrit : un dossier d’artefacts dans le répertoire courant. C’est la raison pour laquelle il déplace d’abord le noyau dans un répertoire temporaire — la bibliothèque n’est pas une fonction pure, et son répertoire courant fait partie de son contrat.

## Installation — Choisir un premier essai

Ouvrez le carnet choisi depuis son répertoire avec le noyau C# de .NET Interactive. Vérifiez les SDK disponibles avec `dotnet --list-sdks` et prévoyez la restauration des paquets NuGet. Le carnet EF Core se suffit à lui-même dans ce répertoire. Les autres carnets s’appuient sur des projets compagnons, conservés auprès d’eux dans chaque sous-répertoire.

- **Avec .NET 9**, le carnet EF Core utilise le paquet SQLite d’EF Core 9.0.7. Scrutor et CopilotSDK ciblent aussi .NET 9. Vérifiez les chemins des exécutables Windows avant de reprendre les cellules de lancement sur un autre système.
- **Avec .NET 10**, commencez par le calcul local de CSharpRepl, les acteurs en mémoire d’Orleans ou le service de diffusion d’Aspire. Pour piloter une interface web sans GPU ni Docker, [l’atelier Vite](Aspire/Aspire-10-AppHost-Frontend-CSharp.ipynb) demande Node.js et pnpm. Consultez le guide de chaque série pour les ports, les conteneurs et les procédures d’arrêt.
- **Avec un accès Copilot authentifié**, prévoyez la consommation éventuelle du quota et utilisez un répertoire d’essai isolé. Dans le carnet CopilotSDK, un gestionnaire refuse une écriture. Le service compagnon approuve toutes les demandes. [Comparez ces deux politiques](CopilotSDK/README.md) avant de choisir les opérations à autoriser.

## Pour aller plus loin — Recherche

Le lecteur envoie son message. Le serveur enregistre le tour, puis la connexion se coupe avant le premier mot de la réponse. Le lecteur recommence. Au retour du service, comment déterminer si sa question a été comptée deux fois ?

Rapprochez [les traces d’Aspire](Aspire/Aspire-03-Observabilite-CSharp.ipynb) et [l’exercice de reprise d’Orleans](Orleans/README.md#pour-aller-plus-loin--recherche). Proposez un identifiant à conserver pour les deux tentatives et un autre à renouveler pour chaque envoi. Décrivez le journal et l’historique que vous vous attendriez à lire si le même utilisateur posait ensuite, volontairement, la même question. C’est en distinguant ces deux histoires que vous pourrez juger la reprise du point de vue du lecteur.

## Rangement

Un carnet autonome se place à la racine de cette section. Lorsqu’un carnet exécute un projet .NET réel, le carnet et son projet restent ensemble dans un sous-répertoire. Cette organisation conserve les chemins relatifs qu’utilisent les cellules de compilation et de lancement.

- **EF Core** utilise SQLite en mémoire sans projet compagnon. Le [carnet](EFCore-01-Requetes-Compilees-CSharp.ipynb) a donc rejoint la racine de la section, conformément à la [PR #14431](https://github.com/jsboige/CoursIA/pull/14431) et au point T2 de [#13581](https://github.com/jsboige/CoursIA/issues/13581).
- **Copilot SDK** exécute `CopilotAgent.App/` dans [CopilotSDK](CopilotSDK/README.md).
- **Scrutor** construit et lance `ScrutorLab/` dans [Scrutor](Scrutor/README.md).
- **CSharpRepl** utilise `csharprepl-demo/` dans [CSharpRepl](CSharpRepl/README.md). L’ensemble a été déplacé depuis `Vibe-Coding/docs/` ([#27237](https://github.com/jsboige/CoursIA/issues/27237)).
- **Aspire** et **Orleans** réunissent plusieurs projets. Les tableaux des [projets Aspire](Aspire/README.md) et des [laboratoires Orleans](Orleans/README.md) permettent de retrouver les dépendances de chaque carnet.

## Ressources — Tous niveaux

- [Registre des expériences .NET et sources de la série](Aspire/distilled-axes-registry.md)
- [Contrôles du code asynchrone avec Roslyn](Aspire/Aspire-06-GardeFous-Roslyn-CSharp.ipynb)
- [Tests d’intégration avec PostgreSQL](Aspire/IntegrationTests/)
