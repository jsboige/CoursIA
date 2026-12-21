# Intégrations .NET — Du premier mot à la reprise d’une conversation

[↑ IA générative](../README.md) · [Les carnets du cours](../../README.md)

Sur votre écran, la réponse de l’agent se compose mot à mot. Vous en faites un service web. Un collègue l’essaie depuis son navigateur et vous dit qu’il attend longtemps, puis reçoit tout le paragraphe d’un coup. Vous retrouvez pourtant dans le journal du serveur les mêmes fragments que sur votre écran. Où les mots ont-ils attendu ?

Pour le découvrir, il faut pouvoir suivre une phrase de part et d’autre d’une requête HTTP. La question se pose à nouveau lorsque votre collègue ferme son navigateur et revient le lendemain. Il retrouve la conversation. Qui s’en est souvenu ? Pour le savoir, il faudra cette fois choisir **ce que l’on arrête entre deux messages**.

Ces ateliers s’adressent à qui sait lire une méthode C# et connaît le principe d’une requête HTTP. Vous pouvez commencer par une expérience locale, puis suivre le trajet d’une réponse ou celui des données qui permettront de reprendre le dialogue.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découvrir.** Envoyez un mot à la route `/echo` de Scrutor. Remontez de la réponse à la classe qui l’a produite. Vous pourrez faire cette première enquête sans accès à un modèle.
- **Expérimenter.** Comparez les fragments recueillis dans CopilotSDK à ceux qu’un client reçoit dans Aspire. Si vous travaillez hors ligne avec les dépendances déjà installées, le producteur de mots d’Aspire fonctionne seul.
- **Approfondir.** Faites varier la durée de vie du code, du processus et du stockage avec CSharpRepl et Orleans. Pour étudier ce que devient une requête C# avant son arrivée en base, entrez directement par EF Core.

### De l’appel C# au premier mot visible dans le navigateur

Une application .NET peut appeler un modèle, exécuter des fonctions, conserver un état de conversation et envoyer la réponse par fragments. Le parcours suit les composants qui se partagent ces responsabilités. Commencez par [Scrutor](Scrutor/README.md) pour retrouver quelle classe reçoit la requête et pourquoi deux appels peuvent retrouver le même objet. Passez ensuite au [SDK Copilot](CopilotSDK/README.md) et horodatez le premier événement de texte, puis la fin du message.

La route de santé peut déjà répondre alors que le modèle n’a encore produit aucun texte. Le SDK peut livrer des fragments que le serveur conserve avant de les renvoyer en bloc. [Le test HTTP](Aspire/04-Aspire-Streaming-Agent.ipynb) compare le JSON mis en tampon aux événements SSE d’un agent simulé. [L’expérience du client web](Aspire/10-Aspire-AppHost-Frontend.ipynb) lance Vite et vérifie les réponses aux requêtes GET. Raccorder le flux au navigateur constitue un prolongement. Si le texte apparaît d’un coup, cherchez la première frontière où deux fragments observés en amont deviennent une seule réponse.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Scrutor](Scrutor/README.md) | Retrouver la convention qui rend une route accessible et le service qui mémorise un compteur. | Découverte | [La mémoire du compteur](Scrutor/README.md#la-mémoire-du-compteur) |
| 02 | [CopilotSDK](CopilotSDK/README.md) | Suivre les événements d’une session et identifier le code qui autorise ou refuse une opération. | Licence | [Le premier octet côté client](CopilotSDK/README.md#le-premier-octet-côté-client) |
| 03 | [Aspire](Aspire/README.md) | Décrire les dépendances d’une application, suivre une requête dans les traces et mesurer le délai perçu par le lecteur. | Licence et recherche | [Le trajet des mots](#le-trajet-des-mots) |
| 04 | [CSharpRepl](CSharpRepl/README.md) | Changer un calcul en cours d’exécution et examiner ce qui subsiste une fois la modification retirée. | Licence | [Les effets de l’annulation](CSharpRepl/README.md#les-effets-de-lannulation) |
| 05 | [Orleans](Orleans/README.md) | Retrouver une conversation par sa clé et éprouver sa persistance en arrêtant les processus qui la servent. | Licence et recherche | [La reprise du dialogue](#la-mémoire-du-dernier-tour) |
| 06 | [EF Core et les requêtes compilées](01-EFCore-Requetes-Compilees.ipynb) | Lire le SQL issu d’une expression C# et mesurer le coût d’une requête répétée sur SQLite. | Licence avancée | [Du code à la mesure](#le-coût-dune-requête) |

## Approfondissements — Licence et recherche

### Le trajet des mots

Dans [le laboratoire Scrutor](Scrutor/ScrutorLab/Endpoints.cs), la route `/echo` renvoie le mot `scrutor` et sa longueur. Dans [le service Copilot](CopilotSDK/CopilotAgent.App/Program.cs), le même mécanisme de découverte installe les routes `/health` et `/prompt`. La première répond dans le carnet. Pour comprendre ce que recevra le lecteur sur la seconde, cherchez l’endroit où le programme rend la main au serveur HTTP.

Le SDK émet des fragments. Le service les dispose au format SSE (*Server-Sent Events*) dans un `StringBuilder` et attend la fin de la lecture du canal pour renvoyer le contenu accumulé. Le découpage est encore visible dans le texte livré au client. Les pauses entre les mots, elles, ont disparu. C’est ce que permet de prévoir la lecture du code. L’appel HTTP à `/prompt` reste à essayer.

Pour préparer la mesure, ouvrez [l’expérience de diffusion d’Aspire](Aspire/04-Aspire-Streaming-Agent.ipynb). Un programme local émet des mots à intervalles réguliers. Dans la capture, la réponse JSON arrive au bout de 378 ms. Sur la route SSE, on peut lire « un » dès 18 ms, alors que le récapitulatif arrive à 394 ms. **Quelle route choisiriez-vous si vous deviez lire la réponse à voix haute ?** Le classement s’inverse selon que vous chronométrez le début de la lecture ou la fin de l’échange.

Le [banc d’essai Copilot en console](Aspire/09-Aspire-Harness-CopilotSdk.ipynb) et [son hébergement sous Aspire](Aspire/11-Aspire-Copilot-Harness-AppHost.ipynb) forment une autre paire d’expériences. L’*AppHost* est le programme qui décrit les ressources à lancer et leurs relations. Ici, on retrouve la configuration du service et son catalogue de modèles. Il reste à envoyer une question à [la route `/ask`](Aspire/CopilotHarness.App/Program.cs) pour vérifier le dialogue de bout en bout. Cette route attend que `SendAndWaitAsync` lui rende la réponse avant de la renvoyer en JSON. Pour connaître l’instant où le SDK a reçu le premier fragment, il faudrait aussi horodater ses événements.

### La mémoire du dernier tour

Commencez par un cas où l’on sait que le processus reste vivant. Dans [l’application de commandes](CSharpRepl/csharprepl-demo/Program.cs), une remise fait passer le prix de 30 à 24 euros. Retirer la remise rétablit le calcul initial. Le journal, lui, continue à numéroter les opérations. À quel moment faudrait-il relever le compteur pour savoir combien d’appels votre propre expérience a ajoutés ?

Avec Orleans, la clé de conversation désigne un acteur appelé *grain*. Un processus, le *silo*, l’héberge. Un nouveau client peut retrouver les messages tant que le silo en garde la mémoire. L’expérience décisive consiste à [écrire dans un processus et relire dans un autre](Orleans/03-Orleans-Persistance-Redis.ipynb). Le stockage en mémoire rend une session vide. Avec Redis, on retrouve trois tours et 240 jetons.

Dans [l’expérience en cluster](Orleans/04-Orleans-Aspire-Cluster-Redis.ipynb), un autre silo peut alors prendre le relais. Recréez aussi le conteneur Redis éphémère du laboratoire et l’historique disparaît. Pour décrire ce qui a survécu à une panne, indiquez quels composants ont redémarré et lesquels ont conservé leurs données.

### Le coût d’une requête

Le carnet EF Core part de travaux de transcription fictifs dans une base SQLite en mémoire. Cherchez d’abord pourquoi `job_007.wav` apparaît en tête du résultat. Le programme retient les travaux terminés de plus de cent secondes, les trie par durée croissante et limite l’affichage. La première durée visible est de 151 secondes.

Lisez ensuite le SQL produit par `ToQueryString()`. Pourquoi le tri est-il descendant ? Vous avez changé de question en changeant de cellule. Cette fois, le programme cherche les travaux en échec. Il affiche la requête sans la lancer. Le compilateur C# vérifie les noms des propriétés du modèle. La traduction par le fournisseur de base de données et la lecture du résultat demandent chacune leur propre contrôle.

Le chronométrage simplifie encore la question. Il ne garde que le seuil de durée. Chaque variante matérialise les résultats avec `ToList()`. L’une construit la requête dans la boucle, l’autre appelle un délégué préparé par `EF.CompileQuery`. Sur trois séries de 200 appels par variante, le rapport des temps médians vaut **2,93** en faveur du délégué. Le chronomètre inclut la récupération des résultats sur cette petite base locale. Quelle part du temps gagneriez-vous encore si chaque appel devait traverser le réseau ?

### Quelle continuité attend-on après un changement ?

Dans [la modification à chaud](CSharpRepl/CSharpRepl-Live-Patching.ipynb), le calcul passe de 30 à 24 dans un processus préparé, puis retrouve sa valeur initiale. Les compteurs, eux, survivent. Comparez cette expérience au cycle de vie d’un [grain Orleans](Orleans/01-Orleans-Grains-Agents.ipynb) et à son [hébergement avec Aspire](Orleans/02-Orleans-Aspire-CoHost.ipynb). Un changement de code, la désactivation d’un acteur et l’arrêt du processus ne préservent pas les mêmes objets.

Pour vérifier une reprise, écrivez avant l’arrêt ce qui doit pouvoir être retrouvé après lui. Distinguez l’identité de l’interlocuteur, le contenu de la conversation et une action déjà exécutée. Une nouvelle instance du service peut être disponible sans que ces trois conditions soient réunies.

## Installation — Choisir un premier essai

Ouvrez le carnet choisi depuis son répertoire avec le noyau C# de .NET Interactive. Vérifiez les SDK disponibles avec `dotnet --list-sdks` et prévoyez la restauration des paquets NuGet. Le carnet EF Core se suffit à lui-même dans ce répertoire. Les autres carnets s’appuient sur des projets compagnons, conservés auprès d’eux dans chaque sous-répertoire.

- **Avec .NET 9**, le carnet EF Core utilise le paquet SQLite d’EF Core 9.0.7. Scrutor et CopilotSDK ciblent aussi .NET 9. Vérifiez les chemins des exécutables Windows avant de reprendre les cellules de lancement sur un autre système.
- **Avec .NET 10**, commencez par le calcul local de CSharpRepl, les acteurs en mémoire d’Orleans ou le service de diffusion d’Aspire. Pour piloter une interface web sans GPU ni Docker, [l’atelier Vite](Aspire/10-Aspire-AppHost-Frontend.ipynb) demande Node.js et pnpm. Consultez le guide de chaque série pour les ports, les conteneurs et les procédures d’arrêt.
- **Avec un accès Copilot authentifié**, prévoyez la consommation éventuelle du quota et utilisez un répertoire d’essai isolé. Dans le carnet CopilotSDK, un gestionnaire refuse une écriture. Le service compagnon approuve toutes les demandes. [Comparez ces deux politiques](CopilotSDK/README.md) avant de choisir les opérations à autoriser.

## Pour aller plus loin — Recherche

Le lecteur envoie son message. Le serveur enregistre le tour, puis la connexion se coupe avant le premier mot de la réponse. Le lecteur recommence. Au retour du service, comment déterminer si sa question a été comptée deux fois ?

Rapprochez [les traces d’Aspire](Aspire/03-Aspire-Observabilite.ipynb) et [l’exercice de reprise d’Orleans](Orleans/README.md#pour-aller-plus-loin--recherche). Proposez un identifiant à conserver pour les deux tentatives et un autre à renouveler pour chaque envoi. Décrivez le journal et l’historique que vous vous attendriez à lire si le même utilisateur posait ensuite, volontairement, la même question. C’est en distinguant ces deux histoires que vous pourrez juger la reprise du point de vue du lecteur.

## Ressources — Tous niveaux

- [Registre des expériences .NET et sources de la série](Aspire/distilled-axes-registry.md)
- [Contrôles du code asynchrone avec Roslyn](Aspire/06-Aspire-GardeFous-Roslyn.ipynb)
- [Tests d’intégration avec PostgreSQL](Aspire/IntegrationTests/)
