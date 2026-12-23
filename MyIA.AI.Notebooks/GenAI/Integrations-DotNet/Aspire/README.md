# Aspire — que sait-on d'une application quand tous ses services sont au vert ?

[↑ Intégrations .NET](../README.md) · [← Les sessions distribuées avec Orleans](../Orleans/README.md) · [Piloter Copilot en C#](../CopilotSDK/README.md)

Le tableau de bord annonce que le service de transcription est prêt. Vous lui envoyez [une phrase en français](assets/echantillon-test-fr.wav). Quelques instants plus tard, vous pouvez lire ce qu'il a compris. Entre le voyant vert et cette phrase, vous avez vérifié le trajet d'un fichier audio, la disponibilité d'un modèle et le retour d'une réponse exploitable.

À mesure que l'application grandit, il devient difficile de savoir quelle partie de ce trajet a réellement été éprouvée. Un appel aboutit, mais le premier mot se fait attendre. Un test réussit, mais a-t-il laissé des données au suivant ? Un agent répond en console, puis on le place derrière un serveur. Que faut-il vérifier à nouveau ?

Ces expériences s'adressent aux lecteurs qui savent lire du C# et échanger des données en HTTP. Vous apprendrez à décrire les dépendances d'une application dans un *AppHost*, le programme qui indique à Aspire quelles ressources lancer et comment les relier. Vous apprendrez aussi à choisir, pour chaque promesse faite à l'utilisateur, une observation qui permet de la mettre à l'épreuve.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) et le matériel dont vous disposez.

- **Découvrir Aspire.** Partez de la transcription en 01. Si vous n'avez ni GPU ni Docker, le serveur web du 10 donne une autre entrée dans le cycle de démarrage, d'observation et d'arrêt.
- **Suivre une requête.** Les expériences 03 et 04 permettent de relier un journal à une trace, puis de chronométrer ce que reçoit le client. Le producteur de mots du 04 fonctionne localement, sans abonnement.
- **Évaluer un système.** Choisissez le contrôle qui manquerait à votre propre application. Les essais 05 à 08 portent sur les écritures, l'asynchronisme et le choix d'un fournisseur. Pour suivre un même programme avant et après son intégration à Aspire, lisez 09 puis 11.

## Parcours principal — De l'appel local à l'application distribuée

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Orchestrer une transcription](01-Aspire-Orchestration-GenAi.ipynb) | Faire cohabiter deux instances, retrouver leurs ports et soumettre un enregistrement à Whisper. | Découverte | [Qui démarre quoi ?](#le-rôle-de-lorchestrateur) |
| 02 | [Réunir des services sur plusieurs machines](02-Aspire-GenAiStack-Reel.ipynb) | Distinguer une ressource lancée localement d'une adresse externe déjà en service. | Licence | [Les services distants](#le-rôle-de-lorchestrateur) |
| 03 | [Retrouver une requête dans les journaux](03-Aspire-Observabilite.ipynb) | Corréler un événement Serilog et une trace OpenTelemetry, exporter les données puis les relire. | Licence | [Du serveur au client](#le-délai-avant-le-premier-mot) |
| 04 | [Livrer une réponse par fragments](04-Aspire-Streaming-Agent.ipynb) | Relier un producteur en arrière-plan à une API, puis comparer les arrivées en JSON et en SSE. | Licence | [Chronométrer les arrivées](#le-délai-avant-le-premier-mot) |
| 05 | [Isoler des tests avec PostgreSQL](05-Aspire-Tests-Integration.ipynb) | Partager une base de test et annuler les écritures de chaque transaction. | Licence avancée | [La portée d'un contrôle](#la-portée-des-contrôles) |
| 06 | [Examiner le code avec Roslyn](06-Aspire-GardeFous-Roslyn.ipynb) | Repérer des attentes bloquantes dans du code asynchrone et construire des exemples qui doivent rester silencieux. | Licence avancée | [Interpréter les diagnostics](#la-portée-des-contrôles) |
| 07 | [Choisir entre plusieurs connecteurs](07-Aspire-SemanticFleet-MultiConnector.ipynb) | Vérifier les réponses avant de déléguer une opération à un fournisseur moins coûteux. | Recherche | [Éprouver le choix](#le-rôle-des-simulations) |
| 08 | [Relier un appel natif à une tâche .NET](08-Aspire-AsyncFFI-Dotnet.ipynb) | Identifier le fil d'exécution qui reprend le travail et raisonner sur la durée de vie des données. | Recherche | [Interpréter la mesure](#le-rôle-des-simulations) |
| 09 | [Interroger Copilot en console](09-Aspire-Harness-CopilotSdk.ipynb) | Vérifier l'accès aux modèles, effectuer un tour de dialogue et en relire les événements. | Licence avancée | [Comparer avec le service](#les-essais-après-le-démarrage) |
| 10 | [Piloter une interface Vite](10-Aspire-AppHost-Frontend.ipynb) | Déclarer un programme externe et vérifier les ressources web servies au navigateur. | Licence | [Observer le démarrage](#les-essais-après-le-démarrage) |
| 11 | [Héberger le programme Copilot](11-Aspire-Copilot-Harness-AppHost.ipynb) | Comparer le port du service et celui du proxy, la configuration reçue et le catalogue accessible. | Licence avancée | [Compléter l'essai](#les-essais-après-le-démarrage) |

## Approfondissements — Licence et recherche

### Le rôle de l’orchestrateur

Dans [le premier AppHost](GenAiStack.AppHost/apphost.cs), Whisper est un conteneur. Aspire le lance, en suit l'état et lui attribue une adresse. La [seconde instance](GenAiStack.AppHost-wt2/apphost.cs) permet de refaire le même travail depuis un autre répertoire. Comparez les adresses avant d'envoyer le fichier audio. C'est le port publié qui indique à quelle instance vous parlez.

Dans [la configuration répartie](GenAiStackReel.AppHost/apphost.cs) et [sa copie](GenAiStackReel.AppHost-wt2/apphost.cs), Whisper reste local. ComfyUI et vLLM apparaissent comme des connexions à des services existants. Le carnet interroge directement leurs adresses. Il obtient un catalogue et une réponse de dialogue de vLLM, puis les statistiques système de ComfyUI. Pour vérifier la génération d'une image, il faudrait encore soumettre un traitement et en lire le résultat. Arrêter l'AppHost laisse les services distants en place.

### Le délai avant le premier mot

Le carnet 03 donne un moyen de retrouver une opération parmi beaucoup d'autres. Suivez son identifiant de trace depuis un événement Serilog jusqu'aux intervalles de travail enregistrés par `ActivitySource`. Dans une expérience distincte, le SDK OpenTelemetry exporte directement les données par OTLP. La relecture des traces et des journaux vérifie leur trajet jusqu'au tableau de bord. Le raccordement de Serilog à cet export est proposé en exercice. Le modèle qui sert d'exemple est simulé.

Changez ensuite de point de vue. Dans le [service du 04](StreamingAgent.App/Program.cs), le producteur découpe une phrase en mots et attend entre deux envois. Il devient possible de mesurer le transport sans y mêler le temps d'inférence d'un modèle.

| Route de l'expérience | Ce que reçoit le client dans la capture |
|---|---|
| `/stream` | Le JSON complet arrive en une fois, après 378 ms. |
| `/stream-sse` | Le mot « un » arrive après 18 ms. Les mots suivants arrivent à 115, 207 et 297 ms. Le récapitulatif arrive à 394 ms. |

Le second échange se termine légèrement plus tard, mais la lecture commence beaucoup plus tôt. Reprenez ce chronométrage dans [l'exercice HTTP de CopilotSDK](../CopilotSDK/README.md). Vous pourrez ainsi vérifier si le découpage en événements côté serveur se traduit par des arrivées successives côté client.

Pour prolonger l'essai, ralentissez le lecteur. Les canaux de la démonstration sont non bornés. L'exercice consiste à limiter leur capacité pour que le producteur attende lorsqu'il n'y a plus de place. Il reste aussi à isoler les réponses de clients simultanés.

### La portée des contrôles

[Les tests d'intégration](IntegrationTests/) démarrent un vrai PostgreSQL 18 avec Testcontainers. TUnit pilote les scénarios, EF Core effectue les écritures et chaque transaction est annulée à la fin de son essai. Pour évaluer l'isolation, cherchez ce qu'un autre test pourrait encore observer. Une écriture effectuée hors de cette transaction, par exemple, échapperait à son annulation.

Avec Roslyn, le travail d'enquête porte sur le code avant son exécution. Comparez [les analyseurs](AgentGuard.Analyzers/), [le programme de démonstration](AgentGuard.Demo/Program.cs) et [les exemples compilés en mémoire](AgentGuard.Verifier/samples/). La compilation de la démonstration produit neuf avertissements. Le [vérificateur](AgentGuard.Verifier/Program.cs) permet d'étudier aussi les cas que les règles acceptent. Si un programme écarte explicitement le résultat d'une tâche, le diagnostic peut disparaître. Qui prendra alors connaissance d'une éventuelle exception ?

### Le rôle des simulations

Dans le 07, les connecteurs répondent à des opérations arithmétiques dont le résultat est connu. En introduisant une mauvaise réponse pour l'addition, on peut vérifier une décision précise. L'addition reste chez le fournisseur principal tandis que les autres opérations sont déléguées. Les coûts et délais du scénario sont simulés. L'essai de réutilisation des connexions WebSocket, lui, passe par un serveur local.

Dans le 08, l'appel à `EnumWindows` est réel dans la capture Windows. L'expérience sur les continuations utilise ensuite un fil .NET pour représenter le producteur qui signale la fin d'un calcul. Comparez les identifiants des fils avant et après `RunContinuationsAsynchronously`. Ils indiquent qui exécute la suite du travail. Les durées obtenues caractérisent ce montage expérimental.

**Précaution pour la lecture du code natif.** Dans l'exemple de vue mémoire, le pointeur sur un tableau managé est encore utilisé après la sortie de `fixed`. À ce stade, le ramasse-miettes peut déplacer le tableau. Gardez toute utilisation du pointeur dans la portée où le tableau reste immobilisé. Pour les types et l'alignement, vérifiez le contrat de chaque bibliothèque native avant de reprendre une déclaration.

### Les essais après le démarrage

Le [programme Copilot](CopilotHarness.App/Program.cs) propose les commandes `auth`, `models`, `ask` et `events`. Le 09 enregistre une réponse distante. Il relit aussi les événements d'un échange terminé. Cet historique indique ce qui s'est passé, tandis que le chronométrage du 04 permet d'étudier quand l'utilisateur en a pris connaissance.

Le 10 introduit une autre manière de lancer un programme. Son [AppHost](FrontendLab/apphost.cs) appelle `pnpm dev` avec `AddExecutable`. Les requêtes HTTP retrouvent la page, le module JavaScript et le client de développement Vite. Reste à modifier une source pour constater le rafraîchissement dans un navigateur.

Le 11 reprend la même idée avec [le programme Copilot en mode `serve`](CopilotHarness.AppHost/apphost.cs). Comparez `/config` en passant par le proxy et en joignant directement le port 5099. Le carnet vérifie la configuration et consulte `/models`. Il reste à effectuer un dialogue par `/ask` et à vérifier le modèle effectivement sollicité. La valeur de `COPILOT_MODEL_ID` affichée par `/config` ne suffit pas à établir ce choix.

## Installation — Choisir son expérience

Prévoyez le SDK .NET 10, un noyau C# .NET Interactive et la restauration des paquets NuGet. Ouvrez les carnets depuis ce répertoire. Pour les expériences avec Aspire, vérifiez que `dotnet --list-sdks` trouve le SDK depuis le terminal qui lance `aspire`. Si nécessaire, installez la CLI avec `dotnet tool install -g Aspire.Cli`. Les AppHosts de ces exemples déclarent le SDK Aspire 13.4.6.

| Carnets | À préparer en plus |
|---|---|
| 01 et 02 | Docker avec un GPU compatible CUDA, [image Whisper locale](../../../../docker-configurations/services/whisper-api/), [module partagé](../../../../docker-configurations/services/shared/) et cache Hugging Face pour `faster-whisper-large-v3-turbo`. Le 02 demande aussi les services distants et leurs autorisations, dont `VLLM_API_KEY` dans la [configuration GenAI](../../.env.example). |
| 03 et 04 | Le tableau de bord autonome et sa CLI pour relire les traces du 03. Le [service local du 04](StreamingAgent.App/) utilise le port 5128, sans Docker. |
| 05 et 06 | Docker pour PostgreSQL dans le 05. Le 06 s'exécute avec le SDK et les dépendances des projets Roslyn. |
| 07 et 08 | Le test WebSocket utilise la boucle locale. Le 08 prévoit aussi une variante POSIX avec `qsort`, distincte du chemin Windows enregistré. |
| 09 et 11 | SDK Copilot 1.0.13 fourni par [le projet](CopilotHarness.App/CopilotHarness.App.csproj), session `gh` authentifiée et abonnement Copilot. Les appels distants peuvent consommer le quota du compte. Le 11 requiert aussi la CLI Aspire et le port cible 5099 libre. |
| 10 | Node.js et pnpm pour [l'interface Vite](FrontendLab/frontend/). Le carnet installe les dépendances à partir du projet et de son fichier de verrouillage. |

### Avant de lancer les AppHosts

- **Chemins.** Dans le 01, faites pointer `NbDir` vers `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire`. Pour les deux expériences Whisper, vérifiez que `repoRoot` atteint bien la racine contenant `docker-configurations`. Depuis le dossier de chaque AppHost, il faut remonter de cinq niveaux. Les chemins relatifs présents dans les fichiers en remontent quatre.
- **Plateforme.** Les lanceurs des carnets 01, 02 et 11 appellent `aspire.cmd`, et le 11 construit aussi un chemin vers `dotnet.exe` : ce sont des commandes Windows, à adapter sur un autre système. Le 10 choisit la bonne forme d'`aspire` et de `pnpm`. Sous Linux et macOS, `pnpm` doit être dans le `PATH`. Si Aspire ne détecte pas un SDK installé pour votre seul compte, vérifiez sa présence dans le `PATH` du terminal.
- **Whisper.** Les configurations du 01 et du 02 sélectionnent respectivement les périphériques CUDA 0 et 1. Vérifiez le choix sur votre machine et la disponibilité de l'image `whisper-api-whisper-api:latest`. L'authentification est désactivée pour ce service de démonstration. Gardez-le sur une machine isolée et ne l'exposez pas au réseau public.

Une fois ces points vérifiés, voici le cycle de vie du premier AppHost depuis la racine du dépôt.

```bash
cd MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/GenAiStack.AppHost
aspire run --detach --isolated
aspire describe whisper-api
aspire logs whisper-api
aspire stop
```

Pour observer la coexistence, laissez la première instance active et lancez la seconde depuis `GenAiStack.AppHost-wt2/` dans un autre terminal. Relancer la commande dans le même dossier remplace l'instance précédente. Exécutez `aspire stop` depuis **chacun** des répertoires qui ont servi au démarrage. Avec `aspire ps`, vérifiez ensuite que les orchestrateurs se sont arrêtés. Contrôlez séparément la liste des conteneurs avec `docker ps`. La dernière cellule du 01 retrouve un conteneur Whisper encore actif après l'arrêt des AppHosts.

## Pour aller plus loin — Recherche

Choisissez une requête et suivez-la de son émission jusqu'à sa première conséquence visible. Le [service de télémétrie de Semantic Kernel](../../SemanticKernel/aspire-otel/README.md) et le [carnet sur les filtres](../../SemanticKernel/SemanticKernel-04-Filters-Observability-Python.ipynb) permettent d'observer ce trajet dans un autre cadre. Avec [le cluster Orleans](../Orleans/04-Orleans-Aspire-Cluster-Redis.ipynb), vous pouvez poser une question supplémentaire. Si une requête doit être répétée après une panne, a-t-elle produit son effet une fois ou deux ?

## Ressources

- [*The Unexpected AI Stack: C#/.NET*](https://chrlschn.dev/blog/2026/08/the-unexpected-ai-stack-csharp-dotnet-part-4/)
- [Registre des expériences et des sources de la série](distilled-axes-registry.md)
- [Configurations des services du dépôt](../../../../docker-configurations/)
