# CopilotSDK — Piloter GitHub Copilot en C# et contrôler les permissions

[↑ Intégrations .NET](../README.md) · [← Les routes avec Scrutor](../Scrutor/README.md) · [Le banc d'essai sous Aspire →](../Aspire/Aspire-09-Harness-CopilotSdk-CSharp.ipynb)

Le SDK GitHub Copilot permet à un programme C# d’ouvrir une session avec un agent, de recevoir sa réponse par fragments et de décider quelles opérations il peut effectuer. Le [carnet sur le SDK](CopilotSDK-01-GitHub-Binding-CSharp.ipynb) exécute le projet ASP.NET Core `CopilotAgent.App/`, qui reste donc dans le même dossier. Ses routes typées permettent de comparer les événements du SDK avec la réponse HTTP reçue par un client.

Un agent répond qu'il a respecté votre consigne de lecture seule. Où chercher la trace de ce qui s'est réellement passé ? Dans le carnet, la preuve la plus instructive arrive **avant** la réponse finale. Le programme qui héberge l'agent reçoit une demande d'écriture et consigne sa décision de la refuser.

Pour suivre cette expérience, il suffit de savoir lire une méthode C# asynchrone. Vous apprendrez à reconstituer une réponse à partir d'événements, à distinguer le dialogue avec le modèle du transport HTTP et à repérer le code qui décide des permissions.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour un premier contact, suivez le trajet d'une phrase. Pour approfondir, comparez les deux politiques de permissions. Pour travailler sur l'intégration web, examinez à quel moment le client HTTP reçoit les données.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Piloter Copilot depuis C#](CopilotSDK-01-GitHub-Binding-CSharp.ipynb) | Ouvrir une session, recueillir ses événements dans un canal et décider de la suite à donner à une demande d'outil. | Licence | [Suivre une réponse jusqu'au navigateur](#le-premier-octet-côté-client) |

Le premier échange livre une phrase complète sur Paris. Au suivant, la réponse sur Tokyo arrive par fragments. Le gestionnaire de `AssistantMessageDeltaEvent` dépose chaque morceau dans un `Channel<string>`. Le lecteur du canal les affiche à mesure qu'ils arrivent, puis le carnet imprime le texte assemblé. Comparez, dans la sortie sur Tokyo, la ligne affichée au fil des événements et celle qui suit `Texte assemble`. La phrase est identique. Ce qui change, c'est le moment où sa lecture peut commencer.

[CopilotAgent.App](CopilotAgent.App/) transporte l'expérience dans une application ASP.NET Core. Scrutor y découvre les classes qui déclarent les routes. Dans la sortie enregistrée, `GET /health` renvoie HTTP 200 et le nom `HealthEndpoint`. La réponse confirme que le serveur écoute et que la route a été enregistrée. L'essai de `POST /prompt` fait partie des exercices.

## Approfondissements — Licence avancée

### Qui refuse l'écriture ?

Dans l'expérience de lecture seule, cherchez les mentions `write` et `-> Reject(feedback)` sur la même ligne du journal. Le gestionnaire `OnPermissionRequest` a reçu la demande et a renvoyé un refus assorti d'une explication. Vous pouvez alors relire la réponse finale de l'agent en sachant quelle décision l'a précédée.

Comparez cette cellule avec [la création de session du service](CopilotAgent.App/Program.cs). Le projet compagnon utilise `PermissionHandler.ApproveAll`. La règle de lecture seule de l'expérience reste donc à transposer au service avant de lui confier un espace de travail sensible. Pour vos essais, utilisez un répertoire isolé et limitez les permissions aux opérations nécessaires.

### Le premier octet côté client

Le SDK émet des fragments. Dans `PromptEndpoint`, chacun est mis au format SSE (*Server-Sent Events*) dans un `StringBuilder`. Le serveur construit la réponse HTTP après la fin de la lecture du canal. Le type `text/event-stream` suffit-il alors pour que le navigateur affiche la première ligne pendant la génération ?

Pour l'exercice sur `/prompt`, relevez séparément l'arrivée du premier événement du SDK, celle du premier octet côté client et la fin de la requête. Compter les lignes `data:` dans le corps reçu permet de vérifier le découpage. Les horodatages permettent d'étudier la latence.

Et à la requête suivante ? À la lecture du code, le service est un singleton. Son canal de sortie est partagé entre les requêtes et le premier événement `SessionIdleEvent` en ferme le côté écriture. Une deuxième session ne pourra plus y déposer ses fragments. Pour servir plusieurs conversations, cherchez où créer un canal par requête et à qui confier sa fermeture. Ce cas reste à tester.

## Installation — Pratique

Ouvrez le carnet depuis ce dossier dans .NET Interactive avec le noyau C#. Le [projet compagnon](CopilotAgent.App/CopilotAgent.App.csproj) cible .NET 9, avec la version 1.0.11 du SDK Copilot et Scrutor 4.0.0. Les dialogues demandent un accès Copilot authentifié.

Avant le premier échange, compilez le projet depuis ce dossier avec `dotnet build CopilotAgent.App`. Vérifiez le chemin de la CLI dans les cellules de dialogue et de permissions. La capture utilise le binaire Windows x64 `copilot.exe` de la version 1.0.79 sous `obj/Debug/net9.0/copilot-cli/`. Ajustez ce chemin si la plateforme ou la version restaurée diffère.

## Pour aller plus loin — Conception

Les exercices prolongent le service avec le routage par convention, la configuration d'un fournisseur externe avec sa propre clé et une liste de commandes autorisées. Pour mener l'enquête sur une autre application, passez au [banc d'essai Copilot](../Aspire/Aspire-09-Harness-CopilotSdk-CSharp.ipynb), puis observez [son démarrage sous Aspire](../Aspire/Aspire-11-Copilot-Harness-AppHost-CSharp.ipynb).

## Ressources

- [Scrutor et la découverte des routes](../Scrutor/README.md)
- [Les gestionnaires HTTP et le service Copilot](CopilotAgent.App/Program.cs)
- [Documentation du SDK Copilot](https://github.com/github/copilot-sdk)

### Place dans la série .NET

Axe **Copilot SDK** de la série *The Unexpected AI Stack: C#/.NET*
([EPIC #10473](https://github.com/jsboige/CoursIA/issues/10473)).
