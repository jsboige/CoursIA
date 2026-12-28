# Orleans — de quoi une conversation se souvient-elle après une panne ?

[↑ Intégrations .NET](../README.md) · [← Observer un processus vivant](../CSharpRepl/README.md) · [Orchestrer les services avec Aspire →](../Aspire/README.md)

Un utilisateur rouvre son application. Il retrouve les derniers messages et poursuit la conversation. Vous pourriez en conclure que son historique a été enregistré sur disque. Un serveur qui serait simplement resté en mémoire aurait pourtant pu lui rendre exactement le même service.

Les expériences de cette série font disparaître tour à tour le client, le serveur qui porte une session et enfin le stockage. À chaque reprise, vous disposez d'une clé de session et d'un nombre de tours attendu. C'est assez pour commencer à distinguer **l'identité d'une conversation, l'endroit où elle s'exécute et la durée de vie de ses données**.

Il faut savoir lire des interfaces C# et des appels asynchrones. Le premier carnet introduit Orleans. Vous y manipulerez un *grain*, l'acteur que l'application désigne par une clé, et un *silo*, le processus qui héberge ses instances actives. Une telle instance s'appelle une *activation*.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) en fonction de la panne que vous voulez expliquer.

- **Découvrir le modèle.** Suivez d'abord deux conversations dans le même processus, puis retrouvez-en une depuis un autre client.
- **Étudier la persistance.** Comparez la même suite d'opérations en mémoire et avec Redis. Cherchez ensuite ce qui empêche une écriture périmée d'effacer une mise à jour plus récente.
- **Étudier la disponibilité.** Observez séparément le routage des requêtes, le placement des activations et le temps de reprise après la perte d'un silo.

## Parcours principal — De la découverte à l'expérimentation

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Grains et agents](01-Orleans-Grains-Agents.ipynb) | Isoler les historiques par clé et vérifier le total d'un compteur partagé sous des appels concurrents. | Découverte | [Les effets des appels](#autour-de-01--compter-les-appels-et-leurs-effets) |
| 02 | [Un silo piloté par Aspire](02-Orleans-Aspire-CoHost.ipynb) | Séparer le client du silo et reprendre une session à partir de son identifiant. | Licence | [Changer de client](#autour-de-02--changer-de-client) |
| 03 | [Persistance avec Redis](03-Orleans-Persistance-Redis.ipynb) | Comparer les fournisseurs de stockage après arrêt du processus, puis provoquer un conflit d'écriture. | Licence avancée | [La version de l'état](#autour-de-03--deux-écritures-sur-la-même-version) |
| 04 | [Un cluster sous Aspire](04-Orleans-Aspire-Cluster-Redis.ipynb) | Suivre une même session entre plusieurs répliques, mesurer une interruption et vérifier la reprise. | Recherche | [Éprouver le stockage](#autour-de-04--les-limites-de-la-reprise) |

## Approfondissements — Licence et recherche

### Autour de 01 — Compter les appels et leurs effets

Dans le [laboratoire en mémoire](OrleansAgentLab/Grains.cs), les sessions `alpha` et `beta` conservent chacune leur historique. Que se passe-t-il si plusieurs clients s'adressent au même compteur de jetons ?

Le carnet part de 1 625 jetons et lance 50 appels concurrents de 10 jetons. Il retrouve 2 125 au total. Il conserve aussi les valeurs intermédiaires renvoyées aux appelants. Elles sont toutes distinctes. La somme vérifie l'effet cumulé des appels, tandis que les réponses individuelles permettent de vérifier comment le compteur a progressé au fil des tours.

### Autour de 02 — Changer de client

[L'AppHost](OrleansAspireLab/apphost.cs) démarre le silo. Le [client](OrleansAspireLab/ClientDriver/) crée des sessions identifiées par des GUID, puis quitte le processus. Un nouveau client lance `resume <guid>` et retrouve les deux tours de la conversation choisie. Le silo, lui, est resté actif. Pour connaître la durée de vie de l'historique, il faut désormais arrêter celui qui s'en souvient.

### Autour de 03 — Deux écritures sur la même version

Dans [le laboratoire de persistance](OrleansPersistenceLab/), l'écriture et la relecture s'exécutent dans des processus distincts. Avec Redis, le second retrouve trois tours et 240 jetons. Avec le fournisseur en mémoire, il repart de zéro. Dans [le code du grain](OrleansPersistenceLab/Grains.cs), cherchez à quel moment `WriteStateAsync` rend une modification visible au prochain processus.

Le scénario `conflict` fait ensuite partager le même stockage à deux clusters distincts. Ils peuvent donc avoir chacun une activation de la même session. Après l'écriture de A, la version lue par B est périmée. L'étiquette de version, ou *ETag*, permet de détecter le désaccord. B reçoit une `InconsistentStateException` et doit relire l'état. Il reste à l'application à décider si elle peut rejouer son opération sans la compter deux fois.

### Autour de 04 — Les limites de la reprise

Dans [le cluster](OrleansClusterLab/apphost.cs), Redis conserve à la fois la liste des membres et les données des sessions. Aspire répartit les requêtes HTTP entre deux répliques. Observez les identifiants dans la trace. Les requêtes passent par les deux répliques alors qu'une seule activation fait avancer la conversation.

| Expérience | Observation enregistrée | Question à se poser |
|---|---|---|
| Arrêt propre du silo qui héberge la session | Le tour suivant fait passer le compteur de 3 à 4 sur l'autre silo. | Où le nouveau silo a-t-il retrouvé l'état ? |
| Arrêt brutal | Après des erreurs HTTP 500, la session reprend au quatrième tour. Il a fallu 15,4 s dans cet essai. | Que voit le client pendant la détection de la panne ? |
| Redémarrage de l'ensemble, Redis compris | La session revient à zéro. | Quelles données auraient dû survivre à la recréation du conteneur ? |

Le délai observé dépend de cette exécution. Le retour à zéro dépend, lui, d'un choix de configuration. Le Redis du laboratoire est éphémère. Si vous lui donnez un volume persistant, vérifiez aussi ce que devient la liste des anciens silos au prochain démarrage.

## Installation — Pratique

Ouvrez les carnets depuis ce dossier dans .NET Interactive avec le noyau C# et le SDK .NET 10. Les projets compagnons utilisent Orleans 10.3.1. Conservez leurs chemins relatifs et exécutez les cellules d'arrêt avant de passer au laboratoire suivant.

| Projet | Préparation et points de contrôle |
|---|---|
| [OrleansAgentLab](OrleansAgentLab/) | Le silo vit dans l'application. Après modification de `Grains.cs`, recompilez avant de rejouer `demo` ou les exercices `ex1` à `ex3` avec `--no-build`. |
| [OrleansAspireLab](OrleansAspireLab/) | Installez la CLI avec `dotnet tool install -g aspire.cli`. Le client rejoint le silo sur la passerelle 30000. Redémarrez le silo après avoir modifié les grains. |
| [OrleansPersistenceLab](OrleansPersistenceLab/Program.cs) | Docker fournit `redis:7-alpine`. L'adresse passe par `ORLEANS_REDIS`. Les couples de ports des silos sont 11131/30031 et 11132/30032. |
| [OrleansClusterLab](OrleansClusterLab/) | Prévoyez Docker et la CLI Aspire. Le proxy HTTP écoute sur le port 5310. Comparez les réponses de `/cluster` et de `/redis/members` avant de solliciter `/session/{id}/turn`. |

## Pour aller plus loin — Recherche

Le dernier exercice met en jeu un incident plus discret qu'une panne franche. Le client perd la réponse et renvoie le même message. Dans l'essai fourni, le compteur avance encore et l'ETag change. Comment reconnaître la répétition d'un même tour sans confondre deux messages identiques voulus par l'utilisateur ? Modifiez [le grain de session](OrleansClusterLab/Silo/Grains.cs), puis rejouez la requête avant et après une reprise.

Ce test d'idempotence complète le test de persistance. Un système peut conserver fidèlement toutes les écritures et néanmoins enregistrer deux fois le même tour de conversation.

## Ressources

- [Les contrats partagés entre le client et le silo](OrleansAspireLab/Grains/)
- [La configuration du cluster et du stockage](OrleansClusterLab/apphost.cs)
- [Les expériences de la série .NET et leurs sources](../Aspire/distilled-axes-registry.md)
- [Documentation d'Orleans](https://learn.microsoft.com/fr-fr/dotnet/orleans/)
