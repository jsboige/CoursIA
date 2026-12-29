# Semantic Kernel et MCP — Quel prix renvoie le serveur ?

[← Semantic Kernel](../README.md) · [Carnet SemanticKernel-08 en C#](../SemanticKernel-08-MCP-CSharp.ipynb) · [Code du serveur](Program.cs)

Une commande vaut 300 hors taxes. On vous accorde 20 % de remise et la TVA est de 20 %. La formule du premier outil, `prix_ttc`, donne 288 toutes taxes comprises. Pourtant, à la fin du carnet, un autre outil dont le nom contient aussi `prix_ttc` renvoie 240 pour cette commande. Quel montant inscrire sur la facture ?

Ce petit serveur permet de suivre le calcul dans les deux sens. Le carnet importe d’abord des outils du **Model Context Protocol** (MCP) dans Semantic Kernel. Il inverse ensuite les rôles et publie une fonction de Semantic Kernel sous forme d’outil MCP. Au passage, l’interface change. Lire son contrat permet de comprendre pourquoi deux montants différents traversent correctement le même protocole.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour suivre le calcul**, ouvrez le [parcours](#parcours-principal--découverte) et les sorties déjà présentes dans le carnet. Vous pouvez les lire sans installer .NET.
- **Pour faire communiquer les deux programmes**, suivez [la compilation et le démarrage](#installation--du-projet-au-carnet).
- **Pour écrire votre propre client**, comparez les [contrats de retour](#approfondissements--du-serveur-au-plugin-et-retour) puis construisez [un test de compatibilité](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape du [carnet C#](../SemanticKernel-08-MCP-CSharp.ipynb) | Indice à retrouver | Ce qu'on y apprend |
|---|---|---|
| Ouvrir la session | `initialize` puis `tools/list` | Le client découvre les outils, leurs descriptions et leurs paramètres auprès du processus qu’il vient de démarrer. |
| Demander un prix | `prix_ttc` avec une base de 100 et une remise de 10 % | La remise ramène le prix à 90 HT. La TVA s’applique à ces 90 et porte le total à 108 TTC. |
| Examiner un refus | Remise de 150 % | Une réponse peut arriver correctement et signaler une erreur de l’outil via `isError`. |
| Importer dans Semantic Kernel | `prix_ttc(200,15)` | La fonction adaptée renvoie 170 HT et 204 TTC. Retrouvez les deux nombres dans le résultat structuré. |
| Exporter depuis Semantic Kernel | `prix_prix_ttc` | L’outil exporté rend 240 pour une base de 300 et une remise de 20 %. Sa description précise que le calcul s’arrête avant la taxe. |

La question de départ se résout en ajoutant 48 de TVA au montant remisé. Dans [le programme](Program.cs), comparez `DemoTools.PrixTtc` et `PrixPlugin.PrixTtc`. La première méthode fournit les deux montants et arrondit chacun à deux décimales. La seconde renvoie directement le prix après remise, sans taxe ni arrondi explicite.

## Approfondissements — Du serveur au plugin et retour

### Lire le schéma avec le résultat

Dans son mode habituel, le serveur expose cinq outils. Les méthodes de `DemoTools` renvoient des objets C# de type `record`. Avec `UseStructuredContent`, le client dispose d’un schéma de sortie et retrouve les champs dans `structuredContent`, en plus de la représentation textuelle.

| Outil | Détail à vérifier avant de l’appeler |
|---|---|
| `prix_ttc` | Base strictement positive et remise entière de 0 à 100, exprimée en pourcentage. |
| `calcule_tva` | Pour 1 000 HT, la taxe vaut 200 et le total 1 200. |
| `tva_inverse` | Le taux est une fraction strictement comprise entre 0 et 1. Pour une TVA de 20 %, passez `0.2`. |
| `analyse_chaine` | La méthode compte les valeurs scalaires Unicode. Elle sépare les mots sur les espaces et autres caractères blancs. |
| `verifie_chemin` | La comparaison des chemins est lexicale. Elle ne résout pas les liens symboliques et ne suffit donc pas à autoriser l’accès à un fichier. |

Le carnet adapte les outils en fonctions utilisables par Semantic Kernel. Le code associe explicitement chaque question à un outil. On peut ainsi vérifier le routage sans appeler de modèle de langage.

### Inverser les rôles

Avec `--sk`, le serveur importe `PrixPlugin` sous le nom `prix` et convertit ses fonctions en outils MCP. La dernière session du carnet découvre un seul nom, `prix_prix_ttc`. Le préfixe désigne le plugin. Dans la sortie enregistrée, le nombre 240 figure dans le contenu textuel et `structuredContent` vaut `null`. Un client qui lirait systématiquement un champ `ttc` manquerait à la fois la valeur et son sens.

## Installation — Du projet au carnet

Prévoyez le SDK .NET 9, le noyau C# de .NET Interactive et l’accès à NuGet pour la restauration initiale. Le [projet](Sk08McpServer.csproj) cible `net9.0` et référence `ModelContextProtocol` 2.4.0 et `Microsoft.SemanticKernel` 1.82.0. Depuis le répertoire du carnet, un niveau au-dessus de ce README, vérifiez la compilation.

```bash
dotnet build sk08-mcp-server/Sk08McpServer.csproj
```

Ouvrez [SemanticKernel-08-MCP-CSharp](../SemanticKernel-08-MCP-CSharp.ipynb) dans ce même répertoire. La cellule de préparation compile aussi le projet. Elle attend la bibliothèque dans `bin/Debug/net9.0` sous le dossier du serveur. Le client démarre un sous-processus local avec `dotnet`, communique par l’entrée et la sortie standard (`stdio`), puis ferme la session. Gardez la sortie standard réservée aux messages du protocole.

## Pour aller plus loin — Recherche

Complétez l’exercice du carnet sur une commande de 1 000 HT avec 25 % de remise. Avant de lancer les deux modes, écrivez les valeurs attendues et la forme de chaque réponse. Ajoutez un cas où la remise sort de l’intervalle autorisé. Les deux méthodes imposent-elles les mêmes conditions d’entrée ? Un bon test de compatibilité doit rendre visible le premier écart de sens, même si les deux programmes continuent à se parler.

## Ressources — Tous niveaux

- La [spécification MCP](https://modelcontextprotocol.io/) décrit la découverte et l’appel d’outils.
- Le [carnet Python](../SemanticKernel-08-MCP-Python.ipynb) permet de retrouver le transport local avec un autre client.
- La [documentation Semantic Kernel](https://learn.microsoft.com/en-us/semantic-kernel/) situe les plugins dans le noyau.
