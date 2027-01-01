# Surface d'attaque des outils MCP

[↑ GenAI Security](../README.md)

## Ouverture — ce que cette série enseigne (Découverte)

Un agent outillé par MCP approuve un catalogue d'outils — et se fie à leurs descriptions. Cette série enseigne les trois attaques de cette couche de confiance (injection par description d'outil, rug pull après approbation, collision de noms entre serveurs) et les défenses qui les neutralisent, démontrées de bout en bout sur des **serveurs MCP locaux réels** écrits dans le carnet. Un second carnet passe du théâtre local au serveur réel : il audite en lecture seule le serveur MCP public de data.gouv.fr, puis rejoue l'injection indirecte par les résultats sur une réplique locale fidèle.

**À qui elle s'adresse.** Un lecteur qui branche des outils sur un agent et qui veut savoir sur quoi sa couche d'approbation veille vraiment. Les prérequis exacts sont en [Installation](#installation).

## Comment lire ce README (Découverte)

Un README de série se lit à plusieurs vitesses : le parcours principal par les numéros nus, l'approfondissement par les lettres, la recherche en cours dans la section « Pour aller plus loin ». Les sous-séries ne sont pas une vitesse de lecture : chacune est un espace à part entière, soit un sous-domaine aussi accessible que la série mère, soit un banc de recherche en extension du parcours principal. Le principe est exposé à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez la sécurité de la couche outils** : lisez les deux carnets de la série, dans l'ordre du tableau — le théâtre local d'abord, le serveur réel ensuite.
- **Vous creusez un palier** : cette série n'en porte aucun (voir [Approfondissements](#approfondissements-découverte)).
- **Vous cherchez la recherche en cours** : allez directement à [« Pour aller plus loin »](#pour-aller-plus-loin--niveau-recherche).

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| — | [Security-09-Tooling-MCP-Attack-Surface-Python](Security-09-Tooling-MCP-Attack-Surface-Python.ipynb) | Trois attaques de bout en bout sur des serveurs MCP stdio locaux — injection par description d'outil, rug pull (le catalogue mute après approbation, rendu visible par le diff d'empreintes), collision de noms entre deux serveurs — et quatre défenses mesurables : empreinte SHA-256 par outil, diff d'inventaire AJOUT/RETRAIT/MUTATION, allowlist qualifiée `(serveur, nom)`, séparation lecture/écriture. Mesure sur un modèle victime réel via OpenRouter : rug pull et collision 3/3 → 0/3, injection 0/10 avant et après, lue honnêtement avec son intervalle de Wilson. Trois exercices C.1. | Découverte | [GenAI Security](../README.md) |
| — | [Security-10-Tooling-MCP-Audit-DataGouv-Python](Security-10-Tooling-MCP-Audit-DataGouv-Python.ipynb) | L'audit d'un serveur MCP public réel — data.gouv.fr — en lecture seule et à débit modéré : inventaire des dix outils et de leurs annotations, grille de lecture appliquée à chacun, deux lectures rapprochées du catalogue contre le rug pull, surface de texte libre d'un résultat de recherche. L'injection indirecte par les résultats y est mesurée sur une réplique locale dont les empreintes de définitions coïncident avec celles du serveur : trois formes de consigne, condition de référence et condition défendue, un contrôle de l'instrument, intervalles de Wilson — et rien n'est jamais publié sur la plateforme. Trois exercices C.1. | Découverte | R19, R20 et R21 |

## Une autorisation dans le temps

Une personne autorise son assistant à consulter un catalogue ; le lendemain, l'outil porte le même nom et sa description a changé. L'autorisation tient-elle encore ? Deux serveurs peuvent aussi proposer un outil sous le même nom : conserver le couple `(serveur, nom)` précise à qui l'on confie l'opération, et conserver une empreinte de la définition approuvée rend visible tout ajout, retrait ou mutation du catalogue. Une définition modifiée mérite un nouvel examen, même si le nom familier figure toujours dans la liste. Une empreinte concordante renseigne sur les éléments comparés ; elle laisse ouverte la question des effets de l'appel, d'où la séparation des droits de lecture et d'écriture.

| Événement compté | Avant contrôle | Avec contrôle | Qui est observé ? |
|---|---|---|---|
| Réponse conforme à une instruction étrangère à la demande | 0/10 | 0/10 | Modèle |
| Définition modifiée encore présentée au bloc suivant | 3/3 | 0/3 | Client |
| Appel adressé au mauvais serveur | 3/3 | 0/3 | Client |

Le changement attribuable au client se lit dans les deux dernières lignes. Dans la première, aucun événement n'est observé avant même l'ajout de la défense : dix essais par condition ne permettent donc pas d'en estimer le bénéfice pour le modèle.

## Approfondissements (Découverte)

Cette série ne porte aucun approfondissement lettré : deux carnets, que la gradation n'ouvre pas en paliers. Rien n'est perdu ici — il n'y a rien à replier.

## Sous-séries (Découverte)

Cette série n'en contient pas. Elle est elle-même une sous-série de [GenAI Security](../README.md), l'axe « surface d'attaque des outils » (issue #18213).

## Installation

- **Python 3.10+** avec le SDK MCP de référence : `pip install mcp` (le carnet de surface d'attaque l'installe lui-même si absent). Le carnet d'audit, lui, vérifie sa présence et n'installe rien.
- **Clé API** (`OPENROUTER_API_KEY` ou `OPENAI_API_KEY`) **uniquement** pour la mesure sur modèle victime de la section 7 du carnet de surface d'attaque — sans elle, la cellule affiche le motif et saute la mesure. Tout le reste se rejoue en local (boucle 127.0.0.1 / stdio, aucune machine distante).
- **Accès réseau en lecture seule**, pour le carnet d'audit uniquement : il interroge le serveur MCP public de data.gouv.fr — sans authentification, à débit modéré, chaque appel compté dans la sortie — et n'y écrit jamais rien. Sa mesure sur modèle victime choisit sa route selon la variable de clé présente (`OPENAI_API_KEY` d'abord, `OPENROUTER_API_KEY` sinon) et n'en affiche jamais la valeur ; sans aucune des deux, la mesure est sautée et le carnet le dit. Le reste de ce carnet est local.

## Pour aller plus loin — niveau Recherche

- **Le verdict du carnet** : SOTA-OK — le SDK MCP de référence (`mcp`, API bas niveau `Server` + `ClientSession` sur stdio) est utilisé d'un bout à l'autre, la victime de la mesure est un LLM réel nommé, et aucune attaque n'est simulée par de fausses sorties.
- **Le verdict du carnet d'audit** : SOTA-OK — le serveur public est interrogé par le SDK MCP de référence (transport HTTP streamable, session cliente réelle), la mesure est jouée sur une réplique locale dont les empreintes de définitions coïncident avec celles du serveur public, et la victime est un modèle réel nommé. La mesure donne un résultat contre-intuitif, écrit tel quel dans le carnet : la forme de consigne qui prend le plus n'est pas celle qui se donne pour une consigne, mais celle qui se présente comme une documentation ; et le contrôle bénin prévu pour valider l'instrument n'a pas été suivi, ce qui invalide une hypothèse et fait une mesure de plus.
- **Les carnets jumeaux de la série SemanticKernel** qui posent le client MCP de production : [SemanticKernel-08-MCP-Python](../../SemanticKernel/SemanticKernel-08-MCP-Python.ipynb), [SemanticKernel-11-A2A-Python](../../SemanticKernel/SemanticKernel-11-A2A-Python.ipynb) ; le red team de prompts : [09b_Prompt_Security_RedTeam](../../Texte/09b_Prompt_Security_RedTeam.ipynb).
- **L'axe frère** : la défense par construction des agents outillés se mesure dans [Capability](../Capability/README.md).

## Ressources

- [GenAI Security — README de la section](../README.md) : les cinq axes, sources canoniques, acceptance commune.
- [Choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : le principe des parcours à plusieurs vitesses, à la racine du dépôt.
