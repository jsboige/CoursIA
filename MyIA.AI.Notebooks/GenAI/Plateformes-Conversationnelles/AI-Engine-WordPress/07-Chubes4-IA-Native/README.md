# WordPress + IA : abilities, agents et MCP natifs — les travaux de Chris Huber

[← AI Engine (WordPress)](../README.md) | [↑ Plateformes conversationnelles](../../README.md)

La série AI Engine enseigne la couche conversationnelle **posée sur** un site WordPress par un plugin. Ce module présente l'autre versant : ce que le cœur de WordPress et les contributeurs de la communauté y ajoutent eux-mêmes — des **abilities** (des capacités déclarées par le cœur, les thèmes et les extensions), un **protocole MCP natif** qui les expose, et une **file de tâches asynchrones** qui tourne sans accès serveur. Aucun code n'est repris ici : le module se lit, il ne s'installe pas, et il ne touche à aucun site en service.

Les huit dépôts concernés ont été inventoriés dans [docs/reference/chubes4-wordpress-ia-inventaire.md](../../../../../docs/reference/chubes4-wordpress-ia-inventaire.md) (livrable 1 de #35367, PR #35381). Les mesures de ce module sont re-mesurées sur l'API GitHub le 2027-01-02, pas reprises du relevé du 2026-12-28.

## Les deux accroches

### 1. `mcp-adapter` — le MCP vu par WordPress

`chubes4/mcp-adapter` est un **fork** de `WordPress/mcp-adapter` (dernière poussée du fork : 2026-12-21, licence GPL-2.0). La copie canonique est l'amont WordPress ; le fork de chubes4 est une photographie de travail, pas une source à suivre. Le principe : l'**Abilities API** déclare des capacités — créer un article, interroger un catalogue, lancer un outil — et l'adaptateur les expose comme des outils MCP qu'un client découvre et invoque sans connaître WordPress. C'est le pendant « serveur natif » de ce que la sous-série [Serveur MCP](../03-Functional/03-4-MCP-Server/README.md) mesure sur AI Engine : là, le plugin expose ses propres routes ; ici, ce sont les capacités du cœur et des extensions qui deviennent la surface.

Ce que ce carnet de lecture donne à voir, sans rien installer : la correspondance ability ↔ outil MCP, la distinction entre découvrir un outil et l'autoriser, et la question que la série pose déjà — un catalogue d'outils générique donne à un agent beaucoup de pouvoir et peu de compréhension.

### 2. `action-scheduler` — l'asynchrone sans serveur

`chubes4/action-scheduler` est un **fork** de `woocommerce/action-scheduler` (dernière poussée du fork : 2026-12-09, licence GPL-3.0). Canonique : l'amont WooCommerce. Le principe : une file de tâches traçables en arrière-plan, stockée dans la base WordPress, sans cron système ni accès serveur — l'alternative à « une tâche planifiée qui relance un script » quand le site tourne sur un hébergeur partagé. C'est la brique qui manque à une chaîne éditoriale automatisée : indexation, régénération, nettoyage d'un cache, sans rien planifier hors du site.

## Les autres dépôts, en une ligne chacun

| Dépôt | Statut mesuré le 2027-01-02 | Ce qu'il apporte à la lecture |
|---|---|---|
| `php-ai-client` | fork de `WordPress/php-ai-client`, GPL-2.0, poussé le 2026-12-12 | un client PHP agnostique fournisseur : l'abstraction « un modèle, une API uniforme » côté serveur, face à la couche providers d'AI Engine |
| `wp-ai-client` | fork de `WordPress/wp-ai-client`, GPL-2.0, poussé le 2026-01-18 | l'équivalent WordPress du client ci-dessus, intégré aux conventions du cœur |
| `ai-http-client` | dépôt propre, GPL-3.0, **archivé** (« superseded by WordPress wp-ai-client ») | le piège classique : dépendance libre mais abandonné — on le présente comme un exemple, on ne l'installe pas |
| `block-format-bridge` | dépôt propre, GPL-2.0, 37 étoiles | conversion bidirectionnelle HTML ↔ Blocks ↔ Markdown : la chaîne éditoriale manuscrit → article |
| `agents-api` | fork de `Automattic/agents-api`, **sans licence** | présenté par son principe seulement (briques d'agents dans WordPress) : aucun code repris, aucun extrait |
| `subrouter` | fork de `remorses/subrouter`, **sans licence** | présenté par son principe seulement : router entre abonnements quand un quota tombe |

## Ce que ce module n'est pas

- **Pas une adoption.** La décision de prendre ou de laisser ces travaux chez LivresAgités est argumentée séparément dans [la note d'adoption](note-adoption-livresagites.md) ; elle ne déploie rien et ne dépend pas de ce module.
- **Pas un banc d'essai.** Aucun carnet ne s'exécute contre un site réel, et aucune extension n'est installée dans l'instance jetable. Les carnets de la série par l'API restent la seule voie d'exécution mesurée.
- **Pas une copie.** Les dépôts sans licence sont décrits par leur principe ; les dépôts GPL sont cités par leur URL d'amont canonique, jamais recopiés.

## Pour aller plus loin

- L'inventaire complet, avec niveau d'insertion, maturité et lisibilité sans installation : [docs/reference/chubes4-wordpress-ia-inventaire.md](../../../../../docs/reference/chubes4-wordpress-ia-inventaire.md).
- Le pont MCP côté plugin : [Serveur MCP](../03-Functional/03-4-MCP-Server/README.md).
- La note d'adoption pour LivresAgités : [note-adoption-livresagites.md](note-adoption-livresagites.md).

*Issue #35367, livrable 2. La rédaction des carnets compagnons (lecture guidée de l'Abilities API sur l'instance jetable) reste ouverte et attend le format retenu par la lane CoursIA.*
