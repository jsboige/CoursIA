# Inventaire — travaux WordPress + IA de Chris Huber (`chubes4`)

> REFERENCE — vivante — dernière révision 2026-12-29

Note d'inventaire pour [#35367](https://github.com/jsboige/CoursIA/issues/35367) : ce que font les huit dépôts d'axe IA du compte `chubes4`, où ils s'insèrent, leur licence et leur maturité, et ce qu'on peut lire sans rien installer. Mesure firsthand via l'API GitHub et les README le 28/12/2026. Cette note ne décide rien sur l'adoption : elle précède le module de cours et la note d'adoption LivresAgités.

## Constat principal : des forks, pas des originaux

Six des huit dépôts sont des **forks** d'un amont actif. Seuls `ai-http-client` et `block-format-bridge` sont des dépôts originaux de `chubes4`. Le point d'entrée pédagogique n'est donc pas le compte `chubes4` mais l'initiative amont **« AI Building Blocks for WordPress »** (WordPress / Automattic) — les forks sont des instantanés de ces amonts, datés de leurs dernières poussées (voir tableau) : plusieurs sont déjà périmés par rapport à l'amont.

## Tableau de mesure

| Dépôt | Statut | Licence | Dernière poussée | Ce que ça fait | Niveau d'insertion | Installation | Lisible sans installer |
|---|---|---|---|---|---|---|---|
| [`mcp-adapter`](https://github.com/chubes4/mcp-adapter) | fork de `WordPress/mcp-adapter` | GPL-2.0 | 21/12/2026 | Pont Abilities API WordPress ↔ MCP : les capacités du cœur, des thèmes et des extensions deviennent des outils MCP (transports HTTP et STDIO, permissions par serveur et par capacité) | Serveur WordPress (paquet officiel) | Plugin WordPress / package `WordPress/mcp-adapter` | README + `docs/guides/` (transports, permissions) |
| [`agents-api`](https://github.com/chubes4/agents-api) | fork de `Automattic/agents-api` (amont actif) | **aucune** (amont et fork) | 14/10/2026 | Fondation pour des agents IA dans WordPress : registre d'agents, runtime `agents/chat` agnostique fournisseur, contrats d'orchestration, outils, mémoire/transcripts/sessions | Paquet WordPress sous-jacent aux produits | Package WordPress (amont `Automattic/agents-api`) | README + [introduction de l'amont](https://github.com/Automattic/agents-api/blob/main/docs/introduction.md) |
| [`php-ai-client`](https://github.com/chubes4/php-ai-client) | fork de `WordPress/php-ai-client` | GPL-2.0 | 12/12/2026 | SDK PHP agnostique fournisseur : API uniforme vers les modèles génératifs | SDK PHP, utilisable hors WordPress (bundleable dans un plugin) | `composer require wordpress/php-ai-client` | README (exemples de génération) |
| [`wp-ai-client`](https://github.com/chubes4/wp-ai-client) | fork de `WordPress/wp-ai-client` (amont archivé, poussé le 01/03/2026) | GPL-2.0 | 18/01/2026 | Client IA natif WordPress, construit sur `php-ai-client` : constructeur de prompts fluent, écran d'administration des identifiants, câblage automatique des clés, API JavaScript via REST | Plugin WordPress (cœur de l'écosystème AI Building Blocks) | `composer require wordpress/wp-ai-client` | README (fonctionnalités, limites admin-only de l'API JS) |
| [`ai-http-client`](https://github.com/chubes4/ai-http-client) | original | GPL-3.0 | 30/04/2026, **archivé** | Client HTTP unifié multi-fournisseurs (OpenAI, Anthropic, Gemini, Grok, OpenRouter) par filtres WordPress | Remplacé par `wp-ai-client` | Ne pas installer pour du nouveau travail | README uniquement, à titre historique |
| [`action-scheduler`](https://github.com/chubes4/action-scheduler) | fork de `woocommerce/action-scheduler` (729 étoiles, poussé le 22/12/2026) | GPL-3.0 | 09/12/2026 | File de tâches en arrière-plan traçable, sans accès serveur (extension de `do_action()` différée et répétée) | Moteur de file WordPress (WooCommerce) | Plugin WordPress | README (architecture, cas d'usage) |
| [`block-format-bridge`](https://github.com/chubes4/block-format-bridge) | original | GPL-2.0 | 05/07/2026 | Pont bidirectionnel de formats de contenu (HTML, Blocks, Markdown) : wrapper public autour du `FormatBridge` du Blocks Engine PHP, sans logique de parsing propre | Plugin et paquet Composer WordPress | Plugin WordPress / Composer | README + suite smoke/Playground |
| [`subrouter`](https://github.com/chubes4/subrouter) | fork de `remorses/subrouter` | **aucune** (amont et fork) | 06/10/2026 | Rotation entre abonnements IA personnels (Claude, ChatGPT, Grok…) quand un quota tombe | Client local de routage de fournisseurs | Binaire/clone local | README |

## Lecture par dépôt

- **`mcp-adapter`** est l'accroche du module de cours : c'est le MCP vu par WordPress. Le comparer aux outils MCP maison du dépôt (cf. série AI Engine, `03-4-MCP-Server`) : chez WordPress, les « outils » sont des *abilities* déclarées par le cœur, les thèmes et les extensions, avec des permissions granulaires par serveur et par capacité.
- **`agents-api`** et **`wp-ai-client`** forment la couche sous-jacente : l'un porte l'identité, l'orchestration et la mémoire des agents ; l'autre l'exécution des prompts et les capacités fournisseur. La frontière est écrite dans le README de `agents-api`. **Sans licence** : on présente le principe, on ne reprend rien.
- **`php-ai-client`** est la couche d'abstraction fournisseur, face à AI Engine Pro : même rôle, autre écosystème (PHP/WordPress contre le service AI Engine).
- **`action-scheduler`** répond au sujet « asynchrone sans serveur » : les tâches tournent sur les visites WordPress, pas sur un cron serveur. C'est le second accroche du module.
- **`block-format-bridge`** sert la chaîne éditoriale (manuscrit → article) : conversion de formats, mais le code de conversion vit dans le Blocks Engine amont — le dépôt n'est qu'une façade publique.
- **`ai-http-client`** est le piège classique : sans dépendance, abandonné, remplacé par `wp-ai-client`. À présenter comme tel.
- **`subrouter`** traite la rotation de quotas entre abonnements personnels. **Sans licence** : principe seulement.

## Ce qui reste à vérifier avant le module

- La compatibilité Python n'entre pas en jeu (écosystème PHP/WordPress) ; la question est l'installation WordPress reproductible (instance jetable, cf. `AI-Engine-WordPress/instance-jetable/`).
- L'activité récente des amonts (`Automattic/agents-api`, `woocommerce/action-scheduler` poussé le 22/12/2026) : les forks `chubes4` peuvent se périmer vite ; citer l'amont dans le module, pas le fork.
- Les publications associées (initiative AI Building Blocks, Abilities API) : à archiver et à lire avant toute attribution de résultats.
