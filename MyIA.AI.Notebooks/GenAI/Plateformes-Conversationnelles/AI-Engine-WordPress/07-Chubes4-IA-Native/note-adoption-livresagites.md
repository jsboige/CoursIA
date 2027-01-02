# Note d'adoption — les travaux WordPress + IA de Chris Huber chez LivresAgités

*Décision argumentée, sans code ni déploiement. Mesures re-mesurées sur l'API GitHub le 2027-01-02. Issue #35367, livrable 3.*

LivresAgités tourne quatre sites sous WordPress, avec AI Engine Pro et 24 outils MCP maison. La question de cette note : les travaux de chubes4 (inventaire dans [docs/reference/chubes4-wordpress-ia-inventaire.md](../../../../../docs/reference/chubes4-wordpress-ia-inventaire.md)) remplacent-ils quelque chose, complètent-ils quelque chose, ou ne doivent-ils pas être pris du tout ?

## Ce qui remplace quoi — rien, pour l'instant

Aucun de ces huit dépôts ne remplace un élément de la pile actuelle :

- **AI Engine Pro** reste la couche conversationnelle du site (chatbots, RAG, génération). Ni `mcp-adapter` ni `php-ai-client` ne fournissent de chatbot ni d'index de corpus : ils parlent de capacités et de transport, pas de conversation.
- **Les 24 outils MCP maison** restent la surface métier. `mcp-adapter` expose les *abilities* du cœur et des extensions ; il ne connaît pas les verbes de la maison d'édition. Le remplacer par l'adaptateur serait perdre le métier pour gagner du générique — exactement le piège que la série nomme déjà.
- **Le traitement asynchrone** n'est pas aujourd'hui une file WordPress : passer par `action-scheduler` changerait le terrain d'exécution sans gain mesuré.

Verdict : **aucune substitution**. Toute lecture « on installe X, on retire Y » est écartée.

## Ce qui complète — deux compléments, à condition

1. **`action-scheduler` (amont WooCommerce, GPL-3.0)** complète la chaîne de production : indexation du corpus, régénération des pages, nettoyage — en file traçable dans la base, sans cron serveur ni accès SSH. C'est le seul gain mesurable sans refonte : les tâches tournent déjà, elles n'ont pas de file ni de journal. Condition : l'adoption se fait depuis l'**amont WooCommerce**, jamais depuis le fork chubes4, et sur un site de test d'abord.
2. **`mcp-adapter` (amont WordPress, GPL-2.0)** complète le catalogue d'outils en exposant les abilities standard du cœur (gestion de contenu, médias) aux clients MCP, à côté des 24 outils maison. Le bénéfice n'est pas le nombre d'outils, mais la provenance : les capacités du cœur deviennent auditablement des outils, au lieu d'être des appels PHP invisibles. Condition : garder la distinction abilities standard / verbes métier, et ne pas exposer une ability sans l'avoir mesurée sur l'instance jetable.

`block-format-bridge` (GPL-2.0) est un complément potentiel de la chaîne éditoriale (manuscrit → article), mais il n'a pas été mesuré sur un corpus réel ; il reste une piste, pas une recommandation.

## Ce qu'on ne prend pas

- **`agents-api` et `subrouter` : rien, pas même un extrait.** Aucune licence publiée (mesuré le 2027-01-02 : pas de fichier de licence dans l'arbre des deux dépôts). Les droits d'auteur restent réservés à leur auteur ; la maison ne les présente que par leur principe.
- **`ai-http-client` : abandonné.** Son propre dépôt le dit : archivé, remplacé par `wp-ai-client`. L'installer serait installer une fin de vie.
- **`php-ai-client` / `wp-ai-client` : pas d'adoption immédiate.** Ils ajouteraient une couche fournisseur PHP en plus de la couche providers d'AI Engine Pro, sans besoin démontré. La question « quel fournisseur quand l'autre sature » est réelle, mais `subrouter` (sans licence) n'y répond pas licitement, et la rotation de modèles se règle aujourd'hui par la configuration d'AI Engine.
- **Aucun fork chubes4.** Sept des huit dépôts sont des forks ; la copie canonique est toujours l'amont (WordPress, WooCommerce, Automattic). Suivre un fork personnel, c'est hériter de ses retards sans en recevoir les correctifs.

## Décision proposée

1. **Surveiller, ne pas adopter.** Les deux compléments ci-dessus (file asynchrone, abilities natives) se rouvrent quand un besoin mesuré les appelle : une tâche récurrente sans file, ou une ability du cœur à exposer aux clients MCP. La mesure se fait sur l'instance jetable « Maison Valmont », jamais sur un site en service.
2. **Le module de cours** ([README.md](README.md)) porte la présentation ; cette note porte la décision. Aucune des deux ne déploie quoi que ce soit sur les quatre sites ni sur la production OVH.
3. **Toute adoption ultérieure** s'ouvre dans `jsboige/livresagites`, décision du mainteneur, avec la checklist de revue habituelle et un `THIRD_PARTY_NOTICES.md` à jour si du code GPL entre dans un dépôt.
