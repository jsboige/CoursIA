# Module 04 - RAG, Outils MCP & Fonctionnalités avancées

> **Format** : deux artefacts. Le fichier TypeScript `04-rag-tools.spec.ts` (tests commentés) est le **moteur de test** ; le notebook `OWUI-04-RAG-Tools-QA-Python.ipynb` (section ci-dessous) en est la **couche pédagogique**. Ouvrez le `.spec.ts` dans VS Code. Certains tests dépendent de la configuration de l'instance (KBs, outils MCP, canaux) — les tests non-applicables seront automatiquement skipped.

## Objectifs pédagogiques

À la fin de ce module, vous serez capable de :

- Tester l'intégration RAG (Retrieval-Augmented Génération) avec des knowledge bases
- Interagir avec les outils MCP (Model Context Protocol) via Playwright
- Tester la fonctionnalité Channels (canaux de discussion de groupe)
- Écrire des tests plus complexes combinant navigation et interactions
- Gérer les interactions conditionnelles (éléments optionnels)

## Durée estimée

**3 heures**

## Contenu du module

### Partie théorique

**RAG dans Open WebUI :**
Le RAG (Retrieval-Augmented Génération) enrichit les réponses du LLM avec des documents.
Dans OWUI (v0.8.8+), on "attache" une Knowledge Base (KB) au chat via le bouton `+`
puis "Joindre une connaissance" :

```
Clic sur le bouton "+" dans la barre de chat
  → Menu avec "Joindre une connaissance"
  → Clic → Liste des KBs disponibles
  → Clic sur "Bibliographie IA"
  → La KB est attachée au chat
  → Les questions suivantes utilisent les documents de la KB
```

> **Note historique** : Avant v0.8.8, le raccourci `#` dans le chat input
> déclenchait un popup de sélection de KB. Ce raccourci a été remplacé.

**Outils MCP :**
Le Model Context Protocol (MCP) permet d'étendre les capacités du LLM
avec des outils externes (recherche web, exécution de code, etc.).
Depuis v0.8.8+, les outils sont accessibles via un bouton icône (engrenages)
dans la barre de chat, qui ouvre un menu avec : Outils, Recherche Web, Image, Code.

**Channels :**
Les canaux sont des espaces de discussion collaboratifs, similaires à Slack.
Il n'y a pas de page `/channels` — les canaux sont accessibles via la sidebar
ou par URL directe `/channels/{id}`.

### Partie pratique

| Test | Description | Concepts |
|------|-------------|----------|
| RAG — menu "+" | Attacher une KB via "Joindre une connaissance" | Menus, sélecteurs |
| RAG — chat avec KB | Poser une question avec KB attachée | Workflow multi-étapes |
| MCP — menu outils | Vérifier la présence des outils (bouton engrenages) | Sélecteurs positionnels |
| MCP — activer outils | Ouvrir le sélecteur d'outils | Dialogs, menus |
| MCP — recherche web | Déclencher une recherche via outil | Toggles, tests fonctionnels |
| Channels — naviguer | Accéder à un canal via API + URL directe | API + navigateur combinés |
| Channels — poster | Envoyer un message dans un canal | TipTap dans un autre contexte |

Précisions de terrain relevées sur la suite :

- Le scénario RAG clique sur la base dont le nom correspond au filtre, envoie la
  question et attend une **réponse de plus de cinquante caractères** — ce seuil
  écarte une réponse trop courte, sans prouver que le bon passage a été retrouvé.
- Le scénario de recherche web active l'option, puis contrôle une **réponse de plus
  de vingt caractères** ; une trace de l'appel au service donnerait une
  information supplémentaire.
- Le scénario de canaux s'appuie sur l'API pour obtenir les canaux disponibles : le
  navigateur ouvre ensuite un canal précis, le dernier scénario y publie un
  message et vérifie qu'il devient visible.

## Couche pédagogique (notebook)

Le notebook [`OWUI-04-RAG-Tools-QA-Python.ipynb`](OWUI-04-RAG-Tools-QA-Python.ipynb) est la quatrième étape de la mission (voir le notebook chapeau [`OWUI-00-Parcours-QA-Python.ipynb`](../OWUI-00-Parcours-QA-Python.ipynb)). Il porte sur les fonctionnalités avancées d'Open WebUI : RAG avec des Knowledge Bases attachées au chat, outils MCP et Channels. Il explique les tests conditionnels (un test non applicable est sauté à l'exécution, sans échouer), l'évolution de l'interface entre versions, et le choix entre un sélecteur robuste et un sélecteur positionnel, avec l'astuce API + navigateur. Il lit `04-rag-tools.spec.ts`, en dresse l'inventaire (`npx playwright test --list`, sans exécution) et propose des exercices en Python : robustesse d'un sélecteur, relation test/concept, assertion de comptage d'outils. Sur une instance minimale, un rapport composé majoritairement de tests `skipped` y est présenté comme un résultat sain. Ses cellules tournent sans instance configurée — ni base de connaissances, ni outil MCP, ni canal requis — et leurs sorties committées viennent d'une exécution complète sur le noyau Python 3.13 (appels de sous-processus à encodage explicite). Sa note de reproductibilité rappelle que la suite a été revalidée sur la flotte v0.11.0 (campagne #9854), dont les pièges mesurés sont consignés dans [`WHATS-NEW-v0.11.md`](../WHATS-NEW-v0.11.md).
La cellule de bilan affiche **deux réussites et cinq sauts** : un cas marqué
`skipped` a laissé une partie du parcours sans vérification ; la condition qui a
interrompu chaque scénario est à retrouver avant de comparer deux bilans.

## Commandes

```bash
npm run test:module4
npx playwright test --grep "04" --headed
npx playwright test 04-rag-tools-avances --list
```

> **Réservation.** Réservez `npm run test:module4` à une instance de cours avec
> des canaux de test : la suite peut y écrire et interroger des services
> externes. Relevez les fonctions effectivement configurées avant de comparer
> deux bilans.

## Points clés à retenir

- Les KBs s'attachent via le bouton `+` → "Joindre une connaissance" (v0.8.8+)
- Les outils MCP sont optionnels — utilisez `test.skip()` si absents
- Les canaux utilisent le même éditeur TipTap que le chat principal
- Combiner API (pour obtenir les IDs) + navigateur (pour tester l'UI) = tests robustes en headless
- Les sélecteurs positionnels (`nth(1)`) sont un dernier recours quand il n'y a pas d'aria-label stable
- Le repère `nth(1)` dépend de l'ordre des boutons : un bouton inséré devant lui
  change la cible du test
- Une réponse de plus de cinquante caractères ne prouve pas que le bon passage a

### Ressources

- [Sélecteurs partagés](../helpers/selectors.ts) — repères stables réutilisés par
  les scénarios du module
- [Opérations sur les données](../helpers/api.ts) — accès API utilisé pour obtenir
  les canaux disponibles
  été retrouvé : rapprochez-la d'une source précise
