# Playwright 04 — Le modèle a-t-il lu le document joint ?

[← 03 — Chat](../03-chat-streaming/README.md) · [↑ Playwright et Open WebUI](../README.md) · [05 — Comparer des instances →](../05-multi-tenant-ci/README.md)

Joignez une base de connaissances et demandez quels sont les principaux algorithmes d'apprentissage supervisé. La réponse est longue et convaincante. Le modèle aurait-il pu la produire sans lire une seule page de la base ?

Après avoir appris à reconnaître une réponse dans le chat, vous allez suivre un parcours plus long. À chaque étape, une question différente se pose. Le menu est-il accessible ? La ressource a-t-elle été sélectionnée ? Quelle trace de son utilisation trouve-t-on dans le résultat ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par suivre le menu « + ». Pour interpréter un rapport incomplet, lisez [les cinq scénarios sautés](#cinq-scénarios-sautés). Pour éprouver la recherche documentaire, préparez une question dont la réponse dépend du texte.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04 | [Documents, outils et canaux](04-RAG-Tools-QA-OWUI.ipynb) | Lire un test conditionnel, reconnaître un sélecteur fragile et combiner une recherche par API avec une visite dans le navigateur. | Après le module 03 | [Mesurer la couverture](#cinq-scénarios-sautés) |

La génération augmentée par recherche, ou **RAG**, apporte au modèle des passages tirés de documents. Le [fichier de tests](04-rag-tools.spec.ts) ouvre le menu « + » et cherche l'option de rattachement d'une base. Un premier scénario vérifie la visibilité du sélecteur. Un autre clique sur une base dont le nom correspond au filtre, envoie la question et attend une réponse de plus de cinquante caractères.

Ce seuil permet de rejeter une réponse très courte. Pour conclure que le système a retrouvé le bon passage, il faudrait encore rapprocher la réponse d'une source précise.

## Approfondissements — Licence avancée

### Cinq scénarios sautés

Le carnet construit un exemple d'instance minimale. La cellule de bilan affiche **deux réussites et cinq sauts**. Un cas marqué `skipped` a laissé une partie du parcours sans vérification. Pour interpréter ce bilan, cherchez quelle condition a interrompu chaque scénario.

- **Outils.** Les tests du protocole MCP examinent le menu et le sélecteur. Le repère `nth(1)` dépend de l'ordre des boutons. Si un bouton apparaît devant lui, le test peut changer de cible.
- **Recherche web.** Après activation de l'option, le contrôle porte sur une réponse de plus de vingt caractères. Une trace de l'appel au service donnerait une information supplémentaire.
- **Canaux.** L'[API](../helpers/api.ts) fournit les canaux disponibles. Le navigateur ouvre ensuite un canal précis. Le dernier scénario y publie un message et vérifie qu'il devient visible.

## Installation — tous niveaux

Prévoyez trois heures. Le carnet Python suffit pour travailler sur les sélecteurs et le comptage des outils. La sortie enregistrée utilise l'inventaire statique. Après [installation](../01-decouverte/README.md), lancez `npx playwright test 04-rag-tools-avances --list` depuis le dossier de la série pour obtenir la liste sans publier de message.

**Réservez `npm run test:module4` à une instance de cours avec des canaux de test.** La suite peut y écrire et interroger des services externes. Relevez les fonctions effectivement configurées avant de comparer deux bilans.

## Pour aller plus loin — Recherche

Rédigez une fiche fictive qui attribue une date inhabituelle à un événement inventé. Posez la même question dans deux conversations neuves, avec et sans cette fiche. Comparez la date obtenue, le passage cité et la source annoncée. Quelle observation vous ferait réviser votre conclusion ?

## Ressources — tous niveaux

[Parcours](../00-Parcours-QA-OWUI.ipynb) · [Sélecteurs partagés](../helpers/selectors.ts) · [Évolutions de l'interface](../WHATS-NEW-v0.11.md)
