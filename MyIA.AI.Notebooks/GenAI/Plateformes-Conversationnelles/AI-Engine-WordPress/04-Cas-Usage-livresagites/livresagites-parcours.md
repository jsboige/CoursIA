# Cas d'usage livresagités — AI-Engine en contexte éditorial

[← README AI-Engine-WordPress](../README.md) | [← Comparatif OWUI vs AI-Engine](../02-Comparatif/comparatif-owui-vs-ai-engine.md)

> Le projet **livresagités** est une installation WordPress de
> **maison d'édition** : soumission de manuscrits, comité de lecture,
> catalogue de livres vendus, et une couche GenAI (chatbots + RAG +
> serveur MCP) posée par-dessus. Il sert ici de **terrain
> d'observation réel** pour AI-Engine, à un niveau architectural et
> fonctionnel.
>
> **Aucune donnée du site n'est reproduite** : ni contenu de
> manuscrit, ni nom de personne, ni titre d'ouvrage, ni identifiant,
> ni capture d'écran. Ce qui est transmis ici, ce sont les *formes
> d'intégration* et les *chiffres de structure* — voir la
> [note de méthode](#note-de-méthode--pourquoi-il-ny-a-aucune-capture)
> qui explique pourquoi il n'y a pas d'illustration.

---

## Contexte

L'erreur d'intuition la plus commune sur AI-Engine est de le ranger
au rayon « plugin de blog ». L'installation observée ici est
l'inverse d'un blog personnel : c'est un **système multi-rôles avec
un workflow métier**.

- Plusieurs **rôles distincts** : autrices qui déposent un
  manuscrit, comité de lecture qui l'évalue, éditrices qui
  arbitrent, clients qui achètent.
- Un **pipeline documentaire** : dépôt d'un fichier, extraction du
  texte, découpage en chunks, indexation vectorielle, pré-lecture
  assistée par LLM, notification.
- Un **catalogue e-commerce** (WooCommerce) adossé au même
  WordPress, donc des produits, des commandes, des stocks.
- Des **agents conversationnels** différenciés selon la surface du
  site où ils apparaissent.

L'enjeu GenAI n'est donc pas « assister un auteur qui rédige » mais
**outiller une chaîne de production éditoriale** — ce qui déplace
complètement le centre de gravité du parcours. C'est pour cette
raison que le cas est intéressant pédagogiquement : il montre
AI-Engine là où on ne l'attend pas.

**Ordres de grandeur mesurés sur l'installation** (relevés
directement sur l'instance, voir [Métriques](#métriques-relevées)) :
AI-Engine Pro 3.4.1, **88 outils MCP exposés**, **6 environnements
d'embeddings** coexistants, ~1600 vecteurs indexés.

**Relevé du 31/12/2026, même méthode** : AI-Engine Pro 3.8.7,
**95 outils MCP exposés** sur la route HTTP (94 à l'index REST), toujours
**6 environnements d'embeddings**, 1 818 lignes dans le magasin de
vecteurs dont 1 563 à jour. La suite du parcours — ce que le
protocole et l'exploitation ont changé depuis la première rédaction —
est en [Parcours 3](#ce-que-le-protocole-a-changé-depuis-la-première-rédaction)
et en [Parcours 5](#parcours-5--faire-tourner-lensemble).

---

## Parcours 0 — L'architecture en modules

> Cette section a déménagé vers le dossier
> [`01-Architecture/`](../01-Architecture/) — voir
> [`architecture-en-modules.md`](../01-Architecture/architecture-en-modules.md) :
> trois familles de modules (Client / Server / Admin), l'empreinte modulable
> d'un déploiement minimal, et les deux sens du protocole MCP qui ne se
> configurent pas au même endroit.

---

## Parcours 1 — Copilot pour l'éditeur WordPress

### Ce que c'est

AI-Engine ajoute un panneau **Copilot** dans l'éditeur Gutenberg de
WordPress. Le rédacteur écrit un brouillon ; le Copilot propose :

- **Résumé** d'un texte long en un paragraphe (meta description,
  Open Graph).
- **Enhancement** stylistique (clarifier, reformuler, ton).
- **Traduction** avec préservation du registre.
- **Rewriting** d'un paragraphe en plusieurs variantes, sans
  remplacer l'original.
- **Génération d'image d'en-tête** à partir d'un prompt court.
- **Alt text automatique** pour les images insérées.

### Comment ça marche

Le rédacteur écrit dans Gutenberg comme d'habitude ; le panneau
Copilot appelle AI-Engine qui route vers le provider sélectionné.
Le résultat apparaît dans une zone de prévisualisation ; le
rédacteur *valide* ou *rejette* l'insertion. Aucune réécriture
automatique — le brouillon reste sous contrôle humain.

### Comparaison OWUI

Open WebUI **n'a pas d'équivalent** : il n'intègre aucun CMS. Le
parcours équivalent supposerait d'exporter le texte, de le coller
dans OWUI, puis de réimporter le résultat à la main. Sur ce *type
d'usage précis*, l'intégration au CMS est l'avantage décisif.

### Ce que l'installation observée en fait

Peu de choses, et c'est un enseignement en soi. Dans une maison
d'édition, le texte de valeur est le **manuscrit**, qui n'entre pas
par Gutenberg mais par un formulaire de dépôt, et qui n'a pas
vocation à être réécrit par un LLM. Le Copilot y sert pour les
contenus *périphériques* (pages de présentation, descriptions de
catalogue), pas pour le cœur éditorial.

> **Leçon transposable.** La fonctionnalité la plus mise en avant
> par un éditeur de plugin n'est pas nécessairement celle qui porte
> la valeur dans un déploiement donné. Cartographier les *flux de
> texte réels* avant de choisir les modules à activer.

> **Notebook compagnon.** [`AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb`](../03-Functional/03-1-Chatbots/AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb)
> creuse le **gate humain** du Copilot (« valide ou rejette »). Les six
> transformations n'ont pas le même effet informationnel : certaines
> ajoutent (image, alt text), d'autres réécrivent sans perdre (enhancement,
> rewriting), d'autres **détruisent** de l'information (résumé, traduction).
> Le notebook modélise chaque transformation par une fonction vectorielle
> déterministe (fixture Maison Valmont) et mesure le **rappel de l'original**
> après des séquences validées. Leçon : une chaîne de transformations
> destructrices complémentaires perd près de la moitié du document, quand
> une chaîne de réversibles en préserve l'intégralité — alors que chaque
> étape, isolément, passait le gate. *Le gate est local (étape par étape) ;
> la dérive est globale (chaîne).*

> **Notebook compagnon (axe conformité).** [`AIEngine-14-Auditer-la-conformite-visuelle-Python.ipynb`](../06-Securite-et-Methode/AIEngine-14-Auditer-la-conformite-visuelle-Python.ipynb)
> traite l'autre moitié du Copilot : non plus la *dérive du contenu* sur une
> chaîne, mais la *conformité visuelle* du rendu final. Un smoke test
> structurel (statut 200, `<main>` non vide, élément d'action présent) passe
> sur une page dont le rendu viole la charte — CTA en bleu Bootstrap, texte
> sous le seuil WCAG, lien semi-transparent sans affordance. Le notebook
> construit les détecteurs dédiés (contraste WCAG par luminance, dominance
> des primaires Bootstrap, affordance des CTA) sur une charte synthétique
> (Maison Valmont) et montre que le smoke test est aveugle aux trois classes
> de défauts visuels. *Le gate « la page est servie » ne certifie pas « le
> rendu est conforme ».* C'est une instance de la **classe 2** du motif « la
> sonde ment » — *la sonde qui mesure le contenant* — documentée dans
> [`verification-verte-systeme-casse.md`](../../../../../docs/reference/verification-verte-systeme-casse.md).

> **Notebook compagnon (série « par son API »).**
> [`AIEngine-09-Assistant-de-l-editeur-Python.ipynb`](../03-Functional/03-1-Chatbots/AIEngine-09-Assistant-de-l-editeur-Python.ipynb)
> ouvre la face API de ce Copilot : la route `mwai-ui/v1/editor/submit`,
> partagée avec le namespace visiteur mais séparée de lui par la paire
> cookie de session + nonce `wp_rest` (le nonce visiteur de
> `start_session` y prend un 403 mesuré). Le contrat s'y découvre par
> les refus — aucun arg déclaré, un 400 « Empty message. » nomme
> `newMessage` — et la réponse inscrit la frontière commerciale du
> plugin dans ses propres champs : completion réelle, `usage` rendu à
> l'appelant (le prix du raisonnement visible), et un champ `actions`
> **vide** — le Copilot payant retourne des actions sur les blocs,
> l'assistant gratuit ne retourne que du texte. La route est
> stateless : le tour isolé oublie, celui qui re-apporte `messages`
> souvient. Neuvième note : le tour des faces (admin, agent,
> visiteur, éditeur) est complet.

---

## Parcours 2 — RAG sur corpus, et le piège du multi-environnement

### Ce que c'est

AI-Engine ingère du contenu dans un vector store, puis permet à un
chatbot de répondre en s'appuyant sur ce corpus. Cinq backends sont
supportés (Chroma, Qdrant, Pinecone, OpenAI Vector Store, **base
WordPress interne**).

### Comment ça marche

**Ingestion** (déclenchée par bouton admin, par cron, ou par un hook
sur la sauvegarde d'un contenu) :

1. Extraction du contenu principal (hors menus, sidebars, footer).
2. Découpage en chunks.
3. Génération d'un embedding par chunk.
4. Stockage embedding + métadonnées dans le vector store.

**Requête** (à chaque message du chatbot) :

1. La question est embedée avec le même modèle.
2. Top-K chunks les plus proches (K paramétrable par chatbot).
3. Mode de recherche sélectionné (Simple, Context-Aware, Smart).
4. Le contexte enrichi part au LLM avec une consigne de type
   « réponds à partir du contexte ; si l'information n'y est pas,
   dis-le ».

### Le point non documenté : plusieurs environnements coexistent

Sur l'installation observée, les vecteurs ne forment **pas** un
corpus unique. Ils sont répartis en **six environnements
d'embeddings** distincts, séparés par une colonne d'identifiant
d'environnement en base. Chaque chatbot pointe vers l'environnement
qui le concerne.

C'est la bonne façon de faire, et elle est contre-intuitive : le
réflexe est d'indexer « tout le site » dans un seul index. Or les
corpus n'ont ni le même public ni le même régime de confidentialité
— du contenu catalogue destiné aux visiteurs ne doit pas cohabiter
dans le même espace de recherche que du contenu réservé à un comité
interne. **La séparation par environnement est un contrôle d'accès,
pas une commodité d'organisation.**

Corollaire opérationnel, appris à ses dépens : une réindexation
lancée sans préciser l'environnement cible écrase un corpus voisin.
Sur une instance servant du contenu en ligne, la perte est immédiate
et silencieuse.

### Comparaison OWUI

Open WebUI a une pile RAG équivalente (**Knowledge** : upload de
documents, hybrid search, injection dans le prompt système). La
différence est l'**intégration native au contenu** : AI-Engine
resynchronise ses chunks quand un contenu est modifié, via les hooks
WordPress ; OWUI demanderait un re-upload.

En revanche, la notion d'**environnements multiples** au sein d'une
même instance est plus explicite côté AI-Engine, où elle est un
champ de configuration de premier niveau.

> [`AIEngine-13-Separation-des-vecteurs-Python.ipynb`](../03-Functional/03-3-RAG-et-Embeddings/AIEngine-13-Separation-des-vecteurs-Python.ipynb)
> convertit les deux défaillances ci-dessus en **mesures reproductibles** :
> sur un vector store synthétique partitionné en six régimes d'accès, il
> démontre la fuite cross-environnement (taux de chunks réservés renvoyés
> à un visiteur public) et l'accident de réindexation silencieux
> (comptage du corpus voisin écrasé). Déterministe, sans clé ni réseau.

> **Notebook compagnon (série « par son API »).**
> [`AIEngine-05-Brancher-des-providers-Python.ipynb`](../03-Functional/03-5-Multi-Provider/AIEngine-05-Brancher-des-providers-Python.ipynb)
> applique la notion d'environnement aux **modèles** cette fois : la
> matrice `ai_<usage>_default_env` (chat, fast, vision, images, audio,
> json, embeddings) route chaque usage vers un environnement distinct,
> lu et écrit par l'API REST. Le notebook démontre le cycle complet sur
> l'instance jetable — déclarer un second environnement, interroger son
> catalogue (`/ai/models`) et sa connexion (`/ai/test_connection`),
> basculer l'usage chat, rétablir — et le piège découvert par accident
> pendant le sondage : `settings/update` **ne met pas à jour, il
> remplace**. Un update partiel détruit la configuration entière
> (environnement custom effacé, modules désactivés, défauts régénérés) ;
> la démonstration est sécurisée par instantané complet en mémoire,
> puis restauration à l'identique.

> **Notebook compagnon (série « par son API »).**
> [`AIEngine-07-Obtenir-des-donnees-structurees-Python.ipynb`](../03-Functional/03-1-Chatbots/AIEngine-07-Obtenir-des-donnees-structurees-Python.ipynb)
> écrit enfin la case que le précédent ne faisait que lire : la route
> `/ai/json` ignore structurellement `envId`/`model` et hérite
> toujours de la case **json** de la matrice — vide par défaut, et
> sans issue sur une instance custom-only (le repli `gpt-5-mini` sans
> environnement ne passe jamais la validation : *The environment is
> required.*). Remplie par read-modify-write du bloc complet, la
> route rend du JSON directement exploitable — et le notebook mesure
> ce que vaut la promesse : le **null silencieux** du parser (une
> réponse non-JSON rend `success: true, data: null` sans un mot)
> reste réel dans le code mais neutralisé ici, car pour un
> environnement custom la contrainte descend au **niveau fil**
> (`response_format`), départagé par comparaison directe avec le
> moteur — avec et sans. État initial restauré à l'identique.

---

## Parcours 3 — WordPress comme serveur MCP métier

C'est le parcours le plus intéressant du dossier, et celui qu'on
sous-estime le plus.

### Ce que c'est

AI-Engine expose l'installation WordPress comme **serveur MCP**, sur
un endpoint REST authentifié par jeton Bearer. Un agent externe
(Claude Code, Claude Desktop, ChatGPT, OpenClaw) reçoit le catalogue
d'outils et pilote le site par conversation, sans glue code.

### Le catalogue réellement exposé

Relevé sur l'installation, l'endpoint retournait **88 outils** à la
première rédaction, et en retourne **95** au relevé du 31/12/2026.
Dans les deux cas, ils se répartissent en couches très différentes :

| Couche | Nombre (31/12/2026) | Nombre (premier relevé) | Préfixe | Nature |
|--------|---------------------|-------------------------|---------|--------|
| Natifs WordPress | 43 | 37 | `wp_*` | Posts, users, comments, media, taxonomies, options |
| Natifs WooCommerce | 25 | 25 | `wc_*` | Produits, commandes, stocks, clients, avis, rapports de vente |
| Natifs AI-Engine | 2 | 2 | `mwai_*` | Vision, génération d'image |
| **Métier, développés pour le site** | **24** | **24** | `livresagites_*` | **Verbes du domaine éditorial** |
| Sonde de vie | 1 | — | `mcp_*` | Répond « présent » ; c'est un outil, pas une méthode |

Les outils natifs (64 au premier relevé, 70 au second) sont du
**CRUD générique** : ils décrivent WordPress, pas le métier. Un agent
qui n'aurait qu'eux devrait reconstituer la logique éditoriale à coups
de requêtes sur des tables et des métadonnées — fragile, verbeux, et
dangereux.

Les 24 outils métier sont d'une autre nature. Ils portent des
**verbes du domaine**, dont voici des représentants :

```
<domaine>_get_manuscripts            <domaine>_submit_manuscript
<domaine>_update_manuscript_status   <domaine>_assign_manuscript
<domaine>_submit_reading_report      <domaine>_get_pending_decisions
<domaine>_get_processing_status      <domaine>_query_rag_manuscripts
```

Chacun encapsule une règle métier : quels statuts sont atteignables
depuis quel statut, qui a le droit d'assigner, quel corpus une
recherche a le droit d'interroger. L'agent n'a pas à connaître le
schéma de la base ; il n'a même pas la possibilité de le contourner.

### La leçon d'architecture

> **Un serveur MCP utile expose les verbes du métier, pas les tables
> de la base.**
>
> Le CRUD générique donne à l'agent un pouvoir maximal et une
> compréhension minimale. Les outils métier font l'inverse : ils
> restreignent le geste possible et y attachent le sens. Le
> deuxième régime est à la fois plus sûr *et* plus performant en
> pratique, parce que l'agent choisit mieux quand le catalogue parle
> sa langue.

C'est le point transposable à n'importe quel projet MCP, quel que
soit le CMS ou le langage : la valeur d'un serveur MCP se mesure à
la distance entre ses outils et le schéma de persistance.

> **Compagnon exécutable.** Le notebook
> [`AIEngine-04b-Auditer-un-serveur-MCP-Python.ipynb`](../03-Functional/03-4-MCP-Server/AIEngine-04b-Auditer-un-serveur-MCP-Python.ipynb) convertit
> cette leçon en une mesure reproductible : il classe chaque outil d'un
> catalogue en CRUD générique ou verbe métier et calcule sa distance au
> schéma de persistance à partir du seul `inputSchema`. Le catalogue audité
> y est synthétique (Maison Valmont) — aucun outil réel du site n'y figure —
> et un chemin live optionnel permet de le rejouer sur son propre serveur.

> **Notebook compagnon (face protocole).**
> [`AIEngine-04-Piloter-WordPress-par-MCP-Python.ipynb`](../03-Functional/03-4-MCP-Server/AIEngine-04-Piloter-WordPress-par-MCP-Python.ipynb)
> démontre le protocole lui-même contre l'instance jetable : l'endpoint
> JSON-RPC `mcp/v1/http` (namespace séparé de l'API REST d'administration),
> le handshake `initialize` avec **négociation de version** réelle, le
> catalogue `tools/list` (43 outils à JSON Schema, miroir vivant de
> `mcp/functions`), puis de vrais `tools/call` — lecture, puis
> création/suppression d'un article éphémère : un client externe qui agit
> sur le site. Frontière mesurée : sans credentials, chaque méthode
> (initialize comprise) répond `401`. Sur la version gratuite, les 43
> outils sont tous génériques `wp_*` — la leçon ci-dessus (« les verbes du
> métier ») se lit en négatif : les 24 outils métier de l'installation
> client viennent du plugin custom, consommables par le même protocole.

> **Notebook compagnon (face autorisation).**
> [`AIEngine-08-OAuth-du-serveur-MCP-Python.ipynb`](../03-Functional/03-4-MCP-Server/AIEngine-08-OAuth-du-serveur-MCP-Python.ipynb)
> répond à la question que le précédent laisse ouverte : un client
> tiers réel (Claude Desktop, un IDE) n'a pas l'application password
> de l'admin — et ne doit pas l'avoir. Le plugin embarque un serveur
> d'autorisation **OAuth 2.0 complet** dans les mêmes routes `mcp/v1` :
> découverte (RFC 9728 puis 8414), enregistrement dynamique (RFC 7591,
> client public sans secret), **PKCE exigé** (RFC 7636), et un
> consentement **réservé aux administrateurs** — un compte editor
> dédié le mesure à 400 : « Only administrators can authorize MCP
> applications ». Le flow complet est mécanisé (consent admin,
> nonce maison `_mwai_nonce`, refus par défaut `action=deny`), le code
> échangé contre un jeton borné (`expires_in` mesuré), et l'appel MCP
> passe au bearer délégué — avant révocation et mesure de la mort.
> C'est la réponse du protocole à la première remarque de sécurité
> ci-dessous : la délégation bornée et consentie, en alternative au
> jeton unique porteur de tout.

### Comparaison OWUI

C'est ici qu'AI-Engine se distingue le plus franchement. Open WebUI
peut *consommer* des outils MCP ; il n'en *expose* pas. AI-Engine
joue **dans les deux sens** : il consomme des serveurs MCP externes
(module Orchestration, voir [l'architecture en modules](../01-Architecture/architecture-en-modules.md)) et expose WordPress comme serveur
MCP. C'est un terrain pédagogique de choix pour comprendre le
protocole des deux côtés du fil, sur une seule installation.

### Sécurité de l'endpoint

Deux remarques valables pour tout déploiement :

- L'authentification par **jeton Bearer** unique donne à son
  porteur l'intégralité du catalogue. Il n'y a pas de granularité
  par outil au niveau du jeton — la granularité vient des
  *capabilities* WordPress de l'utilisateur auquel le jeton est
  rattaché. Choisir cet utilisateur avec soin ; ne pas le prendre
  administrateur par défaut.
- Un jeton MCP est un **secret d'infrastructure** : il ne va ni dans
  un dépôt, ni dans une capture d'écran, ni dans un fichier de
  configuration versionné. Voir la note de méthode ci-dessous.

### Ce que le protocole a changé depuis la première rédaction

*Quatre mesures prises sur l'installation en décembre 2026 (AI-Engine Pro
3.8.7), en lecture seule ; la date de chacune est dans sa puce. Les
chemins sont notés tels qu'ils se lisent sur toute installation ; le
jeton n'y figure jamais.*

- **Une seule route, en Streamable HTTP** (31/12/2026) :
  `POST /wp-json/mcp/v1/http`, jeton dans l'en-tête `Authorization`.
  Les routes de l'ancien transport (`/sse`, `/messages`) répondent
  **404** depuis la 3.6. Un client, un script de test ou une page de
  documentation encore réglés sur l'ancien transport échouent sans
  explication : on les réaligne, on ne les contourne pas.
- **Deux registres d'outils, qui ne disent pas le même nombre**
  (31/12/2026) : la route HTTP en liste **95**, l'index REST
  (`/wp-json/mcp/v1/tools`) en liste **94**. L'outil absent du second
  est la sonde de vie : sur la route HTTP, `ping` est un **outil**
  (`tools/call`), pas une méthode JSON-RPC, et un compteur lu au
  mauvais registre sous-estime le catalogue.
- **Une seconde route porte le jeton dans le chemin** (31/12/2026) :
  `POST /wp-json/mcp/v1/<jeton>`. Elle répond 200 sans en-tête
  d'autorisation, et **404** — pas 401 — quand le jeton est faux.
  C'est elle qu'empruntent les clients réels observés sur
  l'installation (155 requêtes sur 157 au journal d'accès, du 27 au
  30/12/2026). Un jeton dans le chemin se retrouve dans **tous les
  journaux** : on ne lit jamais une ligne brute de ce journal — heure,
  code et empreinte du jeton seulement.
- **Les serveurs MCP externes ne démarrent pas avec toutes les API**
  (décembre 2026) : sur la 3.8.7, ils partent par l'API *Responses*
  ou par l'API *Anthropic*, pas par *Chat Completions*. Quand un
  chatbot « ne voit pas ses outils », l'API choisie est à regarder
  avant le serveur.

> **Leçon transposable.** Un catalogue d'outils n'est pas un nombre :
> c'est *une route*, *un registre* et *une date*. Mesurer les trois,
> et inscrire la date à côté du chiffre — sinon la prochaine lecture
> croira à une dérive ce qui n'est qu'un changement de version.

---

## Parcours 4 — AI Forms, ou le formulaire comme machine à états

### Ce que c'est

**AI Forms** est le module d'AI-Engine qui pousse les formulaires WordPress
au-delà de la collecte passive. Deux propriétés le distinguent d'un
formulaire WordPress classique :

1. **Logique conditionnelle** — la visibilité d'un champ dépend des
   réponses données aux champs antérieurs. Un même formulaire présente des
   « pages » différentes selon qui le remplit et comment.
2. **Traitement LLM à la soumission** — chaque soumission peut être
   synthétisée, classée, traduite ou enrichie par un LLM avant stockage ou
   notification.

### Comment ça marche

Le rédacteur du formulaire déclare une liste de champs, chacun avec une
*règle de visibilité* (un prédicat sur les réponses antérieures) et,
optionnellement, une *action* déclenchée à la soumission. À l'exécution,
le moteur évalue chaque règle à mesure que l'utilisateur répond : un champ
apparaît, disparaît, ou rend une section entière pertinente ou caduque.

Le piège conceptuel est que **ce moteur est une machine à états implicite**.
Chaque règle de visibilité est un point de branchement ; le formulaire
effectif — l'ensemble des chemins qu'un utilisateur peut réellement
emprunter — n'est pas la liste des champs déclarés, mais le graphe qu'ils
engendrent. Et ce graphe, rien ne l'expose : il se calcule.

### Comparaison OWUI

Open WebUI **n'a pas d'équivalent** : c'est un client de conversation, pas
un moteur de formulaires. Le parcours équivalent supposerait un formulaire
externe (Typeform, Tally) connecté à OWUI par webhook — un assemblage qu'AI
Forms évite en intégrant les deux couches dans WordPress.

### Ce que l'installation observée en fait

Le cas d'usage naturel dans une maison d'édition est le **formulaire de
soumission de manuscrit** : l'autrice décrit son projet (genre, longueur,
statut d'édition), et des champs conditionnels adaptent la suite — un
résumé long n'est demandé que pour les manuscrits épais, le nom de l'éditeur
précédent n'apparaît que pour la prose déjà publiée. À la soumission, un
LLM peut synthétiser le résumé ou vérifier la cohérence des métadonnées,
soulageant le comité de lecture d'un premier tri.

La leçon structurelle vaut pour tout formulaire administratif conditionnel :
**le schéma n'est pas le formulaire**. Trois grandeurs sont émergentes et
non lisibles sur la définition statique — le nombre de chemins terminaux
atteignables, le coût en appels LLM de chacun, et les champs déclarés mais
jamais visibles (branches mortes). Auditer un formulaire conditionnel
suppose d'énumérer ses chemins, pas de relire ses champs.

> **Notebook compagnon.** [`AIEngine-03b-Auditer-un-formulaire-conditionnel-Python.ipynb`](../03-Functional/03-2-Forms/AIEngine-03b-Auditer-un-formulaire-conditionnel-Python.ipynb)
> rend cette leçon exécutable : il monte un formulaire de soumission
> synthétique (Maison Valmont) à sept champs conditionnels et **énumère les
> chemins terminaux**. Sept champs engendrent treize états distincts (contre
> un produit cartésien brut de plus de cent), dont près des deux tiers
> déclenchent un appel LLM, et un champ déclaré n'apparaît sur aucun chemin
> — un champ mort que la lecture du schéma compterait à tort comme
> fonctionnel. stdlib pure, aucune clé, aucun réseau.

> **Notebook compagnon (face API).**
> [`AIEngine-03-Administrer-les-formulaires-Python.ipynb`](../03-Functional/03-2-Forms/AIEngine-03-Administrer-les-formulaires-Python.ipynb)
> est la face administrative du même objet : dans AI Engine, un formulaire
> n'est pas une table mais un **contenu** — un custom post type `mwai_form`
> avec CRUD unitaire (`forms/create` alloue une coquille vide, `forms/update`
> écrit titre, corps Gutenberg et statut), rendu au public par le shortcode
> `[mwai_form id=N]`. Le notebook démontre le cycle complet par l'API contre
> l'instance jetable, et **mesure la frontière gratuite/Pro** : sur la
> version gratuite, le formulaire publié rend du contenu (paragraphes, zéro
> `<input>`) — les champs dynamiques pilotés par l'IA du Parcours 4 vivent
> dans la version Pro. Le contraste avec les chatbots (carnet chatbots : liste
> globale remplacée en bloc) porte la leçon d'architecture : deux
> fonctionnalités, deux styles d'API, deux modèles mentaux.

---

## Parcours 5 — Faire tourner l'ensemble

> Trois leçons d'exploitation, tirées de la mise en service du site
> public et des contrôles qui le surveillent en 2026. Elles ne
> dépendent d'aucune donnée du site : structures et gestes seulement.

Un déploiement ne se juge pas à son installation mais à ce qu'il laisse
voir et à ce que ses contrôles mesurent réellement. Les trois points
ci-dessous valent pour tout WordPress qui sert du public.

### 1. Un CMS n'a pas de « fichier de travail »

AI-Engine crée son journal à la racine du répertoire des médias
(`wp-content/uploads/`) tant que son réglage `logs_path` est vide. C'est
le comportement par défaut, lu dans le code de la 3.8.7
(`classes/logging.php`, fonction `get_logs_path`) ; seul le nom du
fichier est aléatoire. Or ce répertoire est celui que le serveur sert
sans demander de compte, et l'obscurité d'un nom n'est pas un contrôle :
un listage ouvert ou un réglage affiché le donne.

L'ordre des gestes compte. **Fermer d'abord** — règle du serveur :
journaux, scripts et archives sous `uploads/` refusés, listage
interdit. **Corriger la cause ensuite** — écrire le journal ailleurs
que sous `uploads/`.

Une garde de répertoire se prouve par des fichiers qui **existent** :
un fichier absent répond 404 avec ou sans règle, il ne prouve rien. On
interroge un fichier présent, on attend un refus strict, et l'on garde
un témoin servi, qui doit continuer de répondre.

> **Leçon transposable.** Sur un CMS, un « fichier de travail »
> n'existe pas : tout ce qu'une extension écrit sous le répertoire servi
> est une publication. L'inventaire de ce qu'une extension écrit
> (journal, sauvegarde, cache) fait partie de sa revue de sécurité,
> au même titre que ses routes.

### 2. Le site « opérationnel » est le site public, pas la copie locale

Quatre régressions consécutives ont été déclarées « site
opérationnel » sur un test de fumée vert **en local**, alors que le
site public était cassé d'une façon nouvelle à chaque fois :
pages vides, puis feuilles de style pointant vers l'adresse locale.
Deux causes, deux règles :

- Les deux constantes d'URL de WordPress (`WP_HOME`, `WP_SITEURL`) se
  déduisent de l'en-tête laissé par le proxy inverse ; écrites en dur,
  elles envoient tous les visiteurs vers une adresse qu'eux seuls
  n'ont pas.
- Ce qui doit survivre à un redémarrage vit dans un volume nommé du
  conteneur, pas dans une liaison vers un dossier de synchronisation
  cloud : celui-ci met plusieurs minutes à se remplir après le
  démarrage, et le site démarre avant lui.

Un test de fumée ne vaut que pour **l'adresse qu'il interroge**. Il
se lance sur le site public, et « opérationnel » ne s'écrit pas sans
avoir regardé la page rendue.

### 3. Une sonde verte n'est pas une mesure

Deux exemples, tous deux mesurés :

- Un script de fumée cumulant deux cibles rendait un code de sortie
  nul **même en panne**.
- Un contrôle de validateurs interrogeait une option et une table qui
  n'existent pas sous ce nom (préfixe réel des tables, nom réel de
  l'option) : il ne pouvait ni passer ni échouer sur le bon objet.

Dans les deux cas, le correctif a été de faire mesurer à la sonde
quelque chose de réel : deux appels séparés, lus séparément ; une
requête à un catalogue qui existe.

> **Leçon transposable.** Avant de faire confiance à un contrôle, lui
> faire prouver qu'il peut rougir — le casser exprès, une fois, et lire
> son code de sortie.

---

## Note de méthode — pourquoi il n'y a aucune capture

Ce dossier ne contient **aucune capture d'écran**, et c'est un choix
documenté, pas un manque.

La posture du dépôt ([`PRIVACY.md`](../../../../../PRIVACY.md) §1)
exclut déjà « aucune capture d'écran, aucun log, aucune sortie nommant
une personne ». Elle y est formulée pour les données d'étudiants ; ce
dossier l'applique à un cas voisin — l'**environnement de travail d'un
tiers** — et le retour d'expérience ci-dessous explique pourquoi la
règle y est encore plus difficile à tenir qu'il n'y paraît.

La tentation initiale était d'illustrer les parcours avec des écrans
de l'administration AI-Engine de l'installation observée. La
première capture a suffi à trancher : un écran de `wp-admin` affiche
simultanément le **nom du compte connecté** dans la barre
d'administration, le **titre du site**, ses **noms de domaine**, et
la **liste complète des extensions installées** dans le menu latéral.
Ces éléments ne sont pas dans le contenu de la page : ils sont dans
son cadre, et le cadre est présent sur *toutes* les pages.

Deux issues seulement, et les deux sont fermées :

- **Retoucher la capture** (flouter, masquer) est proscrit. Une
  retouche est invérifiable par le lecteur, elle rate régulièrement
  une occurrence, et elle donne une fausse assurance. La règle
  d'hygiène applicable ici impose de corriger la *cause* — le
  contenu affiché — puis de recapturer.
- **Modifier l'installation** pour neutraliser le cadre (renommer le
  site, créer un compte au nom neutre) reviendrait à altérer un
  environnement de travail réel pour les besoins d'une illustration.
  Hors de question.

La conclusion vaut au-delà de ce dossier :

> **Une capture d'écran n'est pas un extrait de contenu, c'est un
> extrait de contexte.** On ne l'assainit pas en cachant ce qu'on y
> a repéré ; on la produit sur une instance dédiée, ou on ne la
> produit pas.

Illustrer correctement ces parcours suppose donc de monter une
**instance jetable** — WordPress neuf, nom neutre, compte
d'administration neutre, corpus synthétique, extensions réduites au
nécessaire — et de n'y capturer que des écrans construits pour être
publiés. C'est un travail à part entière, sans lien avec le site
observé ; il n'est pas fait ici.

En attendant, ce dossier privilégie une contrainte simple : **tout
ce qu'il affirme est vérifiable par le lecteur sur sa propre
installation**, puisqu'il ne s'agit que de structures et de
comptages, pas de contenus.

---

## Ce que ce parcours ne montre pas

- **Aucun contenu du site** : ni texte de manuscrit (sous droits
  d'auteur), ni nom de personne, ni titre d'ouvrage, ni extrait de
  corpus indexé.
- **Aucun identifiant** : ni URL d'administration, ni adresse
  e-mail, ni clé d'API, ni jeton MCP, ni mot de passe. Les chemins
  d'API sont donnés sous forme générique
  (`https://VOTRE-INSTALL/wp-json/...`).
- **Aucun nom d'outil métier réel** : les huit exemples du
  Parcours 3 sont donnés avec un préfixe substitué `<domaine>_`.
  Ce qui compte pédagogiquement est le *verbe*, pas le préfixe.
- **Aucune capture d'écran**, pour la raison exposée ci-dessus.
- **Rien de nominatif dans les ajouts du 31/12/2026** : ni nom de
  chatbot, ni nom de domaine, ni nom d'hôte, ni identifiant
  d'environnement. Les mesures sont datées ; les chemins restent
  génériques.

---

## Métriques relevées

Relevés directement sur l'installation observée. Ce sont des
**chiffres de structure** (comptages de configuration), pas des
mesures de performance : aucun benchmark n'a été conduit, et aucune
latence n'est publiée ici.

| Grandeur | Premier relevé | Relevé du 31/12/2026 |
|----------|----------------|----------------------|
| Version AI-Engine | Pro 3.4.1 | Pro 3.8.7 |
| Version WordPress | — | 7.1.5 |
| Outils MCP exposés sur la route HTTP | 88 | 95 |
| — même catalogue, lu à l'index REST (`/tools`) | — | 94 |
| dont natifs WordPress (`wp_*`) | 37 | 43 |
| dont natifs WooCommerce (`wc_*`) | 25 | 25 |
| dont natifs AI-Engine (`mwai_*`) | 2 | 2 |
| dont sonde de vie (`mcp_*`) | — | 1 |
| dont **outils métier** développés pour le site | **24** | **24** |
| Environnements d'embeddings coexistants | 6 | 6 |
| Environnements de modèles (fournisseurs) | — | 4 |
| Serveurs MCP externes consommés | — | 2 |
| Chatbots | — | 6 (1 de repli sans fonction, 4 à 5 fonctions, 1 à 12) |
| Lignes dans le magasin de vecteurs | ~1600 | 1 818 |
| — dont à jour (`ok`) | — | 1 563 |
| — dont périmées (`stale`) | — | 143 |
| — dont orphelines (`orphan`) | — | 112 |
| Familles de modules AI-Engine | 3 (Client, Server, Admin) | inchangé |

**Ce que le second relevé ajoute.** Le nombre de lignes du magasin de
vecteurs n'est pas un corpus : 255 lignes sur 1 818 (14 %) sont
périmées ou orphelines. Le compte brut embellit l'index ; l'état par
ligne dit ce qui sert vraiment.

> **Ce que ces chiffres ne disent pas.** Ni la latence, ni le coût
> par requête, ni la qualité du retrieval. Ces grandeurs-là dépendent
> du modèle choisi, du volume du corpus et du provider ; les publier
> depuis une seule installation, sans protocole de mesure, n'aurait
> aucune valeur. Elles feront l'objet d'un travail séparé s'il est
> mené.

---

## Voir aussi

- [README AI-Engine-WordPress](../README.md) — point d'entrée
- [Comparatif OWUI vs AI-Engine](../02-Comparatif/comparatif-owui-vs-ai-engine.md) —
  tableau structuré
- [Tour OWUI](../../Open-WebUI/00-Tour-Plateforme/README.md) — pendant Open WebUI
- Issue [#9734](https://github.com/jsboige/CoursIA/issues/9734) —
  mandat user à l'origine
- Epic [#4433](https://github.com/jsboige/CoursIA/issues/4433) —
  refonte GenAI (extension)
