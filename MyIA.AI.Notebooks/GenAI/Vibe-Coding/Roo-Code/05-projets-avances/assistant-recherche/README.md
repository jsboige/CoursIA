# 🔍 Assistant de Recherche avec Roo

## Introduction

Ce guide présente les techniques avancées pour utiliser Roo comme assistant de recherche et de synthèse d'informations. Roo peut transformer votre approche de la recherche en automatisant la collecte, l'analyse et la synthèse de données provenant de sources diverses.

## Capacités de Roo en matière de recherche

### 1. Collecte multi-sources

Roo peut collecter des informations à partir de multiples sources:

- **Recherche web** via SearXNG, JinaNavigator et le navigateur intégré
- **Bases de données** accessibles via API
- **Documents locaux** (PDF, DOCX, TXT, etc.)
- **Dépôts de code** via GitHub et autres plateformes
- **Données structurées** (CSV, JSON, XML)

### 2. Analyse contextuelle

Roo excelle dans:

- L'analyse sémantique du contenu
- La détection des informations pertinentes
- L'identification des contradictions entre sources
- L'évaluation de la fiabilité des sources
- La mise en relation d'informations disparates

### 3. Synthèse intelligente

Les capacités de synthèse incluent:

- Résumés adaptatifs (longueur et complexité variables)
- Extraction des points clés et des insights
- Organisation thématique des informations
- Génération de visualisations conceptuelles
- Identification des lacunes informationnelles

## Architecture d'un système de recherche avec Roo

```
┌─────────────────────┐     ┌─────────────────────┐     ┌─────────────────────┐
│  Collecte de données │     │  Analyse et tri     │     │  Synthèse           │
│                     │     │                     │     │                     │
│  - SearXNG          │     │  - Filtrage         │     │  - Résumés          │
│  - JinaNavigator    │     │  - Classification   │     │  - Rapports         │
│  - Browser Action   │     │  - Validation       │     │  - Visualisations   │
│  - MCP Resources    │     │  - Enrichissement   │     │  - Recommandations  │
└─────────────────────┘     └─────────────────────┘     └─────────────────────┘
          │                           │                           │
          ▼                           ▼                           ▼
┌─────────────────────────────────────────────────────────────────────────────┐
│                         Orchestration des workflows                         │
│                                                                             │
│  - Définition des objectifs de recherche                                    │
│  - Sélection des sources pertinentes                                        │
│  - Configuration des filtres et critères                                    │
│  - Planification des étapes d'analyse                                       │
│  - Personnalisation des formats de sortie                                   │
└─────────────────────────────────────────────────────────────────────────────┘
```

## Intégration avec les MCP Servers

Roo peut exploiter plusieurs MCP Servers pour améliorer ses capacités de recherche:

| MCP Server | Fonctionnalités pour la recherche |
|------------|-----------------------------------|
| SearXNG | Recherche web agrégée, filtrage par date, recherche multilingue |
| JinaNavigator | Conversion de pages web en Markdown, extraction de structure |
| GitHub | Recherche de code, analyse de dépôts, extraction de documentation |
| Filesystem | Analyse de documents locaux, recherche dans des fichiers |
| Jupyter | Analyse de données, visualisation, traitement statistique |

## Cas d'usage avancés

### 1. Veille technologique automatisée

Configurez Roo pour surveiller les avancées dans un domaine technologique spécifique:

```mermaid
graph TD
    A[Définition des mots-clés] --> B[Recherche périodique]
    B --> C[Filtrage des résultats]
    C --> D[Détection de nouveautés]
    D --> E[Génération de rapport]
    E --> F[Notification]
```

### 2. Analyse comparative de produits/technologies

Utilisez Roo pour comparer objectivement différentes solutions:

- Collecte des spécifications techniques
- Analyse des avis utilisateurs
- Extraction des avantages/inconvénients
- Évaluation des performances
- Génération de tableaux comparatifs

### 3. Recherche académique et scientifique

Exploitez Roo pour accélérer la recherche académique:

- Revue de littérature automatisée
- Extraction de méthodologies
- Analyse de résultats d'études
- Identification de tendances de recherche
- Génération de bibliographies

## Parcours guidé : combien de cas derrière une moyenne ?

La [synthèse sur les architectures Zero Trust](exemple-synthese.md) annonce 47 sources. Sa méthode en classe neuf parmi les études de cas. Pourtant, la partie consacrée aux effets mesurés s’appuie sur 28 études de cas. Un même rapport pourrait très bien décrire plusieurs déploiements. Où trouver la correspondance qui permettrait de le vérifier ?

Avec Roo, vous allez remonter d’une phrase de synthèse aux documents et aux observations qu’il faudrait réunir pour pouvoir la signer. Vous pourrez alors écrire une réponse utile même si une partie des pièces manque.

### Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Document à produire |
|---|---|---|---|
| Choisir une question | [Méthode proposée pour Roo](methodologie-recherche.md) | Définir la population, la période et la mesure qui nous intéressent. | Une question à laquelle les sources pourraient répondre. |
| Inventorier | [Méthodologie de la synthèse](exemple-synthese.md) | Distinguer une publication d’un cas observé. | Un relevé des sources annoncées. |
| Examiner une affirmation | [Résultats de la section 2.2](exemple-synthese.md) | Repérer les données nécessaires pour refaire un calcul. | Une ligne par affirmation. |
| Rédiger | [Étapes de synthèse et de validation](methodologie-recherche.md) | Préciser jusqu’où va la conclusion. | Un paragraphe accompagné de ses réserves. |

#### Refaire le compte

Additionnez les catégories de la dernière section. Les 18 études académiques, 12 rapports techniques, 9 études de cas et 8 analyses d’incidents donnent bien 47. Pour passer de ce décompte aux 28 cas, il faudrait pouvoir ouvrir chaque document retenu et identifier les observations qu’il apporte. Deux publications peuvent aussi décrire le même déploiement.

> Travaille uniquement sur l’exemple fourni. Pour chaque affirmation du résumé, donne le passage où elle réapparaît, la source primaire identifiée, la méthode de calcul et la principale incertitude. Quand un élément manque, laisse la case ouverte et écris ce que tu demanderais pour la remplir.

#### Peser les mots du résumé

Prenez la baisse moyenne annoncée du temps de détection. La section 2.2 donne une valeur agrégée de 42 %. Pour la retrouver, il faudrait connaître, pour chaque cas, les durées avant et après le changement et la règle de pondération. La moyenne des baisses relatives donne-t-elle le même poids aux organisations que la variation d’une moyenne calculée sur tous les incidents ?

Le fichier offre un exemple de rédaction. Il manque la bibliographie détaillée et les observations individuelles. Le graphique sur la maturité renvoie à `example.com`. Vous pouvez donc rapporter ce que l’exemple affirme, en indiquant sa provenance. Pour estimer un effet sur le terrain, la collecte reste à faire.

### Installation — Commencer avec les deux textes

Placez une copie de la synthèse et de la méthode dans un dossier de travail. Un éditeur Markdown suffit pour le relevé. Dans Roo Code, limitez le premier essai à ces fichiers afin de voir ce qu’ils établissent à eux seuls. Le nom `PRISMA-R` désigne ici la démarche proposée dans le guide. Décrivez précisément les opérations réalisées si vous utilisez cette démarche dans une revue de littérature.

### Approfondissements — Constituer un corpus que l’on peut relire

Choisissez une période et une définition du temps de détection. Consignez chaque requête, sa date, les références candidates et le motif d’inclusion ou d’exclusion. Donnez ensuite à chaque déploiement un identifiant distinct de celui de la publication. Vous pourrez relier deux articles au même cas sans compter deux fois ses incidents.

Si deux études aboutissent à des résultats opposés, relisez leurs définitions. L’une mesure-t-elle le temps écoulé jusqu’à la première alerte et l’autre jusqu’à sa confirmation ? Conserver deux lignes dans le relevé peut faire apparaître une différence que la moyenne aurait masquée.

### Pour aller plus loin — Recherche

Le texte associe la maturité de l’organisation à la réduction des incidents. Imaginez que les équipes les mieux dotées adoptent aussi plus tôt le dispositif étudié. Quelles données permettraient de distinguer le rôle des moyens disponibles de celui du déploiement ? Indiquez la comparaison à conduire avant d’employer un verbe qui exprime une cause.

## Bonnes pratiques

1. **Définissez clairement vos objectifs de recherche**
   - Utilisez des questions précises et structurées
   - Établissez des critères de pertinence

2. **Diversifiez vos sources**
   - Combinez sources académiques, techniques et grand public
   - Équilibrez entre sources récentes et références historiques

3. **Itérez progressivement**
   - Commencez par une recherche large puis affinez
   - Utilisez les résultats préliminaires pour guider les recherches suivantes

4. **Validez les informations**
   - Recoupez les données entre plusieurs sources
   - Identifiez les biais potentiels

5. **Structurez vos résultats**
   - Organisez par thèmes, chronologie ou pertinence
   - Utilisez des formats adaptés à votre audience

## Ressources complémentaires

- [Méthodologie de recherche avancée](./methodologie-recherche.md)
- [Exemple de synthèse d'informations](./exemple-synthese.md)
- [Documentation SearXNG](../../02-orchestration-taches/recherche-web/searxng.md)
- [Documentation JinaNavigator](../../02-orchestration-taches/recherche-web/jinavigator.md)
- [Passer d’une page à une synthèse avec plusieurs outils](../integration-outils/exemples-integration.md)

---

Pour aller plus loin, explorez les techniques d'intégration avec d'autres outils dans la section [Intégration d'outils](../integration-outils/README.md).
