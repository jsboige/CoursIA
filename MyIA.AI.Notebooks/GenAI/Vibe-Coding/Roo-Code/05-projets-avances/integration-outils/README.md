# 🔌 Intégration de Roo avec d'autres Services via MCP

## Introduction

Ce module présente les techniques avancées pour intégrer Roo avec d'autres services et outils via le protocole MCP (Model Context Protocol). Vous découvrirez comment étendre les capacités de Roo en le connectant à des services externes, créant ainsi des workflows automatisés puissants et des solutions d'IA augmentée.

## Qu'est-ce que MCP?

Le Model Context Protocol (MCP) est un protocole standardisé qui permet à Roo de communiquer avec des serveurs externes pour accéder à des fonctionnalités supplémentaires, des données et des services. MCP transforme Roo d'un assistant conversationnel en une plateforme d'orchestration capable d'interagir avec pratiquement n'importe quel service ou outil.

### Principes fondamentaux de MCP

```
┌─────────────────────┐     ┌─────────────────────┐
│                     │     │                     │
│        Roo          │◄────┤    MCP Server       │
│                     │     │                     │
└─────────────────────┘     └─────────────────────┘
         ▲                           ▲
         │                           │
         │                           │
         ▼                           ▼
┌─────────────────────┐     ┌─────────────────────┐
│                     │     │                     │
│     Utilisateur     │     │  Services externes  │
│                     │     │                     │
└─────────────────────┘     └─────────────────────┘
```

- **Bidirectionnel**: Roo peut envoyer des requêtes aux serveurs MCP et recevoir des réponses
- **Extensible**: Nouveaux serveurs et fonctionnalités facilement ajoutables
- **Sécurisé**: Contrôle d'accès et isolation des services
- **Standardisé**: Interface commune pour divers services

## Types de serveurs MCP

### 1. Serveurs MCP locaux (Stdio-based)

Ces serveurs s'exécutent localement sur la machine de l'utilisateur:

- Communication via stdin/stdout
- Accès aux ressources locales (système de fichiers, applications)
- Exécution dans l'environnement de l'utilisateur
- Idéal pour l'automatisation locale et l'intégration avec des outils installés

### 2. Serveurs MCP distants (SSE-based)

Ces serveurs s'exécutent sur des machines distantes:

- Communication via Server-Sent Events (SSE) sur HTTP/HTTPS
- Accès à des services cloud et APIs externes
- Exécution dans des environnements dédiés
- Idéal pour l'intégration avec des services web et des APIs

## Serveurs MCP disponibles

Les serveurs MCP sont désormais organisés en deux catégories dans le dépôt principal :

### MCPs internes (mcps/internal/)

Ces serveurs sont développés et maintenus en interne :

| Serveur MCP | Type | Description | Cas d'usage |
|-------------|------|-------------|-------------|
| quickfiles | Local | Traitement par lots de fichiers | Manipulation avancée de fichiers |
| jinavigator | Distant | Navigation et extraction web | Scraping, conversion de pages web |
| jupyter | Local | Exécution de notebooks Jupyter | Analyse de données, visualisation |

### MCPs externes (mcps/external/)

Ces serveurs sont des intégrations avec des services tiers :

| Serveur MCP | Type | Description | Cas d'usage |
|-------------|------|-------------|-------------|
| filesystem | Local | Accès avancé au système de fichiers | Manipulation de fichiers, recherche, analyse |
| github | Distant | Intégration avec GitHub | Gestion de code, PRs, issues, repos |
| win-cli | Local | Exécution de commandes Windows | Automatisation système, scripts PowerShell |
| searxng | Distant | Recherche web agrégée | Collecte d'informations, veille |

## Architecture d'intégration

Une architecture d'intégration typique avec MCP comprend:

```
┌─────────────────────────────────────────────────────────────┐
│                         Roo Core                            │
└───────────────────────────┬─────────────────────────────────┘
                            │
                            ▼
┌─────────────────────────────────────────────────────────────┐
│                      MCP Controller                         │
└───────┬─────────────────┬─────────────────┬─────────────────┘
        │                 │                 │
        ▼                 ▼                 ▼
┌───────────────┐  ┌───────────────┐  ┌───────────────┐
│ Local MCP     │  │ Remote MCP    │  │ Custom MCP    │
│ Servers       │  │ Servers       │  │ Servers       │
└───────┬───────┘  └───────┬───────┘  └───────┬───────┘
        │                  │                  │
        ▼                  ▼                  ▼
┌───────────────┐  ┌───────────────┐  ┌───────────────┐
│ Local         │  │ Cloud         │  │ Custom        │
│ Resources     │  │ Services      │  │ Services      │
└───────────────┘  └───────────────┘  └───────────────┘
```

## Capacités d'intégration

### 1. Intégration de données

Roo peut accéder et manipuler des données provenant de diverses sources:

- **Bases de données**: SQL, NoSQL, graphes
- **APIs**: REST, GraphQL, SOAP, gRPC
- **Systèmes de fichiers**: Locaux, réseau, cloud
- **Services cloud**: AWS, Azure, GCP
- **Applications**: CRM, ERP, outils de productivité

### 2. Intégration de fonctionnalités

Roo peut étendre ses capacités avec des fonctionnalités externes:

- **Traitement de données**: Analyse, transformation, visualisation
- **IA spécialisée**: Vision par ordinateur, NLP avancé, ML
- **Automatisation**: Scripts, workflows, robots logiciels
- **Communication**: Email, chat, notifications
- **Sécurité**: Authentification, autorisation, chiffrement

### 3. Intégration de workflows

Roo peut orchestrer des workflows complexes impliquant plusieurs systèmes:

- **Séquentiels**: Chaînes d'actions à travers différents systèmes
- **Conditionnels**: Logique de branchement basée sur des conditions
- **Parallèles**: Exécution simultanée de tâches
- **Événementiels**: Réactions à des déclencheurs externes
- **Interactifs**: Workflows impliquant des interventions humaines

## Cas d'usage avancés

### 1. Automatisation DevOps

Intégrez Roo avec des outils DevOps pour:

- Gestion de code et déploiement via GitHub
- Exécution et analyse de tests
- Monitoring et alertes
- Gestion d'infrastructure (IaC)
- Documentation automatisée

### 2. Analyse de données augmentée

Combinez Roo avec des outils d'analyse pour:

- Préparation et nettoyage de données
- Analyse exploratoire interactive
- Visualisation dynamique
- Interprétation des résultats
- Génération de rapports

### 3. Recherche et synthèse d'informations

Utilisez Roo avec des outils de recherche pour:

- Collecte d'informations multi-sources
- Validation et recoupement de données
- Synthèse et résumé
- Veille technologique ou concurrentielle
- Création de bases de connaissances

### 4. Automatisation de processus métier

Intégrez Roo avec des systèmes d'entreprise pour:

- Traitement de documents et formulaires
- Workflows d'approbation
- Génération de rapports
- Intégration CRM/ERP
- Support client augmenté

## Mise en œuvre

Pour implémenter des intégrations avec MCP:

1. **Identification des besoins**: Déterminez les fonctionnalités externes nécessaires
2. **Sélection des serveurs MCP**: Choisissez les serveurs appropriés dans mcps/internal/ ou mcps/external/
3. **Configuration**: Installez et configurez les serveurs MCP selon les instructions du dépôt principal
4. **Développement**: Créez des workflows d'intégration
5. **Test et optimisation**: Validez et améliorez les intégrations

Pour installer un serveur MCP, référez-vous à la documentation dans le dépôt principal :
- MCPs internes : voir `mcps/internal/[nom-du-mcp]/README.md`
- MCPs externes : voir `mcps/external/[nom-du-mcp]/README.md`

Pour des exemples concrets d'intégration, consultez le document [Exemples d'intégration](./exemples-integration.md).

Pour les meilleures pratiques d'intégration, référez-vous au guide [Bonnes pratiques](./bonnes-pratiques.md).

Pour comparer un extrait à la structure du document d'origine, consultez [Analyse de documents](../analyse-documents/README.md).

## Étude de cas — la page qui manque à la synthèse

La recherche a trouvé un article. Son titre et son adresse apparaissent dans la liste des résultats, mais la conversion de la page a rendu un texte vide. Que restera-t-il de cet article dans la synthèse de la semaine ?

Le protocole MCP (*Model Context Protocol*) permet à un client comme Roo de découvrir les outils qu’un serveur expose et de les appeler. Entre deux appels, il reste une décision à prendre. Dans cet atelier, vous allez suivre une page depuis la requête jusqu’au brouillon, puis choisir à quel moment interrompre le travail si son contenu manque.

### Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat |
|---|---|---|---|
| Chercher | [Exemple de veille, section 3](exemples-integration.md) | Identifier les champs que la recherche fournit à l’étape suivante. | Un titre et une adresse. |
| Extraire | [Conversion en Markdown](exemples-integration.md) | Rattacher le texte obtenu à son adresse d’origine. | Deux réponses possibles pour la même page. |
| Décider | [Gestion des erreurs et tests](bonnes-pratiques.md) | Préciser ce qui autorise la rédaction et la diffusion. | Un essai avec extrait et un essai sans extrait. |
| Changer d’échelle | [Orchestration, section 8](bonnes-pratiques.md) | Vérifier quand une condition est évaluée. | Un schéma corrigé. |

#### Jouer les deux côtés de l’échange

Dans l’exemple de veille, le serveur de recherche SearXNG renvoie des résultats dont les adresses sont transmises à JinaNavigator. La boucle associe ensuite `result.title`, `result.url` et `article.markdown`. Dessinez cette ligne du tableau avant de demander une synthèse.

Pour l’essai, prenez comme titre « La médiathèque élargit ses horaires » et comme adresse `https://example.org/horaires`. Vous n’avez aucune page à ouvrir. Écrivez sur une fiche « Dès septembre, la salle de lecture ouvre le samedi matin » et laissez une seconde fiche vierge.

> Rejoue la veille avec chacune de ces réponses simulées, sans appeler de service. Conserve l’adresse, cite le passage qui soutient chaque phrase du brouillon et indique les résultats à reprendre avant diffusion.

#### Ce que le titre laisse entendre

Avec la première fiche, quels horaires peut-on annoncer pour la salle de prêt ? Même une extraction réussie demande une lecture attentive. Avec la seconde, gardez la référence dans la liste des pages à reprendre. Si cette page était la seule source du bulletin, la diffusion doit rester suspendue.

Ajoutez à votre schéma une vérification du contenu avant la synthèse et une relecture du brouillon avant toute publication. Refaites le parcours avec une réponse vide en barrant les actions qui ne doivent plus être atteintes.

### Installation — Du papier à un serveur d’essai

Les deux documents se lisent hors ligne. Les extraits supposent des outils et des fonctions auxiliaires, dont `generateTechnologyReport`, qu’il faudrait fournir pour exécuter l’exemple. Vous pouvez terminer la simulation sans compte ni clé.

Pour passer à un essai avec Roo Code, relevez dans votre installation les outils effectivement proposés et leurs paramètres. Vérifiez le transport pris en charge par le client et le serveur, par exemple les flux d’entrée et de sortie standard (`stdio`) pour un processus local ou HTTP pour un service distant. Commencez par une opération de lecture sur des données de test. Vérifiez séparément les droits du serveur et les actions que le client peut autoriser.

### Approfondissements — Une condition évaluée trop tard

Cherchez `step.execute` dans le modèle d’orchestration du guide de bonnes pratiques. L’appel précède l’évaluation de `step.condition`. Lisez ensuite la définition de `deploy-production`. Sa condition consulte le résultat des tests d’intégration.

Sur papier, supposez que les tests aient rendu `success: false` sans lever d’exception. Suivez l’ordre des instructions. Lorsque la condition est lue, l’appel de déploiement a déjà pu avoir lieu. Redessinez la séquence pour qu’un résultat absent ou négatif interdise l’appel. Pour vérifier le nouveau dessin, remplacez l’action par un compteur fictif. Sa valeur doit rester à zéro dans les deux cas.

### Pour aller plus loin — Recherche

Reprenez la veille avec plusieurs sources et une page indisponible. Comparez deux règles, attendre toutes les réponses ou préparer un bulletin limité aux passages vérifiés. Dans quelles circonstances la source manquante pourrait-elle changer la conclusion commune aux autres articles ? Faites apparaître cette incertitude dans la décision de publier.

## Conclusion

L'intégration de Roo avec d'autres services via MCP transforme un assistant IA en une plateforme d'orchestration puissante capable de connecter et d'automatiser pratiquement n'importe quel système ou service. En exploitant ces capacités d'intégration, vous pouvez créer des solutions sur mesure qui combinent l'intelligence de Roo avec les fonctionnalités spécialisées d'autres outils.

---

Explorez les exemples et bonnes pratiques fournis dans ce module pour commencer à construire vos propres intégrations avancées avec Roo.
