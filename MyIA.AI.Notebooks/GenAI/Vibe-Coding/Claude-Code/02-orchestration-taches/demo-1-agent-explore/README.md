# Demo 1 - Agent Explore

[← Orchestration des tâches](../README.md) · [Projet de départ](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md) · [Construire un plan →](../demo-2-agent-plan/README.md)

## Objectif

Apprendre à utiliser l'agent Explore pour naviguer, comprendre et cartographier un codebase inconnu.

Pour découvrir le projet, suivez les étapes dans l'ordre ; si vous connaissez déjà son code, commencez par la vérification des imports. Pour préparer un atelier, délimitez d'abord le dossier à examiner, puis choisissez un trajet à faire suivre au groupe.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Durée estimée

**40 minutes**

## Concepts

### Qu'est-ce que l'agent Explore ?

L'agent Explore est un sous-agent spécialisé de Claude Code qui :

- Parcourt automatiquement la structure d'un projet
- Utilise Glob pour trouver des fichiers par pattern
- Utilise Grep pour rechercher du contenu
- Lit les fichiers pertinents avec Read
- Synthétise les informations en une vue cohérente

### Quand utiliser Explore ?

| Situation | Utiliser Explore |
|-----------|------------------|
| Nouveau projet à comprendre | ✅ Oui |
| Recherche d'un fichier précis | ❌ Non (utiliser `@` ou Glob) |
| Comprendre une architecture | ✅ Oui |
| Trouver un bug spécifique | ❌ Non (recherche ciblée) |
| Documentation de projet | ✅ Oui |

## Étapes

### Étape 1 : Préparer un projet à explorer (5 min)

Vous pouvez utiliser :
- Le projet exemple de l'atelier 01
- Un de vos projets personnels
- Un projet open-source (voir suggestions ci-dessous)

**Suggestions de projets open-source** :
```bash
# Projet Python simple
git clone https://github.com/pallets/flask --depth 1
cd flask

# Projet Node.js
git clone https://github.com/expressjs/express --depth 1
cd express
```

### Étape 2 : Exploration basique (10 min)

Lancez Claude Code dans le dossier du projet :

```bash
claude
```

#### Exploration générale

```
Explore ce projet et donne-moi une vue d'ensemble :
- Quel est le but de ce projet ?
- Quelle est la structure des dossiers ?
- Quels sont les fichiers principaux ?
```

#### Observer le comportement

Notez que Claude :
1. Lit d'abord les fichiers de configuration (package.json, setup.py, etc.)
2. Liste la structure des dossiers
3. Identifie les points d'entrée
4. Lit les fichiers clés

### Étape 3 : Exploration ciblée (15 min)

#### Comprendre un module spécifique

```
Explore le dossier @src/models/ et explique :
- Quelles classes sont définies ?
- Comment elles sont liées entre elles ?
- Quels patterns sont utilisés ?
```

#### Tracer un flux

```
Trace le flux d'une requête HTTP dans ce projet, de l'entrée jusqu'à la réponse.
Identifie chaque fichier impliqué.
```

#### Trouver des patterns

```
Explore le code et identifie les design patterns utilisés.
Pour chaque pattern, donne un exemple concret du projet.
```

### Étape 4 : Créer une documentation (10 min)

#### Générer un rapport d'architecture

```
Génère un fichier ARCHITECTURE.md qui documente :
1. Vue d'ensemble du projet
2. Structure des dossiers (avec descriptions)
3. Composants principaux et leurs responsabilités
4. Diagramme des dépendances (format Mermaid)
5. Points d'entrée et flux principaux
```

## Vérifier une carte d'imports

Dans une copie du [projet exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), comparez les imports du [programme principal](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/main.py) et des [tests](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py), puis consultez les [utilitaires](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py). Si une flèche relie le programme au modèle utilisateur, quel fichier la justifie ? Que dessiner si l'import existe mais que la définition reste introuvable ? Pour chaque flèche du diagramme, relevez le symbole, son emplacement et le fichier qui le définit. Distinguez une définition introuvable dans le périmètre examiné d'un fichier que vous n'avez pas encore consulté.

Vous pouvez construire cette carte à la main. Pour essayer la délégation à Explore, utilisez Claude Code avec un accès au modèle et vérifiez dans la trace si le sous-agent a effectivement été appelé. Ouvrez la copie à la racine contenant `src/` et `tests/` ; dans un grand dépôt, précisez le dossier, la question et la profondeur de recherche souhaitée. Le [guide d'installation](../../docs/INSTALLATION-CLAUDE-CODE.md) prépare la partie assistée.

Avant de donner votre propre diagnostic, demandez une première carte dans la conversation : limitez la recherche au dossier du projet et demandez les points d'entrée, les fichiers de test, les modules importés et la liste des fichiers effectivement ouverts. Autorisez séparément l'écriture du rapport après avoir relu cette carte. Relisez chaque flèche : une autre personne doit pouvoir retrouver sa source sans rouvrir votre conversation. `Glob`, `Grep` et `Read` se complètent dans un ordre adapté à la question ; pour un emplacement connu, une référence comme `@src/main.py` peut suffire.

Les tests importent les fonctions de `src.utils` ; le programme principal utilise les utilitaires et demande aussi `User` à `models.user`. Recherchez ce dernier module dans la copie avant de tracer une flèche vers sa définition. Cette comparaison explique pourquoi une suite de tests limitée peut réussir sans établir que le programme démarre. Deux chemins d'import vers le même fichier ne prouvent pas que les commandes bénéficient du même contexte d'exécution : ouvrez les sources et vérifiez les conditions de lancement. Notez également dans la trace si une délégation à Explore a réellement eu lieu.

Vérifiez notamment que `main.py` utilise `format_name` et `calculate_age` sans appeler directement `validate_email`, tandis que les tests importent ces trois fonctions. Le bloc final appelle `main()` seulement après la réussite des imports du module. Une flèche en pointillé peut représenter l'import demandé de `models.user` dont la définition n'a pas été trouvée dans le dossier. Pour chaque flèche, conservez fichier et ligne ; une permission manquante, un répertoire ignoré ou une limite de contexte ne prouvent pas l'absence d'une définition. Dans `ARCHITECTURE.md`, indiquez la finalité du projet, le périmètre examiné, un trajet commenté et les questions ouvertes ; convenez d'une graphie unique : les tâches 1 et 2 de l'atelier emploient `architecture.md`.

```mermaid
flowchart LR
    Tests["tests/test_utils.py"] -->|src.utils| Fonctions["src/utils.py"]
    Entree["src/main.py"] -->|utils| Fonctions
    Entree -.->|User| Absent["models.user non trouvé dans le dossier"]
```

### Comparer avec un autre trajet

Dans le [projet de statistiques](../../notebooks/examples/sample_project/main.py), retrouvez les appels à `calculate_statistics` et `format_report`, puis leurs définitions dans [utils.py](../../notebooks/examples/sample_project/utils.py). Distinguez les preuves du trajet des données des éléments de la trace qui établiraient une délégation effective à un sous-agent. Le [carnet Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) propose aussi une exploration de ce projet : sa cellule configure la CLI avec les outils `Read`, `Glob` et `Grep`, ce qui ne prouve pas à lui seul une délégation réelle.

Pour le trajet HTTP proposé plus haut, choisissez une route et une révision précise de [Flask](https://github.com/pallets/flask) ou [Express](https://github.com/expressjs/express) ; suivez son enregistrement jusqu'à la réponse et repérez le premier endroit où une erreur modifie le parcours.

## Exercice pratique

### Mission

Explorez un projet open-source et créez sa documentation d'architecture.

### Étapes

1. Choisissez un projet (ou utilisez Flask suggéré ci-dessus)
2. Demandez une exploration complète
3. Posez des questions de suivi sur les parties floues
4. Générez un fichier `ARCHITECTURE.md`

### Critères d'évaluation

- [ ] Vue d'ensemble claire
- [ ] Structure de dossiers documentée
- [ ] Composants principaux identifiés
- [ ] Diagramme Mermaid inclus
- [ ] Flux principaux décrits

## Exemples de prompts efficaces

### Pour démarrer

```
Explore ce projet comme si tu étais un nouveau développeur qui rejoint l'équipe.
Que dois-je savoir en priorité ?
```

### Pour approfondir

```
Explore comment la gestion des erreurs est implémentée dans ce projet.
Quels patterns sont utilisés ? Est-ce cohérent ?
```

### Pour documenter

```
Explore le projet et génère une documentation technique pour les nouveaux
développeurs. Inclus les conventions de code observées.
```

### Pour analyser

```
Explore ce projet et identifie :
- Les points forts de l'architecture
- Les améliorations possibles
- Les dettes techniques potentielles
```

## Points clés à retenir

1. **Explore est intelligent** : Il choisit automatiquement quels fichiers lire

2. **Guidez l'exploration** : Plus votre question est précise, meilleure est l'exploration

3. **Itérez** : Commencez large, puis zoomez sur les parties intéressantes

4. **Demandez des livrables** : Diagrammes, documentation, rapports

## Limitations

- L'exploration de très grands projets peut prendre du temps
- Les fichiers binaires ne sont pas analysés
- Le contexte a une limite : très grands projets = exploration partielle

## Ressources

Le [guide de séance](docs/guide-agent.md) fournit des questions de relance ; les [tâches de l'atelier](../taches-demo.md), l'[aide-mémoire](../../docs/CHEAT-SHEET.md) et la [documentation des sous-agents](https://code.claude.com/docs/en/sub-agents) accompagnent la vérification de la carte et de sa transmission. Le [mode Plan](../demo-2-agent-plan/README.md) permet ensuite de transformer une question ouverte en proposition de modification.

- [Projet exemple Flask](https://github.com/pallets/flask)
- [Documentation agents](https://code.claude.com/docs/en/agents)

---

**Prochaine étape** : [Demo 2 - Agent Plan](../demo-2-agent-plan/)
