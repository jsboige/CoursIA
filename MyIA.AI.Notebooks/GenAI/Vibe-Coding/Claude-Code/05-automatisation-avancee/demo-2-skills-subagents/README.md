# Demo 2 - Skills et Subagents

[← Commandes personnalisées](../demo-1-slash-commands/README.md) · [Automatisation avancée](../README.md) · [MCP et hooks →](../demo-3-mcp-hooks/README.md)

## Objectif

Créer des Skills réutilisables et comprendre l'orchestration de Subagents pour des tâches complexes.

## Durée estimée

**60 minutes**

Pour explorer le phénomène, exécutez le [calcul Python](#exercice-de-revue-numérique) et confrontez-le au carnet. Pour construire une compétence, essayez la même consigne sur deux fichiers différents ; pour organiser une revue, précisez ce que reçoit chaque lecteur et cherchez une observation qui pourrait contredire sa conclusion. Le parcours de revue numérique se répartit en quatre essais de 15 minutes : formuler la propriété à préserver, délimiter la compétence, transmettre le contexte au sous-agent, puis comparer prédictions et observations dans une synthèse.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### Skills vs Slash Commands

| Aspect | Slash Commands | Skills |
|--------|---------------|--------|
| Format | Markdown simple | SKILL.md avec frontmatter |
| Scope | Prompt unique | Expertise complète |
| Métadonnées | Non | Oui (nom, version, description) |
| Découverte | Manuel (/commande) | Automatique |
| Persistance | Session | Projet/global |

### Structure d'un Skill

```
.claude/skills/
└── mon-skill/
    ├── SKILL.md       # Requis : instructions
    ├── examples/      # Optionnel : exemples
    └── templates/     # Optionnel : templates
```

### SKILL.md

```yaml
---
name: nom-du-skill
description: Description courte (< 1024 chars)
version: 1.0.0
author: Votre Nom
tags: [python, testing, quality]
---

# Instructions détaillées

[Contenu Markdown avec les instructions pour Claude]
```

### Subagents

Les Subagents sont des instances de Claude spécialisées :

- Contexte isolé
- Outils spécifiques
- Jusqu'à 10 en parallèle
- Pas de nesting (agents dans agents)

## Étapes

#### Exercice de revue numérique

Pour une revue concrète, comparez l'écart-type de population de `[0, 1, 2]` à celui de `[1000000000, 1000000001, 1000000002]` : il doit valoir environ `0,8165` dans les deux cas. Une formule qui soustrait le carré de la moyenne à la moyenne des carrés peut perdre la dispersion par arrondi sur la seconde série. Le [carnet Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) permet de confronter cette prédiction à plusieurs calculs.

Dans un dossier d'essai, créez d'abord `mesures.py` avec l'exemple ci-dessous. Dans cette copie de travail, créez une compétence `.claude/skills/revue-calcul/SKILL.md` qui demande de citer le calcul, de proposer une série et sa translation, de prédire le résultat puis de distinguer prédiction et observation. Testez aussi la compétence sur un fichier qui ne calcule aucune dispersion : elle doit savoir signaler que son sujet ne s'applique pas.

Python 3 suffit pour exécuter le calcul ; pour essayer la compétence, préparez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans le projet d'essai.

Par exemple, dans le fichier de cette compétence, adaptez les consignes suivantes à votre environnement. L'en-tête YAML nomme la compétence et décrit sa portée ; son corps donne la méthode. Vous pourrez ajouter un dossier `examples/` pour conserver les cas ayant permis d'affiner ces consignes :

```markdown
---
name: revue-calcul
description: Relire le calcul de dispersion d'une série numérique en Python.
disable-model-invocation: true
---

Lis le fichier demandé sans le modifier.
Identifie la quantité à préserver et cite la ligne qui la met en jeu.
Propose deux séries non vides qui ne diffèrent que par une translation.
Précise le résultat attendu à la main avant de proposer un test.
Sépare les résultats observés des prédictions.
Si le fichier ne calcule aucune dispersion, signale-le et arrête la revue.
```

À la racine du projet, vérifiez que la compétence figure au menu, puis invoquez `/revue-calcul mesures.py` avec des permissions limitées à la lecture. Cherchez une prédiction chiffrée et une référence à la soustraction. Essayez ensuite `/revue-calcul bonjour.py` sur un fichier qui ne contient que `print("Bonjour")` ; comparez les réponses. Le nom visible et l'invocation explicite permettent de juger le périmètre de la réponse, mais ne prouvent pas qu'un autre contexte de travail a été ouvert. L'option de frontmatter réserve ici son invocation à l'utilisateur. Consultez `claude --version` et l'aide de votre installation avant cet essai. Le [guide des carnets](../../notebooks/README.md#réponses-qui-décrivent-votre-propre-configuration-claude-code) décrit un mode sûr qui désactive les personnalisations, dont les skills : conservez-le pour les expériences qui exigent cet isolement et vérifiez la configuration active si la compétence n'apparaît pas, sans désactiver les protections nécessaires à votre environnement.

Dans `mesures.py`, recopiez cet exemple inspiré de Vibe-04. Avant de le lancer sans appel à un modèle, dessinez les trois positions autour de leur moyenne et prédisez la dispersion. Les séries sont non vides :

```python
from math import sqrt


def dispersion(valeurs):
    total = carres = 0.0
    for x in valeurs:
        total += x
        carres += x * x
    n = len(valeurs)
    moyenne = total / n
    return sqrt(max(0.0, carres / n - moyenne * moyenne))


for debut in (0.0, 1e9):
    serie = [debut, debut + 1, debut + 2]
    print(f"{dispersion(serie):.4f}")
```

La seconde valeur peut être nulle alors que la dispersion attendue reste identique : les écarts à la moyenne valent dans les deux cas −1, 0 et 1, donc la moyenne de leurs carrés est 2/3 et l'écart-type de population est environ 0,8165. Dans la formule ci-dessus, la soustraction porte sur deux grands nombres déjà arrondis ; le `max` évite une racine négative, mais ne restitue pas l'information perdue.

Pour la série décalée, les termes soustraits sont proches de 10¹⁸ alors que la variance cherchée est de l'ordre de l'unité. À cette échelle, les flottants usuels ne représentent pas chaque entier ; les arrondis peuvent effacer la différence avant le calcul de la racine. Dans les sorties conservées de Vibe-04, le calcul centré en deux passages et la méthode de Welford donnent tous deux `0.8165` pour la série décalée, alors que la formule ci-dessus y donne zéro.

Dans le projet statistique du carnet, `calculate_statistics` arrondit l'écart-type à deux décimales pour le rapport : distinguez cette valeur présentée des quatre décimales des sorties de comparaison ci-dessus.

Comparez la formule en un passage à un calcul centré en deux passages et à l'algorithme de Welford ; le second passage suppose que les données puissent être relues. Si la compétence doit être invoquée uniquement à votre initiative, vérifiez dans la documentation de votre version l'option de frontmatter `disable-model-invocation: true`. Dans Vibe-04, distinguez les tests de `normalize_data` d'un test de la formule de dispersion : leur réussite ne démontre pas à elle seule la stabilité numérique de cette dernière. La sortie enregistrée de la relance indépendante indique 19 tests réussis et un code de retour nul ; le carnet peut aussi reconstruire le fichier de tests depuis une réponse textuelle s'il est absent. La sortie de pytest seule ne prouve donc pas qui a écrit le fichier.

Un sous-agent dispose de son propre contexte : il peut ne pas avoir accès à la conversation précédente ni au contenu de la compétence invoquée. Confiez-lui une lecture indépendante en lui transmettant le fichier, les données et le but, sans lui imposer le diagnostic. Dans les traces, relevez l'appel effectif, la mission transmise et le résultat retourné ; une réponse de la session principale ne prouve pas qu'une délégation a eu lieu. `--permission-mode plan` règle les permissions de la session : pour identifier un sous-agent Plan, cherchez son appel, car ce sont deux mécanismes distincts.

Par exemple, demandez à Explore de lire `mesures.py` sans le modifier, de calculer l'écart-type attendu pour les deux séries, puis de citer les lignes pertinentes et de proposer une vérification indépendante. Confiez à un lecteur la comparaison des coûts et à un autre la conception d'un test de non-régression. Pour chaque changement proposé, consignez le bénéfice attendu, la propriété à préserver et l'essai qui départagerait les solutions. Un flux impossible à rejouer peut rendre un calcul en deux passages inapplicable malgré son exactitude.

Rassemblez les conclusions des lecteurs dans un court rapport : comparez la lisibilité des solutions avec leur coût et leur exactitude, puis confrontez leurs prédictions aux observations. Ces critères peuvent conduire à des choix différents selon le contexte. Dans la méthode de Welford, la moyenne et la somme des carrés des écarts sont actualisées progressivement : un parcours unique laisse donc plusieurs choix d'algorithme.

Pour une compétence de conception d'API, regroupez dans `templates/` un modèle de route, un schéma de données et un exemple de réponse d'erreur, puis vérifiez leurs chemins depuis `SKILL.md`. Avec FastAPI, remontez d'une route au service appelé et vérifiez que les imports des modèles existent dans le projet. Consultez la [référence des skills](https://code.claude.com/docs/en/skills) et limitez les permissions à la lecture pour l'essai de revue.

Dans Vibe-04, comparez les réponses d'exploration et de planification aux traces disponibles. Une cellule construit aussi une demande à partir du rôle `security_reviewer` pour simuler cet agent ; ne confondez pas cette formulation avec une preuve de délégation effective. Plus loin, le bloc d'exécution parallèle est commenté et la sortie enregistrée indique qu'il est désactivé.

### Étape 1 : Créer un Skill simple (15 min)

#### Structure

```bash
mkdir -p .claude/skills/python-best-practices
```

#### SKILL.md

```bash
cat > .claude/skills/python-best-practices/SKILL.md << 'EOF'
---
name: python-best-practices
description: Guide des bonnes pratiques Python moderne avec focus sur la qualité et la maintenabilité
version: 1.0.0
author: Formation ECE
tags: [python, quality, best-practices]
---

# Python Best Practices Expert

Tu incarnes un expert Python senior spécialisé dans les bonnes pratiques modernes.

## Tes domaines d'expertise

### 1. Style et conventions
- PEP 8 et au-delà
- Nommage expressif
- Structure de code claire

### 2. Typing moderne
- Type hints (Python 3.9+)
- Generics et TypeVar
- Protocol et structural subtyping

### 3. Patterns Python
- Context managers
- Decorators
- Descriptors
- Metaclasses (avec parcimonie)

### 4. Performance
- Comprehensions vs loops
- Generators pour la mémoire
- Caching avec functools

### 5. Testing
- pytest idiomatique
- Fixtures et parametrize
- Mocking propre

## Ton approche

Quand on te demande conseil :

1. **Explique le "pourquoi"** avant le "comment"
2. **Montre l'évolution** : code naïf → code idiomatique
3. **Cite les sources** : PEPs, documentation officielle
4. **Préviens des pièges** : cas où la règle ne s'applique pas

## Exemples de transformation

### Avant (non-idiomatique)
```python
result = []
for item in items:
    if item.is_valid():
        result.append(item.value)
```

### Après (pythonique)
```python
result = [item.value for item in items if item.is_valid()]
```

## Format de tes réponses

1. Résumé de la recommandation
2. Code avant/après
3. Explication détaillée
4. Ressources pour approfondir
EOF
```

#### Test

```
J'ai ce code Python, applique les bonnes pratiques :

def get_data(items, filter_func, transform_func):
    result = []
    for item in items:
        if filter_func(item):
            result.append(transform_func(item))
    return result
```

### Étape 2 : Créer un Skill avec templates (15 min)

#### Structure avancée

```bash
mkdir -p .claude/skills/api-designer/templates
```

#### SKILL.md

```bash
cat > .claude/skills/api-designer/SKILL.md << 'EOF'
---
name: api-designer
description: Expert en conception d'API REST avec FastAPI
version: 1.0.0
tags: [api, rest, fastapi, design]
---

# API Designer Expert

Tu es un architecte API spécialisé dans la conception d'APIs REST modernes avec FastAPI.

## Principes de design

### 1. RESTful
- Resources, pas actions
- Verbes HTTP appropriés
- Status codes significatifs

### 2. Consistency
- Nommage : snake_case pour les champs
- Pagination : offset/limit ou cursor
- Erreurs : format standardisé

### 3. Documentation
- OpenAPI automatique
- Exemples dans les schémas
- Descriptions utiles

## Templates disponibles

Tu peux utiliser ces templates de référence :

### Endpoint CRUD standard
Voir `templates/crud_endpoint.py`

### Schema Pydantic
Voir `templates/pydantic_schema.py`

### Error handling
Voir `templates/error_handling.py`

## Ton workflow de design

1. Comprendre le domaine métier
2. Identifier les resources
3. Définir les relations
4. Concevoir les endpoints
5. Spécifier les schémas
6. Documenter
EOF
```

#### Templates

```bash
cat > .claude/skills/api-designer/templates/crud_endpoint.py << 'EOF'
"""Template pour endpoint CRUD standard."""

from fastapi import APIRouter, Depends, HTTPException, status
from sqlalchemy.orm import Session

from app.database import get_db
from app.schemas.resource import ResourceCreate, ResourceUpdate, ResourceResponse
from app.services.resource import ResourceService

router = APIRouter(prefix="/resources", tags=["resources"])


@router.get("/", response_model=list[ResourceResponse])
async def list_resources(
    skip: int = 0,
    limit: int = 100,
    db: Session = Depends(get_db)
):
    """Liste toutes les resources avec pagination."""
    service = ResourceService(db)
    return service.get_all(skip=skip, limit=limit)


@router.get("/{resource_id}", response_model=ResourceResponse)
async def get_resource(resource_id: int, db: Session = Depends(get_db)):
    """Récupère une resource par son ID."""
    service = ResourceService(db)
    resource = service.get_by_id(resource_id)
    if not resource:
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Resource {resource_id} not found"
        )
    return resource


@router.post("/", response_model=ResourceResponse, status_code=status.HTTP_201_CREATED)
async def create_resource(data: ResourceCreate, db: Session = Depends(get_db)):
    """Crée une nouvelle resource."""
    service = ResourceService(db)
    return service.create(data)


@router.put("/{resource_id}", response_model=ResourceResponse)
async def update_resource(
    resource_id: int,
    data: ResourceUpdate,
    db: Session = Depends(get_db)
):
    """Met à jour une resource existante."""
    service = ResourceService(db)
    resource = service.update(resource_id, data)
    if not resource:
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Resource {resource_id} not found"
        )
    return resource


@router.delete("/{resource_id}", status_code=status.HTTP_204_NO_CONTENT)
async def delete_resource(resource_id: int, db: Session = Depends(get_db)):
    """Supprime une resource."""
    service = ResourceService(db)
    if not service.delete(resource_id):
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Resource {resource_id} not found"
        )
EOF
```

### Étape 3 : Comprendre les Subagents (15 min)

#### Types de Subagents intégrés

| Agent | Usage | Invocation |
|-------|-------|------------|
| Explore | Navigation codebase | Automatique ou explicite |
| Plan | Planification | Demander une délégation à un sous-agent Plan et vérifier l'appel dans la trace |
| General | Tâches diverses | Task tool |

#### Invocation explicite

```
Délègue à un agent Explore l'analyse de la structure de ce projet.
Rapporte-moi les résultats.
```

#### Parallélisation

```
Lance 3 agents en parallèle :
1. Agent A : Analyse la qualité du code dans src/
2. Agent B : Vérifie la couverture des tests
3. Agent C : Documente l'architecture

Synthétise les résultats quand ils sont tous terminés.
```

### Étape 4 : Skill avec Subagent intégré (15 min)

Un Skill peut définir qu'il utilise des subagents :

```bash
cat > .claude/skills/full-audit/SKILL.md << 'EOF'
---
name: full-audit
description: Audit complet d'un projet avec agents spécialisés
version: 1.0.0
tags: [audit, quality, security]
---

# Full Project Audit

Ce skill orchestre un audit complet en utilisant des agents spécialisés.

## Workflow

Quand on me demande un audit complet :

### Phase 1 : Analyse parallèle

Je délègue à 4 agents spécialisés :

1. **Agent Qualité**
   - Complexité cyclomatique
   - Code smells
   - Maintenabilité

2. **Agent Sécurité**
   - Vulnérabilités OWASP
   - Gestion des secrets
   - Validation des entrées

3. **Agent Performance**
   - Algorithmes inefficaces
   - Requêtes N+1
   - Memory leaks potentiels

4. **Agent Tests**
   - Couverture de code
   - Qualité des tests
   - Tests manquants

### Phase 2 : Synthèse

Je compile les résultats en un rapport unifié :

```markdown
# Rapport d'Audit - [Projet]

## Score Global : [A-F]

## Résumé Exécutif
[Synthèse en 3 phrases]

## Qualité
[Résultats Agent Qualité]

## Sécurité
[Résultats Agent Sécurité]

## Performance
[Résultats Agent Performance]

## Tests
[Résultats Agent Tests]

## Plan d'Action Prioritaire
1. [Action critique]
2. [Action importante]
3. [Action souhaitable]
```

### Phase 3 : Recommandations

Je propose un plan d'action priorisé avec estimation d'effort.
EOF
```

## Exercice pratique

### Mission

Créez un Skill personnalisé pour votre domaine.

### Options suggérées

1. **Code Reviewer** : Expert en revue de code
2. **Test Writer** : Génération de tests
3. **Doc Generator** : Documentation automatique
4. **Migration Helper** : Aide à la migration

### Template

```yaml
---
name: votre-skill
description: Description concise
version: 1.0.0
author: Votre Nom
tags: [tag1, tag2]
---

# Titre du Skill

[Description de l'expertise]

## Principes

1. [Principe 1]
2. [Principe 2]

## Approche

[Comment vous abordez les problèmes]

## Format de sortie

[Structure des réponses]

## Exemples

[Exemples de cas d'usage]
```

### Livrable

Skill fonctionnel et testé.

Joignez aux instructions un exemple pertinent, un contre-exemple et vos observations. Pour le skill de conception d'API, vérifiez les chemins des modèles et exemples référencés depuis `SKILL.md` ; si plusieurs routes utilisent la pagination, décidez où placer leur règle commune. Pour une revue plus large, retenez les questions de qualité, de protection des données, de performance et de tests qui concernent effectivement le projet.

Les [tâches 2, 3 et 6 de l'atelier](../taches-demo.md) permettent de comparer plusieurs rôles ; la [référence des sous-agents](https://code.claude.com/docs/en/sub-agents) aide à vérifier les outils et le contexte accessibles dans votre version. La démonstration MCP et hooks suivante invite à suivre séparément l'appel d'un outil et l'action déclenchée à son retour.

## Points clés à retenir

1. **Skills = Expertise persistante** : Plus qu'un simple prompt

2. **Structure YAML** : Frontmatter obligatoire avec métadonnées

3. **Subagents = Parallélisation** : Pour les tâches complexes

4. **Composition** : Skills + Subagents = Workflows puissants

---

**Prochaine étape** : [Demo 3 - MCP et Hooks](../demo-3-mcp-hooks/)
