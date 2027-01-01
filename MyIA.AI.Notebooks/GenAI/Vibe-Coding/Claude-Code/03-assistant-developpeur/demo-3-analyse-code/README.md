# Demo 3 - Analyse de Code

[← Débogage et refactorisation](../demo-2-debug-refactor/README.md) · [Assistant développeur](../README.md) · [Création de code →](../../04-creation-code/README.md)

## Objectif

Apprendre à utiliser Claude Code pour évaluer la qualité du code, analyser les dépendances et justifier une priorité. Dans le gestionnaire de tâches fourni, la recherche est plus complexe que la sauvegarde, mais cette dernière peut laisser un fichier incomplet : quelle intervention choisir en premier ?

## Durée estimée

**40 minutes**

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### Métriques de qualité

Claude Code peut analyser :

| Métrique | Description |
|----------|-------------|
| Complexité cyclomatique | Nombre de chemins d'exécution |
| Couplage | Dépendances entre modules |
| Cohésion | Unité fonctionnelle d'un module |
| Couverture des tests | Lignes ou branches exécutées par une suite donnée |
| Documentation | Contrats et comportements expliqués |

### Types d'analyse

- **Statique** : Analyse du code sans l'exécuter
- **Dépendances** : Relations entre modules
- **Qualité** : Code smells, anti-patterns
- **Sécurité** : Vulnérabilités potentielles

## Étapes

Les invites visant `@src/` ci-dessous sont des exemples pour un autre projet disposant de ce répertoire. Pour le gestionnaire fourni, utilisez la copie de `@app.py` décrite à l'étape 1 et adaptez les questions à ce fichier. Le graphe multi-modules de l'étape 2 est lui aussi fictif. Les durées sont indicatives : le relevé concret peut demander une séance supplémentaire.

### Étape 1 : Analyse de complexité (10 min)

#### Demander une analyse de complexité

```
Analyse la complexité de @src/ :
- Identifie les fonctions avec une complexité cyclomatique > 10
- Liste les fichiers avec le plus de lignes de code
- Trouve les fonctions avec trop de paramètres (> 5)
```

#### Interpréter les résultats

| Complexité | Évaluation |
|------------|------------|
| 1-10 | Simple, facile à tester |
| 11-20 | Modérée, attention requise |
| 21-50 | Élevée, passage à examiner |
| > 50 | Très élevée, passage à examiner |

Le guide initial associait la plage 21–50 à un « refactoring conseillé » et les valeurs supérieures à 50 à un « refactoring urgent ». Conservez ces formulations comme points de comparaison historiques : ces plages restent des repères indicatifs, non des preuves qu'une modification est urgente. Confrontez-les aux conséquences et aux tests.

#### Relier la mesure à un risque observable

Pour lire le programme, commencez par ses responsabilités ; pour vérifier les chiffres d'un rapport, reproduisez le relevé ci-dessous sur une copie. En revue collective, confrontez ensuite deux ordres de priorité et les conséquences qui les justifient.

Python 3 suffit pour cette mesure avec `ast`. Placez `app.py` et le relevé ci-dessous, nommé `releve.py`, dans un répertoire neuf sans fichier `tasks.json` à conserver. Pour une lecture assistée, ouvrez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans ce dossier.

Examinez le [gestionnaire de tâches fourni](../demo-2-debug-refactor/ressources/projet-buggy/app.py) sans l'exécuter : `Task` porte les champs et `TaskManager` gère notamment la collection et la sauvegarde. Un relevé avec le module standard `ast` peut compter les méthodes définies directement dans chaque classe, mais il faut préciser cette convention ; ce nombre ne mesure pas à lui seul la qualité du programme.

Repérez aussi comment `main` crée deux tâches et demande leur sauvegarde. Le gestionnaire attribue les identifiants, filtre, recherche et calcule des statistiques : ces responsabilités ont-elles les mêmes raisons de changer ? Deux tâches peuvent par ailleurs partager une liste d'étiquettes sans appel direct entre elles.

Avec cette convention, en incluant les constructeurs et sans compter les méthodes héritées, on relève quatre méthodes dans `Task` et onze dans `TaskManager`. Reproduisez le comptage sur la version étudiée avant de comparer ces nombres à un seuil. Depuis le dossier contenant `app.py`, ce relevé lit le fichier sans exécuter son programme principal :

```python
import ast
from pathlib import Path

arbre = ast.parse(Path("app.py").read_text(encoding="utf-8"))
for classe in (noeud for noeud in arbre.body if isinstance(noeud, ast.ClassDef)):
    methodes = [noeud.name for noeud in classe.body if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))]
    print(classe.name, len(methodes), methodes)
```

Examinez les noms relevés et classez les méthodes par responsabilité : quelles responsabilités se cachent derrière les deux nombres ?

Pour `search_tasks`, relevez la boucle, le test et le `or` avant de comparer les scores d'outils différents. La recherche distingue les majuscules des minuscules : décidez de la règle souhaitée et testez deux graphies. Classez également les méthodes par responsabilité : lesquelles devraient changer si le format JSON était remplacé ?

Comparez ensuite le graphe des imports au trajet des données : `json` et `datetime` viennent de la bibliothèque standard, tandis que `Task.to_dict` transmet des dates à `TaskManager.save_to_file`, qui les envoie à `json.dump`. Une méthode courte peut présenter un risque important : l'écriture du fichier commence avant que la sérialisation des dates échoue. Pour tester ce scénario, utilisez une copie dans un dossier vide ; ne manipulez pas une sauvegarde utile.

Le schéma suivant représente l'écriture **tentée**, pas la preuve d'un fichier valide :

```mermaid
flowchart LR
    A["main"] --> B["TaskManager.save_to_file"]
    B --> C["Task.to_dict"]
    C -->|dates et autres champs| D["Dictionnaires"]
    D --> E["json.dump"]
    E --> F["tasks.json"]
```

Relisez le fichier produit pour déterminer si la sauvegarde a abouti. Si vous avez corrigé le projet pendant la séance précédente, comparez votre copie à l'original avant de reprendre ce diagnostic.

Un seuil de complexité aide à choisir une zone à relire, sans prouver qu'elle doit être refactorisée en priorité. Le comptage des expressions booléennes dépend de l'outil : indiquez sa version et ses options. Un graphe d'imports statique peut manquer un chargement dynamique ou une dépendance au format des données ; une ligne exécutée ne prouve pas que sa valeur a été vérifiée.

Pour étudier le couplage, confrontez aussi les appels et les objets partagés au graphe des imports. Pour la couverture, indiquez la suite exécutée, son périmètre et si la mesure porte sur les lignes ou les branches. La [référence de `ast`](https://docs.python.org/3/library/ast.html) décrit les nœuds utilisés par le relevé.

Dans la copie, vous pouvez demander : « Analyse @app.py sans le modifier. Pour chaque constat, cite la méthode et la ligne, distingue l'effet observé du risque supposé et propose un essai qui pourrait te donner tort. Pour chaque chiffre, donne la méthode de calcul ou marque la mesure comme indisponible. » Dans le rapport, associez chaque constat à sa conséquence et à un essai ; si vous attribuez une note globale, par exemple de A à F, publiez le barème et expliquez le traitement des données manquantes.

Examinez aussi les contrats documentés de suppression, de chargement et de recherche : une méthode commentée peut laisser indéterminé le sort des données en cas d'erreur. Avant toute extraction, identifiez la difficulté précise à résoudre, par exemple une répétition, un nom ambigu ou un groupe de paramètres récurrent.

Pour le `quality-report.md` de la [tâche 7](../taches-demo.md), commencez par une décision justifiée, indiquez la version du fichier analysé, les mesures reproductibles, le graphe et les limites des mesures. Comparez notamment le risque de sauvegarde interrompue au filtrage de deux tâches partageant une étiquette. Après correction, provoquez une erreur de conversion sur une copie et vérifiez que la sauvegarde précédente reste lisible ; ajoutez une étiquette à une seule tâche et contrôlez les deux résultats du filtrage. Prévoyez d'abord deux semaines pour protéger les comportements par des tests, puis une période de réorganisation dont l'intérêt est mesurable. Votre priorité changerait-elle si les tâches étaient jetables et les filtres utilisés en permanence ?

Pour commencer le rapport, essayez de formuler la décision et sa justification en deux phrases ; le reste du document permettra au lecteur de contrôler les preuves.

Pour comparer appels et imports sur un second terrain, examinez le [programme de statistiques](../../notebooks/examples/sample_project/main.py). Le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) illustre séparément une proposition de message de commit et un contrôle automatisé de contenu.

### Étape 2 : Analyse des dépendances (10 min)

#### Cartographier les imports

```
Analyse les dépendances de @src/ et crée :
1. Un graphe des imports entre modules (format Mermaid)
2. La liste des dépendances circulaires s'il y en a
3. Les modules les plus couplés
```

#### Exemple de sortie

```mermaid
graph TD
    A[main.py] --> B[services/user.py]
    A --> C[services/auth.py]
    B --> D[models/user.py]
    C --> D
    C --> E[utils/crypto.py]
    B --> C
```

### Étape 3 : Détection de code smells (10 min)

#### Demander une analyse de code smells

```
Analyse @src/ et identifie les code smells :
- Fonctions trop longues (> 50 lignes)
- Classes avec trop de responsabilités
- Code dupliqué
- Dead code (code non utilisé)
- Magic numbers et strings
- Mauvais nommage
```

#### Code smells courants

Ces exemples signalent des pistes à examiner, pas des corrections systématiques ; justifiez chaque changement par une difficulté observée.

| Smell | Description | Solution |
|-------|-------------|----------|
| Long Method | Fonction > 50 lignes | Extraire en sous-fonctions |
| Large Class | Classe > 500 lignes | Diviser en classes |
| Feature Envy | Méthode utilise plus une autre classe | Déplacer la méthode |
| Data Clumps | Groupes de données répétés | Créer une classe |
| Primitive Obsession | Utilisation excessive de primitifs | Value Objects |

### Étape 4 : Rapport de qualité (10 min)

#### Générer un rapport complet

```
Génère un rapport de qualité complet pour @src/ incluant :

1. Score global facultatif (A à F), accompagné du barème et du traitement des données manquantes
2. Métriques clés, leur méthode et leurs limites
3. Top 5 des problèmes prioritaires
4. Recommandations d'amélioration
5. Plan d'action suggéré

Format : Markdown avec tableaux et graphiques Mermaid
```

## Exercice pratique

### Mission

Réalisez un audit de qualité complet sur un projet.

### Étapes

1. **Analyse initiale**
   ```
   Donne-moi une vue d'ensemble de la qualité de ce projet.
   ```

2. **Analyse détaillée par aspect**
   ```
   Analyse détaillée de la complexité
   ```
   ```
   Analyse détaillée des dépendances
   ```
   ```
   Analyse détaillée de la sécurité
   ```

3. **Identification des priorités**
   ```
   Parmi tous les problèmes identifiés, lesquels sont prioritaires
   et pourquoi ?
   ```

4. **Plan d'action**
   ```
   Crée un plan d'action avec des sprints de 2 semaines pour
   améliorer la qualité du code.
   ```

Pour le premier sprint, choisissez les comportements à protéger et les tests associés ; pour le second, proposez une réorganisation dont l'intérêt pourra être mesuré.

### Livrable

Fichier `quality-report.md` avec :
- Score global facultatif, avec barème et traitement des données manquantes
- Analyse par catégorie
- Problèmes prioritaires
- Plan d'action

## Template de rapport

Les cibles sont à définir pour le projet et sa méthode de mesure, pas à supposer universelles. Une mesure indisponible reste indiquée comme telle. Le modèle initial proposait les repères suivants : complexité moyenne inférieure à 10, couverture de tests supérieure à 80 %, documentation supérieure à 70 % et aucune dépendance circulaire. Ce sont des exemples à justifier, non des garanties de qualité. Il demandait aussi un score global de A à F ; il reste utilisable si son barème et les données manquantes sont explicités.

````markdown
# Rapport de Qualité - [Projet]

## Score global facultatif : [A-F, barème et traitement des données manquantes]

## Résumé Exécutif
[2-3 phrases sur l'état général]

## Métriques

| Métrique | Valeur | Cible | Statut |
|----------|--------|-------|--------|
| Complexité moyenne | [valeur et méthode] | [cible justifiée] | [constat] |
| Couverture tests | [valeur, suite et périmètre] | [cible justifiée] | [constat] |
| Documentation | [méthode et constat] | [objectif justifié] | [constat] |
| Dépendances circulaires | [valeur et périmètre] | [objectif justifié] | [constat] |

## Graphe des Dépendances

```mermaid
[Diagramme]
```

## Problèmes Identifiés

### Critiques (à traiter immédiatement)
1. [Problème] - [Fichier:ligne]

### Importants (à traiter cette semaine)
1. [Problème] - [Fichier:ligne]

### Mineurs (à planifier)
1. [Problème] - [Fichier:ligne]

## Plan d'Action

### Sprint 1 (Semaine 1-2)
- [ ] Action 1
- [ ] Action 2

### Sprint 2 (Semaine 3-4)
- [ ] Action 3
- [ ] Action 4

## Recommandations Long Terme
- [Recommandation 1]
- [Recommandation 2]
````

## Bonnes pratiques

### Fréquence d'analyse

| Type | Fréquence |
|------|-----------|
| Analyse rapide | Chaque PR |
| Analyse complète | Hebdomadaire |
| Audit approfondi | Mensuel |

### Métriques à suivre

- Évolution de la complexité
- Couverture de tests
- Nombre de code smells
- Dette technique estimée

## Points clés à retenir

1. **Analyse régulière** : Intégrez l'analyse dans votre workflow

2. **Priorisez** : Tout ne peut pas être corrigé en même temps

3. **Mesurez** : Suivez l'évolution des métriques

4. **Automatisez** : Utilisez des hooks pour les analyses automatiques

---

**Prochaine étape** : [Atelier 04 - Création de Code](../../04-creation-code/)
