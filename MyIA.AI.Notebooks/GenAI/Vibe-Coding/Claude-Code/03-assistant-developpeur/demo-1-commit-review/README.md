# Demo 1 - Commits et Reviews

[← Assistant développeur](../README.md) · [Exercices](../taches-demo.md) · [Débogage et refactorisation →](../demo-2-debug-refactor/README.md)

## Objectif

Maîtriser le workflow Git avec les commandes `/commit` et `/review` de Claude Code pour maintenir un historique propre et du code de qualité.

## Durée estimée

**45 minutes**

Pour découvrir Git, préparez le dépôt d'essai et suivez le parcours dans l'ordre. Pour pratiquer la revue, prédisez d'abord les résultats ordinaires et les cas limites ; pour préparer une contribution, essayez ensuite le découpage en commits sur le module de tâches.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### La commande /commit

Si `/commit` figure dans `/help` de votre installation, lisez sa description avant de l'utiliser. Selon la commande disponible et ses permissions, elle peut proposer un message et effectuer des opérations Git : vérifiez la portée et l'index avant de l'autoriser. Pour travailler uniquement le message, demandez une proposition sans exécution de Git.

### La commande /review

Si `/review` ou une commande de revue figure dans `/help`, vérifiez sa portée dans votre installation. Une revue peut signaler des bugs potentiels, des problèmes de style ou des incohérences, mais ne garantit pas de les trouver tous. Pour limiter l'exercice, demandez explicitement une lecture sans modification des changements visés.

## Étapes

### Étape 1 : Préparer un projet Git (5 min)

Choisissez un dossier neuf, séparé de vos projets en cours. Prévoyez Git, une identité de commit configurée et Python 3 ; pour la partie assistée, consultez le [guide d'installation de Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md).

```bash
# Créer un nouveau projet
mkdir mon-projet-git
cd mon-projet-git
git init

# Créer un premier fichier
echo "# Mon Projet" > README.md
git add README.md
git commit -m "Initial commit"
```

### Étape 2 : Premier /commit (10 min)

1. Créez un fichier Python :
   ```python
   # calculatrice.py
   def additionner(a: float, b: float) -> float:
       """Additionne deux nombres."""
       return a + b

   def soustraire(a: float, b: float) -> float:
       """Soustrait b de a."""
       return a - b
   ```

2. Lancez Claude Code :
   ```bash
   claude
   ```

3. Si `/commit` est disponible et que sa portée vous convient après lecture de `/help`, utilisez-le dans le dépôt d'essai :
   ```
   /commit
   ```

4. Observez les fichiers effectivement retenus, le message proposé et les éventuelles demandes d'autorisation ; ces comportements dépendent de la commande et des permissions actives.

5. Examinez le message et le périmètre avant toute validation.

#### Vérifier le périmètre réellement proposé

Dans le dépôt d'essai, un nouveau fichier apparaît dans `git status --short` avec `??`, mais son contenu n'apparaît pas encore dans `git diff`. Après `git add -- calculatrice.py`, lisez `git diff --cached` : il montre la version indexée. Si vous modifiez ensuite le fichier, comparez cette version à `git diff`, qui montre les changements non indexés.

Un `git diff` vide peut aussi signifier que toutes les modifications sont déjà indexées : comparez alors `git diff --cached` avant de conclure que le prochain commit sera vide. Choisissez les lignes que le lecteur doit examiner et les tests correspondant aux changements retenus ; chaque étape de l'historique doit raconter une décision.

Si deux intentions se mêlent dans un fichier déjà suivi, `git add -p -- calculatrice.py` permet d'examiner les fragments avant de les indexer. Par exemple, examinez séparément la gestion d'un diviseur nul et l'ajout d'une fonction de puissance. Des changements voisins peuvent toutefois être présentés dans un même bloc : vérifiez que la sélection reste cohérente et testable.

Vérifiez aussi `additionner(2, 3)` et `soustraire(3, 2)`. Si le fichier a changé après son ajout, choisissez la version à retenir et indexez-la à nouveau si nécessaire.

Dans cet exercice, gardez le travail Git local. Une demande à un modèle peut transmettre du contenu à un service : utilisez des exemples fictifs et relisez les différences avant de les partager. L'absence d'alerte ne garantit pas la confidentialité du reste du fichier.

Dans le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb), un contrôle pédagogique repère dans son exemple une possible clé API et un import générique. Il cherche des motifs textuels limités : son résultat ne prouve ni l'absence d'autres secrets ni son branchement à une session réelle.

Avant tout commit, relisez `git diff --cached` et lancez `git diff --cached --check`. Ce contrôle signale notamment certains problèmes d'espacement ou des marqueurs de conflit, pas les erreurs de calcul. Une proposition de message par l'assistant n'est pas non plus une preuve de commit : vérifiez l'historique avec `git log -1` et le contenu enregistré avec `git show -1`. Consultez `/help` pour les commandes disponibles et la portée de la revue dans votre installation ; pour travailler uniquement le message, demandez une proposition sans exécution de commande Git.

Dans le dépôt d'essai seulement, après avoir vérifié l'index et les tests, vous pouvez enregistrer vous-même les opérations de base avec `git commit -m "feat(calcul): ajouter les opérations de base"`, puis examiner le résumé des fichiers avec `git show --stat -1`. Ce résumé ne remplace pas la lecture du contenu avec `git show -1`.

La [référence des commandes](https://code.claude.com/docs/en/commands) complète l'aide de votre version : si `/commit` figure dans `/help`, lisez sa description avant de l'utiliser. Ne présumez pas qu'un alias est disponible dans toutes les installations.

Le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) montre une proposition de titre `fix(utils)` à partir d'une différence sur les données vides. La cellule affiche un message ; elle ne montre pas la création d'un commit.

### Étape 3 : Utiliser /review (15 min)

1. Ajoutez du code avec des problèmes subtils :
   ```python
   # Dans calculatrice.py, ajoutez :

   def diviser(a, b):
       return a / b  # Pas de gestion division par zéro

   def moyenne(nombres):
       return sum(nombres) / len(nombres)  # Pas de gestion liste vide

   API_KEY = "sk-secret-12345"  # Secret en dur !
   ```

   Avant la revue, prédisez les résultats de `diviser(6, 2)` et `moyenne([2, 4])` : les deux donnent 3. Essayez séparément `diviser(6, 0)` et `moyenne([])`. Python lève `ZeroDivisionError` dans les deux derniers cas : distinguez ce comportement du contrat que votre interface devrait annoncer. Choisissez une règle pour la liste vide et écrivez un test avant de demander une correction limitée.

   Examinez `git diff -- calculatrice.py`, puis demandez une revue sans modification : « Relis uniquement les changements non indexés de calculatrice.py. Propose un cas ordinaire et un cas limite par fonction. Ne modifie rien. » La chaîne illustrée ci-dessus est fictive : n'utilisez jamais de véritable clé et ne partagez pas de secret.

2. Si `/review` est disponible et que sa portée convient, demandez une revue :
   ```
   /review
   ```

3. Comparez les retours aux cas de division par zéro, de liste vide et à la chaîne fictive : la revue peut en manquer.

4. Demandez une correction limitée à la règle choisie pour la liste vide et à son test, puis exécutez ce test. Ne supposez pas que tous les autres points ont été corrigés.

5. Relisez la différence, sélectionnez les fichiers et tests retenus, puis vérifiez `git diff --cached` et `git diff --cached --check` avant tout commit. Une nouvelle revue peut aider, sans remplacer ces vérifications.

### Étape 4 : Workflow avancé (15 min)

#### Commits atomiques

Faites plusieurs changements distincts :

1. Ajoutez une fonction :
   ```python
   def puissance(base: float, exposant: float) -> float:
       """Calcule base^exposant."""
       return base ** exposant
   ```

2. Modifiez une fonction existante :
   ```python
   def diviser(a: float, b: float) -> float:
       """Divise a par b avec gestion d'erreur."""
       if b == 0:
           raise ValueError("Division par zéro impossible")
       return a / b
   ```

3. Demandez des commits séparés :
   ```
   Je veux créer deux commits distincts :
   1. L'ajout de la fonction puissance
   2. L'amélioration de la fonction diviser
   Aide-moi à faire ça.
   ```

#### Review d'une PR

Si votre installation propose une revue de PR, vérifiez dans `/help` la syntaxe et la portée disponibles avant de cibler une PR de test autorisée. Une commande comme `/review #42` n'est pas nécessairement disponible ni configurée partout ; inspectez les changements vous-même avant de partager une revue.

## Exercice pratique

### Mission

Créez un module complet avec un workflow Git professionnel.

### Étapes

1. **Créer le module de base**
   ```
   Crée un module Python pour gérer une liste de tâches (todo list)
   avec ajout, suppression et marquage comme fait.
   ```

2. **Review initiale**
   ```
   /review
   ```

3. **Corriger et améliorer**

4. **Commit initial**
   ```
   /commit
   ```

5. **Ajouter des fonctionnalités** (une par commit)
   - Filtrage par statut
   - Sauvegarde JSON
   - Recherche

6. **Review finale du module complet**

Associez des essais aux fonctionnalités ajoutées, puis relisez `git log --oneline` dans le dépôt d'essai. Choisissez une révision : son titre permet-il de prévoir le comportement et le test présents dans sa différence ?

### Livrables

- Module `todo.py` fonctionnel
- Historique Git avec 3-4 commits propres
- Chaque commit correspond à une fonctionnalité

## Bonnes pratiques

### Messages de commit

| Bon | Mauvais |
|-----|---------|
| `feat(auth): add password reset flow` | `update code` |
| `fix(api): handle timeout in requests` | `fix bug` |
| `refactor(db): extract query builder` | `refactoring` |

### Structure d'un bon message

```
type(scope): description courte (< 50 chars)

Corps optionnel avec plus de détails.
Expliquez le "pourquoi" pas le "quoi".

Références:
- Closes #123
- Related to #456
```

### Fréquence de review

- Avant chaque commit important
- Après un refactoring
- Avant une PR
- Quand vous avez un doute

## Points clés à retenir

1. **Review avant commit** : `/review` puis `/commit`

2. **Commits atomiques** : Un changement logique par commit

3. **Messages descriptifs** : Expliquez le "pourquoi"

4. **Pas de secrets** : Vérifiez vous-même les données avant toute transmission ; une revue peut en manquer.

Une revue automatique peut manquer une donnée sensible : l'absence d'alerte ne garantit pas que la différence soit partageable. Vérifiez le contenu avant toute transmission à un service.

Les références de [`git diff`](https://git-scm.com/docs/git-diff) et [`git add`](https://git-scm.com/docs/git-add), les [tâches 1 et 2 de l'atelier](../taches-demo.md) et le [guide de séance](docs/guide-agent.md) accompagnent la sélection et la revue des changements. La démonstration suivante propose notamment de relire un gestionnaire de tâches qui échoue pendant sa sauvegarde.

## Dépannage

### /commit ne détecte pas mes changements

- Vérifiez que vous êtes dans un repo Git : `git status`
- Vérifiez que les fichiers sont dans le working tree

### Le message proposé ne me convient pas

- Donnez des instructions : `/commit avec un message en français`
- Modifiez manuellement après la proposition

### /review est trop permissif

- Soyez explicite : `/review avec focus sur la sécurité`
- Demandez des critères spécifiques

---

**Prochaine étape** : [Demo 2 - Debug et Refactoring](../demo-2-debug-refactor/)
