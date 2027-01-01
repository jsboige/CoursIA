# Demo 2 - Debug et Refactoring

[← Commits et revue](../demo-1-commit-review/README.md) · [Assistant développeur](../README.md) · [Analyse de code →](../demo-3-analyse-code/README.md)

## Objectif

Apprendre à utiliser Claude Code pour identifier, corriger des bugs et améliorer du code existant de manière sécurisée.

## Durée estimée

**50 minutes**

Pour mener l'enquête, ouvrez le programme fourni à côté de l'exercice. Avant de l'exécuter, préparez une copie sans données à conserver ; pour réorganiser le code, définissez d'abord ce que la sauvegarde doit préserver, puis essayez les variantes de l'atelier.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### Debug avec Claude Code

Claude Code peut vous aider à :
- Identifier la cause racine d'un bug
- Proposer des corrections
- Suggérer des tests pour éviter les régressions
- Expliquer pourquoi le bug se produit

### Refactoring assisté

Le refactoring avec Claude Code :
- Analyse le code existant
- Propose des améliorations structurées
- Applique des design patterns
- Maintient la compatibilité

## Étapes

### Étape 1 : Debug simple (15 min)

#### Le bug

Créez ce fichier avec un bug évident :

```python
# gestionnaire_stock.py

class GestionnaireStock:
    def __init__(self):
        self.produits = {}

    def ajouter_produit(self, nom, quantite, prix):
        if nom in self.produits:
            self.produits[nom]['quantite'] += quantite
        else:
            self.produits[nom] = {
                'quantite': quantite,
                'prix': prix
            }

    def retirer_produit(self, nom, quantite):
        if nom not in self.produits:
            return False
        self.produits[nom]['quantite'] -= quantite  # Bug: peut devenir négatif
        return True

    def valeur_totale(self):
        total = 0
        for produit in self.produits.values():
            total += produit['prix']  # Bug: oubli * quantite
        return total
```

#### Demandez l'analyse

```
@gestionnaire_stock.py Ce code a des bugs.
Quand je retire plus de produits que le stock, ça devient négatif.
Et la valeur totale semble incorrecte.
Identifie et corrige les bugs.
```

#### Observez

Claude va :
1. Identifier les deux bugs
2. Expliquer pourquoi ils se produisent
3. Proposer des corrections
4. Suggérer des améliorations

#### Enquête sur le projet fourni

Dans une copie de [`ressources/projet-buggy/app.py`](ressources/projet-buggy/app.py), créez deux objets `Task` sans préciser leurs étiquettes. Ajoutez `urgent` au premier : comparez leurs listes avec `is`, puis vérifiez que la seconde tâche a aussi reçu l'étiquette. Écrivez un test qui exige leur indépendance avant de corriger la valeur par défaut partagée. Décidez séparément si une liste fournie par l'appelant doit être copiée.

Gardez le programme d'origine comme témoin et copiez `app.py` dans un dossier vide : il utilise la bibliothèque standard de Python 3. Depuis ce dossier, `python app.py` affiche d'abord les deux listes identiques, puis les statistiques de deux tâches en attente, avant de rencontrer une erreur de sérialisation des dates. Le programme ouvre `tasks.json` en écriture dans le répertoire courant : ne lancez pas cet essai là où un fichier utile pourrait être écrasé. Pour l'étape assistée, ouvrez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans la copie.

Pour rendre le partage observable, exécutez cet extrait dans une session Python neuve, depuis le dossier contenant `app.py` :

```python
from app import Task

courses = Task("Courses")
revision = Task("Révision")
courses.add_tag("urgent")
print(courses.tags is revision.tags)
print(revision.tags)
```

Dans le code fourni, `DEFAULT_TAGS` existe avant les appels au constructeur ; `add_tag` utilise `append` pour modifier cette même liste sur place. Sur le code fourni, la première ligne affiche `True` et la seconde `['urgent']`. L'identité des listes révèle le partage ; leur simple égalité ne suffirait pas à le démontrer. Dans un fichier `test_app.py` de la copie, traduisez le comportement attendu :

```python
import unittest
from app import Task


class TestEtiquettes(unittest.TestCase):
    def test_deux_taches_independantes(self):
        premiere = Task("Courses")
        seconde = Task("Révision")
        premiere.add_tag("urgent")
        self.assertEqual(seconde.tags, [])
```

Lancez `python -m unittest -v test_app` : sur le code fourni, ce test échoue. Pour une demande assistée depuis la copie, comparez `@app.py` et `@test_app.py` : demandez quand la liste est créée, le plus petit correctif et, séparément, ce qui arrive à une liste fournie par l'appelant. Une correction possible consiste à utiliser `None` comme valeur par défaut et à créer une liste dans le constructeur. Après correction, testez également le cas où l'appelant transmet une liste puis la modifie : la tâche doit-elle conserver cette référence ou copier la liste ?

La sauvegarde est un autre défaut : le fichier est ouvert en écriture avant que `json.dump` ne rencontre les dates `datetime`. Un fichier peut donc exister tout en restant illisible ; une représentation possible est une chaîne ISO 8601, à condition de définir aussi sa conversion à la lecture et le traitement d'une date d'achèvement absente. Travaillez dans un dossier vide, sans `tasks.json` utile. Choisissez une représentation des dates et vérifiez aussi le chargement : le code fourni recrée la date de création, ne restaure ni l'identifiant ni la date d'achèvement, et ne met pas à jour `next_id`. Dans un gestionnaire neuf, chargez une tâche terminée avec un identifiant et des dates connus, comparez les champs et ajoutez une tâche pour contrôler le prochain identifiant. Décidez si le chargement remplace ou fusionne les tâches et comment préserver la dernière sauvegarde valide si l'écriture échoue.

Pour tester la lecture indépendamment de l'écriture défectueuse, préparez à la main un JSON valide avec une tâche terminée, un identifiant connu et deux dates distinctes. Le chargement fourni recopie déjà `completed` : vérifiez ce comportement à conserver en même temps que les champs perdus. Après avoir protégé les comportements choisis par des tests, envisagez d'extraire la conversion JSON du gestionnaire : les mêmes tests doivent réussir avant et après cette réorganisation.

Formalisez aussi les comportements attendus pour une statistique sans tâche, la suppression d'un identifiant absent, la lecture d'un fichier manquant et la recherche d'une étiquette avec une casse différente. Le programme actuel lève respectivement `ZeroDivisionError`, `ValueError` et `FileNotFoundError` pour les trois premiers cas ; le filtrage distingue `Urgent` de `urgent`.

Précisez si une statistique sans tâche doit valoir zéro ou rester indéfinie, et distinguez un premier démarrage d'un fichier attendu mais introuvable. Pour un identifiant absent, `get_task` retourne `None` avant que `remove_task` ne lève `ValueError`. Dans `Task.to_dict`, les dates restent des objets `datetime` : l'encodeur JSON par défaut ne les convertit pas automatiquement.

Décidez aussi du résultat attendu si la même suppression est demandée une seconde fois. Après chaque correction, rejouez les tests et relisez le diff avant de poursuivre.

Transférez ensuite la démarche à d'autres domaines : avec trois unités à cinq euros, prévoyez la valeur du stock, puis tentez d'en retirer quatre et définissez l'état qui doit rester inchangé en cas de refus. Pour des commandes de création, modification et suppression d'une fiche, déterminez quelles données conserver pour annuler chaque opération, notamment pour reconstruire une fiche supprimée. Dans l'historique, rendez chaque correction et chaque refactorisation identifiables séparément.

### Étape 2 : Debug complexe (15 min)

#### Le bug subtil

```python
# cache.py

class Cache:
    def __init__(self, max_size=100):
        self.max_size = max_size
        self.data = {}
        self.access_order = []

    def get(self, key):
        if key in self.data:
            # Mettre à jour l'ordre d'accès
            self.access_order.remove(key)
            self.access_order.append(key)
            return self.data[key]
        return None

    def set(self, key, value):
        if key in self.data:
            self.data[key] = value
            return

        # Éviction si cache plein
        if len(self.data) >= self.max_size:
            oldest = self.access_order.pop(0)
            del self.data[oldest]

        self.data[key] = value
        self.access_order.append(key)

    def clear(self):
        self.data = {}
        # Bug: access_order n'est pas vidé !
```

#### Demandez une analyse approfondie

```
@cache.py Ce cache LRU a un comportement étrange après un clear().
Analyse le code et trouve le bug.
Propose aussi des améliorations pour le rendre plus robuste.
```

Pour vérifier l'hypothèse, remplissez un petit cache, videz-le, ajoutez de nouvelles clés puis provoquez une éviction. Comparez les clés encore présentes à l'ordre d'accès : une ancienne clé ne doit plus intervenir après `clear()`. Écrivez un test de cette séquence avant la correction.

### Étape 3 : Refactoring basique (10 min)

#### Code à refactorer

```python
# user_service.py

def handle_user_request(request_type, data):
    if request_type == 'create':
        if not data.get('email'):
            return {'error': 'Email requis'}
        if not data.get('password'):
            return {'error': 'Mot de passe requis'}
        if len(data['password']) < 8:
            return {'error': 'Mot de passe trop court'}

        import hashlib
        hashed = hashlib.sha256(data['password'].encode()).hexdigest()

        # Simulation DB
        print(f"Creating user: {data['email']}")
        return {'success': True, 'id': 123}

    elif request_type == 'update':
        if not data.get('id'):
            return {'error': 'ID requis'}
        print(f"Updating user: {data['id']}")
        return {'success': True}

    elif request_type == 'delete':
        if not data.get('id'):
            return {'error': 'ID requis'}
        print(f"Deleting user: {data['id']}")
        return {'success': True}

    else:
        return {'error': 'Type de requête inconnu'}
```

#### Demandez le refactoring

```
@user_service.py Refactore ce code en appliquant :
1. Le principe de responsabilité unique
2. Des classes séparées pour chaque opération
3. Une meilleure gestion des erreurs avec des exceptions
4. Un pattern qui facilite l'ajout de nouvelles opérations
```

### Étape 4 : Refactoring avec pattern (10 min)

#### Demande spécifique

```
Applique le pattern Command au code refactoré pour :
- Encapsuler chaque opération
- Permettre l'annulation (undo)
- Faciliter le logging
```

#### Résultat attendu

```python
from abc import ABC, abstractmethod

class UserCommand(ABC):
    @abstractmethod
    def execute(self) -> dict:
        pass

    @abstractmethod
    def undo(self) -> dict:
        pass

class CreateUserCommand(UserCommand):
    def __init__(self, data: dict):
        self.data = data
        self.created_id = None

    def execute(self) -> dict:
        # Validation et création
        ...

    def undo(self) -> dict:
        # Suppression de l'utilisateur créé
        ...
```

## Exercice pratique

### Mission

Corrigez et refactorez un module complet.

### Code fourni

Utilisez le fichier dans `ressources/projet-buggy/app.py`.

### Étapes

1. **Identifier les bugs**
   ```
   @app.py Liste tous les bugs et problèmes de ce code.
   ```

2. **Corriger les bugs** (un par un)
   ```
   Corrige le bug de [description]. Montre-moi le diff.
   ```

3. **Ajouter des tests** pour chaque correction

4. **Refactorer** le code corrigé
   ```
   Maintenant que les bugs sont corrigés, refactore le code
   pour améliorer sa maintenabilité.
   ```

5. **Review finale**
   ```
   /review
   ```

### Livrables

- Code corrigé
- Tests unitaires
- Code refactoré
- Historique Git propre

## Bonnes pratiques

### Pour le debug

1. **Reproduire d'abord**
   - Comprendre quand le bug se produit
   - Avoir un cas de test qui échoue

2. **Isoler**
   - Identifier le fichier/fonction concerné
   - Réduire le scope de l'analyse

3. **Corriger minimalement**
   - Ne pas profiter pour "améliorer" autre chose
   - Une correction = un changement

4. **Tester**
   - Test qui reproduit le bug
   - Test qui vérifie la correction
   - Tests de non-régression

### Pour le refactoring

1. **Tests d'abord**
   - Avoir des tests avant de refactorer
   - Ils valident que le comportement ne change pas

2. **Petites étapes**
   - Un changement à la fois
   - Commit après chaque étape qui passe les tests

3. **Patterns appropriés**
   - Ne pas sur-architecturer
   - Le pattern doit résoudre un problème réel

4. **Documenter**
   - Expliquer les choix architecturaux
   - Mettre à jour la documentation

## Ressources pour poursuivre

Le [tutoriel Python](https://docs.python.org/3/tutorial/controlflow.html) explique l'évaluation des arguments par défaut ; les références de [`json`](https://docs.python.org/3/library/json.html) et [`unittest`](https://docs.python.org/3/library/unittest.html) détaillent conversions et assertions. Les [tâches 3 à 6](../taches-demo.md) prolongent ces exercices, puis la [séance d'analyse](../demo-3-analyse-code/README.md) aide à classer les changements.

## Points clés à retenir

1. **Debug ≠ Refactoring** : Corrigez d'abord, améliorez ensuite

2. **Tests obligatoires** : Pas de refactoring sans filet de sécurité

3. **Petits pas** : Changements incrémentaux, validés à chaque étape

4. **Review systématique** : `/review` après chaque modification

---

**Prochaine étape** : [Demo 3 - Analyse de Code](../demo-3-analyse-code/)
