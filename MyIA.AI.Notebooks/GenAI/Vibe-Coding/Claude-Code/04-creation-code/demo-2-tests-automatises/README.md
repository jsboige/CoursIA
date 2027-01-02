# Demo 2 - Tests Automatisés

[← Génération de projet](../demo-1-generation-projet/README.md) · [Création de code](../README.md) · [Documentation →](../demo-3-documentation/README.md)

## Objectif

Apprendre à générer des tests complets et efficaces pour du code existant ou nouvellement créé.

## Durée estimée

**45 minutes**

Pour une première expérience, préparez une copie et suivez le cas des adresses jusqu'au premier échec. Pour tester un service, comparez la base temporaire au mock ; pour évaluer la suite produite, introduisez un défaut connu dans une copie et vérifiez quel test le révèle.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### Types de tests

| Type | Description | Scope |
|------|-------------|-------|
| Unitaire | Teste une fonction/méthode isolée | Fonction |
| Intégration | Teste plusieurs composants ensemble | Module |
| End-to-End | Teste le système complet | Application |

### Structure des tests avec pytest

```python
# test_module.py

import pytest
from src.module import fonction

class TestFonction:
    """Tests pour la fonction."""

    def test_cas_normal(self):
        """Test du comportement normal."""
        result = fonction(input_valide)
        assert result == expected

    def test_cas_limite(self):
        """Test des cas limites."""
        result = fonction(input_limite)
        assert result == expected

    def test_erreur(self):
        """Test de la gestion d'erreur."""
        with pytest.raises(ValueError):
            fonction(input_invalide)
```

## Étapes

Les invites visant `@src/services.py` sont des exemples à adapter à un service réellement présent dans votre projet : le projet d'exemple des adresses utilise `src/utils.py`. BookTracker est à construire avant ses tests. Les durées sont indicatives ; l'expérience détaillée et les approfondissements peuvent nécessiter davantage de temps.

### Étape 1 : Analyser le code à tester (5 min)

Avant de générer des tests, analysez le code :

```
@src/services.py Analyse ce code et liste :
1. Toutes les fonctions publiques à tester
2. Les dépendances externes à mocker
3. Les cas limites à couvrir
4. Les branches conditionnelles
```

#### Expérience : une couverture élevée ne suffit pas

Deux adresses vont servir de témoins : l'une contient deux arobases, l'autre se termine par un point. La ligne manquante du rapport vous guide d'abord vers la première ; gardez la seconde en réserve. Pour chaque proposition de l'assistant, distinguez le chemin effectivement suivi par le code de l'exigence et de la réponse attendue : ces deux lectures peuvent diverger même avec une suite verte.

Dans une copie du [projet d'exemple](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md), à la racine contenant `src/` et `tests/`, activez un environnement virtuel et installez `pytest` et `pytest-cov`, puis lancez `python -m pytest -q tests/ --cov=src.utils --cov-report=term-missing`. Les 13 tests fournis réussissent ; une mesure de référence compte 20 instructions, dont une non exécutée, soit 95 % de couverture. Repérez dans le rapport le `return False` après le découpage de l'adresse : une adresse sans arobase est rejetée avant ce point. Ajoutez un test refusant `a@b@c.d` pour exercer la branche qui rejette un nombre incorrect de morceaux, puis relancez la mesure : la référence passe à 14 tests réussis et 100 % des 20 instructions couvertes.

Dans l'environnement virtuel de la copie, installez les outils avec `python -m pip install pytest pytest-cov` avant la première mesure.

La tâche 4 des [exercices](../taches-demo.md) nomme un support `projet-a-tester` ; ce dossier n'a pas été trouvé dans cet atelier. Pour la présente expérience, utilisez la copie du projet d'exemple citée ci-dessus. La mesure porte sur `src.utils`, importé par les [tests fournis](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py). Pour étudier tout le paquet, utilisez `--cov=src` et indiquez cette portée dans votre compte rendu : les deux pourcentages ne portent pas sur le même ensemble de code.

Après chaque ajout de test, relancez la suite et comparez le rapport. Pour produire aussi un rapport navigable et vérifier le seuil de l'exercice, ajoutez `--cov-report=html --cov-fail-under=80`, puis ouvrez `htmlcov/index.html` : quelles lignes ou branches suggèrent encore un cas à examiner ? Livrez les tests, le rapport et une explication des cas encore fragiles ; le seuil atteint ne suffit pas à démontrer leur correction. Une fois l'API de recettes des [tâches](../taches-demo.md) construite, appliquez la même démarche à ses routes ; l'[atelier documentation](../demo-3-documentation/README.md) montre comment rendre un exemple vérifiable depuis une docstring.

Dans la copie, vous pouvez placer le premier test dans `tests/test_adresses.py` :

```python
from src.utils import validate_email


def test_deux_arobases():
    assert validate_email("a@b@c.d") is False
```

Choisissez ensuite, pour cet exercice, de refuser `a@b.`. Ajoutez au même fichier le test ci-dessous et conservez `a@b.c` comme témoin accepté :

```python
def test_suffixe_absent():
    assert validate_email("a@b.") is False
```

Cette règle concerne le format simplifié de l'exercice ; une adresse acceptée ne prouve pas l'existence d'une boîte aux lettres. Dans la mesure de référence, ce test échoue tandis que les 14 autres réussissent et que la couverture reste à 100 % : il révèle une condition absente même si toutes les lignes existantes sont couvertes. Une couverture de lignes ne garantit donc pas que toutes les exigences ont été testées.

Demandez ensuite à l'assistant d'expliquer les chemins suivis par les deux adresses refusées, de proposer un cas voisin qui doit rester accepté et une correction limitée à la règle du point final, puis de montrer le changement avant application. Conservez les assertions existantes et vérifiez par exemple que `a@b.c` reste accepté.

Dans le [carnet Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb), une relance indépendante des tests générés sur `normalize_data` affiche 19 réussites et un code de retour nul. Identifiez la fonction réellement testée avant de généraliser ce résultat à un autre calcul.

Pour le service BookTracker, si vous l'avez construit, isolez chaque essai dans une base SQLite temporaire. Testez le refus des notes `0` et `6`, comparez les champs du livre avant et après le refus, puis relisez-le depuis une autre session. Testez aussi les bornes acceptées `1` et `5`, et, pour une vérification de bout en bout, relisez la base depuis un second processus.

Si votre projet utilise SQLAlchemy, que `Base` regroupe ses modèles et que `BookService` reçoit une session, voici une fixture à adapter aux imports de votre implémentation dans `tests/conftest.py` :

```python
import pytest
from sqlalchemy import create_engine
from sqlalchemy.orm import Session

from booktracker.models import Base


@pytest.fixture
def db_session(tmp_path):
    engine = create_engine(f"sqlite:///{tmp_path / 'essai.sqlite'}")
    try:
        Base.metadata.create_all(engine)
        with Session(engine) as session:
            yield session
    finally:
        engine.dispose()
```

Chaque test dispose d'un répertoire distinct, même si le service appelle `commit()`. Adaptez les noms de modèles et de service au projet généré : BookTracker est un exercice, pas une bibliothèque fournie. Par exemple, si votre service expose les méthodes et exception ci-dessous, ce test compare cinq champs en mémoire puis dans une autre session :

```python
import pytest
from sqlalchemy.orm import Session

from booktracker.models import Book
from booktracker.services import BookService, InvalidRating


def etat(livre):
    return livre.is_read, livre.rating, livre.read_date, livre.notes, livre.updated_at


@pytest.mark.parametrize("note", [0, 6])
def test_refus_conserve_le_livre_a_lire(db_session, note):
    service = BookService(db_session)
    livre = service.add_book("Le Phare", "Collectif", 120)
    identifiant = livre.id
    avant = etat(livre)

    with pytest.raises(InvalidRating):
        service.mark_as_read(identifiant, note)

    assert etat(livre) == avant
    with Session(db_session.get_bind()) as autre_session:
        copie = autre_session.get(Book, identifiant)
        assert copie is not None
        assert etat(copie) == avant
```

Une modification prématurée peut autrement passer inaperçue. Par exemple, inscrire la date avant de refuser la note laisse éventuellement le livre « à lire », mais la comparaison de `read_date` détecte ce changement. Pour le contrôle de bout en bout, démarrez la commande installée et relisez la même base depuis un second processus, dans le même dossier d'essai. La tâche 5 des [exercices](../taches-demo.md) propose également des tests d'intégration.

Une simulation de dépendance vérifie les appels, mais ne remplace pas ce contrôle de persistance. Dans un fichier de test séparé, cet exercice de notification indépendant transmet un titre à une dépendance fournie par le test : utilisez `Mock()` et `assert_called_once_with(...)` pour vérifier destinataire et contenu ; avec `Mock(side_effect=TimeoutError)`, vérifiez aussi le comportement choisi lorsque l'envoi échoue. Aucun message réel n'est nécessaire.

```python
from unittest.mock import Mock
import pytest


def notifier(envoyer, titre):
    envoyer("lecture@example.org", f"Livre terminé — {titre}")


def test_notification():
    envoyer = Mock()
    notifier(envoyer, "Le Phare")
    envoyer.assert_called_once_with("lecture@example.org", "Livre terminé — Le Phare")


def test_panne_visible():
    envoyer = Mock(side_effect=TimeoutError)
    with pytest.raises(TimeoutError):
        notifier(envoyer, "Le Phare")
```

Si le service doit réessayer après un délai dépassé, choisissez explicitement le nombre maximal d'envois et ajoutez une assertion sur ce nombre.

### Étape 2 : Générer des tests unitaires (15 min)

#### Demande de génération

```
@src/services.py Génère des tests unitaires complets avec pytest.

Pour chaque fonction, couvre :
- Cas normal (happy path)
- Cas limites (valeurs extrêmes, listes vides)
- Cas d'erreur (exceptions attendues)
- Différentes branches du code

Structure :
- Un fichier test par module source
- Classes de test groupées par fonctionnalité
- Nommage descriptif : test_<fonction>_<scenario>

Inclus :
- Fixtures pour les données de test
- Commentaires explicatifs
- Type hints
```

#### Exemple de résultat

```python
# tests/test_book_service.py

import pytest
from datetime import date
from src.services import BookService
from src.models import Book
from src.exceptions import BookNotFound, InvalidRating


@pytest.fixture
def service(db_session):
    """Service avec base de données de test."""
    return BookService(db_session)


@pytest.fixture
def sample_book(service):
    """Livre de test."""
    return service.add_book(
        title="1984",
        author="George Orwell",
        pages=328,
        genre="Dystopia"
    )


class TestAddBook:
    """Tests pour BookService.add_book"""

    def test_add_book_success(self, service):
        """Ajouter un livre avec des données valides."""
        book = service.add_book(
            title="Le Petit Prince",
            author="Saint-Exupéry",
            pages=96
        )

        assert book.id is not None
        assert book.title == "Le Petit Prince"
        assert book.is_read is False

    def test_add_book_with_genre(self, service):
        """Ajouter un livre avec genre optionnel."""
        book = service.add_book(
            title="Dune",
            author="Frank Herbert",
            pages=412,
            genre="Science-Fiction"
        )

        assert book.genre == "Science-Fiction"

    def test_add_book_empty_title_fails(self, service):
        """Titre vide doit lever une erreur."""
        with pytest.raises(ValueError, match="titre"):
            service.add_book(title="", author="Test", pages=100)


class TestMarkAsRead:
    """Tests pour BookService.mark_as_read"""

    def test_mark_as_read_success(self, service, sample_book):
        """Marquer un livre comme lu."""
        updated = service.mark_as_read(sample_book.id, rating=4)

        assert updated.is_read is True
        assert updated.rating == 4
        assert updated.read_date == date.today()

    def test_mark_as_read_invalid_rating(self, service, sample_book):
        """Note invalide (hors 1-5) doit lever une erreur."""
        with pytest.raises(InvalidRating):
            service.mark_as_read(sample_book.id, rating=6)

    def test_mark_as_read_book_not_found(self, service):
        """Livre inexistant doit lever une erreur."""
        with pytest.raises(BookNotFound):
            service.mark_as_read(book_id=99999, rating=3)
```

### Étape 3 : Ajouter des fixtures (10 min)

#### Fichier conftest.py

```
Génère un fichier conftest.py avec :

Fixtures de base :
- db_session : Session SQLAlchemy de test (rollback après chaque test)
- client : TestClient pour API (si applicable)
- sample_data : Données de test réutilisables

Fixtures spécifiques :
- Utilisateurs de test avec différents rôles
- Données représentatives du domaine

Configuration :
- Markers personnalisés (slow, integration)
- Hooks de setup/teardown
```

### Étape 4 : Tests avec mocking (10 min)

#### Mocker des dépendances

```
@src/services/email.py Cette fonction envoie des emails.
Génère des tests qui mockent l'envoi réel.

Le mock doit :
- Vérifier que send_email est appelé avec les bons arguments
- Simuler les cas de succès et d'échec
- Ne pas envoyer de vrais emails
```

#### Exemple avec mock

```python
from unittest.mock import Mock, patch

class TestEmailService:

    @patch('src.services.email.smtp_client')
    def test_send_welcome_email(self, mock_smtp):
        """Test d'envoi d'email de bienvenue."""
        mock_smtp.send.return_value = True

        service = EmailService()
        result = service.send_welcome("user@test.com", "John")

        assert result is True
        mock_smtp.send.assert_called_once_with(
            to="user@test.com",
            subject="Bienvenue John !",
            body=pytest.any(str)
        )

    @patch('src.services.email.smtp_client')
    def test_send_email_failure(self, mock_smtp):
        """Test de gestion d'erreur d'envoi."""
        mock_smtp.send.side_effect = ConnectionError("SMTP down")

        service = EmailService()

        with pytest.raises(EmailSendError):
            service.send_welcome("user@test.com", "John")
```

### Étape 5 : Vérifier la couverture (5 min)

```bash
# Installer pytest-cov
pip install pytest-cov

# Lancer les tests avec couverture
pytest --cov=src --cov-report=html --cov-report=term

# Ouvrir le rapport HTML
open htmlcov/index.html
```

Si la couverture est insuffisante :

```
La couverture de @src/services.py est de 65%.
Génère des tests supplémentaires pour atteindre 80%.
Focus sur les lignes non couvertes.
```

## Exercice pratique

### Mission

Atteignez 80% de couverture sur un module existant.

### Étapes

1. **Mesurer la couverture actuelle**
   ```bash
   pytest --cov=src --cov-report=term-missing
   ```

2. **Identifier les lacunes**
   ```
   Quelles lignes ne sont pas couvertes dans @src/services.py ?
   ```

3. **Générer les tests manquants**
   ```
   Génère des tests pour couvrir les lignes [X, Y, Z] de @src/services.py
   ```

4. **Valider**
   ```bash
   pytest --cov=src --cov-fail-under=80
   ```

   Ce seuil accepte exactement 80 % : pour le livrable ci-dessous, visez davantage et vérifiez aussi que tous les tests réussissent. Dans une copie, remplacez temporairement une borne inclusive par une borne stricte et repérez quel test détecte la modification ; rétablissez ensuite le code et comparez votre suite à celle proposée par l'assistant.

### Livrable

- Suite de tests complète
- Couverture > 80%
- Rapport de couverture HTML
- Pour les tâches 4 et 5, explication des cas qui restent fragiles malgré la couverture obtenue

## Bonnes pratiques

### Nommage des tests

```python
# Pattern : test_<fonction>_<scenario>_<resultat_attendu>

def test_add_book_with_valid_data_returns_book():
def test_add_book_with_empty_title_raises_error():
def test_list_books_when_empty_returns_empty_list():
```

### Organisation des tests

```
tests/
├── conftest.py           # Fixtures globales
├── factories.py          # Factories de données
├── unit/
│   ├── test_models.py
│   └── test_services.py
├── integration/
│   └── test_api.py
└── e2e/
    └── test_workflows.py
```

### AAA Pattern

```python
def test_example():
    # Arrange - Préparer les données
    input_data = {"key": "value"}

    # Act - Exécuter l'action
    result = function(input_data)

    # Assert - Vérifier le résultat
    assert result == expected
```

## Points clés à retenir

1. **Couverture ≠ Qualité** : 100% de couverture ne garantit pas des bons tests

2. **Testez les comportements** : Pas l'implémentation

3. **Isolez les tests** : Chaque test doit être indépendant

4. **Nommez clairement** : Le nom doit décrire le scénario

---

**Prochaine étape** : [Demo 3 - Documentation](../demo-3-documentation/)
