# Tests automatisés — Que manque-t-il à une suite verte ?

[← Génération de projet](../demo-1-generation-projet/README.md) · [Création de code](../README.md) · [Documentation →](../demo-3-documentation/README.md)

Une adresse comporte deux arobas. Une autre se termine par un point. Laquelle a le plus de chances de révéler un défaut dans une fonction de validation ? Si vous consultez le rapport de couverture du projet d’exemple, il vous conduira tout droit vers la première. Gardez la seconde en réserve.

Pendant **45 minutes**, vous allez confier à Claude Code une partie du travail de conception des tests. Vous pourrez contrôler chaque proposition en regardant le chemin que prend le programme et la réponse que vous attendez de lui. Ces deux lectures vont bientôt diverger.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première expérience**, préparez [la copie de travail](#installation--une-copie-du-projet) et suivez le [parcours](#parcours-principal--découverte) jusqu’au premier échec.
- **Pour tester un service**, partez de [la base temporaire](#approfondissements--isoler-les-effets) et comparez ce qu’une base réelle et un objet simulé permettent d’affirmer.
- **Pour évaluer des tests générés**, inversez la démarche et [introduisez un défaut connu](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape | Observation à produire | Ce qu'on y apprend |
|---|---|---|
| Lire le code · 5 min | Une règle et un exemple qui la met à l’épreuve | Distinguer une exigence d’un détail d’implémentation |
| Écrire des tests unitaires · 15 min | Deux adresses refusées pour des raisons différentes | Choisir une assertion capable de révéler un défaut |
| Installer une fixture · 10 min | Une bibliothèque vide au début de chaque test | Isoler les données malgré les écritures sur disque |
| Simuler un envoi · 10 min | Une tentative dont le destinataire et le contenu sont connus | Tester aussi la panne d’une dépendance |
| Lire le rapport · 5 min | Un résultat de test et un périmètre de mesure | Interpréter une couverture élevée |

### Suivre la ligne qui manque

Depuis la copie du projet, lancez la commande suivante. Répétez-la **après chaque ajout**.

```bash
python -m pytest -q tests/ --cov=src.utils --cov-report=term-missing --cov-report=html --cov-fail-under=80
```

Sur le [module fourni](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py), les 13 tests réussissent. La mesure porte sur 20 instructions de `src.utils`. Une seule n’a pas été exécutée, le `return False` qui suit le découpage de l’adresse lorsque le nombre de morceaux diffère de deux. Une chaîne sans arobas est rejetée plus tôt. Comment franchir ce premier filtre et obtenir trois morceaux ?

Créez `tests/test_adresses.py` dans votre copie.

```python
from src.utils import validate_email


def test_deux_arobases():
    assert validate_email("a@b@c.d") is False
```

Relancez la commande. Vous devriez lire 14 réussites et voir la couverture passer de 95 % à 100 %. Ouvrez `htmlcov/index.html` dans un navigateur. À quel endroit du rapport iriez-vous maintenant chercher une raison de poursuivre ?

### Écrire une exigence que le code ignore

Décidons pour cet exercice qu’une adresse dont le domaine se termine par un point doit être refusée. Ajoutez au même fichier cette seule fonction.

```python
def test_suffixe_absent():
    assert validate_email("a@b.") is False
```

Cette fois, **un test échoue, quatorze réussissent et la couverture reste à 100 %**. Le domaine contient bien un point, ce qui suffit à la fonction actuelle. Elle n’examine jamais ce qui suit. Aucune ligne manquante ne pouvait vous indiquer où trouver une condition qui n’avait jamais été écrite.

Demandez une proposition à Claude Code en précisant la règle que vous venez d’ajouter.

> Lis `src/utils.py` et les tests. Explique pourquoi les deux adresses suivent des chemins différents. Propose un cas voisin qui doit rester accepté et une correction limitée à la règle du point final. Conserve les assertions existantes et montre-moi le changement avant application.

Vérifiez par exemple que `a@b.c` reste accepté. L’exercice porte sur un format simplifié. Une adresse qui le respecte peut encore désigner une boîte inexistante.

## Installation — Une copie du projet

Utilisez une copie du [projet d’exemple de la découverte](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md). Placez-vous au niveau de `src/` et `tests/` dans cette copie, avec un environnement virtuel Python activé. Installez les outils de mesure.

```bash
python -m pip install pytest pytest-cov
```

Le sujet de la [tâche 4](../taches-demo.md) appelle son support `projet-a-tester`. Ce dossier manque dans l’atelier. Ici, `src.utils` désigne le module importé par [les tests disponibles](../../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/tests/test_utils.py). Pour évaluer tout le paquet, élargissez la mesure à `--cov=src` et indiquez cette portée dans votre compte rendu.

## Approfondissements — Isoler les effets

### Une vraie base pour le service de lecture

Revenez dans votre projet [BookTracker](../demo-1-generation-projet/README.md) si vous l’avez construit. Voici une fixture à placer dans `tests/conftest.py` si `Base` regroupe les modèles SQLAlchemy et si `BookService` reçoit une session. Adaptez les imports aux noms retenus.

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

Chaque invocation du test reçoit son propre répertoire, y compris si le service valide ses écritures avec `commit()`. Dans `tests/test_services.py`, préparez un livre, tentez la lecture et vérifiez ce qu’il reste après le refus.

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

Ce test d’intégration compare d’abord les champs de l’objet en mémoire, puis relit la fiche enregistrée depuis une autre session. Un service qui aurait inscrit la date avant de vérifier la note pourrait laisser le livre parmi les titres à lire et échouer tout de même à ce test. Ajoutez les deux bornes acceptées, 1 et 5. Pour aller de bout en bout, faites aussi démarrer la commande installée, puis relisez le livre depuis un second processus dans le même dossier d’essai.

### Une fausse messagerie pour vérifier un appel

Voici un exercice autonome. Placez-le dans un fichier de test séparé. Le programme transmet un titre à une dépendance que vous lui fournissez.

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

Aucun message ne part. Le premier test établit les arguments de l’appel. Le second précise que l’appelant est informé d’un délai dépassé. Si vous choisissez une nouvelle tentative automatique, il faudra préciser combien d’envois sont permis.

## Pour aller plus loin — Recherche

Dans une copie, remplacez une borne inclusive par une borne stricte. Quel test le signale ? Rétablissez le code, puis comparez votre suite à celle que propose l’assistant. Pour les [tâches 4 et 5](../taches-demo.md), livrez les tests, le rapport HTML et une explication des cas encore fragiles. Le seuil `--cov-fail-under=80` accepte exactement 80 %. Visez plus de 80 % pour le livrable et exigez aussi que chaque test réussisse.

## Ressources — Tous niveaux

- [Vibe-04, agents](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) montre une autre expérience sur `normalize_data`. La relance indépendante des tests générés affiche 19 réussites et un code de retour nul.
- [Tâches du module](../taches-demo.md) pour appliquer la même démarche aux routes de l’API de recettes une fois celle-ci construite.
- [Documentation](../demo-3-documentation/README.md) pour rendre un exemple vérifiable directement depuis la docstring.
