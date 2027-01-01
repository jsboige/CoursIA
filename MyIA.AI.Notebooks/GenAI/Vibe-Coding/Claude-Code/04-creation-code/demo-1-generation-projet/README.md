# Demo 1 - Génération de Projet

[← Création de code](../README.md) · [Exercices](../taches-demo.md) · [Tests automatisés →](../demo-2-tests-automatises/README.md)

Un livre ajouté hier ne figure plus dans la liste aujourd'hui : le programme l'a-t-il oublié, ou la commande a-t-elle ouvert une autre bibliothèque ? Le scénario de persistance ci-dessous permet de départager ces hypothèses.

## Objectif

Apprendre à générer un projet complet et fonctionnel depuis une spécification textuelle.

## Durée estimée

**50 minutes**

Pour préparer votre première demande, écrivez d'abord le résultat attendu ; pour essayer le projet, installez votre version puis comparez les deux consultations de la bibliothèque. Pour concevoir une autre application, reprenez les questions de transposition à la fin de l'exercice.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture), puis passez aux [étapes](#étapes), à la [vérification de persistance](#vérifier-la-persistance-de-booktracker) ou à l'[exercice de transposition](#exercice-pratique).

## Concepts

### Principes de génération

1. **Spécification claire** : Plus vous êtes précis, meilleur est le résultat
2. **Génération incrémentale** : Structure → Modèles → Logique → Interface
3. **Validation continue** : Testez à chaque étape
4. **Itération** : Affinez progressivement

### Ce que Claude Code peut générer

- Structures de projet complètes
- Fichiers de configuration (pyproject.toml, setup.py)
- Code fonctionnel avec gestion d'erreurs
- Tests associés
- Documentation

## Étapes

À chaque étape, cherchez une observation : la spécification rend une promesse vérifiable ; la structure relie l'installation au premier appel ; le modèle distingue l'objet en mémoire de la ligne sur disque ; le service maintient les règles indépendamment de l'interface ; l'interface rend leurs effets observables par l'utilisateur.

### Étape 1 : Définir la spécification (10 min)

Une bonne spécification inclut :

```markdown
## Projet : [Nom]

### Description
[2-3 phrases décrivant le but]

### Fonctionnalités
- Fonctionnalité 1
- Fonctionnalité 2
- ...

### Stack technique
- Langage : [Python 3.11+]
- Framework : [FastAPI / Click / etc.]
- Base de données : [SQLite / PostgreSQL / etc.]
- Tests : [pytest]

### Structure attendue
```
projet/
├── src/
├── tests/
└── ...
```

### Contraintes
- [Contrainte 1]
- [Contrainte 2]
```

### Étape 2 : Générer la structure (10 min)

#### Demande initiale

```
Crée la structure du projet suivant :

Projet : BookTracker - Suivi de lecture

Description : Application CLI pour suivre ses lectures, noter les livres et générer des statistiques.

Fonctionnalités :
- Ajouter un livre (titre, auteur, pages, genre)
- Marquer comme lu avec date et note (1-5)
- Lister les livres (filtres : lu/non lu, genre, note)
- Statistiques (livres lus par mois, pages totales, moyenne notes)
- Export CSV

Stack :
- Python 3.11+
- Click pour la CLI
- SQLite avec SQLAlchemy
- pytest

Génère d'abord uniquement la structure et les fichiers de configuration : paquet sous src/booktracker/, pyproject.toml et dossier tests/. Prévois le groupe de dépendances test et une entrée de commande permettant booktracker --help. Montre les fichiers créés et attends ma relecture avant de créer la base.
```

Pour une première itération bornée, demandez une configuration compatible avec SQLAlchemy 2, l'entrée de commande et les dépendances de test, puis examinez les fichiers proposés avant de demander la création de la base. Vérifiez ensuite chaque différence avec le test qui la motive.

#### Résultat attendu

```
booktracker/
├── src/
│   └── booktracker/
│       ├── __init__.py
│       ├── cli.py
│       ├── models.py
│       ├── database.py
│       ├── services.py
│       └── utils.py
├── tests/
│   ├── __init__.py
│   ├── conftest.py
│   └── test_services.py
├── pyproject.toml
├── README.md
└── .gitignore
```

### Étape 3 : Générer les modèles (10 min)

```
Maintenant, implémente les modèles SQLAlchemy dans models.py :

Modèle Book :
- id : Integer, primary key
- title : String, required
- author : String, required
- pages : Integer, required
- genre : String, optional
- is_read : Boolean, default False
- read_date : Date, optional
- rating : Integer (1-5), optional
- notes : Text, optional
- created_at : DateTime, auto
- updated_at : DateTime, auto

Ajoute aussi la configuration de la base de données dans database.py.
```

### Étape 4 : Générer la logique métier (10 min)

```
Implémente les services dans services.py :

BookService avec :
- add_book(title, author, pages, genre=None) -> Book
- mark_as_read(book_id, rating, notes=None) -> Book
- list_books(is_read=None, genre=None, min_rating=None) -> List[Book]
- get_statistics() -> dict avec :
  - total_books
  - books_read
  - total_pages (tous les livres)
  - total_pages_read
  - average_rating
  - books_per_month (dict)
- export_to_csv(filepath) -> None

Gère les exceptions appropriées (BookNotFound, InvalidRating, etc.)
```

### Étape 5 : Générer l'interface CLI (10 min)

```
Implémente la CLI dans cli.py avec Click :

Commandes :
- booktracker add <title> <author> <pages> [--genre]
- booktracker read <book_id> <rating> [--notes]
- booktracker list [--read/--unread] [--genre] [--min-rating]
- booktracker stats
- booktracker export <filepath>

Ajoute :
- Aide pour chaque commande
- Pour add, uniquement l'identifiant sur la sortie standard ; erreurs sur la sortie d'erreur avec un code non nul
- Refus d'écraser un export existant
- Gestion d'erreurs compréhensible

Après validation de ces comportements, une présentation avec Rich est facultative : si elle est ajoutée, déclare la dépendance et préserve la sortie standard exploitable par un script. Si une future commande permet une action destructive, précise sa portée et demande une confirmation avant de l'exécuter ; le refus d'écraser un export reste la règle de cet exercice.
```

## Vérifier la persistance de BookTracker

Avant de créer la base, demandez à l'assistant de montrer les fichiers de structure et relisez-les. Pour rendre la commande installable, vérifiez dans `pyproject.toml` l'entrée `[project.scripts]` associant `booktracker` à `booktracker.cli:cli`, si ce dernier est bien le groupe Click créé. Prévoyez un groupe de dépendances de test avec pytest et pytest-cov, puis vérifiez `booktracker --help` dans l'environnement installé.

Déclarez les outils de test dans un groupe de dépendances optionnelles nommé `test`. Dans `pyproject.toml`, l'entrée de commande à vérifier prend cette forme si `cli` est le groupe Click :

```toml
[project.scripts]
booktracker = "booktracker.cli:cli"
```

Commencez dans un dossier vide avec une première demande assez courte pour pouvoir relire toute la réponse. Préparez Git et, pour les échanges assistés, consultez le [guide d'installation de Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md).

Une fois la structure créée et relue, depuis le dossier contenant `pyproject.toml` et dans un environnement virtuel Python 3.11 ou plus récent, installez votre projet et ses dépendances de test :

```bash
python -m pip install -e ".[test]"
booktracker --help
python -m pytest -q
```

Ces commandes concernent le projet que vous aurez créé ; gardez aussi l'environnement virtuel hors de Git. L'installation éditable permet de modifier le code source entre deux appels sans réinstaller le projet.

Pour cet exercice, décidez qu'une bibliothèque correspond au fichier `lectures.sqlite` du répertoire courant. L'application est à construire : ce dossier fournit sa spécification, pas une implémentation prête à lancer. Dans un dossier vide, ajoutez un livre, terminez le processus puis relancez la commande de liste depuis le même dossier. Dans un second dossier vide, prévoyez puis vérifiez le résultat : ce n'est pas la même bibliothèque.

Une fois l'application construite et installée, voici un parcours dans un terminal Bash, depuis un dossier d'essai neuf. Chaque commande démarre un nouveau processus ; `add` doit respecter le contrat de sortie décrit ci-dessous pour que la variable ne contienne que l'identifiant.

```bash
livre=$(booktracker add "Le Phare" Collectif 120 --genre récit)
booktracker list --unread
booktracker read "$livre" 4 --notes "À relire"
booktracker add "Le Pont" Collectif 80
booktracker list --read --genre récit --min-rating 4
booktracker stats
booktracker export lectures.csv
```

La première liste contient *Le Phare* à lire ; la seconde le retrouve parmi les livres lus. *Le Pont* n'existe pas encore à la première consultation et n'est pas lu à la seconde. Gardez la base et l'export hors de l'historique Git.

Ajoutez un test dans `tests/test_services.py` qui ferme la session de base de données avant de relire le titre par son identifiant. Pour une note hors de l'intervalle de 1 à 5, vérifiez à la fois le refus et l'absence de modification de la fiche. Dans les statistiques, distinguez les pages de tous les livres de celles des livres lus ; une note absente ne doit pas être comptée comme zéro sans décision explicite.

Après l'ajout, vérifiez aussi que `is_read` est faux et que la date de lecture, la note et le commentaire sont absents. Pour ce scénario, `mark_as_read` inscrit la date du jour, une note entière de 1 à 5 et le commentaire éventuel ; vérifiez ces valeurs lors du passage à l'état lu. Le modèle conserve aussi les dates de création et de modification. À chaque étape, relisez la différence proposée et le test qui justifie le comportement.

Pour permettre à un script de réutiliser l'identifiant créé, définissez le contrat de `add` : seul l'identifiant est écrit sur la sortie standard. Les erreurs vont sur la sortie d'erreur avec un code de retour non nul. Combinez les filtres de `list_books` ; dans le scénario proposé, un livre sans note ne satisfait aucun seuil de note minimale.

Précisez aussi les contraintes à faire respecter : nombre de pages strictement positif, genre facultatif et transition explicite vers l'état lu. Testez un identifiant introuvable sans modifier les autres fiches. Dans le contrat proposé, `BookNotFound` signale un identifiant inconnu et `InvalidRating` une note invalide ; aucun des deux refus ne doit modifier la bibliothèque. Pour les statistiques mensuelles, considérez un livre ajouté en décembre et terminé en janvier : le regrouper selon sa date de création le placerait dans le mauvais mois. Si vous ajoutez une présentation avec Rich, préservez également la sortie standard exploitable par le shell.

Avant de demander `get_statistics()`, calculez à la main les résultats attendus pour le scénario suivant.

Pour un scénario de contrôle, ajoutez deux livres totalisant 200 pages, dont un livre lu de 120 pages noté 4 : les statistiques attendues distinguent 200 pages au catalogue, 120 pages lues et une moyenne de 4. Compter la note absente du second livre comme zéro donnerait à tort une moyenne de 2. Convenez du résultat lorsqu'aucun livre n'est noté, par exemple « moyenne indisponible », et regroupez les lectures mensuelles par date de lecture plutôt que par date de création. Pour l'export CSV, testez le refus d'écraser un fichier existant ainsi que les accents et champs facultatifs vides ; ouvrez l'export pour vérifier les deux fiches.

## Exercice pratique

### Mission

Créez un projet complet de votre choix.

### Options suggérées

1. **Note Keeper** : Gestionnaire de notes en CLI
2. **Expense Tracker** : Suivi de dépenses
3. **Todo API** : API REST de gestion de tâches
4. **URL Shortener** : Raccourcisseur d'URL

Pour le projet choisi, précisez quelle information doit survivre à la fermeture du programme, quelle opération doit échouer sans rien modifier et quelle observation extérieure permettra de le vérifier.

### Template de spécification

```markdown
## Projet : [Votre nom de projet]

### Description
[Description en 2-3 phrases]

### Fonctionnalités
1. [Fonctionnalité principale 1]
2. [Fonctionnalité principale 2]
3. [Fonctionnalité principale 3]
4. [Fonctionnalité bonus optionnelle]

### Stack technique
- Langage : Python 3.11+
- [Framework CLI/Web]
- Base de données : SQLite
- Tests : pytest

### Modèles de données
[Décrivez vos entités principales]

### Interface
[CLI avec commandes X, Y, Z]
ou
[API REST avec endpoints X, Y, Z]

### Contraintes
- Tests avec couverture > 70%
- Documentation complète
- Gestion d'erreurs robuste
```

### Processus

1. Rédigez votre spécification
2. Demandez la structure
3. Générez composant par composant
4. Testez à chaque étape
5. Documentez

### Livrable

Projet fonctionnel avec :
- Code complet
- Tests
- README
- Historique Git propre

Le README doit permettre à une autre personne de refaire l'essai ; découpez l'historique pour que les commits séparent les décisions et leurs tests.

## Bonnes pratiques

### DO

- Soyez spécifique dans vos demandes
- Générez par petites étapes
- Testez le code généré
- Demandez des corrections si nécessaire
- Utilisez `/review` avant de continuer

### DON'T

- Ne demandez pas tout d'un coup
- Ne supposez pas que le code fonctionne sans tester
- N'ignorez pas les erreurs
- Ne sautez pas la phase de planification

## Points clés à retenir

1. **Spécification = Qualité** : Investissez du temps dans la spec

2. **Incrémental** : Structure → Modèles → Services → Interface

3. **Validation** : Testez chaque composant avant de continuer

4. **Itération** : Affinez et améliorez progressivement

Pour aller plus loin, les [tâches de l'atelier](../taches-demo.md) proposent d'autres projets et la [démonstration de documentation](../demo-3-documentation/README.md) invite une autre personne à refaire l'essai. La documentation des [points d'entrée Python](https://packaging.python.org/en/latest/guides/writing-pyproject-toml/#creating-executable-scripts) relie la commande au paquet installé. La prochaine démonstration montre aussi pourquoi une couverture de 100 % peut laisser passer un défaut.

Les tâches 1 à 3 proposent notamment de passer d'un convertisseur Markdown vers HTML à une API de recettes ou à un paquet Python.

---

**Prochaine étape** : [Demo 2 - Tests Automatisés](../demo-2-tests-automatises/)
