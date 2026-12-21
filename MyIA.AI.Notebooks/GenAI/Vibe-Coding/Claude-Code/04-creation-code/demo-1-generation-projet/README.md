# Génération de projet — Le livre sera-t-il encore là demain ?

[← Création de code](../README.md) · [Exercices](../taches-demo.md) · [Tests automatisés →](../demo-2-tests-automatises/README.md)

Vous venez d’ajouter *Le Phare* à votre bibliothèque. Le terminal vous répond « Livre ajouté ». Le lendemain, la liste est vide. Le programme a-t-il oublié le livre, ou avez-vous ouvert une autre bibliothèque ?

En **50 minutes**, vous allez apprendre à confier la construction d’un petit projet à Claude Code. BookTracker est l’application en ligne de commande que vous allez écrire. Ce dossier contient le sujet de l’atelier. Pour juger la première version, il vous suffira de deux commandes lancées dans deux processus différents et d’une décision très concrète sur l’emplacement d’un fichier.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour préparer une première demande**, partez du [parcours](#parcours-principal--découverte) et écrivez le résultat attendu avant de lancer Claude Code.
- **Pour essayer votre version**, vérifiez [l’installation locale](#installation--du-code-à-la-commande), puis jouez [deux lectures possibles](#approfondissements--une-bibliothèque-de-deux-livres) du même catalogue.
- **Pour concevoir un autre projet**, empruntez [la grille de questions](#pour-aller-plus-loin--recherche) et changez de domaine.

## Parcours principal — Découverte

Convenons qu’une bibliothèque correspond à un fichier `lectures.sqlite` dans le répertoire courant. Deux invocations depuis le même dossier ouvrent la même bibliothèque. Un répertoire neuf permet de recommencer l’expérience à vide. Voilà déjà de quoi expliquer un résultat qui surprendrait le lecteur si le guide d’utilisation passait ce choix sous silence.

| Étape | Travail à confier à Claude Code | Ce qu'on y apprend |
|---|---|---|
| Spécification · 10 min | Décrire l’ajout et ce que doit retrouver la commande suivante | Rendre une promesse observable |
| Structure · 10 min | Préparer le paquet, ses dépendances et la commande | Suivre le chemin de l’installation jusqu’au premier appel |
| Modèle · 10 min | Enregistrer un livre, fermer la session et en ouvrir une seconde | Distinguer l’objet en mémoire de la ligne conservée sur disque |
| Service · 10 min | Accepter une lecture notée, refuser une note hors limites | Décider quelles règles doivent rester vraies quelle que soit l’interface |
| Interface · 10 min | Relier les commandes au service et rejouer le scénario | Vérifier les effets que l’utilisateur pourra constater |

### Donner un premier périmètre à l’assistant

Dans un dossier de travail vide, formulez une première demande assez courte pour pouvoir en relire toute la réponse.

> Prépare un projet Python 3.11+ nommé BookTracker. Il suivra mes lectures en ligne de commande avec Click, SQLite et SQLAlchemy 2. Commence par le paquet sous `src/booktracker/`, la configuration de construction dans `pyproject.toml` et un dossier `tests/`. Déclare un groupe de dépendances optionnelles `test` avec pytest et pytest-cov. Fais en sorte que `booktracker --help` fonctionne. Montre les fichiers créés et attends ma relecture avant de créer la base.

Ouvrez `pyproject.toml`. L’entrée suivante indique que l’installation doit exposer le groupe Click `cli` défini dans `src/booktracker/cli.py`. Vérifiez que le nom correspond bien à l’objet Python.

```toml
[project.scripts]
booktracker = "booktracker.cli:cli"
```

### Passer de la fiche du livre à la lecture

Demandez ensuite de définir `Book` dans `models.py` et l’ouverture de la base dans `database.py`. Un livre reçoit un identifiant entier. Il lui faut un titre, un auteur et un nombre entier de pages strictement positif. Le genre est facultatif. Enregistrez les dates de création et de modification. Faites écrire dans `tests/test_services.py` un premier test qui retrouve le titre par son identifiant **après fermeture de la session**.

À l’ajout, `is_read` vaut faux. La date de lecture, la note et le commentaire sont absents. Dans `services.py`, confiez à `BookService` la transition entre ces deux états.

- `add_book(title, author, pages, genre=None)` rend le livre créé. La commande `add` écrit son seul identifiant sur la sortie standard, pour qu’une autre commande puisse le reprendre.
- `mark_as_read(book_id, rating, notes=None)` inscrit la date du jour, une note entière de 1 à 5 et le commentaire éventuel. Un identifiant inconnu déclenche `BookNotFound`. Une note invalide déclenche `InvalidRating`. Dans les deux cas, l’état de la bibliothèque reste intact.
- `list_books(is_read=None, genre=None, min_rating=None)` combine les filtres. Un livre sans note ne satisfait aucun seuil de note.

Au fil des demandes, faites montrer la différence apportée au code et le test qui la justifie. Quand ces règles tiennent, reliez-les aux arguments de Click. Réservez les messages d’erreur à la sortie d’erreur et faites renvoyer un code non nul en cas de refus.

## Installation — Du code à la commande

Prévoyez [Claude Code configuré](../../docs/INSTALLATION-CLAUDE-CODE.md), Git et un environnement virtuel Python 3.11 ou plus récent. Une fois la structure créée et relue, lancez ces commandes **à côté du `pyproject.toml` de votre projet** dans l’environnement activé.

```bash
python -m pip install -e ".[test]"
booktracker --help
```

L’installation en mode éditable permet de modifier le code source entre deux appels. À chaque étape qui ajoute des tests, lancez `python -m pytest -q` depuis la racine du projet. Gardez bases de travail, exports et environnement virtuel hors de l’historique Git.

## Approfondissements — Une bibliothèque de deux livres

Une fois les commandes implémentées, placez-vous dans un dossier d’essai neuf. Dans un même terminal Bash, chaque appel ci-dessous démarre un nouveau processus. La variable `livre` contient l’identifiant attribué par votre programme.

```bash
livre=$(booktracker add "Le Phare" Collectif 120 --genre récit)
booktracker list --unread
booktracker read "$livre" 4 --notes "À relire"
booktracker add "Le Pont" Collectif 80
booktracker list --read --genre récit --min-rating 4
booktracker stats
booktracker export lectures.csv
```

La première liste contient *Le Phare* à lire. La seconde retrouve ce même titre parmi les livres lus. *Le Pont* manque dans les deux listes pour des raisons différentes. Il n’existait pas encore lors de la première consultation. À la seconde, il attend toujours d’être lu.

Avant de demander `get_statistics()`, faites le calcul à la main. La bibliothèque compte deux livres et 200 pages, dont **un livre lu et 120 pages lues**. La moyenne des notes est 4. Compter une note nulle pour *Le Pont* la ferait tomber à 2. Si aucun livre n’est noté, convenez d’afficher une moyenne indisponible. Pour le décompte mensuel, regroupez les livres par date de lecture. Que se passerait-il pour un livre ajouté en décembre et terminé en janvier si vous utilisiez sa date de création ?

Ouvrez enfin `lectures.csv`. Demandez à `export_to_csv(filepath)` de conserver les deux fiches, les accents et les champs vides. Relancez l’export vers le même chemin et vérifiez que le programme refuse d’écraser le premier fichier. Vous pouvez maintenant essayer une présentation enrichie avec Rich en conservant la sortie de `add` exploitable par le shell.

## Pour aller plus loin — Recherche

Transposez le scénario à un carnet de notes, un suivi de dépenses, une API de tâches ou un raccourcisseur d’URL. Quelle information doit survivre à la fermeture du programme ? Quelle opération doit échouer sans rien changer ? Quelle observation permet de s’en assurer depuis l’extérieur ?

Livrez le code, les tests, un README qui permet de refaire l’essai et un historique Git qui sépare les décisions. L’exercice vise une couverture supérieure à 70 %. Dans [l’atelier suivant](../demo-2-tests-automatises/README.md), vous allez chercher un défaut que même une couverture de 100 % peut laisser passer.

## Ressources — Tous niveaux

- [Tâches 1 à 3](../taches-demo.md) pour passer du convertisseur Markdown vers HTML à une API de recettes ou à un paquet Python.
- [Documentation](../demo-3-documentation/README.md) pour faire essayer le projet à une personne qui n’a pas suivi sa construction.
- [Points d’entrée des commandes Python](https://packaging.python.org/en/latest/guides/writing-pyproject-toml/#creating-executable-scripts) pour relier le paquet installé à la commande du terminal.
