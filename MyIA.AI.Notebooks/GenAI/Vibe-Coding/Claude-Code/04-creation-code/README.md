# Atelier 04 — Création de code, tests et documentation avec Claude Code

[← Assistant développeur](../03-assistant-developpeur/README.md) · [Claude Code](../README.md) · [Automatisation avancée →](../05-automatisation-avancee/README.md)

Cet atelier apprend à créer un projet Python à partir d’une spécification, à générer des tests unitaires et d’intégration et à rédiger une documentation vérifiable. Vous construirez BookTracker, une application de gestion de livres en ligne de commande. Les exercices sur la couverture de code et les exemples exécutables utilisent deux autres projets fournis.

Une personne qui découvre BookTracker accepte de tester votre documentation. Elle suit votre guide, ajoute un livre et vous envoie une capture du message de confirmation. Vous lui demandez de fermer le terminal, d’en ouvrir un autre et de retrouver le livre. « Dans quel dossier ? » vous répond-elle.

La spécification doit préciser où BookTracker enregistre les livres. De cette décision dépendent le chemin de la base de données, le test d’intégration et les indications à donner au lecteur pour qu’il retrouve sa bibliothèque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour construire**, partez d’un répertoire vide et faites naître BookTracker par petites étapes. Le dossier contient le sujet de ce projet. Vous écrirez l’application pendant la séance.
- **Pour mettre des tests à l’épreuve**, reprenez directement [le formulaire de la découverte](#démo-2--couverture-des-tests-et-validation-des-adresses). L’exercice se fait indépendamment de BookTracker.
- **Pour travailler la documentation**, ouvrez [le projet de statistiques](#démo-3--documenter-et-tester-le-calcul-de-lécart-type). Demandez à deux lecteurs de prédire une valeur avant de leur montrer le calcul.

Les démonstrations et la reprise de leurs résultats occupent une séance d’environ trois heures. Une connaissance de Python et des tests unitaires permet d’aborder les trois parcours.

## Objectifs pédagogiques

- Générer un projet complet depuis une spécification
- Créer des tests unitaires et d'intégration
- Documenter du code de manière professionnelle
- Structurer un projet selon les bonnes pratiques

## Prérequis

- Ateliers 01, 02 et 03 complétés
- Connaissance de base en Python
- Compréhension des tests unitaires

## Durée estimée

**3 heures**

## Parcours principal — Structure de l’atelier

| # | Démonstration et durée | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Génération de projet](demo-1-generation-projet/README.md) · 50 min | Décrire une commande, faire écrire le service et contrôler ce qui subsiste à la fermeture du programme. | Découverte | [Créer BookTracker et vérifier la persistance des livres](#démo-1--créer-booktracker-et-vérifier-la-persistance-des-livres) |
| 02 | [Tests automatisés](demo-2-tests-automatises/README.md) · 45 min | Choisir les assertions, isoler les données et interpréter une mesure de couverture. | Licence | [Couverture des tests et validation des adresses](#démo-2--couverture-des-tests-et-validation-des-adresses) |
| 03 | [Documentation](demo-3-documentation/README.md) · 40 min | Faire apparaître une convention de calcul dans un exemple exécutable et guider le premier essai. | Licence | [Documenter et tester le calcul de l’écart-type](#démo-3--documenter-et-tester-le-calcul-de-lécart-type) |

## Concepts clés

### Génération de code avec Claude Code

Les productions à vérifier au fil de l’atelier sont les suivantes.

- Structures de projet complètes
- Fonctions et classes avec documentation
- Tests couvrant les cas normaux et limites
- Documentation technique (README, API docs)

### Étapes de création

```
Spécification → Plan → Génération → Tests → Documentation → Revue
```

## Approfondissements — Démos et exercices

### Démo 1 — Créer BookTracker et vérifier la persistance des livres

Décrivez le résultat attendu de chaque commande. Faites créer la structure du projet, puis demandez une fonctionnalité à la fois et vérifiez-la avant de poursuivre.

Pour BookTracker, convenez qu’un fichier `lectures.sqlite` dans le répertoire courant représente une bibliothèque. Demandez d’abord le paquet Python, son point d’entrée Click et l’aide de la commande. Faites ensuite enregistrer un livre avec SQLAlchemy et SQLite. Relisez la fiche depuis une nouvelle session avant d’ajouter les filtres et les statistiques.

Lorsque la commande fonctionne, faites ajouter *Le Phare* dans un dossier vide. Relancez le programme dans ce dossier, puis dans un autre. Prévoyez ce que chaque liste doit contenir. Voilà un test que la personne chargée de la documentation peut déjà reprendre.

Un refus aussi a des effets à vérifier. Proposez une note de six sur cinq. Après le message d’erreur, relisez la fiche depuis une autre session. Une date de lecture inscrite par mégarde suffit à révéler une modification, même si le livre figure encore parmi les titres à lire.

**Variante pour une API de bibliothèque avec FastAPI**

```text
Crée une API REST pour gérer une bibliothèque de livres.
Fonctionnalités : CRUD livres, recherche, pagination.
Stack : Python, FastAPI, SQLite.
```

### Démo 2 — Couverture des tests et validation des adresses

Utilisez pytest pour les cas ordinaires et les cas limites. Isolez les dépendances externes, puis préparez un essai d’intégration qui relit les données depuis une nouvelle session. Le seuil de 80 % proposé pour les services de BookTracker est un objectif pour cet exercice. Précisez le module mesuré et contrôlez aussi les assertions.

Dans le [validateur d’adresses](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py), la suite initiale laisse une instruction de côté. Essayez `a@b@c.d`. Le découpage produit trop de morceaux et le programme emprunte enfin le chemin du refus qu’il restait à exercer. La couverture des instructions de `src.utils` atteint 100 %.

Reprenez la règle choisie à [l’atelier 02](../02-orchestration-taches/README.md). Le formulaire doit refuser `a@b.`. Cette nouvelle assertion échoue alors que la couverture reste entière. Comment un rapport sur les lignes exécutées pourrait-il vous signaler une condition que personne n’a écrite ?

Dans les [tâches de démonstration](taches-demo.md), le nom `projet-a-tester` désigne le support à préparer. Utilisez une copie du [projet d’exemple](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md). Pour revenir ensuite à BookTracker, la séance sur les tests propose une base temporaire par essai et un exemple de messagerie simulée. La base permet de relire ce qui a été enregistré. La simulation permet de vérifier les arguments d’un appel sans envoyer de message.

**Variante pour les services de BookTracker**

```text
@src/services/ Génère des tests unitaires avec couverture > 80%
```

### Démo 3 — Documenter et tester le calcul de l’écart-type

Relisez les docstrings proposées, puis faites suivre le README et le guide d’utilisation par un autre groupe. Si le projet propose une API, confrontez un exemple de sa documentation OpenAPI ou Swagger à la réponse réelle.

Changez de dossier. Dans [`sample_project/utils.py`](../notebooks/examples/sample_project/utils.py), l’exemple de `calculate_statistics` vérifie la moyenne. Il continuerait à réussir si vous changiez le dénominateur de la variance. Pour les valeurs 1 et 3, quelle valeur de `std_dev` promettez-vous ?

Depuis la copie de [`sample_project`](../notebooks/examples/sample_project/), essayez sous Bash les commandes suivantes.

```bash
python -m doctest -v utils.py
python -c 'from utils import calculate_statistics as stats; print(stats([1, 3])["std_dev"])'
```

La seconde commande affiche `1.0`. Le module calcule l’écart-type de population. En divisant la somme des carrés par l’effectif diminué de un, on obtiendrait environ 1,41. Ajoutez le cas à la docstring et relancez `doctest`. Un lecteur peut désormais retrouver le choix du dénominateur dans une phrase et le contrôler avec un calcul.

**Variante pour documenter l’ensemble du projet**

```text
Génère la documentation complète de ce projet :
README, API docs, guide de contribution.
```

## Installation — Garder les projets distincts

Après les ateliers de [découverte](../01-decouverte/README.md), d’[orchestration](../02-orchestration-taches/README.md) et de [revue](../03-assistant-developpeur/README.md), préparez Git, [Claude Code](../docs/INSTALLATION-CLAUDE-CODE.md) et un environnement virtuel. Pour BookTracker, prévoyez Python 3.11 ou ultérieur et vérifiez les dépendances déclarées dans le `pyproject.toml` que vous aurez créé. Pour le formulaire, installez pytest et pytest-cov. La vérification de la docstring utilise la bibliothèque standard.

## Types de projets à générer

### CLI (Command Line Interface)

```
Crée une CLI Python pour [fonctionnalité].
Utilise argparse ou click.
Prévois une aide, la validation des arguments et un affichage en couleurs.
```

### API REST

```
Crée une API REST avec FastAPI pour [domaine].
Prévois la validation avec Pydantic, la documentation Swagger et la pagination.
```

### Script utilitaire

```
Crée un script qui [action].
Gère les erreurs, le logging, et la configuration externe.
```

### Package/Bibliothèque

```
Crée un package Python réutilisable pour [fonctionnalité].
Structure avec setup.py/pyproject.toml, tests, documentation.
```

## Bonnes pratiques de génération

### Spécification claire

**Demande à préciser**

```
Fais-moi une app de todo
```

**Spécification à tester**

```
Crée une application de gestion de tâches avec :

Fonctionnalités :
- CRUD des tâches (titre, description, date limite, statut)
- Filtrage par statut (todo, in_progress, done)
- Recherche par titre
- Export JSON/CSV

Technique :
- Python 3.11+
- CLI avec Click
- Stockage SQLite
- Tests pytest avec couverture > 80%

Structure :
- src/ pour le code source
- tests/ pour les tests
- docs/ pour la documentation
```

### Génération progressive

1. **Structure d'abord** · Créez la structure vide.
2. **Modèles ensuite** · Définissez les données.
3. **Logique métier** · Implémentez les services.
4. **Interface** · CLI ou API.
5. **Tests** · À chaque étape.
6. **Documentation** · En dernier.

## Commandes essentielles

Depuis le terminal du projet, lancez la session.

```bash
claude
```

Les chemins supposent que vous avez créé le projet. Adaptez-les à sa structure. Vérifiez la disponibilité et la portée de `/review` et `/commit` dans `/help`. Relisez le changement avant de l’enregistrer.

```text
Crée la structure d'un projet Python avec src/, tests/, docs/
```

```text
Ajoute une fonction de recherche à @src/services/book.py
```

```text
Génère des tests pour @src/services/book.py
```

```text
Ajoute des docstrings Google-style à @src/
```

```text
/review
```

```text
/commit
```

## Checklist de validation

- [ ] Ma spécification décrit un résultat observable et au moins un refus attendu.
- [ ] Je peux retrouver le modèle, le service et la commande dans la structure produite.
- [ ] Les tests vérifient les cas limites et la persistance au-delà d’une session.
- [ ] Un autre lecteur a reproduit un exemple de la documentation.
- [ ] Je peux relier chaque étape de génération à une vérification puis à la revue finale.

## Pour aller plus loin — Tester les exemples d’une API

Transposez le parcours au convertisseur Markdown, à un paquet réutilisable ou à l’API de recettes des [exercices](taches-demo.md). Pour une API, construisez et testez une route avant d’écrire son exemple OpenAPI. Faites rejouer par un autre groupe une requête valide et une requête refusée. Où faut-il modifier la spécification si les deux groupes comprennent différemment la réponse ?

## Ressources — Tous niveaux

La [structure du paquet](https://packaging.python.org/en/latest/guides/writing-pyproject-toml/), les [fixtures de pytest](https://docs.pytest.org/en/stable/how-to/fixtures.html) et le [tutoriel FastAPI](https://fastapi.tiangolo.com/tutorial/) accompagnent les exercices. Relisez les changements et leurs tests avant de choisir les contrôles à répéter dans [l’atelier d’automatisation](../05-automatisation-avancee/README.md).

- [Python Project Structure](https://docs.python-guide.org/writing/structure/)
- [pytest Documentation](https://docs.pytest.org/)
- [Google Docstring Style](https://google.github.io/styleguide/pyguide.html#38-comments-and-docstrings)
