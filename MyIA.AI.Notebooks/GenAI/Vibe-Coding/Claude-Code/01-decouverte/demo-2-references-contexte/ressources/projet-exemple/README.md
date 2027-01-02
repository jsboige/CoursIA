# Projet Exemple - Gestion Utilisateurs

Petit projet Python pour démontrer les fonctionnalités de Claude Code.

Les tests passent, mais le programme ne démarre pas dans un environnement isolé. Pour comprendre pourquoi, comparez les imports de [test_utils.py](tests/test_utils.py) à ceux de [main.py](src/main.py) : les tests appellent directement les fonctions de [utils.py](src/utils.py), sans charger la classe `User`.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) : suivez les trois fichiers dans l'ordre pour mener l'enquête ; comparez les demandes de l'exercice pour travailler les références ; ou effectuez les essais locaux puis cherchez un cas oublié.

Dans `utils.py`, `format_name` capitalise le prénom et met le nom en majuscules ; `calculate_age` soustrait l'année de naissance de l'année courante et refuse une année future. Ces observations ne nécessitent pas de construire un utilisateur. La présence de `validate_email` ne prouve pas qu'une adresse est contrôlée lors de la création d'un utilisateur.

## Installation

```bash
python -m pip install -r requirements.txt
```

Placez-vous dans ce dossier avec un environnement Python isolé avant l'installation et les essais. Le fichier de dépendances déclare pytest, Black et Flake8 ; aucune clé de modèle n'est nécessaire pour exécuter les commandes locales.

## Utilisation

```bash
python src/main.py
```

Dans une copie isolée du projet, le lancement s’arrête sur `ModuleNotFoundError: No module named 'models'`. Le point d’entrée importe `User` depuis `models.user`, mais ce module n’est pas fourni. On peut lire dans `main.py` les attributs attendus de la classe, sans en déduire par exemple la valeur initiale de `is_active`.

Si le résultat diffère, vérifiez le dossier de travail et les modules accessibles à Python avant de conclure. Installer au hasard un paquet nommé `models` pourrait masquer l'origine du problème.

## Tests

```bash
python -m pytest -q tests/
```

Les 13 tests portent sur les utilitaires : formatage du nom, calcul de l’âge et validation de la forme d’une adresse électronique. Ils ne testent ni la création d’un utilisateur ni le démarrage du programme.

## Structure

```
src/
├── main.py          # Point d'entrée
└── utils.py         # Fonctions utilitaires
tests/
└── test_utils.py    # Tests unitaires
```

## Exercice — Élargir le contexte

1. Demandez à Claude Code de lire `@src/utils.py` et `@tests/test_utils.py`, puis de citer un comportement testé par fonction et un cas non couvert.
2. Ajoutez `@src/main.py` à la demande. Faites identifier l’import nécessaire au démarrage, vérifier si le fichier correspondant existe et citer la ligne motivant la conclusion, sans créer de fichier.
3. Comparez les réponses : qu’est-ce que les tests démontrent, et qu’est-ce que seul l’examen du point d’entrée permet de constater ?

Pour trouver un cas non couvert, comparez `validate_email('a@b')` et `validate_email('a@b.')` : la fonction renvoie respectivement `False` et `True`. Quelle règle voudriez-vous appliquer au domaine, et quel test permettrait de vérifier cette règle ?

Consignez séparément les comportements lus dans le code, les résultats des essais et les choix à faire pour compléter le projet. Si vous essayez `/init` dans votre copie, comparez les consignes proposées au [gabarit](../template-claude-md.md) et aux résultats observés : ne présentez pas l'affichage des fiches comme opérationnel sans l'avoir vérifié.

Le [carnet Vibe-03](../../../../notebooks/Vibe-03-Claude-CLI-References-Python.ipynb) utilise un [autre projet](../../../../notebooks/examples/sample_project/main.py), consacré aux statistiques et aux rapports. Repérez la lecture tronquée et la proposition de consignes en attente de validation, puis transposez la démarche en vérifiant les chemins de votre copie. L'[atelier Explore](../../../../02-orchestration-taches/demo-1-agent-explore/README.md) reprend la distinction entre dépendances des tests et du programme ; la [documentation pytest](https://docs.pytest.org/en/stable/how-to/usage.html) explique l'invocation avec `python -m`.
