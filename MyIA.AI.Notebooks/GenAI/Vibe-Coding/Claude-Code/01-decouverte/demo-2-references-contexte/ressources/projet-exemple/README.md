# Projet Exemple - Gestion Utilisateurs

Petit projet Python pour démontrer les fonctionnalités de Claude Code.

Les tests passent, mais le programme ne démarre pas dans un environnement isolé. Pour comprendre pourquoi, comparez les imports de [test_utils.py](tests/test_utils.py) à ceux de [main.py](src/main.py) : les tests appellent directement les fonctions de [utils.py](src/utils.py), sans charger la classe `User`.

## Installation

```bash
pip install -r requirements.txt
```

## Utilisation

```bash
python src/main.py
```

Dans une copie isolée du projet, le lancement s’arrête sur `ModuleNotFoundError: No module named 'models'`. Le point d’entrée importe `User` depuis `models.user`, mais ce module n’est pas fourni. On peut lire dans `main.py` les attributs attendus de la classe, sans en déduire par exemple la valeur initiale de `is_active`.

## Tests

```bash
pytest tests/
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

1. Demandez à Claude Code de lire `@src/utils.py` et `@tests/test_utils.py`, puis de citer un comportement testé et un cas non couvert.
2. Ajoutez `@src/main.py` à la demande. Faites identifier l’import nécessaire au démarrage et vérifier si le fichier correspondant existe, sans créer de fichier.
3. Comparez les réponses : qu’est-ce que les tests démontrent, et qu’est-ce que seul l’examen du point d’entrée permet de constater ?

Pour trouver un cas non couvert, comparez `validate_email('a@b')` et `validate_email('a@b.')` : la fonction renvoie respectivement `False` et `True`. Quelle règle voudriez-vous appliquer au domaine, et quel test permettrait de vérifier cette règle ?
