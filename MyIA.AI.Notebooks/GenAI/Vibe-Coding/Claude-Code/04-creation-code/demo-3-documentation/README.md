# Demo 3 - Documentation

[← Tests automatisés](../demo-2-tests-automatises/README.md) · [Création de code](../README.md) · [Automatisation avancée →](../../05-automatisation-avancee/README.md)

## Objectif

Apprendre à générer une documentation professionnelle et complète pour vos projets.

## Durée estimée

**40 minutes**

Deux programmes peuvent afficher `1` et `1,41` pour l'écart-type des valeurs 1 et 3 : avant de conclure à un bug, vérifiez leur convention. Au fil du parcours, demandez-vous pourquoi ce nombre apparaît, comment le reproduire, quelles données l'API accepte et que faire si une autre valeur apparaît. Pour essayer l'exemple, préparez la copie du projet statistique et suivez le parcours des docstrings. Pour présenter votre propre projet, faites rejouer sa première commande par une autre personne ; pour entretenir la documentation, choisissez les exemples à vérifier lorsque le code change.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Concepts

### Types de documentation

| Type | Audience | Contenu |
|------|----------|---------|
| README | Tous | Vue d'ensemble, installation, quickstart |
| API Docs | Développeurs | Endpoints, paramètres, exemples |
| Docstrings | Développeurs | Documentation inline du code |
| Guides | Utilisateurs | Tutoriels, how-to |
| Architecture | Équipe | Décisions techniques, diagrammes |

### Formats courants

- **Markdown** : README, guides
- **reStructuredText** : Sphinx
- **OpenAPI/Swagger** : API REST
- **Docstrings** : Google, NumPy, Sphinx style

## Étapes

### Étape 1 : Générer des docstrings (10 min)

#### Format Google Style

```
@src/ Ajoute des docstrings Google-style à toutes les fonctions et classes.

Format attendu :
```python
def fonction(param1: str, param2: int = 0) -> dict:
    """Description courte sur une ligne.

    Description plus longue si nécessaire, expliquant
    le comportement et le contexte.

    Args:
        param1: Description du premier paramètre.
        param2: Description avec valeur par défaut. Defaults to 0.

    Returns:
        Description de ce qui est retourné.

    Raises:
        ValueError: Si param1 est vide.
        TypeError: Si param2 n'est pas un entier.

    Examples:
        >>> fonction("test", 5)
        {'result': 'test', 'count': 5}
    """
```

Ne modifie pas la logique, uniquement ajouter documentation.
```

#### Vérifier le sens d'un exemple numérique

Dans une copie du [projet de statistiques](../../notebooks/examples/sample_project/), examinez `utils.py` et sa fonction `calculate_statistics`. Pour les valeurs `[1, 3]`, l'écart-type de population vaut `1.0` ; l'écart-type d'échantillon vaudrait environ `1.41`. La docstring doit préciser la convention utilisée plutôt que simplement promettre un « écart-type ».

Ce projet est distinct de celui qui valide les adresses dans l'atelier précédent. Vous pouvez effectuer ces vérifications à la main ou utiliser [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) pour préparer les propositions. Depuis le dossier de la copie contenant `utils.py` et `tests/`, activez un environnement virtuel et établissez une référence avant vos modifications :

```bash
python -m doctest -v utils.py
python -m pip install pytest
python -m pytest -q tests/
```

La première commande utilise la bibliothèque standard ; la suite initiale contient 13 tests. Consultez aussi `tests/test_utils.py` pour vérifier le comportement attendu sur une liste vide. Rejouez ces vérifications après vos changements.

La moyenne est 2 et la somme des carrés des écarts est 2 : divisée par l'effectif 2, elle donne une variance de 1 ; divisée par `n - 1`, elle donne une variance de 2. La racine carrée de chaque variance donne respectivement un écart-type de 1 et d'environ 1,41. Comparez les rubriques `Args`, `Returns`, `Raises` et `Example` de la docstring aux champs réellement renvoyés. Le dictionnaire contient aussi la médiane, le minimum, le maximum, l'effectif et l'écart-type.

Ajoutez à la docstring de votre copie cet exemple, en conservant l'indentation des exemples existants :

```pycon
>>> calculate_statistics([1, 3])["std_dev"]
1.0
```

Lancez ensuite `python -m doctest -v utils.py` depuis ce dossier. Le doctest existant vérifie la moyenne : sa réussite seule ne vérifie ni l'écart-type ni les autres valeurs du dictionnaire. Sa première instruction crée le dictionnaire sans affichage ; la seconde vérifie la moyenne affichée :

```pycon
>>> stats = calculate_statistics([1, 2, 3, 4, 5])
>>> stats["mean"]
3.0
```

Le code arrondit la moyenne et l'écart-type à deux décimales et lève `ValueError` pour une liste vide. L'exemple permet de confronter la phrase sur la convention au résultat du code ; la phrase explique ce que l'exemple vérifie. Dans une copie, modifiez le dénominateur puis relancez le doctest avant et après l'ajout de l'exemple à deux valeurs : quelle vérification révèle le changement ?

Demandez ensuite uniquement une nouvelle docstring pour `normalize_data`, sans modifier le code et dans le style des fonctions voisines : incluez un exemple exécutable pour une liste vide et un autre pour une série constante, et demandez séparément les lignes du code qui les justifient. Vérifiez la portée de l'intervention dans le diff. Dans ce module, `normalize_data([7, 7, 7])` renvoie `[0.5, 0.5, 0.5]` et `normalize_data([])` renvoie `[]`. Ce choix de `0.5`, milieu de l'intervalle de sortie, est propre au module : la formule soustrait le minimum et divise par l'étendue, qui vaut zéro pour une série constante. Promettre seulement des valeurs entre 0 et 1 laisserait le comportement de la série constante indéterminé.

### Étape 2 : Générer le README (15 min)

#### Template complet

Adaptez ce modèle aux faits vérifiés : une commande d'installation publiée, une licence ou un badge ne doivent être annoncés qu'après vérification de leur existence et de leur portée. Pour un projet local comme BookTracker, indiquez aussi le dossier du projet et le répertoire où la base est créée.

Pour le projet de statistiques, une première commande reproductible sous Bash, lancée depuis le dossier contenant `utils.py`, est :

```bash
python -c 'from utils import calculate_statistics as stats; print(stats([1, 3])["std_dev"])'
```

La sortie attendue est `1.0`. Faites rejouer cet essai depuis une copie neuve : le lecteur doit pouvoir identifier les prérequis et le dossier de départ sans supposer qu'un paquet a été publié.

Pour la [tâche 6](../taches-demo.md), essayez de présenter ce démarrage en moins de cinq lignes, tout en conservant le dossier et les prérequis nécessaires. Pour la tâche 7, confrontez une requête valide et une entrée refusée aux résultats réellement observés avant de documenter une API ; à défaut d'API construite, décrivez plutôt les arguments et les codes de retour de votre commande.

```
Génère un README.md professionnel avec cette structure :

# [Nom du Projet]

## Badges
- Build status
- Coverage
- Version
- License

## Description
- Courte (1 phrase)
- Longue (1 paragraphe)
- Captures d'écran si applicable

## Features
- Liste des fonctionnalités principales
- Avec émojis appropriés

## Installation

### Prérequis
- Liste des dépendances système

### Via pip
```bash
pip install mon-projet
```

### Depuis les sources
```bash
git clone ...
pip install -e .
```

## Quick Start
Exemple minimal fonctionnel en 5 lignes max.

## Usage
Exemples plus détaillés pour chaque fonctionnalité.

## Configuration
Variables d'environnement et fichiers de config.

## API Reference
Lien vers documentation détaillée ou résumé.

## Contributing
Guidelines pour contribuer.

## License
Type de licence.

## Changelog
Lien vers CHANGELOG.md

Style : Professionnel, concis, avec émojis appropriés
```

#### Exemple de résultat

```markdown
# BookTracker

![Build Status](https://img.shields.io/github/workflow/status/user/booktracker/ci)
![Coverage](https://img.shields.io/codecov/c/github/user/booktracker)
![PyPI](https://img.shields.io/pypi/v/booktracker)
![License](https://img.shields.io/github/license/user/booktracker)

Track your reading habits and discover insights about your book collection.

BookTracker is a command-line application that helps you manage your personal library,
track reading progress, and generate statistics about your reading habits.

## Features

- Add books with metadata (title, author, pages, genre)
- Mark books as read with ratings and notes
- Filter and search your collection
- Generate reading statistics
- Export to CSV for backup

## Installation

```bash
pip install booktracker
```

## Quick Start

```bash
# Add a book
booktracker add "1984" "George Orwell" 328 --genre "Dystopia"

# Mark as read
booktracker read 1 --rating 5 --notes "Masterpiece!"

# View statistics
booktracker stats
```

[... suite du README ...]
```

### Étape 3 : Documenter une API (10 min)

#### Documentation OpenAPI

```
@src/api/ Génère la documentation API au format OpenAPI 3.0.

Inclure pour chaque endpoint :
- Summary et description
- Paramètres (path, query, body)
- Schémas de request/response
- Codes de réponse possibles
- Exemples de requêtes curl
- Exemples de réponses

Format : YAML ou JSON selon préférence du projet
```

#### Documentation Markdown

```
Génère une documentation API en Markdown incluant :

## Endpoints

### GET /books
Liste tous les livres.

**Paramètres Query:**

| Param | Type | Default | Description |
|-------|------|---------|-------------|
| page | int | 1 | Numéro de page |
| limit | int | 20 | Résultats par page |
| genre | string | null | Filtrer par genre |

**Réponse:**
```json
{
  "data": [...],
  "pagination": {...}
}
```

**Exemple:**
```bash
curl -X GET "http://api.example.com/books?genre=fiction&limit=10"
```

[Pour chaque endpoint du projet]
```

Pour une API réellement implémentée, comparez une requête valide et une entrée refusée, puis confrontez le schéma OpenAPI aux réponses des tests. Dans l'API de recettes des [tâches](../taches-demo.md), choisissez une route testée et relevez méthode, chemin, paramètres, corps éventuel, statut et contenu. Inspectez le rendu dans Swagger UI : une page bien présentée peut malgré tout omettre un paramètre obligatoire. Si le projet n'expose qu'une interface en ligne de commande, documentez plutôt ses arguments, options et codes de retour.

### Étape 4 : Créer un guide utilisateur (5 min)

```
Crée un guide utilisateur pour ce projet couvrant :

1. Introduction
   - Qu'est-ce que c'est
   - À qui ça s'adresse
   - Prérequis

2. Premiers pas
   - Installation
   - Configuration initiale
   - Premier exemple

3. Fonctionnalités
   - Tutoriel pour chaque fonctionnalité
   - Avec captures d'écran/exemples

4. Configuration avancée
   - Toutes les options
   - Personnalisation

5. FAQ
   - Questions fréquentes
   - Problèmes courants

6. Ressources
   - Liens utiles
   - Support
```

Pour une FAQ du projet de statistiques, partez de l'écart entre les deux résultats obtenus avec `[1, 3]` : expliquez en quelques lignes les valeurs, le calcul et la convention à vérifier dans l'autre outil. Réservez les instructions de contribution à `CONTRIBUTING.md` et l'historique des changements de comportement à `CHANGELOG.md` lorsque ces fichiers sont maintenus.

## Exercice pratique

### Mission

Documentez complètement un projet existant.

### Checklist

- [ ] Docstrings sur toutes les fonctions publiques
- [ ] README adapté au projet, avec badges uniquement si leur source et leur portée sont vérifiées
- [ ] Documentation API (si applicable)
- [ ] CONTRIBUTING.md et CHANGELOG.md si ces documents sont pertinents et maintenus pour le projet
- [ ] Guide utilisateur

### Processus

1. **Audit documentation**
   ```
   @src/ Liste les fonctions sans docstring.
   ```

2. **Ajout docstrings**
   ```
   Ajoute des docstrings Google-style aux fonctions identifiées.
   ```

3. **Génération README**
   ```
   Génère un README professionnel basé sur le code.
   ```

4. **Documentation supplémentaire**
   ```
   Si le projet maintient des instructions de contribution ou un historique des changements,
   propose les mises à jour vérifiables de CONTRIBUTING.md et CHANGELOG.md.
   ```

### Livrable

Documentation complète du projet.

## Outils recommandés

### Génération de documentation

| Outil | Usage |
|-------|-------|
| Sphinx | Documentation Python complète |
| MkDocs | Documentation Markdown simple |
| pdoc | Auto-doc depuis docstrings |
| Swagger UI | Documentation API interactive |

### Vérification

```bash
# Vérifier les docstrings
pip install pydocstyle
pydocstyle src/

# Vérifier le README
pip install readme-renderer
python -m readme_renderer README.md

# Linter Markdown
npm install -g markdownlint-cli
markdownlint README.md
```

Dans une copie du projet de statistiques, cherchez aussi quelle vérification automatisée, exécutée en intégration continue, détecterait un changement du dénominateur de la variance et déclencherait une alerte. Comparez le doctest initial à celui enrichi avec `[1, 3]` : une vérification de présentation seule ne garantit pas le résultat numérique.

Pour la [tâche 8](../taches-demo.md), conservez le style de docstring du projet, qu'il suive les rubriques de ce module, le format NumPy ou les champs Sphinx. Vérifiez dans le diff que votre proposition de documentation pour `normalize_data` ne modifie pas la logique.

## Points clés à retenir

1. **Documentation = Premier contact** : Soignez-la

2. **Exemples concrets** : Montrez, ne décrivez pas seulement

3. **Maintenez à jour** : Documentation obsolète est pire que pas de doc

4. **Ciblez l'audience** : Adaptez le niveau de détail

Les [tâches 6 à 8](../taches-demo.md) précisent les livrables. Consultez [Vibe-04](../../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) pour examiner les outils accordés à un rédacteur pouvant lire les fichiers du projet, et [Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) pour compléter l'exercice de génération de docstrings avec vos propres vérifications.

---

**Prochaine étape** : [Atelier 05 - Automatisation Avancée](../../05-automatisation-avancee/)
