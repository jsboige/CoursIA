# Scripts Utilitaires - SymbolicAI

Ce répertoire contient les scripts Python utilitaires de la série SymbolicAI : installation de dépendances externes (solveurs) et utilitaires de génération/maintenance de documentation des notebooks.

## Scripts Disponibles

### install_clingo.py

Installe Clingo (solveur ASP - Answer Set Programming, suite Potassco) sous Windows ; sous Linux et macOS, affiche les commandes du gestionnaire de paquets. Utilisé par les notebooks Tweety qui font appel à ASP via `ClingoSolver`, et par les carnets C# 04 et 06 d'[ApprentissageSymbolique](../../ML/ApprentissageSymbolique/README.md), qui lancent `clingo` en ligne de commande.

**Usage:**
```bash
python install_clingo.py [--target-dir DOSSIER] [--force]
```

**Fonctionnalités:**

- Windows : téléchargement de Clingo 5.4.0 depuis GitHub, puis extraction de `clingo.exe` dans `SymbolicAI/ext_tools/clingo/`, quel que soit le dossier de lancement ; rien n'est refait si le binaire est déjà présent, sauf avec `--force`
- Linux et macOS : rien n'est téléchargé, le script affiche les commandes `conda`, `pip`, `apt-get install gringo`, `dnf` et `brew` ; clingo est alors dans le `PATH`, où les notebooks le cherchent (`pip` n'installe que le module Python, qui se lance par `python -m clingo`)

**Note technique:** Dans Clingo 5.0+, `gringo` a été fusionné dans `clingo`. `GringoGrounder` de TweetyProject ne fonctionne donc pas directement, mais `ClingoSolver` reste pleinement opérationnel.

### extract_notebook_content.py

Utilitaire d'analyse de notebooks pour générer/maintenir la documentation. Parcourt tous les notebooks `.ipynb` du répertoire SymbolicAI et extrait pour chacun : le kernel, le nombre de cellules par type, et un aperçu des premières lignes de chaque cellule.

**Usage:**
```bash
python extract_notebook_content.py
```

**Fonctionnalités:**

- Scan récursif des notebooks SymbolicAI
- Extraction du kernel et statistiques de cellules
- Génération de previews (limites de lignes et de caractères par cellule définies dans le script)
- Sortie utilisable pour rédaction/mise à jour de README

## Maintenance

Ces scripts sont des outils d'appui à la série SymbolicAI :

- `install_clingo.py` : à exécuter une fois par environnement pour activer les notebooks ASP de Tweety
- `extract_notebook_content.py` : utilitaire de génération de documentation, utile lors de la mise à jour des README de séries
