# Projet Python — Que prouvent les tests de la fiche utilisateur ?

[← Références et contexte](../../README.md) · [Gabarit de consignes](../template-claude-md.md) · [Explorer le projet →](../../../../02-orchestration-taches/demo-1-agent-explore/README.md)

Les tests passent. Vous lancez le programme pour voir la première fiche utilisateur et le terminal s’arrête sur `No module named 'models'`. Comment les deux observations peuvent-elles être vraies ?

Ce petit projet permet de vérifier ce qu’une réponse fondée sur un fichier laisse dans l’ombre. Lisez d’abord les fonctions de présentation, puis les tests qui les appellent. Ouvrez le programme principal en dernier. Une seule ligne d’import suffit à changer le diagnostic.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour suivre l’enquête**, ouvrez les trois fichiers du [parcours](#parcours-principal--découverte).
- **Pour travailler les références**, comparez [deux demandes](#approfondissements--élargir-le-contexte) sur une copie du dossier.
- **Pour vérifier par vous-même**, suivez [les essais locaux](#installation--deux-essais-dans-le-même-dossier), puis cherchez [un cas oublié](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Fichier | Point de repère | Ce qu'on y apprend |
|---|---|---|
| [Fonctions](src/utils.py) | `format_name`, `calculate_age` et `validate_email` | Le prénom est capitalisé, le nom passe en majuscules et l’âge correspond à une différence d’années. La validation d’adresse applique quelques règles de forme. |
| [Tests](tests/test_utils.py) | L’import depuis `src.utils` | Les tests exercent directement les fonctions, y compris le refus d’une année future. Ils peuvent s’exécuter sans construire d’utilisateur. |
| [Programme](src/main.py) | `from models.user import User` | Le programme doit charger cette classe avant de composer les fiches. Le dossier fourni ne contient pas le module correspondant. |

Relisez maintenant `main()`. Les attributs utilisés indiquent une partie de ce que la classe devrait fournir. On peut en déduire le besoin d’un indicateur `is_active`. On ne peut pas en déduire sa valeur initiale. De même, la présence de `validate_email` dans les utilitaires ne prouve pas qu’une adresse sera contrôlée à la création d’un utilisateur.

## Approfondissements — Élargir le contexte

Dans Claude Code, depuis la copie du projet, comparez les réponses aux demandes suivantes.

> Lis @src/utils.py et @tests/test_utils.py. Donne un comportement testé par fonction et un cas sur lequel ces tests ne disent rien.

> Ajoute @src/main.py à ton analyse. Quel import supplémentaire faut-il résoudre avant de pouvoir afficher la première fiche ? Vérifie la présence du fichier correspondant et cite la ligne qui motive ta conclusion. Ne crée aucun fichier.

Consignez séparément le comportement lu dans le code, le résultat de vos essais et les choix à faire si vous deviez compléter le projet. Si vous essayez `/init` sur votre copie, comparez la proposition de `CLAUDE.md` au [gabarit](../template-claude-md.md). Retirez toute instruction présentant l’affichage des fiches comme déjà opérationnel.

Le [carnet Vibe-03](../../../../notebooks/Vibe-03-Claude-CLI-References-Python.ipynb) travaille sur [un autre programme](../../../../notebooks/examples/sample_project/main.py), consacré aux statistiques et aux rapports. Repérez la lecture tronquée et la proposition de consignes en attente de validation. Transposez la méthode en vérifiant les chemins de votre copie.

## Installation — Deux essais dans le même dossier

Placez-vous dans `projet-exemple/` avec un environnement Python isolé actif. Le fichier de [dépendances](requirements.txt) déclare pytest, Black et Flake8. Aucune clé de modèle n’est nécessaire pour ces essais.

```bash
python -m pip install -r requirements.txt
python -m pytest -q tests/
```

Sur la copie fournie, les treize tests réussissent. Lancez ensuite le programme dans le même environnement.

```bash
python src/main.py
```

Un environnement vierge s’arrête à l’import de `models.user`. Si le résultat diffère, vérifiez le dossier de travail et les modules déjà accessibles à Python. Installer au hasard un paquet appelé `models` risquerait de masquer l’origine du problème.

## Pour aller plus loin — Recherche

Prédisez le résultat des deux appels avant de les lancer.

```bash
python -c "from src.utils import validate_email; print(validate_email('a@b'), validate_email('a@b.'))"
```

Vous obtenez `False True`. Le point suffit à faire accepter le second domaine, même sans texte après lui. Quelle règle souhaitez-vous appliquer ? Formulez-la et proposez un test qui échouerait aujourd’hui. Cette question est indépendante de la classe manquante.

## Ressources — Tous niveaux

- La [documentation de pytest](https://docs.pytest.org/en/stable/how-to/usage.html) explique l’effet de l’invocation par `python -m`.
- L’[atelier Explore](../../../../02-orchestration-taches/demo-1-agent-explore/README.md) reprend la différence entre les dépendances des tests et celles du programme.
