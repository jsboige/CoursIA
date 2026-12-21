# Atelier 04 — Créer un programme que quelqu’un d’autre pourra vérifier

[← Assistant développeur](../03-assistant-developpeur/README.md) · [Claude Code](../README.md) · [Automatisation avancée →](../05-automatisation-avancee/README.md)

Vous confiez votre bibliothèque à une personne qui n’a jamais vu le programme. Elle suit votre guide, ajoute un livre et vous envoie une capture du message de confirmation. Vous lui demandez de fermer le terminal, d’en ouvrir un autre et de retrouver le livre. « Dans quel dossier ? » vous répond-elle.

La question manquait à la spécification. Elle va maintenant décider de l’emplacement de la base, de la manière de conduire un test d’intégration et de la première phrase du guide. C’est le fil de cet atelier. **Une promesse faite au lecteur doit pouvoir se suivre jusque dans le code et revenir sous la forme d’un essai qu’il peut refaire.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour construire**, partez d’un répertoire vide et faites naître BookTracker par petites étapes. Le dossier contient le sujet de ce projet. Vous écrirez l’application pendant la séance.
- **Pour mettre des tests à l’épreuve**, reprenez directement [le formulaire de la découverte](#la-ligne-qui-ne-manque-plus). L’exercice se fait indépendamment de BookTracker.
- **Pour travailler la documentation**, ouvrez [le projet de statistiques](#une-convention-dans-un-exemple). Demandez à deux lecteurs de prédire une valeur avant de leur montrer le calcul.

Les démonstrations et la reprise de leurs résultats occupent une séance d’environ trois heures. Une connaissance de Python et des tests unitaires permet d’aborder les trois parcours.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Génération de projet](demo-1-generation-projet/README.md) · 50 min | Décrire une commande, faire écrire le service et contrôler ce qui subsiste à la fermeture du programme. | Découverte | [Retrouver le livre](#retrouver-le-livre) |
| 02 | [Tests automatisés](demo-2-tests-automatises/README.md) · 45 min | Choisir les assertions, isoler les données et interpréter une mesure de couverture. | Licence | [La ligne qui ne manque plus](#la-ligne-qui-ne-manque-plus) |
| 03 | [Documentation](demo-3-documentation/README.md) · 40 min | Faire apparaître une convention de calcul dans un exemple exécutable et guider le premier essai. | Licence | [Une convention dans un exemple](#une-convention-dans-un-exemple) |

## Approfondissements — Licence et recherche

### Retrouver le livre

Pour BookTracker, convenez qu’un fichier `lectures.sqlite` dans le répertoire courant représente une bibliothèque. Demandez d’abord le paquet Python, son point d’entrée Click et l’aide de la commande. Faites ensuite enregistrer un livre avec SQLAlchemy et SQLite. Relisez la fiche depuis une nouvelle session avant d’ajouter les filtres et les statistiques.

Lorsque la commande fonctionne, faites ajouter *Le Phare* dans un dossier vide. Relancez le programme dans ce dossier, puis dans un autre. Prévoyez ce que chaque liste doit contenir. Voilà un test que la personne chargée de la documentation peut déjà reprendre.

Un refus aussi a des effets à vérifier. Proposez une note de six sur cinq. Après le message d’erreur, relisez la fiche depuis une autre session. Une date de lecture inscrite par mégarde suffit à révéler une modification, même si le livre figure encore parmi les titres à lire.

### La ligne qui ne manque plus

Dans le [validateur d’adresses](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py), la suite initiale laisse une instruction de côté. Essayez `a@b@c.d`. Le découpage produit trop de morceaux et le programme emprunte enfin le chemin du refus qu’il restait à exercer. La couverture des instructions de `src.utils` atteint 100 %.

Reprenez la règle choisie à [l’atelier 02](../02-orchestration-taches/README.md). Le formulaire doit refuser `a@b.`. Cette nouvelle assertion échoue alors que la couverture reste entière. Comment un rapport sur les lignes exécutées pourrait-il vous signaler une condition que personne n’a écrite ?

Dans les [tâches de démonstration](taches-demo.md), le nom `projet-a-tester` désigne le support à préparer. Utilisez une copie du [projet d’exemple](../01-decouverte/demo-2-references-contexte/ressources/projet-exemple/README.md). Pour revenir ensuite à BookTracker, la séance sur les tests propose une base temporaire par essai et un exemple de messagerie simulée. La base permet de relire ce qui a été enregistré. La simulation permet de vérifier les arguments d’un appel sans envoyer de message.

### Une convention dans un exemple

Changez de dossier. Dans [`sample_project/utils.py`](../notebooks/examples/sample_project/utils.py), l’exemple de `calculate_statistics` vérifie la moyenne. Il continuerait à réussir si vous changiez le dénominateur de la variance. Pour les valeurs 1 et 3, quelle valeur de `std_dev` promettez-vous ?

Depuis la copie de [`sample_project`](../notebooks/examples/sample_project/), essayez sous Bash les commandes suivantes.

```bash
python -m doctest -v utils.py
python -c 'from utils import calculate_statistics as stats; print(stats([1, 3])["std_dev"])'
```

La seconde commande affiche `1.0`. Le module calcule l’écart-type de population. En divisant la somme des carrés par l’effectif diminué de un, on obtiendrait environ 1,41. Ajoutez le cas à la docstring et relancez `doctest`. Un lecteur peut désormais retrouver le choix du dénominateur dans une phrase et le contrôler avec un calcul.

## Installation — Garder les projets distincts

Après les ateliers de [découverte](../01-decouverte/README.md), d’[orchestration](../02-orchestration-taches/README.md) et de [revue](../03-assistant-developpeur/README.md), préparez Git, [Claude Code](../docs/INSTALLATION-CLAUDE-CODE.md) et un environnement virtuel. Pour BookTracker, prévoyez Python 3.11 ou ultérieur et vérifiez les dépendances déclarées dans le `pyproject.toml` que vous aurez créé. Pour le formulaire, installez pytest et pytest-cov. La vérification de la docstring utilise la bibliothèque standard.

## Pour aller plus loin — Recherche

Transposez le parcours au convertisseur Markdown, à un paquet réutilisable ou à l’API de recettes des [exercices](taches-demo.md). Pour une API, construisez et testez une route avant d’écrire son exemple OpenAPI. Faites rejouer par un autre groupe une requête valide et une requête refusée. Où faut-il modifier la spécification si les deux groupes comprennent différemment la réponse ?

## Ressources — Tous niveaux

La [structure du paquet](https://packaging.python.org/en/latest/guides/writing-pyproject-toml/), les [fixtures de pytest](https://docs.pytest.org/en/stable/how-to/fixtures.html) et le [tutoriel FastAPI](https://fastapi.tiangolo.com/tutorial/) accompagnent les exercices. Relisez les changements et leurs tests avant de choisir les contrôles à répéter dans [l’atelier d’automatisation](../05-automatisation-avancee/README.md).
