# Débogage et refactorisation — Pourquoi les deux tâches ont-elles les mêmes étiquettes ?

[← Commits et revue](../demo-1-commit-review/README.md) · [Assistant développeur](../README.md) · [Analyse de code →](../demo-3-analyse-code/README.md)

La première tâche consiste à faire les courses. Vous lui ajoutez l’étiquette `urgent`. La seconde consiste à réviser Python et reçoit `étude`. À l’écran, chacune porte les deux étiquettes. Quelques lignes plus bas, le programme s’arrête en tentant de sauvegarder les tâches.

Par quel défaut commencer ? Les étiquettes sont déjà fausses avant l’écriture du fichier. Vous pouvez donc étudier leur comportement sans ouvrir un seul fichier JSON. C’est le fil conducteur de cette séance d’environ 50 minutes. Isolez un symptôme, écrivez un test qui le rend visible, corrigez sa cause, puis améliorez la structure du code en conservant les résultats acquis.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour mener l’enquête**, ouvrez le [programme fourni](ressources/projet-buggy/app.py) à côté du [parcours](#parcours-principal--découverte).
- **Pour tester sans risque pour vos données**, préparez [une copie de travail](#installation--une-copie-et-un-fichier-jetable) avant toute exécution.
- **Pour réorganiser le code**, définissez d’abord [ce que la sauvegarde doit préserver](#approfondissements--retrouver-la-même-tâche-après-lecture), puis essayez [les variantes](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape dans [`app.py`](ressources/projet-buggy/app.py) | Question à poser | Ce qu'on y apprend |
|---|---|---|
| `main` | À laquelle des deux tâches a-t-on ajouté chaque étiquette ? | Les deux instructions visent des objets distincts. |
| `Task.__init__` | Quelle liste reçoit une tâche lorsque l’appelant omet `tags` ? | La liste `DEFAULT_TAGS` existe déjà quand le constructeur est appelé. |
| `Task.add_tag` | Que modifie `append` ? | La liste est modifiée sur place. Deux attributs qui désignent cette même liste rendent la mutation visible sur les deux tâches. |
| `Task.to_dict` | Sous quelle forme les dates quittent-elles l’objet ? | Le dictionnaire contient encore des objets `datetime`. L’encodeur JSON par défaut ne sait pas les représenter directement. |

### Réduire le problème à deux objets

Depuis le dossier de votre copie, essayez ces lignes dans une nouvelle session Python.

```python
from app import Task

courses = Task("Courses")
revision = Task("Révision")
courses.add_tag("urgent")
print(courses.tags is revision.tags)
print(revision.tags)
```

Le programme fourni affiche `True` puis `['urgent']`. La comparaison d’identité avec `is` explique ce que la simple égalité de deux listes aurait laissé incertain. Remontez maintenant du symptôme à la règle métier. Une tâche doit pouvoir recevoir une étiquette sans modifier sa voisine.

Dans la copie, créez `test_app.py` à côté de `app.py`.

```python
import unittest
from app import Task


class TestEtiquettes(unittest.TestCase):
    def test_deux_taches_independantes(self):
        premiere = Task("Courses")
        seconde = Task("Révision")
        premiere.add_tag("urgent")
        self.assertEqual(seconde.tags, [])
```

Lancez `python -m unittest -v test_app`. Sur la version fournie, l’assertion échoue. Faites ensuite une demande ciblée à l’assistant.

> Compare @app.py et @test_app.py. Explique à quel moment la liste est créée. Propose le plus petit changement qui donnerait sa propre liste à chaque nouvelle tâche. Montre séparément ce qui se passerait si je fournissais moi-même une liste.

Remplacer la valeur par défaut par `None` et créer une liste dans le constructeur traite le premier cas. Il reste à décider si la tâche doit conserver une référence à la liste fournie ou en recevoir une copie. Écrivez un second test pour cette décision.

## Approfondissements — Retrouver la même tâche après lecture

### Distinguer une écriture réussie d’un aller-retour fidèle

Dans `save_to_file`, l’ouverture en écriture précède `json.dump`. La conversion d’une date peut donc échouer après le début de l’écriture. Un fichier nommé `tasks.json` peut exister et rester illisible. Pour corriger le format, choisissez une représentation de la date, par exemple une chaîne ISO 8601, et définissez comment la relire. Traitez aussi la date d’achèvement encore absente pour une tâche en cours.

Vérifiez ensuite le chargement indépendamment de la sauvegarde. Préparez à la main un fichier JSON valide avec une tâche terminée, un identifiant connu et deux dates distinctes. Dans le code fourni, `load_from_file` reprend le statut, mais recrée la date de création, laisse l’identifiant et la date d’achèvement à `None` et conserve l’ancien compteur `next_id`.

Pour tester votre correction, relisez la tâche dans un gestionnaire neuf, comparez les champs, puis ajoutez une autre tâche. L’identifiant suivant doit rester disponible. Décidez aussi si un chargement doit remplacer les tâches en mémoire ou les fusionner. Comment conserveriez-vous la dernière sauvegarde valide si une nouvelle écriture échouait ?

### Écrire les règles qui manquent

| Essai | Comportement du programme fourni | Décision à formaliser |
|---|---|---|
| Statistiques sans tâche | `ZeroDivisionError` lors du calcul du taux | Distinguer une activité nulle d’un taux indéfini. |
| Suppression d’un identifiant absent | `get_task` renvoie `None`, puis la suppression lève `ValueError`. | Choisir le résultat attendu d’une suppression répétée. |
| Lecture d’un fichier absent | `FileNotFoundError` | Distinguer un premier démarrage d’un fichier que l’utilisateur s’attendait à retrouver. |
| Filtrage avec `gestionnaire.get_tasks_by_tag("Urgent")` | Si la seule étiquette est `urgent`, le résultat est `[]`. | Décider si la casse fait partie de l’identité d’une étiquette. |

## Installation — Une copie et un fichier jetable

Copiez [`app.py`](ressources/projet-buggy/app.py) dans un nouveau dossier vide. Le programme utilise la bibliothèque standard de Python 3. Lancez-le depuis ce dossier, en vérifiant que vous n’y conservez aucun `tasks.json` utile. Le fichier est ouvert en écriture dans le répertoire courant.

```bash
python app.py
```

Avant toute correction, vous devriez voir deux listes identiques, puis des statistiques sur deux tâches en attente et enfin une erreur de sérialisation de `datetime`. Pour la partie assistée, ouvrez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans la copie. Gardez le programme d’origine comme témoin.

## Pour aller plus loin — Recherche

Après chaque correction, rejouez les tests et relisez la différence. Lorsque les comportements retenus sont couverts, essayez d’extraire la conversion JSON du gestionnaire. À ce stade, les mêmes tests doivent passer avant et après le déplacement du code.

Transférez la démarche à trois exercices courts.

- **Stock.** Avec trois unités à cinq euros, prévoyez la valeur du stock, puis tentez de retirer quatre unités. Quel état doit rester inchangé en cas de refus ?
- **Cache.** Un cache à éviction du moins récemment utilisé conserve les valeurs et leur ordre d’accès. Videz-le, ajoutez de nouvelles clés et provoquez une éviction. Une ancienne clé peut-elle encore intervenir ?
- **Commandes.** Séparez création, modification et suppression d’une fiche. Pour chaque commande, précisez quelle information conserver afin de pouvoir annuler son effet. La signature d’une méthode `undo` suffit-elle à reconstruire la fiche supprimée ?

Remettez la copie corrigée, les tests, la version réorganisée et un historique qui permet de retrouver séparément chaque correction et chaque refactorisation.

## Ressources — Tous niveaux

- Le [tutoriel Python](https://docs.python.org/3/tutorial/controlflow.html) explique quand les arguments par défaut sont évalués.
- Les références de [`json`](https://docs.python.org/3/library/json.html) et [`unittest`](https://docs.python.org/3/library/unittest.html) précisent les conversions et les assertions disponibles.
- Les [tâches 3 à 6](../taches-demo.md) prolongent le débogage et la [séance d’analyse](../demo-3-analyse-code/README.md) invite à classer les changements par priorité.
