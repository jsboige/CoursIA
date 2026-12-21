# Analyse de code — Quelle modification mérite de passer en premier ?

[← Débogage et refactorisation](../demo-2-debug-refactor/README.md) · [Assistant développeur](../README.md) · [Création de code →](../../04-creation-code/README.md)

La méthode de recherche des tâches contient une boucle, une condition et un choix entre deux champs. La méthode de sauvegarde tient en quelques lignes. Si vous deviez décider où consacrer la prochaine heure de travail, commenceriez-vous par la plus compliquée ?

Dans le [gestionnaire de tâches](../demo-2-debug-refactor/ressources/projet-buggy/app.py), la méthode la plus courte des deux peut laisser un fichier incomplet. Pour choisir une priorité, il faut joindre à la lecture de la structure une observation du comportement et une estimation de ses conséquences. Au terme de cette séance d’environ 40 minutes, votre lecteur devra pouvoir vérifier pourquoi vous proposez d’intervenir à un endroit précis.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour lire le programme**, partez de [la carte des responsabilités](#parcours-principal--découverte).
- **Pour vérifier les chiffres d’un rapport**, préparez [une copie](#installation--une-mesure-sur-une-copie) et suivez [le relevé des méthodes](#approfondissements--une-mesure-avec-sa-convention).
- **Pour mener une revue collective**, utilisez [la grille de décision](#pour-aller-plus-loin--recherche) et confrontez deux ordres de priorité.

## Parcours principal — Découverte

| Question | Où regarder dans [`app.py`](../demo-2-debug-refactor/ressources/projet-buggy/app.py) | Ce qu'on y apprend |
|---|---|---|
| Qui orchestre la démonstration ? | `main` crée deux tâches, les confie au gestionnaire et demande une sauvegarde. | Le point d’entrée fournit un premier scénario de lecture. |
| Qui détient l’état ? | `Task` conserve le titre, les étiquettes, les dates et le statut. | Deux instances peuvent dépendre l’une de l’autre en partageant une liste, sans appel direct entre elles. |
| Qui fait évoluer la collection ? | `TaskManager` attribue les identifiants, filtre, recherche, calcule des statistiques et gère les fichiers. | Le nombre de raisons possibles de modifier une classe aide à interroger sa cohésion. |
| Qui choisit la représentation des données ? | `Task.to_dict` transmet les dates, `TaskManager.save_to_file` envoie les dictionnaires à `json.dump`. | La difficulté se situe ici dans l’accord entre le format produit et le format attendu. |

Dessinez d’abord un graphe des imports. Vous y verrez `json` et `datetime`, deux modules de la bibliothèque standard. Dessinez maintenant le trajet d’une sauvegarde. Le second dessin explique pourquoi une donnée produite à un endroit pose problème un peu plus loin.

```mermaid
flowchart LR
    A["main"] --> B["TaskManager.save_to_file"]
    B --> C["Task.to_dict"]
    C -->|dates et autres champs| D["Dictionnaires"]
    D --> E["json.dump"]
    E --> F["tasks.json"]
```

Le dernier segment décrit l’écriture tentée. Il faut relire le fichier pour établir que l’opération a abouti. Si vous avez fait [la séance précédente](../demo-2-debug-refactor/README.md), comparez votre version corrigée à l’original avant de reprendre son diagnostic.

## Approfondissements — Une mesure avec sa convention

### Compter ce que contient le fichier

Enregistrez le code suivant dans `releve.py` à côté de la copie de `app.py`. Le module `ast` de Python lit la structure du programme sans exécuter sa fonction principale.

```python
import ast
from pathlib import Path

source = Path("app.py").read_text(encoding="utf-8")
arbre = ast.parse(source)
for classe in arbre.body:
    if isinstance(classe, ast.ClassDef):
        methodes = [
            ligne.name for ligne in classe.body
            if isinstance(ligne, (ast.FunctionDef, ast.AsyncFunctionDef))
        ]
        print(classe.name, len(methodes), methodes)
```

Sur le fichier fourni, `python releve.py` trouve quatre méthodes dans `Task` et onze dans `TaskManager`. Ce relevé inclut `__init__` et compte les définitions directement dans le corps de chaque classe. Il ignore les méthodes héritées. Classez les méthodes par responsabilité. Lesquelles devraient changer si vous remplaciez le format JSON ?

### Choisir une mesure qui répond à la question

| Indicateur | Méthode de lecture | Limite à mentionner |
|---|---|---|
| Complexité cyclomatique | Examinez les chemins indépendants du graphe de contrôle. Dans `search_tasks`, repérez la boucle, le test et le `or`. | Le comptage des expressions booléennes dépend de la convention de l’outil. Indiquez sa version et ses options avec le résultat. |
| Couplage | Comparez le graphe d’imports, les appels et les objets partagés. | Un graphe d’imports statique peut manquer un chargement dynamique ou une dépendance à un format de données. |
| Couverture des tests | Fixez la suite exécutée, le périmètre et le choix entre lignes et branches. | Une ligne exécutée peut produire une valeur que personne ne vérifie. |
| Documentation | Cherchez les contrats de suppression, de chargement et de recherche. | Une méthode commentée peut encore laisser indéterminé le sort des données en cas d’erreur. |

Un seuil de dix pour la complexité ou une alerte sur une fonction longue peut servir à sélectionner un passage à relire. Avant d’extraire une méthode, cherchez la difficulté précise que cette extraction ferait disparaître. Faites de même pour une répétition, un nom ambigu ou un groupe de paramètres qui revient souvent.

## Installation — Une mesure sur une copie

Placez [le fichier de démonstration](../demo-2-debug-refactor/ressources/projet-buggy/app.py) et `releve.py` dans un répertoire neuf. Python 3 suffit pour cette mesure. Si vous lancez ensuite `app.py`, utilisez ce même répertoire sans fichier `tasks.json` à conserver.

Pour une lecture assistée, ouvrez [Claude Code](../../docs/INSTALLATION-CLAUDE-CODE.md) dans la copie et formulez une demande dont vous pourrez vérifier les réponses.

> Analyse @app.py sans le modifier. Pour chaque constat, cite la méthode et la ligne, distingue l’effet observé du risque supposé et propose un essai qui pourrait te donner tort. Pour chaque chiffre, donne la méthode de calcul ou marque la mesure comme indisponible.

## Pour aller plus loin — Recherche

Préparez `quality-report.md` pour la [tâche 7](../taches-demo.md). Commencez par une décision et sa justification en deux phrases. Ajoutez la version du fichier, les mesures reproductibles, le graphe, les limites de l’analyse et les priorités.

| Constat de départ | Conséquence à évaluer | Vérification à proposer |
|---|---|---|
| L’écriture peut s’interrompre après ouverture du fichier. | La dernière sauvegarde valide risque d’être perdue. | Provoquer une erreur de conversion sur une copie et vérifier que la version précédente reste lisible après correction. |
| Des tâches partagent des étiquettes. | Un filtre peut inclure une tâche qui ne devrait pas apparaître. | Ajouter une étiquette à une seule tâche et contrôler les deux résultats du filtrage. |
| La recherche distingue minuscules et majuscules. | Le résultat peut surprendre selon les attentes des utilisateurs. | Obtenir une règle explicite, puis tester deux graphies du même mot. |

Pour une première période de deux semaines, choisissez les comportements à protéger et les tests associés. Pour la suivante, proposez une réorganisation dont l’intérêt pourra être mesuré. Si vous attribuez une note globale de A à F, publiez votre barème et indiquez comment vous traitez les données manquantes. La priorité changerait-elle si les tâches étaient jetables et les filtres utilisés en permanence ?

## Ressources — Tous niveaux

- La [référence de `ast`](https://docs.python.org/3/library/ast.html) précise ce que représente chaque nœud.
- Le [programme de statistiques](../../notebooks/examples/sample_project/main.py) offre un second terrain pour comparer appels et imports.
- Le [carnet Vibe-05](../../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb) illustre la proposition d’un message de commit et un contrôle automatisé de contenu.
- L’[atelier de création de code](../../04-creation-code/README.md) permet d’appliquer ces critères dès la conception.
