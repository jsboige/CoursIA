# Scripts Tweety — Quel carnet vient-on de vérifier ?

[↑ Série Tweety](../README.md) · [Scripts d’IA symbolique](../../scripts/README.md) · [Archive du découpage](_archive/README.md)

Vous venez de modifier le [carnet 12](../Tweety-12-Grounded-Via-TweetyProject-Python.ipynb). Vous demandez au vérificateur de le relire. Le programme termine normalement. Son rapport indique zéro erreur et zéro fichier manquant. Vous pourriez fermer le terminal. Regardez encore la ligne `notebooks_found`.

Zéro, elle aussi.

Le vérificateur cherche votre demande dans une liste de noms inscrite dans le script. Le carnet existe bien sur le disque. Son nom manque à cette liste. **La première information à chercher dans un compte rendu de vérification est le nom de ce qui a été vérifié.** Vous rencontrerez la même question en relisant les sorties des cellules, puis en comparant plusieurs solveurs sur un même problème de logique.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première lecture**, reproduisez le rapport vide et comparez-le à celui du carnet d’installation. Vous pouvez faire cette expérience sans Java.
- **Pour reprendre un carnet**, choisissez entre la lecture des résultats, une exécution séparée et la [mise à jour des sorties](#le-double-de-dix-neuf).
- **Pour préparer un cours de logique**, essayez de départager [deux réponses différentes à la même formule](#plusieurs-solutions-pour-une-formule).

## Parcours principal — Découverte et pratique

Placez-vous dans le dossier `Tweety`, un niveau au-dessus de ce README. Les premières commandes lisent les fichiers sans lancer les cellules.

```bash
python scripts/verify_all_tweety.py --quick --notebook Tweety-12 --json
python scripts/verify_all_tweety.py --quick --notebook Tweety-01-Setup-Python --json
python scripts/validate_syntax.py
```

| Étape | Point d’observation | Ce qu’on peut en conclure |
|---|---|---|
| 01 | [Structure du carnet](verify_all_tweety.py) | Le nom figure-t-il dans `notebooks` ? Vérifiez ensuite le JSON, le noyau déclaré et la présence de cellules de texte et de code. |
| 02 | [Syntaxe Python](validate_syntax.py) | Pour les fichiers effectivement ouverts, retrouvez la cellule et la ligne qu’un analyseur Python ne sait pas lire. |
| 03 | [Environnement du premier carnet](../Tweety-01-Setup-Python.ipynb) | Repérez les bibliothèques et les outils dont dépend le calcul envisagé. |
| 04 | [Démonstration de satisfaisabilité](sat_comparison_demo.py) | Comparez d’abord les réponses des solveurs sur une formule que vous savez vérifier à la main. |
| 05 | [Calibration](sat_calibration.py) | Cherchez des problèmes qui départagent les solveurs et discutez ce que leurs temps permettent d’affirmer. |

Le filtre `--notebook` retient la première correspondance pour chaque fragment fourni. Essayez `Tweety-07`, puis `Tweety-07b`. Pour obtenir les deux carnets dans le même rapport, donnez `--notebook Tweety-07,Tweety-07b`. Le champ `notebooks_expected` garde la taille de la liste complète du script. Lisez les noms retenus pour contrôler votre sélection.

L’analyseur de syntaxe possède sa propre liste. Il signale par `SKIP` un ancien nom du chapitre sur l’argumentation. Il passe les cellules de code à `ast.parse`. Une commande spéciale de Jupyter peut lui poser problème, tandis qu’un import parfaitement écrit peut échouer au démarrage. Les [tests de syntaxe](test_validate_syntax.py) permettent d’essayer ces contrôles sur de petits fichiers.

## Approfondissements — Licence et master

### Le double de dix-neuf

Imaginez une cellule qui affichait la valeur de `x`, alors égale à 19. Vous changez la source en `x = 21` suivi de `print(x)`, sans la relancer. La sortie enregistrée indique encore 19. La cellule suivante contient `print(2 * x)` et n’a aucune sortie. Sur un carnet d’essai construit ainsi, la reprise avec `--execute-missing` a laissé à l’écran **19 et 42**.

Lorsqu’une cellule a besoin d’une sortie, le script rejoue les cellules de code dans l’ordre pour reconstruire l’état du noyau. Il enregistre les nouveaux résultats pour les cellules sans sortie ou en erreur. Une ancienne sortie qui paraît valide peut donc rester à côté d’un résultat calculé avec la nouvelle valeur. Les autres effets du code, comme les écritures de fichiers, peuvent se reproduire eux aussi.

Avant toute reprise, lisez les sorties conservées.

```bash
python scripts/verify_all_tweety.py --quick --analyze-outputs --notebook Tweety-01-Setup-Python --json
```

Puis choisissez une méthode sur une copie de travail.

| Option | Effet à prévoir |
|---|---|
| `--execute` | Papermill exécute le carnet avec le noyau `python3` et vise un fichier voisin terminé par `.verified.ipynb`. |
| `--cell-by-cell` | Le client Jupyter suit les cellules une à une. Examinez les erreurs et la durée de chacune. |
| `--execute-missing` | La reprise peut réécrire le carnet source après avoir rejoué son code. |
| `--clean-errors` | Le script efface toutes les sorties des cellules qui contiennent une erreur et remplace leur compteur d’exécution par `null` dans le fichier. Conservez d’abord le diagnostic. |

Même pendant une exécution neuve, il faut rattacher chaque sortie à la bonne cellule. Le [test du canal IOPub](test_verify_tweety_iopub.py) démarre un vrai noyau et fait afficher deux messages différents. Un signal de fin resté en attente après le changement de répertoire pouvait faire perdre le premier message et le faire apparaître sous la cellule suivante.

### Plusieurs solutions pour une formule

La démonstration SAT demande s’il existe des valeurs de vérité qui rendent toutes les clauses vraies. Dans son premier problème, `[1, 2]` signifie que la première ou la deuxième variable doit être vraie. Le signe moins marque la négation. Les clauses suivantes sont `[-1, 3]` et `[2, -3]`.

Un solveur affiche `[2]`, un autre `[1, 2, 3]`. La démonstration montre les variables vraies de ce petit exemple. Vérifiez les deux propositions clause par clause. Si seule la deuxième variable est vraie, quelle partie de la deuxième clause suffit à la satisfaire ? Pouvez-vous trouver une autre solution ?

Le problème suivant impose à la fois `[1]` et `[-1]`. Le verdict attendu est `UNSAT`. Les [tests de la démonstration](test_sat_comparison_demo.py) prolongent le raisonnement avec les reines sur un échiquier et la coloration d’un cycle impair.

## Installation et prérequis

Python 3.10 ou plus récent suffit aux premières lectures. Pour les exemples SAT, installez le paquet `python-sat`, importé sous le nom `pysat`. Pour les tests du dossier, prévoyez aussi `pytest` et, pour le canal de sortie, `jupyter_client` et un noyau Python disponible.

```bash
python -m pip install python-sat pytest jupyter_client ipykernel
python -m pytest -q -ra scripts
python scripts/sat_comparison_demo.py
```

Pour les carnets qui interrogent TweetyProject depuis Python, vérifiez le JDK, JPype et les bibliothèques Java avec `python scripts/verify_all_tweety.py --check-env`. En mode `--quick` seul, le rapport peut afficher `environment_ready` à faux avec `environment` à `null`. Ajoutez `--check-env` à `--quick` pour demander explicitement le contrôle de l’environnement.

Le [script de téléchargement](download_tweety_tools.py) permet de sélectionner les bibliothèques et les ressources avec `--jars --resources`, le JDK 17 avec `--jdk`, Clingo avec `--clingo`, SPASS sous Linux avec `--spass` et les bibliothèques SAT natives avec `--native-sat`. Consultez `--help` avant de choisir `--all`. Les téléchargements écrivent sur disque. La préparation des JAR peut supprimer par défaut les anciennes versions de Tweety. Pour les conserver, utilisez `--keep-old-generations` et vérifiez ensuite quelle version sera chargée.

## Pour aller plus loin — Recherche

Lancez `python scripts/sat_calibration.py` pour comparer CaDiCaL, Glucose et MiniSat sur une grille de problèmes. Le script distingue un résultat, un dépassement du délai et une erreur. Les [tests de calibration](test_sat_calibration.py) montrent comment une erreur de chargement pouvait passer pour un calcul trop long. L’attente de dix secondes porte sur l’obtention du résultat. Le solveur peut encore travailler lorsque ce délai expire.

Le tableau désigne le plus rapide sur un passage et conserve le dernier verdict obtenu avec succès. Pour comparer les méthodes, relevez d’abord le verdict de chaque solveur. Gardez les mêmes clauses, répétez les mesures en faisant varier l’ordre de passage et examinez la dispersion des temps. Sur quels problèmes l’écart entre les solveurs dépasse-t-il les variations que vous observez en relançant le même programme ?

## Ressources — Tous niveaux

L’[archive des scripts](_archive/README.md) explique pourquoi le graphe d’attaque et les règles qui l’engendrent se lisent aujourd’hui dans des carnets distincts. L’ancien programme de migration peut remplacer ou supprimer des fichiers. Pour retrouver un exemple, suivez les liens du registre. Pour contrôler un carnet qui échappe aux listes de Tweety, consultez les [outils généraux du dépôt](../../../../scripts/notebook_tools/).
