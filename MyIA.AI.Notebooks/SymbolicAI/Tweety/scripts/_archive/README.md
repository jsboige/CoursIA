# Archive des scripts Tweety — pourquoi séparer le graphe des règles ?

[↑ Série Tweety](../../README.md) · [05 · Argumentation abstraite](../../Tweety-05-Abstract-Argumentation-Python.ipynb) · [06 · Argumentation structurée](../../Tweety-06-Structured-Argumentation-Python.ipynb)

Deux arguments s’attaquent. On peut dessiner les flèches et chercher quels arguments accepter ensemble. On peut aussi demander d’où viennent les flèches. Quelles prémisses et quelles règles ont conduit à des conclusions incompatibles ?

L’ancien cinquième carnet passait d’une question à l’autre dans la même séance. Le script conservé ici a séparé ces deux gestes. Pour retrouver un exemple cité sous son ancien numéro, il faut regarder **ce qu’il prenait en entrée**, un graphe déjà donné ou une théorie dont le graphe restait à construire.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre un conflit depuis les prémisses, commencez par [les deux chemins vers une conclusion](#deux-chemins-vers-une-conclusion). Pour situer une ancienne cellule, consultez la [disposition par fonction](#disposition-par-fonction).

**Le script a déjà servi.** Il écrit des carnets dans le répertoire courant et peut supprimer un ancien fichier. Pour travailler sur les exemples, ouvrez directement les carnets de la série.

## Registre

| Script archivé | Verdict daté | Successeur | Décision |
|---|---|---|---|
| [reorganize_tweety.py](reorganize_tweety.py) | OBSOLETE le 2026-02-01, découpage terminé | Aucun script de remplacement. Le chapitre issu du découpage se lit en [Python](../../Tweety-06-Structured-Argumentation-Python.ipynb) et en [C#](../../Tweety-06-Structured-Argumentation-CSharp.ipynb). | [Classement du script historique](https://github.com/jsboige/CoursIA/commit/5ef0b8f1b798f473bcb0afc048602967253bf8c6) |

## Approfondissements — Licence et Master

### Deux chemins vers une conclusion

Dans le [05](../../Tweety-05-Abstract-Argumentation-Python.ipynb), un cycle à cinq sommets ne donne aucune extension stable. Sur le même graphe, la sémantique CF2 propose cinq paires. Les flèches restent en place, le critère de sélection change.

Dans le [06 en Python](../../Tweety-06-Structured-Argumentation-Python.ipynb), partez des faits `b` et `c`. Une règle permet de conclure `d` à partir de `b`. Une autre conduit de `b` et `c` à `a`, puis une dernière de `a` à `¬d`. ASPIC+ construit alors deux arguments qui se réfutent mutuellement. L’extension fondée affichée conserve les arguments qui établissent `b`, `c` et `a`. Elle laisse les deux conclusions adverses en suspens.

Le [06 en C#](../../Tweety-06-Structured-Argumentation-CSharp.ipynb) rend la construction inspectable en programmant les règles et les arguments avant d’interroger la bibliothèque. L’ancien sixième carnet, consacré aux extensions du cadre, a poursuivi son chemin dans le [07](../../Tweety-07-Extended-Frameworks-Python.ipynb). C’est ce décalage qui explique les renvois anciens vers le numéro 6.

### Disposition par fonction

| Fonction | Ce qu'on y apprend | Devenir |
|---|---|---|
| `read_notebook()` et `write_notebook()` | La lecture et la réécriture portent sur le document JSON entier. L’écriture remplace le contenu du chemin reçu. | Utilitaires propres à cette opération, sans reprise directe. L’[outillage courant](../../../../../scripts/notebook_tools/) est séparé du script. |
| `create_notebook_from_cells()` | Les cellules choisies sont réunies avec les métadonnées du carnet source dans un document au format 4.5. | Le découpage a produit des documents Python. La version C# actuelle permet d’étudier le même thème. |
| `main()` | Après sauvegarde, les cellules 0 et 1 servent aux deux volets. Les cellules 2 à 10 restent avec les graphes, les cellules 11 à 20 passent au chapitre structuré. La navigation est reconstruite. | Migration achevée. Si l’ancien 6 existe, le script réécrit ses liens, écrit le 7 puis supprime le fichier du 6. |

### Pourquoi les noms ne concordent plus

Le [renommage du dossier le 6 août 2026](https://github.com/jsboige/CoursIA/pull/9724) a précédé la [renumérotation du 15 septembre](https://github.com/jsboige/CoursIA/pull/16002). Cette dernière date figure dans l’en-tête du script, ajouté lors de la [mise en conformité du 25 septembre](https://github.com/jsboige/CoursIA/pull/17752). Elle concerne les noms des carnets. Le classement du script remonte à février.

On trouve ainsi dans le même fichier l’entrée ancienne `Tweety-5-Abstract-Argumentation.ipynb` et la destination actuelle `Tweety-06-Structured-Argumentation-Python.ipynb`. Une sauvegarde de la première ne protégerait pas la seconde contre une réécriture. La [convention d’archivage](../../../../../docs/reference/_archive-convention.md) permet de conserver la trace de cette transformation et d’en retrouver le résultat sans la répéter.
