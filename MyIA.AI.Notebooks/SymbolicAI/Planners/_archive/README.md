# Archive de Planners — du premier appel à Fast Downward à la comparaison des plans

[↑ Planification](../README.md) · [Prendre en main le moteur](../02-Classical/Planners-04-Fast-Downward-Python.ipynb) · [Construire la recherche en C#](../02-Classical/Planners-04-Fast-Downward-CSharp.ipynb)

Un robot a deux pinces. Pour transporter des balles entre deux pièces, il peut très bien n’en utiliser qu’une. Il atteindra le but. Combien de traversées aurait-il pu économiser ? Avec cet exemple de *Gripper*, on passe de la question « le plan fonctionne-t-il ? » à deux autres questions. Quel prix paie le robot pour l’exécuter ? Combien d’états le planificateur a-t-il dû examiner pour le trouver ?

Le premier cours réunissait la compilation du solveur, le choix des options et la lecture du plan dans un carnet C#. La série actuelle permet de changer un de ces éléments à la fois. L’archive reste utile lorsqu’une option de la ligne de commande explique un ancien résultat.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour étudier le robot, allez directement au [plan valide avec une seule pince](../02-Classical/Planners-06-Domains-Python.ipynb). Pour interpréter une trace de recherche, comparez [les deux expériences en C#](#deux-expériences-en-c). Le registre indique où poursuivre chaque manipulation. Les sorties de l’archive se consultent sur place, sans relancer son installateur.

## Registre

| Carnet archivé | Verdict daté | Successeur | Décision |
|---|---|---|---|
| [Fast-Downward-Legacy.ipynb](Fast-Downward-Legacy.ipynb) | OBSOLETE le 2026-03-04, cours réparti en série | [04 · Fast Downward en Python](../02-Classical/Planners-04-Fast-Downward-Python.ipynb) pour l’appel au solveur | [Découpage et copie initiale](https://github.com/jsboige/CoursIA/commit/83b88a320b56b78e1e3107373185686d79941426) |

## Approfondissements — Licence et Master

### Deux expériences en C#

Le [carnet 04 en C#](../02-Classical/Planners-04-Fast-Downward-CSharp.ipynb) n’est pas un portage du carnet archivé. Son premier domaine est un bac qui transporte des voitures. On écrit directement les variables à plusieurs valeurs de SAS+, les conditions d’application des opérateurs et leurs effets. Sur ce même problème, A* guidé par `hmax` et la recherche gloutonne guidée par `hFF` rendent tous deux un plan de coût 11. Leurs sorties indiquent respectivement 37 et 12 nœuds développés. Comme la stratégie **et** l’heuristique changent, l’écart ne mesure pas à lui seul l’effet de l’heuristique.

Plus loin, le carnet confie un autre problème, écrit en PDDL, au service Fast Downward 24.06.1. Le moteur traduit le domaine, instancie les actions et lance A* avec LM-cut. La sortie affiche deux actions pour un coût de 2. Comparer ce 2 au 11 du bac reviendrait à changer de problème au milieu de l’expérience. Le [carnet 13 sur la qualité des plans](../03-Advanced/Planners-13-Mesure-Qualite-Plans-Python.ipynb) fournit un tableau pour examiner ensemble succès, longueur, coût, états évalués et temps.

### Comment lire la trace de compilation

Dans la cellule 2 de l’archive, les sources sont déjà présentes. La compilation s’arrête avec le code 1, car le système ne trouve pas `cmake` dans le `PATH`. La dernière ligne annonce pourtant que le programme de lancement est initialisé. Les cellules 6 et 10 en donnent la clé. La commande peut être construite, mais l’exécutable `release` manque. Ces sorties renseignent sur la préparation de la recherche. Elles ne permettent pas de départager les heuristiques.

### Retrouver une section du premier cours

| Cellules de l’archive | Ce qu'on y apprend | Où poursuivre |
|---|---|---|
| 0–1, planification et optimisation | Décrire une action par ses préconditions et ses effets, puis choisir ce que l’on cherche à minimiser. | [01 · STRIPS](../01-Foundation/Planners-01-Introduction-Python.ipynb) et [07 · ordonnancement avec OR-Tools](../03-Advanced/Planners-07-OR-Tools-Python.ipynb) |
| 2, `FastDownwardRunner` | Le programme C# prévoit de télécharger la version 24.06.1 si nécessaire, de la compiler puis de lancer une commande. | [00 · préparer l’environnement](../00-Environment/Planners-00-Setup-Python.ipynb) et [04 · interroger le service HTTP](../02-Classical/Planners-04-Fast-Downward-Python.ipynb), fourni par l’image Docker `jsboige/coursia-fast-downward` |
| 4–15, 19, 21 et 25, commandes et validation | Distinguer traduction, recherche et contrôle du plan. Les alias et limites de temps ou de mémoire expliquent la forme des anciennes commandes. | [04 · configurations de recherche](../02-Classical/Planners-04-Fast-Downward-Python.ipynb) et [06 · domaines et validité](../02-Classical/Planners-06-Domains-Python.ipynb) pour les exemples |
| 17–44 et 47–57, heuristiques | Estimer ce qui reste à faire à partir d’un problème simplifié. | [05 · heuristiques](../02-Classical/Planners-05-Heuristics-Python.ipynb) reprend notamment `hadd`, `hmax`, FF et LM-cut. Le [carnet 04](../02-Classical/Planners-04-Fast-Downward-Python.ipynb) lance aussi une recherche avec `cg` et situe `cea` et *merge-and-shrink* dans un tableau. iPDB, l’*operator counting* et l’optimisation *post hoc* n’apparaissent dans aucun carnet actuel de la série. |
| 23, 59, 61, 63, 65, 67 et 68, configurations avancées | Combiner des recherches en portfolios, adapter les coûts, optimiser *post hoc*, réduire les étiquettes et choisir des collections de motifs. | Référence historique pour ces réglages et le contexte des compétitions, sans chapitre équivalent dédié. |
| 46 et 58, exercices | Les deux sorties invitent encore à compléter le code. | Amorces conservées sans corrigé ni reprise directe. |

### Lire les dates du fichier

Le [premier support du 24 mai 2024](https://github.com/jsboige/CoursIA/commit/0da5e56a98eb6f62c703bed0f6a2b06f9dde76c0), `Fast-Downward.ipynb`, a [rejoint SymbolicAI le 31 janvier 2025](https://github.com/jsboige/CoursIA/commit/a7848f07540744b9eccfb9f5bd8077ccb9fe0f6b). Le 4 mars 2026 est la date d’auteur du découpage. Git enregistre le 10 mars comme date de validation de cette même révision. Le [retrait du fichier du cours initial](https://github.com/jsboige/CoursIA/commit/a10fb3bc53a89860ef3def900ff0bd3391286f5c) est daté du 5 mars.

La copie était intégrale lors du découpage. Une [réexécution au printemps](https://github.com/jsboige/CoursIA/pull/384) a été suivie d’une [autre passe](https://github.com/jsboige/CoursIA/pull/542), de [l’ajout d’un lien le 23 mai](https://github.com/jsboige/CoursIA/pull/1487) et d’une [nouvelle exécution le 3 juin](https://github.com/jsboige/CoursIA/pull/2204). Le [nettoyage des chemins](https://github.com/jsboige/CoursIA/pull/3487) a été [complété](https://github.com/jsboige/CoursIA/pull/3891) avant la [correction des accents](https://github.com/jsboige/CoursIA/pull/7261). Le dossier a [pris le nom `_archive` le 6 août](https://github.com/jsboige/CoursIA/pull/9724). Les normalisations des [5](https://github.com/jsboige/CoursIA/pull/14716) et [15 septembre](https://github.com/jsboige/CoursIA/pull/15958) ont encore modifié sa représentation.

Le [registre des traductions](../../../../translations/planners/planners.csv) suit le carnet sous son chemin actuel, dans `_archive/`. Le [relevé PDDL](../../../../docs/ledgers/3801-sota-axe2.md) et le [rapprochement des décomptes](../../../../docs/archive/reference/notebook-counts-reconciliation.md) explicitent son exclusion du parcours. Les évolutions pédagogiques se poursuivent dans la série, selon la [convention d’archivage](../../../../docs/reference/_archive-convention.md).
