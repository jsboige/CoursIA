# Archives EML — quand peut-on lire une porte logique dans un neurone ?

[↑ Apprentissage symbolique](../../README.md) · [SL-12 · Réseaux de portes logiques différentiables](../../SL-12-DifferentiableLogicGateNetworks-Python.ipynb)

Une porte NAND renvoie 1 sauf lorsque ses deux entrées valent 1. Sur le carré unité, la surface `1 − x·y` passe par les quatre valeurs de cette table de vérité. Si un neurone épouse presque toute la surface, peut-on déjà le lire comme une porte NAND, puis assembler plusieurs neurones pour calculer la parité de trois bits ?

Les deux expériences conservées ici séparent ces questions. La première ajuste une fonction continue et mesure son erreur. La seconde change la façon de combiner les fonctions. Le cours actuel aborde le même désir d’interprétation par un autre chemin. Dans SL-12, on connaît d’avance les portes parmi lesquelles l’apprentissage devra choisir.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour comprendre le changement d’approche, lisez [les résultats sur huit entrées](#les-huit-entrées-de-la-parité) puis la note historique de SL-12. Pour retrouver les paramètres ou une perte d’entraînement, utilisez les sorties originales du registre. Ces expériences sont retirées du parcours d’exécution.

## Registre

| Fichier archivé | Verdict daté | Suite de la question | Décision |
|---|---|---|---|
| [EML-NAND-Explore](EML-NAND-Explore.ipynb) | INCONCLUSIF sur NAND, parité non confirmée. Archivé le 2026-07-04 | [Motivation de SL-12](../../SL-12-DifferentiableLogicGateNetworks-Python.ipynb), choix explicite de la porte | [Expérience initiale](https://github.com/jsboige/CoursIA/pull/4903) et [archivage](https://github.com/jsboige/CoursIA/pull/5304) |
| [EML-NAND-Compose](EML-NAND-Compose.ipynb) | PARTIELLEMENT CONFIRMÉ selon la synthèse du carnet. Archivé le 2026-07-04 | [SL-12](../../SL-12-DifferentiableLogicGateNetworks-Python.ipynb) reprend l’objectif de lisibilité. La comparaison des compositions EML s’arrête ici. | [Archivage des deux expériences](https://github.com/jsboige/CoursIA/pull/5304) |

## Approfondissements — Master

### Une surface et une table de vérité

Le premier carnet examine la proposition de [*EML Trees Are Universal Approximators*](https://arxiv.org/abs/2606.23179), de Joe Germany, Elie Abdo et Joseph Bakarji (22 juin 2026). Leur résumé décrit la fonction EML (Exp-Minus-Log), récemment introduite, comme « continuous analogue of NAND gates ». Le carnet ajuste un atome paramétré à la cible `1 − x·y` sur une grille de 11 × 11 points. Après 30 départs de l’optimisation, la cellule 7 conserve le meilleur vecteur de paramètres et une erreur quadratique moyenne de 0,010016. La cellule 8 donne une erreur absolue maximale de 0,253346.

La moyenne décrit l’ensemble de la grille. Le maximum suffit à écarter la tolérance de 0,01 exigée sur toute la grille, mais sa valeur seule ne dit pas où il se produit. Pour conclure sur les quatre entrées booléennes, il faudrait examiner ces quatre sorties et préciser la règle qui transforme une valeur continue en bit.

### Les huit entrées de la parité

Pour trois bits, on peut écrire en entier la table attendue. La sortie vaut 1 quand le nombre de bits à 1 est impair. Chaque réponse correcte représente donc un huitième de la note. Le meilleur score de l’architecture B, 0,625, correspond à **cinq réponses justes sur huit**.

| Expérience | Sortie conservée | Ce qu'on y apprend |
|---|---|---|
| Explore, chaîne de sept atomes et perceptron témoin | Exactitudes respectives de 0,250 et 0,750 | Le premier assemblage reste en retrait sur cette tâche. La perte quadratique de 0,250 et l’exactitude de 0,250 sont deux mesures distinctes. La cellule 15 affiche 0,500 pour chacune des huit entrées de l’arbre : l’exactitude se joue sur des écarts au seuil que cet affichage ne montre pas. |
| Compose, architecture A, cellule 6 | Un essai à 0,250 | Le témoin retrouve le résultat de la première expérience. |
| Compose, architecture B, cellule 8 | Un essai à 0,625 et neuf à 0,500 | Le mélange aléatoire des opérations franchit une fois le seuil de quatre bonnes réponses. Trois pertes affichent `NaN`. |
| Compose, architecture C, cellule 10 | Dix essais à 0,500 | La variante à deux flux reste à quatre bonnes réponses dans cette série d’essais. |

La cellule 12 de Compose qualifie le résultat de « partiellement confirmé ». Le meilleur essai de B reste isolé et les pertes indéfinies invitent à vérifier la stabilité numérique des compositions. On ne peut déduire de ce maximum ni la fréquence de réussite sur de nouveaux essais ni la capacité à traiter davantage de bits.

### La piste reprise dans SL-12

Dans [le carnet actuel](../../SL-12-DifferentiableLogicGateNetworks-Python.ipynb), une unité apprend une distribution sur les seize tables de vérité possibles pour deux entrées. À l’évaluation, le choix d’une porte permet d’inspecter ses quatre sorties. La section consacrée aux prédictions explique comment retrouver cette table à partir de l’indice retenu.

L’exécution sur processeur rapporte 8 261 bonnes réponses sur 10 000 images MNIST réduites à 20 × 20 pixels, après 2 000 itérations. On a changé de données et de tâche. Cette exactitude décrit un classifieur d’images. La question de la parité par composition EML garde les résultats du registre. Pour retrouver les conditions de l’étude de référence, consultez la [publication sur les réseaux de portes différentiables](https://arxiv.org/abs/2210.08277) de Petersen et al. (NeurIPS 2022). SL-12 s’appuie sur la bibliothèque `difflogic` de Felix Petersen.

## Provenance

La [veille expérimentale](https://github.com/jsboige/CoursIA/issues/4653) s’est achevée le 2 juillet 2026. Le [dépôt des carnets en archive](https://github.com/jsboige/CoursIA/pull/5304) a suivi le 4 juillet. Le [réalignement des résultats de Compose](https://github.com/jsboige/CoursIA/pull/20611) explique la distinction entre le témoin et les deux séries d’essais. Le chemin `SymbolicAI/Neurosymbolic-EML/` que SL-12 cite encore est l’emplacement d’avant l’archivage ; le dossier a ensuite [suivi la série vers ApprentissageSymbolique](https://github.com/jsboige/CoursIA/pull/32518). Pour reprendre l’expérience, conservez la référence à ces sorties et décrivez séparément tout nouveau protocole.
