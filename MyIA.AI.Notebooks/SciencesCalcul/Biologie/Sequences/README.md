# Séquences — quand le meilleur score désigne le mauvais endroit

[↑ Biologie](../README.md) · [Dynamiques](../Dynamiques/README.md) · [Structures](../Structures/README.md)

Sur la séquence d'indice 7 du jeu d'essai, on sait exactement où chercher. Le programme qui a fabriqué les données a placé le motif à la position 46. Pourtant, dans les deux versions du carnet, la recherche retient la position 132. Le score à cet endroit atteint 12,34 bits, contre 5,90 à l'endroit attendu.

Pour comprendre ce désaccord, il faut séparer deux questions. L'algorithme a-t-il trouvé le meilleur score possible ? Ce score récompense-t-il la correspondance que l'on voulait retrouver ? Le premier carnet permet de répondre à la première question jusque dans le détail d'un chemin. Le second montre pourquoi la réponse à la seconde demande un jeu d'essai dont on connaît l'histoire.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre le raisonnement algorithmique, commencez par deux mots courts et leurs alignements possibles. Pour lire les résultats d'un détecteur, allez directement aux [deux dénominateurs](#deux-dénominateurs-pour-les-mêmes-réponses). La dernière expérience sur l'estimation d'un motif suppose de connaître le principe du maximum de vraisemblance.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Alignement par programmation dynamique](Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) | Aligner deux séquences entières ou seulement deux fragments, retrouver le chemin choisi et contrôler son score. | Licence, Python et récurrences | [Compter les chemins](#autour-de-01--compter-les-chemins) |
| 02 | Motifs et poids positionnels en [Python](Sequences-02-Recherche-Motif-Poids-Positionnel-Python.ipynb) ou en [C#](Sequences-02-Recherche-Motif-Poids-Positionnel-CSharp.ipynb) | Lire un score en bits, comprendre ce que contrôle son seuil et mesurer les erreurs de localisation. | Licence, probabilités élémentaires | [Mesurer la précision et le rappel](#deux-dénominateurs-pour-les-mêmes-réponses) |

## Approfondissements — Licence

### Autour de 01 — Compter les chemins

Écrivez un mot le long des lignes d'une grille et l'autre le long des colonnes. À chaque pas, vous pouvez avancer dans le premier mot, dans le second ou dans les deux à la fois. Une diagonale place deux lettres face à face. Un pas horizontal ou vertical laisse une place vide, appelée *brèche*. L'alignement global doit consommer les deux mots en entier. L'alignement local peut choisir où commence et où finit la partie comparable.

Si ouvrir une brèche coûte plus cher que la prolonger, la meilleure suite dépend aussi du sens du dernier pas. La récurrence conserve donc trois possibilités à chaque case. Pour une brèche de longueur $k$, le carnet compte une ouverture et $k-1$ prolongations. Le contrôle sur des longueurs de 1 à 4 donne les pénalités −7, −8, −9 et −10.

Sur un alphabet de deux lettres, il existe 30 mots de longueur 1 à 4. On peut encore parcourir tous les alignements de leurs 900 paires ordonnées. Le carnet en examine 127 180. La programmation dynamique retrouve partout le maximum et fournit chaque fois un chemin valide. Le test local retrouve le même accord sur 196 paires de mots courts.

Mais qui vérifie que l'énumération a bien parcouru la grille ? Les nombres de Delannoy donnent un contrôle du nombre de chemins. Sur quatre grilles de référence, on en attend respectivement 3, 5, 25 et 321. Le carnet retrouve ces nombres, puis confronte le calcul à une autre implémentation, `Bio.Align.PairwiseAligner`.

| Mise à l'épreuve | Résultat observé |
|---|---|
| Choisir à chaque pas l'option immédiatement la plus avantageuse | Le choix glouton manque l'optimum sur 97 paires parmi les 100 essayées. |
| Modifier le calcul du coût des brèches | L'énumération révèle un désaccord avec la récurrence modifiée sur 210 des 900 paires. |
| Comparer les implémentations sur deux paires de protéines publiques | L'aligneur du carnet et celui de Biopython retrouvent les scores 437 pour les insulines et 288 pour les globines. |

### Le choix de la matrice

Un même accord entre deux lettres n'apporte pas toujours autant d'information. Il faut savoir quelle était sa probabilité de survenir par hasard. Le carnet construit une matrice de substitution à partir d'un modèle simple où toutes les substitutions vers une autre lettre sont équiprobables. Le score est un logarithme de rapport de probabilités. Sa moyenne sur les paires issues du modèle rejoint l'information mutuelle.

Cette simplification produit seulement deux valeurs de score. La comparaison avec BLOSUM62 montre tout ce qu'une table aussi courte laisse de côté. Même sur les données simulées, la qualité de l'alignement dépend du rapport entre le coût d'une substitution et celui d'une ouverture de brèche. À distance 0,3, la matrice ajustée à cette distance retrouve en moyenne 94 % des couples de positions attendus. Celle ajustée à 0,5 en retrouve 96,6 % avec les mêmes pénalités de brèche.

Sur les quatre distances étudiées, la proportion moyenne de couples correctement remis face à face descend de 0,996 à 0,592. À la plus grande distance, elle varie de 0,280 à 0,853 sur cinq jeux. Cette mesure porte sur les colonnes appariées. Un voisinage entier peut être décalé même si certaines paires restent correctes.

### Autour de 02 — Une fenêtre parmi beaucoup d'autres

Le deuxième carnet part d'exemples déjà alignés. Certaines colonnes imposent presque toujours la même lettre, d'autres en acceptent plusieurs. Une matrice de poids positionnelle (*PWM*) exprime, pour chaque colonne, le poids des lettres par rapport à leur fréquence dans le fond. Des pseudocomptes évitent qu'une lettre simplement absente du petit échantillon reçoive un poids infiniment défavorable.

Les douze positions du motif représentent ici 10,97 bits d'information. Cette valeur moyenne ne sert pas directement de seuil. Le détecteur parcourt de nombreuses fenêtres et retient la meilleure. C'est donc le **maximum par séquence** que le carnet observe sur 4 000 séquences de fond. Dans l'essai Python, environ 1 % de ces maxima dépassent 11,66 bits. Un seuil défini sur une fenêtre isolée répondrait à une question différente.

### Deux dénominateurs pour les mêmes réponses

Dans le jeu simulé en Python, 200 séquences contiennent un motif à une position connue. Le détecteur signale 89 séquences et localise correctement 88 sites, à deux positions près. Aucun des 40 leurres supplémentaires ne déclenche de réponse.

| Question | Calcul | Résultat |
|---|---|---:|
| Parmi les réponses annoncées, combien sont bien localisées ? | Précision, 88 sur 89 | 98,9 % |
| Parmi les sites présents, combien sont bien localisés ? | Rappel, 88 sur 200 | 44,0 % |

L'écart d'une unité entre 89 et 88 ramène à la séquence de l'ouverture. Une réponse peut dépasser le seuil et viser le mauvais endroit. Et une très bonne précision reste compatible avec plus de la moitié des sites manqués.

À données identiques, le mot consensus exact ne retrouve que 0,5 % des sites. Une écriture qui admet plusieurs lettres aux positions peu contraintes porte ce rappel à 25,5 %. Le tableau complet des poids atteint les 44,0 % ci-dessus. La version C# obtient 45,5 % avec sa propre calibration aléatoire. La comparaison des matrices et des scores à entrées fixées permet de situer l'origine de cet écart.

La version Python contrôle le calcul avec `Bio.motifs`. Les 48 positions testées concordent. Deux expériences vérifient ensuite d'où vient le signal. Après permutation des colonnes de la matrice, aucune des 200 séquences ne dépasse le seuil recalculé. Après brassage des séquences, deux le dépassent. La permutation conserve les profils des colonnes et perturbe leur ordre. Le brassage, lui, conserve la composition de chaque séquence et modifie l'ordre de ses lettres.

## Approfondissements — Licence avancée

### Quand les positions sont inconnues

La dernière expérience retire l'alignement fourni au départ. L'estimation alterne entre des poids attribués aux positions possibles et une nouvelle description du motif. Le modèle simplifié suppose une occurrence par séquence et omet le fond dans l'étape d'attribution des poids. Ces hypothèses limitent la comparaison avec le modèle de mélange présenté dans la bibliographie.

Sur cinq départs, aucun ne retrouve le site selon le critère du carnet à 25 itérations. À 150 itérations, deux y parviennent. L'un retrouve le consensus exact. Pour l'autre, une seule lettre sur douze concorde quand on compare les colonnes directement, et onze concordent après un décalage d'une position. La mesure doit donc préciser si elle évalue le motif, son emplacement ou les deux.

Un départ constitué d'une seule lettre devait rendre l'estimation impossible. Or le calcul remplace les probabilités nulles par un petit plancher positif. Dès la première itération, il peut à nouveau pondérer les fenêtres. L'expérience révèle une propriété de l'implémentation qui change le sens du contrôle.

## Installation — Pratique

Dans un environnement Python, ouvrez le dossier depuis la racine du dépôt.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib biopython
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Sequences
```

Le carnet 01 utilise le noyau `python3`. Son dernier contrôle fait appel aux services publics du NCBI pour lire quatre séquences protéiques. Les exemples de détection du 02 sont simulés localement. Pour leur version C#, suivez la [préparation de .NET Interactive](../../../../docs/reference/kernels-runtime.md) et sélectionnez `.net-csharp`.

Les exercices laissés à compléter portent notamment sur les pénalités des brèches, les matrices de substitution, l'effet des pseudocomptes, la portée du seuil par fenêtre et la symétrie entre les deux brins.

## Pour aller plus loin — Recherche

Quelle part du meilleur score local provient de la longueur des mots comparés ? Plus on propose de fragments, plus on offre au hasard d'occasions de produire une bonne correspondance. Les carnets ne donnent pas de probabilité de dépassement pour ce score d'alignement. Le contrôle du maximum par séquence dans le second carnet permet de formuler la question.

La récurrence d'alignement rejoint le [décodage de Viterbi](../../../NLP/03-HMM-Viterbi.ipynb). L'estimation du motif ouvre sur [l'inférence probabiliste](../../../Probas/Infer/README.md). Les [méthodes de recherche](../../../Search/README.md) permettent d'aborder le coût d'une exploration exhaustive. Les modèles de profil, l'alignement multiple et la recherche à grande échelle prolongent ces trois sujets.

## Ressources

- [Biopython](https://biopython.org/docs/latest/Tutorial/) fournit BLOSUM62, l'aligneur et les outils de calcul sur les motifs. Les références du carnet 01 documentent la provenance des séquences et les conditions de diffusion.
- La bibliographie du carnet 02 précise, pour les travaux de 1990 et de 1994 sur les motifs, les passages consultés et les choix propres à l'expérience.
- [Biologie](../README.md) présente la méthode commune. Le [catalogue](../../../../COURSE_CATALOG.generated.md) indique les noyaux et les états d'exécution.
