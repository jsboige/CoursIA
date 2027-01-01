# Archives de 03-Deep-Learning — retrouver une expérience de compression

[↑ Cours de réseaux profonds](../README.md) · [Comparer les méthodes sur le même terrain](../DL-09g-Compression-Comparatif-A-vs-B-Python.ipynb)

Un élève entraîné par distillation atteint-il 86,42 % ou 86,20 % de bonnes réponses ? Le premier résultat figure dans l’ancien 3.9d, le second dans le 3.7 qui a repris l’expérience. Pour citer une mesure, il faut retrouver **l’exécution qui l’a produite**. Pour apprendre la méthode, ouvrez le successeur indiqué dans le registre.

Ces archives conservent les sorties historiques. Elles sont exclues du rendu, de la maintenance pédagogique et des réexécutions. Les dates du registre sont celles des fusions. La [convention d’archivage](../../../../docs/reference/_archive-convention.md) précise comment consigner la destination des contenus retirés.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le registre conduit du fichier retiré au support actuel. Le détail par section permet de retrouver une cellule, de suivre un exercice renuméroté ou de comparer deux exécutions.

## Registre

| Carnet archivé | Verdict daté | Successeur | Décision et révision |
|---|---|---|---|
| [3.9a · Quantification entière](3.9a-Compression-Quantization-INT8.ipynb) | FUSÉ le 2026-10-29 | [DL-09d · Quantification INT8](../DL-09d-Quantization-INT8-Calibration-Python.ipynb) | [PR #22513](https://github.com/jsboige/CoursIA/pull/22513) · [57e5f7cd](https://github.com/jsboige/CoursIA/commit/57e5f7cd6c2cb3427b29be4b482893179a879774) |
| [DL-09d · Distillation](3.9d-Compression-Distillation-from-scratch.ipynb) | ABSORBED le 2026-10-27 | [DL-07 · Distillation maître-élève](../DL-07-Distillation-Maitre-Eleve-Python.ipynb), expérience sur CIFAR-10 | [PR #22530](https://github.com/jsboige/CoursIA/pull/22530) · [2a39f8ba](https://github.com/jsboige/CoursIA/commit/2a39f8ba623efe1254a09e47702e06ab1a19136c) |
| [3.9f · Élagage](3.9f-Compression-Pruning-SOTA.ipynb) | FUSÉ le 2026-10-30 | [DL-09e · Compression avec les bibliothèques](../DL-09e-Compression-SOTA-Python.ipynb), partie B | [PR #22522](https://github.com/jsboige/CoursIA/pull/22522) · [58ca96ec](https://github.com/jsboige/CoursIA/commit/58ca96ec309552fa08f7711ef48bc765b9adf1c4) |

La fusion du 29 octobre avait placé la matière de 3.9a dans la partie II du 3.9. Depuis le 22 décembre 2026, [cette partie II forme son propre carnet](https://github.com/jsboige/CoursIA/pull/33283), numéroté 3.9d. Ce numéro désignait auparavant la distillation archivée ci-dessus : le 3.9d archivé et le 3.9d actuel sont deux carnets différents. Les trois fusions se réclament de [#22395](https://github.com/jsboige/CoursIA/issues/22395).

## Approfondissements — Licence et Master

| Expérience | Ce qu'on y apprend en confrontant les versions |
|---|---|
| [Quantification](#disposition-par-section--39a) | Calculer la perte de précision en prenant pour référence le réseau de la même exécution. |
| [Distillation](#disposition-par-section--39d) | Lire ensemble l’exactitude et la fiabilité des probabilités annoncées. |
| [Élagage](#disposition-par-section--39f) | Repérer le masque utilisé pour la mesure de latence. |

### Disposition par section — 3.9a

Le carnet 3.9 décrit le passage de FP32 à FP16 ou BF16. La question de 3.9a se poursuit dans le 3.9d. Comment répartir un nombre limité de valeurs entières sur l’intervalle utile à chaque couche du réseau ?

| Dans 3.9a | Dans 3.9d |
|---|---|
| Contrat, équation de quantification et terrain (sections 1 à 2) | Les sections 12 à 14 reprennent le contrat, le choix du pas et du zéro, puis le ResNet-20 sur CIFAR-10. |
| Poids et activations (sections 3 à 4) | Les sections 15 et 16 séparent la conversion des poids en INT8 et la détermination du pas des activations à la volée. |
| Calibration (sections 5 à 6) | Les sections 17 et 18 opposent la plage min/max au choix d’un seuil par divergence KL. |
| INT4 et résumé (section 7 et bilan) | La section 19 mesure la dégradation quand le nombre de niveaux disponibles diminue. La section 20 fait le bilan. |
| Exercices 1, 2 et 3 | La section 21 les reprend dans le même ordre, sous les numéros 5 à 7. On étudie le percentile, la divergence KL à 64 niveaux et la sensibilité par étage. |

En lisant les lignes FP32 puis INT4 pour les poids seuls, on trouve 0,9019 puis 0,8778 dans l’archive et 0,8984 puis 0,8686 dans le cours. Calculez la perte d’exactitude à l’intérieur de chaque exécution. Le rapport théorique de quatre entre les largeurs de FP32 et INT8 concerne les poids convertis. La taille du modèle enregistré et le temps de calcul se mesurent séparément.

### Disposition par section — 3.9d

Le carnet 3.7 reprend le terrain de 3.9d. Un ResNet-20 enseigne à un ResNet-8, avec 272 474 paramètres pour le maître et 78 042 pour l’élève. On compare l’élève qui apprend des étiquettes à celui qui reçoit aussi la distribution des réponses du maître.

| Dans 3.9d | Destination dans 3.7 | Traitement |
|---|---|---|
| Titre et contrat | Ouverture | Les questions sur le gain à budget égal, la température, les représentations intermédiaires et le coût sont complétées par le contrôle du facteur `T²` et la calibration. |
| Imports, graine, `DEV`, `EPOCHS`, `SEEDS`, `T_DEFAULT` et `ALPHA` | Préparation | Reprise des réglages. |
| Perte de distillation et lecture de la distribution (section 1) | section 1 | La masse des huit autres classes passe de 0,086 à 0,609 quand la température passe de 1 à 4. Le renvoi au contrôle du gradient devient interne. |
| CIFAR-10, `ResNetCifar`, descente de gradient, décroissance cosinus et augmentation (section 2) | section 2 | Reprise des architectures et du protocole. |
| `run_student` | section 2 | Le paramètre `tchr` permet de changer de maître. Le quatrième résultat rend le modèle entraîné pour mesurer sa calibration. |
| Entraînement du maître et élève témoin (section 3) | section 3 | Le témoin est entraîné seul sur trois graines. |
| Distillation sur les scores de sortie (section 4) | section 4 | Reprise de la comparaison à budget égal. |
| Indices intermédiaires de FitNets et lecture du gain (section 5) | section 5 | Reprise de `forward_with_hint`, des composantes de la perte, de `runs_hint`, de `delta_sigma` et des courbes par graine. |
| Températures 1, 2, 4 et 8 (section 6) | section 7 | Le balayage suit désormais l’étude de la calibration. |
| Tableau final, lecture et résumé | section 8 et synthèse | Les mesures sont refaites. L’erreur de calibration, la taille sérialisée et la latence rejoignent l’exactitude et le nombre de paramètres. |
| Étiquettes rares, similarité cosinus et température 16 | Exercices 2, 3 et 4 | Reprise des expériences et adaptation des renvois. |

Deux exceptions expliquent les différences de navigation. La rubrique « Pour aller plus loin » cède la place à la bibliographie et aux liens du carnet commun, ce qui évite de renvoyer le lecteur vers le carnet déjà ouvert. La numérotation change avec l’insertion de la calibration en section 6 et de l’exercice sur le dosage des cibles en première position. La bibliographie du 3.7 cite Hinton, Vinyals et Dean, *Distilling the Knowledge in a Neural Network* (2015), et Romero et al., *FitNets: Hints for Thin Deep Nets* (2015).

#### Ce que conserve la fusion du premier 3.7

L’ancien protocole sur Fashion-MNIST utilisait un perceptron multicouche, 1 500 étiquettes, cinq plis et quatre graines. Le gain sur les pertes par exemple s’accompagnait d’un écart d’exactitude inférieur au seuil retenu de deux écarts types. En passant à CIFAR-10, le cours garde la distinction entre **mieux prédire en moyenne** et **classer correctement davantage d’images**.

On retrouve la vérification numérique du facteur `T²` sur le gradient de la divergence KL (section 1), le test apparié de Diebold–Mariano sur les pertes par exemple (section 5), la mesure de l’erreur de calibration attendue, ou ECE (section 6), la taille et la latence (section 8). La section 9 rapproche quantification, distillation et régularisation par divergence KL dans l’apprentissage par retour humain. Les exercices 1 et 5 font varier le poids `α` et la qualité du maître.

Dans l’archive, l’exactitude passe de 0,8437 à 0,8642, soit un écart de 12,6 σ selon le calcul du carnet. Dans 3.7, elle passe de 0,8438 à 0,8620, soit 7,3 σ avec le même indicateur. L’ECE augmente de 0,0188 à 0,0526. L’élève classe donc mieux les images alors que ses niveaux de confiance reflètent moins bien ses fréquences de réussite.

### Disposition par section — 3.9f

L’ancien 3.9e sur la quantification avec `torch.ao` fournit la partie A du carnet commun. La partie B reprend l’élagage avec `torch.nn.utils.prune`. Les deux parties partagent l’entraînement initial du ResNet-20 sur CIFAR-10.

| Dans 3.9f | Dans 3.9e |
|---|---|
| Paysage de l’élagage et terrain (sections 1 à 2) | Le terrain est mutualisé en section 1. La partie B s’ouvre sur les choix de masque en section 7. |
| Masque par amplitude et `prune.l1_unstructured` (sections 3 à 4) | Les sections 8 et 9 comparent le calcul manuel à la bibliothèque. |
| Répartition locale ou globale et retrait de canaux (sections 5 à 6) | Les sections 10 et 11 distinguent le choix des coefficients et celui des structures. |
| Taille, vitesse et récapitulatif (sections 7 à 8) | Les sections 12 et 13 reprennent les mesures et la comparaison. |
| Exercices 1 à 3 | Les exercices 4 à 6 reprennent le réentraînement, l’élagage itératif et l’hypothèse du ticket gagnant. |

Attention au taux d’élagage. La démonstration manuelle essaie des masques de 50 %, 75 % et 90 %. Le chronométrage utilise un masque global de **75 %**. Dans l’archive, le lot de 64 images prend 30,7 ms sur le modèle dense et 33,8 ms avec le masque. Les tenseurs du `state_dict` passent de 1 071 à 2 129 Ko quand on garde les poids et leur masque. Après `prune.remove`, ils occupent de nouveau 1 071 Ko. Les zéros restent stockés dans des tenseurs denses.

## Vérification de la provenance

Pour retrouver un état précis, utilisez la révision du registre. Après l’archivage, [des renvois de 3.9d ont été adaptés](https://github.com/jsboige/CoursIA/pull/22513) et [des identifiants de carnets ont été attribués](https://github.com/jsboige/CoursIA/pull/32242). Certains chemins relatifs conservent le point de départ de l’ancien cours. Pour poursuivre la lecture, utilisez les destinations du registre, en particulier le 3.9d de quantification pour toute ancienne mention de 3.9a.
