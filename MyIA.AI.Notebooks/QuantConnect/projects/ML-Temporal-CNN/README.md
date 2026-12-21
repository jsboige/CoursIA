# ML-Temporal-CNN — Prévoir la direction des grands titres de QQQ avec un CNN temporel

Ce projet LEAN reprend l'exemple 14 du chapitre 6 de *Hands-On AI Trading* (HandsOn Ex14). Chaque semaine, il entraîne un réseau convolutif Keras par titre pour les trois plus fortes pondérations de QQQ, et classe les quinze dernières barres journalières en hausse, baisse ou stabilité. Les prévisions dont la confiance dépasse 0,55 deviennent des poids de portefeuille, positifs à la hausse et négatifs à la baisse. Rejoué dans les conditions du livre, le projet obtient un Sharpe de 0,202, à la borne haute du balayage publié.

**Classe d'actifs :** Actions US (QQQ top-3)
**Cloud project ID :** aucun (exécution locale)

## Quatre clôtures pour donner un sens aux quinze précédentes

Le titre finit la semaine à 100. Il reste à 100 pendant trois séances puis clôture à 100,06. Ce mouvement de six centièmes suffit à donner la classe hausse à la dernière séquence observée. Avec un dernier cours de 100,04, la classe attendue aurait été la stabilité. D’où vient la frontière entre les deux réponses ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par [calculer la moyenne](#objectif--dater-la-réponse), puis suivez [le trajet des quinze barres](#de-la-fenêtre-au-portefeuille) jusqu’aux poids du portefeuille. Pour comparer une simulation au livre, vérifiez [les dates des mesures](#mesures--deux-périodes-pour-les-mêmes-réglages).

## Description

CNN Conv1D temporel pour la prévision de la direction des cours. Chaque exemple est une fenêtre glissante des 15 dernières barres journalières, décrites par cinq variables (ouverture, plus haut, plus bas, clôture, volume), en entrée d'un réseau de convolution 1D (`n_tsteps=15` dans [temporalcnn.py](temporalcnn.py), `tail(15)` dans [main.py](main.py)). La sortie classe le mouvement à venir en hausse, baisse ou stabilité.

## Objectif — Dater la réponse

Chaque exemple fourni au réseau contient quinze séances d’un titre. Pour chacune, il connaît l’ouverture, le plus haut, le plus bas, la clôture et le volume. Au soir de la quinzième séance, on dispose donc de tout ce qu’il faut pour prévoir la classe. Il reste **quatre clôtures à attendre** pour savoir si la prévision était juste.

La fonction `_prepare_data` compare la dernière clôture observée à la moyenne de cinq cours, celui du jour et les quatre suivants. L’écart relatif doit dépasser un point de base, soit 0,01 %, dans un sens ou dans l’autre pour quitter la classe stable.

| Cours du jour et quatre clôtures suivantes | Moyenne | Variation depuis 100 | Classe |
|---|---:|---:|---|
| 100, 100, 100, 100 et 100,04 | 100,008 | +0,008 % | Stable |
| 100, 100, 100, 100 et 100,06 | 100,012 | +0,012 % | Hausse |
| 100, 100, 100, 100 et 99,94 | 99,988 | −0,012 % | Baisse |

Un historique complet de 500 barres fournit ainsi 482 exemples. Deux exemples consécutifs partagent quatorze barres d’entrée et quatre cours de leur moyenne cible. Pour évaluer le modèle sur une période ultérieure, il faut veiller à ce que les réponses utilisées pour apprendre soient déjà connues à la date du premier test.

## De la fenêtre au portefeuille

Dans [temporalcnn.py](temporalcnn.py), trente filtres glissent sur quatre séances à la fois. Chacun peut reconnaître le même motif à douze endroits de la fenêtre. Le réseau sépare ensuite ces douze positions en trois groupes de quatre. Un motif apparu récemment peut ainsi avoir un effet différent du même motif en début de fenêtre.

<details>
<summary>Retrouver les dimensions et le recouvrement des trois groupes</summary>

Numérotez les quinze barres de 1 à 15. Le premier groupe contient les motifs qui commencent aux barres 1 à 4 et couvrent ensemble les barres 1 à 7. Le deuxième couvre les barres 5 à 11 et le dernier les barres 9 à 15. La séparation intervient **après** la première convolution.

Une convolution de largeur un combine ensuite les trente réponses à chaque position, avec ses propres coefficients dans chaque groupe. Les douze valeurs obtenues rejoignent une couche de sortie à trois classes. Le programme standardise les cinq variables sur les fenêtres d’apprentissage mises bout à bout et ajuste le réseau pendant vingt époques.

</details>

Au début de chaque semaine de bourse, [main.py](main.py) sélectionne par défaut les trois plus fortes pondérations de QQQ. Il programme l’entraînement de chaque modèle à 9 h, puis l’arbitrage deux minutes après l’ouverture. Une classe stable ou une confiance inférieure ou égale à 0,55 écarte le titre. Pour les autres, la confiance donne le poids, positif à la hausse, négatif à la baisse.

Si deux prévisions opposées obtiennent 0,75 et 0,60 de confiance, l’exposition brute atteindrait 135 %. Le programme divise les deux poids par 1,35 et vise environ +55,6 % et −44,4 %. Avec un seul achat à 0,75, il conserve une exposition de 75 %.

## Mesures — Deux périodes pour les mêmes réglages

Le [tableau de comparaison du chapitre 6](../../BOOK_MAPPING.md) distingue la période du programme et le rejeu de l’exemple 14 de *Hands-On AI Trading*. Le réglage de référence porte sur 500 barres et trois titres, avec un capital de départ de 100 000 dollars.

| Période rapportée | Sharpe | Rendement annualisé | Recul maximal |
|---|---:|---:|---:|
| Du 1er janvier 2015 au 1er janvier 2024 | 0,161 | 4,81 % | 31,7 % |
| Du 31 décembre 2018 au 1er avril 2024, conditions du livre | 0,202 | 6,11 % | 44,7 % |

Le rejeu compte 624 ordres et un gain net de 36,6 %. Son Sharpe se situe près de la borne haute lue sur la figure du livre. Cette concordance avec une plage de valeurs laisse ouverte la question de la stabilité hors échantillon. Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) signale en outre `tradeableDates=0` pour la première mesure. Vérifiez le calendrier avant de comparer les ordres d’un nouveau calcul.

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|----------|--------|
| Modèle | CNN Conv1D (Keras) : 30 filtres de largeur 4, trois régions temporelles, sortie à trois classes |
| Univers | QQQ top-3 (`universe_size` 3), resélectionné au début de chaque semaine |
| Rééquilibrage | hebdomadaire : entraînement à 9 h, ordres deux minutes après l'ouverture, le premier jour de bourse de la semaine |
| Historique d'apprentissage | 500 barres journalières par titre (`training_samples`) |
| Seuil de confiance | strictement supérieur à 0,55 |
| Période | 2015-01-01 → 2024-01-01 |

## Fichiers

- main.py - Stratégie (v1.0, CNN temporel)
- temporalcnn.py - Architecture du CNN, étiquettes et entraînement (le README d'origine citait ici un `research.ipynb`, qui ne figure pas dans le dossier)
- README.en.md - version anglaise de ce README

Le dossier réunit [le réseau et ses étiquettes](temporalcnn.py) et [l’algorithme de marché](main.py). Le [carnet Cloud consacré au CNN](../../Python/QC-Py-Cloud-07-TemporalCNN-Python.ipynb) se trouve dans la série Python. Il décrit une autre simulation, celle du projet `29816576`.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Temporal-CNN"`
**QC Cloud :** aucun identifiant de projet n'est enregistré pour ce dossier. Copier les fichiers dans un nouveau projet QC Cloud pour exécuter.

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Temporal-CNN"
```

Prévoyez les historiques des constituants de QQQ et un environnement compatible avec les imports Keras et TensorFlow du projet. Pour explorer l’effet de la profondeur d’historique, faites varier `training_samples` en maintenant `universe_size` à trois et relevez le nombre de titres qui franchissent le seuil chaque semaine.

## Références

- Hands-On AI Trading, Section 06, Exemple 14
- [Correspondance avec le livre](../../BOOK_MAPPING.md) : exemple 14 du chapitre 6 et son rejeu

[Retrouver les projets](../README.md) · [Comparer avec des variables calculées à trois échelles](../Temporal-CNN-Prediction/README.md)
