# ML-Ensemble — Combiner Ridge, forêt aléatoire et gradient boosting sur trente actions

Ce projet LEAN fait la moyenne de trois modèles — une régression Ridge et deux classifieurs, forêt aléatoire et gradient boosting — pour classer chaque lundi trente grandes capitalisations américaines et en détenir au plus douze. Sur 29 titres et la période 2020–2025, le [carnet de recherche](quantbook.ipynb) obtient un Sharpe de 0,928 contre 0,975 pour SPY conservé, et conclut `NO BEATS`.

**Classe d'actifs :** Actions US (30 grandes capitalisations)
**ID projet Cloud :** `35167240` d'après le [relevé Cloud](../../../../docs/qc/qc-strategies-status.md)

## Que vaut la moyenne de trois prévisions ?

La régression prévoit une perte de 1 %. La forêt et le gradient boosting donnent chacun 48 % de chances à une hausse. Les trois modèles penchent donc vers une baisse. Pourtant, en faisant la moyenne de −0,01, 0,48 et 0,48, on obtient 0,317. Le titre franchit largement le seuil d’achat de 0,005. Comment expliquer ce paradoxe ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Refaites [le calcul du score](#objectif--donner-une-unité-au-score) avant de lire les courbes. Pour juger la sélection, comparez ensuite [les mêmes jours de marché](#mesures--choisir-les-titres-ou-détenir-le-panier) en changeant seulement la façon de choisir les actions.

## Objectif — Donner une unité au score

Dans [main.py](main.py), la régression Ridge estime le rendement du lendemain. Les deux classifieurs estiment la probabilité que ce rendement soit positif. La moyenne donne à chacun le même coefficient, mais les rendements s’expriment couramment en millièmes et les probabilités en dixièmes. Le score dépend donc surtout des deux classifieurs. Le lire comme un rendement de 31,7 % ou comme une probabilité de hausse de 31,7 % serait tout aussi trompeur.

Le programme soustrait de 1 l’écart-type des trois sorties et appelle le résultat « confiance ». Dans notre exemple, elle vaut environ 0,769 et dépasse elle aussi son seuil de 0,6. Le titre reste candidat à l’achat. Dans le [carnet](quantbook.ipynb), **tous les scores observés** franchissent 0,005 et toutes les confiances dépassent 0,6. C’est le rang parmi les candidats qui décide.

Le carnet essaie alors une unité commune. À partir du rendement prévu et de la dispersion des résidus d’apprentissage, il estime une probabilité de hausse sous hypothèse gaussienne. Il fait la moyenne des trois probabilités et exige qu’elle dépasse 0,5. On peut enfin distinguer un vote majoritaire d’une décision unanime.

## Mesures — Choisir les titres ou détenir le panier

Sur les trente titres demandés, SQ ne renvoie aucun cours. Les vingt-neuf autres couvrent 2020–2025. Avec une réestimation toutes les vingt séances sur l’historique disponible et un classement quotidien, le carnet obtient 1 367 rendements comparables à SPY du 24 juillet 2020 au 31 décembre 2025. Il calcule le Sharpe à taux sans risque nul.

| Règle du carnet | Exposition moyenne | Sharpe | Rendement annualisé | Recul maximal | Sharpe médian des tirages |
|---|---:|---:|---:|---:|---:|
| Score initial | 95,0 % | 0,928 | 21,3 % | 40,1 % | 0,950 |
| Probabilités, accord d’au moins deux modèles | 92,7 % | 0,988 | 23,3 % | 40,2 % | 0,999 |
| Probabilités, unanimité | 82,5 % | 1,017 | 22,3 % | 35,1 % | 1,054 |
| Panier équipondéré | 95,0 % | 0,943 | 20,8 % | 39,3 % | — |
| SPY conservé | — | 0,975 | 16,4 % | 24,5 % | — |

L’unanimité donne le meilleur Sharpe des trois variantes. Elle réduit aussi l’exposition. Pour isoler le choix des titres, le carnet tire au hasard le même nombre de positions chaque jour dans le même univers. L’unanimité ne dépasse que sept des vingt tirages, la règle initiale neuf. Le verdict **`NO BEATS`** résume cette comparaison. Vingt tirages sur une liste fixe ne suffisent pas à établir une équivalence générale.

**Verdict de recherche** (carnet) : **NO BEATS** — sur 29 titres et 2020-2025, l'ensemble obtient un Sharpe de 0,928 (taux sans risque nul) contre 0,975 pour SPY buy-and-hold. Il ne choisit pas mieux qu'un tirage au hasard des titres dans le même univers (médiane de 20 tirages : 0,950), et un portefeuille équipondéré des 29 titres fait aussi bien (0,943).

<details>
<summary>Vérifier la date des données dans LEAN</summary>

Le lundi, trente minutes après l’ouverture, le programme planifie le rééquilibrage et l’apprentissage sur les trente titres. Après le filtre de confiance, il vise au plus douze positions de 8 % chacune, soit 96 % si toutes les places sont prises.

Comparez `PrepareFeatures` et `GetFeatures` au même jour t. À l’apprentissage, `returns.shift(1)` fournit le rendement de la veille. À la prédiction, `returns.iloc[-1]` fournit le dernier rendement. Les décalages de cinq et vingt séances diffèrent aussi d’un cran. Pour le momentum, le quotient des cours aux positions −1 et −5 ne couvre que quatre intervalles. Au total, cinq des douze entrées peuvent différer à date égale. Le contrôle du carnet sur une série tronquée vérifie son propre calcul.

Le [relevé Cloud](../../../../docs/qc/qc-strategies-status.md) identifie le projet `35167240`, essai `ensemble-2018-2025-status25`. Il indique un Sharpe de 0,724, un rendement annualisé de 18,80 % et un recul maximal de 39,4 % pour cette simulation hebdomadaire.

</details>

## Description — Trois modèles, une moyenne

Stratégie ML d'ensemble combinant la régression Ridge, le Random Forest et le Gradient Boosting sur un univers de 30 actions. Rebalancement hebdomadaire avec ré-entraînement hebdomadaire (chaque lundi), trente minutes après l'ouverture. Douze variables servent d'entrées : RSI, ratio EMA20/EMA50, rendements décalés (1/5/20 j), volatilité glissante (5/20 j), rapport du volume à sa moyenne, momentum (5/20 j) et distance aux moyennes mobiles EMA20 et EMA50. La régression prévoit le rendement du lendemain, les deux classifieurs la probabilité qu'il soit positif. La présentation du programme mentionne LightGBM ; le code instancie `GradientBoostingClassifier`.

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|----------|--------|
| Modèles | Ensemble Ridge (`alpha=1.0`) + Random Forest (50 arbres, profondeur 5) + Gradient Boosting (50 arbres, profondeur 3) |
| Univers | 30 grandes capitalisations, données journalières |
| Historique d'apprentissage | 90 séances (`lookback`) |
| Rebalancement | Hebdomadaire, chaque lundi |
| Réentraînement | Chaque lundi, malgré le commentaire « bi-weekly » du code |
| Filtre et positions | Confiance supérieure à 0,6, score supérieur à 0,005 ; au plus 12 positions de 8 % |
| Période et capital | Du 1er janvier 2018 au 1er janvier 2025, 100 000 dollars sur marge |

## Fichiers

Dans [quantbook.ipynb](quantbook.ipynb), partez des scores individuels, puis suivez `walk_forward_predictions` jusqu’aux tirages témoins. La [figure de sensibilité](ml_ensemble_analysis.png) montre ce qui change quand on fait varier le seuil de confiance ou le nombre maximal de titres. Retrouvez les ordres dans `Rebalance` de [main.py](main.py).

- `main.py` — Stratégie (`MLEnsembleAlgorithm`)
- `quantbook.ipynb` — QuantBook de recherche : analyse de la stratégie d'ensemble ML
- `ml_ensemble_analysis.png` — figure de sensibilité produite par le carnet
- `README.en.md` — version anglaise de cette fiche

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Ensemble"
```

La simulation s’étend du 1er janvier 2018 au 1er janvier 2025 avec 100 000 dollars de capital initial sur marge. Pour retrouver le tableau, ouvrez le carnet dans QuantBook et conservez les mêmes dates pour les variantes et leurs témoins.

**QC Cloud :** le projet `35167240` cité plus haut ; pour une copie personnelle, copier les fichiers dans un nouveau projet QC Cloud.

[Retrouver les projets](../README.md) · [Étudier la prévision d’un rendement](../ML-Regression/README.md) · [Filtrer une décision déjà prise](../Corrective-AI/README.md)
