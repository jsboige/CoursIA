# ML-Reversion-Trending — Deux chemins de 100 à 104

Un cours gagne quatre points en une séance puis reste immobile. Un autre monte tous les jours et finit au même prix. Pour le portefeuille qui a conservé le titre, le gain est identique. Pour le classifieur de ce projet, seul le second trajet est une tendance. Cette distinction commande le choix entre accompagner le mouvement et miser sur un retour à la moyenne.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par [construire la classe](#objectif--reconnaître-un-trajet) sur des prix fictifs. Lisez ensuite le [rapport de classification](#mesures--les-tendances-qui-échappent-au-modèle) avant la courbe de capital. Vous pourrez alors dire à quelle fréquence le modèle reconnaît les tendances quand elles se produisent.

## Objectif — Reconnaître un trajet

Dans [main.py](main.py), `_get_label` lit 21 cours successifs, soit **vingt variations**. Au-delà de 3 % de hausse, il faut au moins treize variations positives pour obtenir la classe tendance. Une baisse de plus de 3 % accompagnée d’au moins treize variations négatives convient aussi. Tous les autres trajets reçoivent la classe zéro. Cette classe rassemble donc aussi bien un marché oscillant qu’un saut isolé. L’appeler « retour à la moyenne » exprime le pari de la stratégie.

Une fois par mois, un modèle de gradient boosting, de la classe `GradientBoostingClassifier` de `scikit-learn`, apprend cette distinction sur SPY. Les entrées décrivent le passé du cours, entre autres sa persistance, l’autocorrélation des rendements successifs et le rapport entre leur variance sur cinq séances et celle attendue à partir d’une séance. La cible décrit le trajet qui suit.

Chaque jour, trente minutes après l’ouverture, le programme choisit la règle à appliquer. En tendance, il compare deux moyennes mobiles exponentielles et consulte le rendement à cinq séances. Dans l’autre cas, il cherche un excès conjoint du RSI et de la distance à la moyenne mobile, mesurée en largeurs de bande de Bollinger. **Ces indicateurs interviennent après la classification.** Le programme répartit alors le capital entre SPY, TLT et GLD. Il reçoit aussi les cours d’IWM et d’EFA sans leur attribuer de poids. La stratégie lit donc les cours de cinq actifs.

<details>
<summary>Refaire le calcul de la classe et d’une allocation</summary>

Pour essayer les deux trajets dans `_get_label`, utilisez 21 valeurs de 100 à 104 régulièrement espacées, puis 100 suivi de vingt valeurs à 104. Ajoutez dans chaque cas un cours supplémentaire. La condition de longueur exige que l’indice suivant existe, bien que la tranche s’arrête avant lui. Avec `idx=0`, les réponses sont respectivement 1 et 0.

Avant le premier ajustement, un exposant de Hurst supérieur à 0,55 oriente vers la tendance. Après ajustement, la probabilité de la classe choisie module certaines allocations. Par exemple, un signal de retour à la moyenne de 0,5 et une confiance de 0,8 donnent à SPY un poids de `(0,5 + 0,5 × 0,3) × 0,8`, soit 52 %. TLT reçoit 15 % et GLD les 33 % restants. En l’absence de signal marqué, les poids reviennent à 40 %, 30 % et 30 %.

</details>

## Mesures — Les tendances qui échappent au modèle

Le [carnet](research.ipynb) utilise les cours `yfinance` de SPY, TLT et GLD de 2010 à 2025. Dans le test de classification 2020–2025, le modèle donne **74,8 % de réponses justes**. Sur les 1 423 exemples, 1 076 relèvent de la classe zéro. Toujours répondre zéro suffirait à atteindre 75,6 %. Pour les 347 tendances, le rappel tombe à **0,01**. Le modèle laisse ainsi passer presque tous les épisodes qui devraient déclencher l’autre règle.

Le carnet évalue séparément le portefeuille, avec un coût de cinq points de base sur la rotation et un taux sans risque annuel de 4 % pour le Sharpe. Le recul maximal diminue, mais le rendement composé est presque divisé par deux.

| Simulation du carnet | Sharpe | Rendement annualisé | Recul maximal |
|---|---:|---:|---:|
| Gradient boosting, graine 42 | 0,307 | 7,08 % | 20,43 % |
| Forêt aléatoire sur la même période | 0,414 | 8,14 % | 20,42 % |
| SPY conservé | 0,580 | 13,99 % | 33,72 % |

La validation chronologique réutilise cinq périodes avec quatre graines. Le Sharpe moyen atteint 0,301, avec un écart-type de 0,808. Les moyennes par période vont de −0,516 à 1,300. Les vingt essais partagent les mêmes épisodes de marché et la comparaison finale reprend le Sharpe de SPY sur toute la série. Le verdict enregistré reste **`INCONCLUSIVE`**. L’écart au témoin n’y est pas significatif : le Sharpe moyen reste inférieur de 0,279 à celui de SPY, avec un score z de −0,35. Aucun avantage n’est donc établi.

<details>
<summary>Situer la simulation Cloud</summary>

Le [relevé des simulations](../../../../docs/qc/qc-strategies-status.md) rapporte pour le projet `35168132` un essai du 14 août 2026, du 1er janvier 2018 au 1er janvier 2025. Cet essai a été refait pour le relevé de référence de l’[issue #1630](https://github.com/jsboige/CoursIA/issues/1630), sur la même fenêtre que le code. Le Sharpe atteint 0,495, le rendement annualisé 9,85 %, le recul maximal 20,7 % et le PSR environ 4,6 %. L’ancienne fenêtre 2015–2024 donnait 0,571 de Sharpe. Cette valeur vient de la tranche 7 du même relevé, prise avant la mise à jour de la fenêtre ; le changement de fenêtre retire environ 0,08 de Sharpe. Le programme et le carnet diffèrent aussi par leurs entrées, la volatilité annualisée dans le premier et l’indicateur de force de tendance ADX dans le second.

</details>

## Fichiers

Suivez `_compute_regime_features`, `_get_label` et `rebalance` dans [main.py](main.py). Retrouvez dans [research.ipynb](research.ipynb) la répartition des régimes, les résultats par période et le rapport par classe. Le projet prolonge l’exemple 3 de la section 6 de *Hands-On AI Trading*.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-Reversion-Trending"
```

Sur QuantConnect Cloud, copiez `main.py` dans un projet Python, compilez, puis lancez le backtest.

Pour la recherche, exécutez le carnet dans l’ordre avec un accès aux cours. Gardez les mêmes dates quand vous remplacez le classifieur.

[Retrouver les projets](../README.md) · [Mesurer la pente sur plusieurs horizons](../ML-Trend-Scanning/README.md)
