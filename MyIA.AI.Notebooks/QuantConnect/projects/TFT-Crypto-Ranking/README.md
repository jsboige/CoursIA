# Classement BTC ou ETH — à quel jour appartient le rendement ?

Le bitcoin passe de 100 à 110 puis à 99. L’ether reste stable. Quel actif a gagné ? Au premier intervalle, le bitcoin devance l’ether de 10 points. Au second, il lui en cède 10. Une seule journée de décalage suffit donc à récompenser une prévision que le classement juge fausse. Le carnet permet de suivre cette divergence jusque dans les indices des tableaux.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Ce dossier est un travail de recherche : il contient un carnet et aucun algorithme à déployer sur QuantConnect. Ouvrez [research.ipynb](research.ipynb) et suivez une séquence de la [construction des variables](#objectif--comparer-deux-actifs-à-chaque-date) au [calcul du rendement](#une-prévision-deux-intervalles). Les [résultats enregistrés](#résultats--le-modèle-retenu) se lisent ensuite à deux niveaux, la justesse du classement et la performance de la position simulée.

## Objectif — comparer deux actifs à chaque date

Si les deux cours baissent, le modèle doit désigner celui qui recule le moins. La simulation reste investie dans un seul actif à la fois. Elle retient BTC si la probabilité prédite dépasse strictement 0,5 et ETH dans tous les autres cas. Le premier achat est gratuit dans le calcul. Un changement de position coûte dix points de base, soit 0,1 %.

Les séries BTC-USD et ETH-USD couvrent 2 610 jours communs du 9 novembre 2017 au 31 décembre 2024. Chaque actif apporte onze variables, dont les variations sur 5, 10 et 20 jours, la volatilité, la position dans la plage récente de prix et le rapport des moyennes à 20 et 50 jours. Quatre variables les relient directement, le logarithme du rapport des prix, les écarts de progression à 5 et 20 jours et la corrélation des rendements récents.

Après initialisation, le carnet conserve 2 560 observations à 26 variables et construit 2 558 cibles. BTC dépasse ETH dans 1 378 cas (53,9 %). Les 1 180 autres observations regroupent les cas où BTC ne le dépasse pas, égalités comprises.

### Une prévision, deux intervalles

Prenez `i` comme indice dans les observations nettoyées. Dans `prepare_sequences`, les 60 observations fournies au modèle vont de `i−60` à `i−1`. La fonction leur associe `y[i]`. Pour savoir ce que prédit réellement le modèle, remontez ensuite à la création de `ranking_target`.

| Étape du carnet | Indices utilisés | Variation correspondante |
|---|---|---|
| Calcul des rendements par différence | `btc_returns[i]` | De la clôture `i` à la clôture `i+1` |
| Construction de la cible avec `btc_returns[1:]` | `y[i]` compare les rendements de rang `i+1` | De `i+1` à `i+2` |
| Début de la simulation avec `ret_start = test_start + SEQ_LEN` | Pour cette même séquence, rendement de rang `i` | De `i` à `i+1` |

Appliquez le tableau aux trois cours d’ouverture de cette page. La cible désigne ETH, puisque BTC recule de 110 à 99. Une prévision en faveur de BTC est donc classée incorrecte. Pourtant, `simulate_trading` lui attribue la hausse de 100 à 110. **La précision et le rendement portent sur deux intervalles différents.** Le rendement simulé commence bien après la dernière donnée connue, donc la simulation ne regarde pas dans l’avenir. Mais le modèle apprend à prévoir le lendemain de la journée sur laquelle on le juge. Le défaut est suivi dans l’issue [#36438](https://github.com/jsboige/CoursIA/issues/36438) ; les chiffres ci-dessous datent d’avant sa correction. Avant d’interpréter un écart de performance, vérifiez pour chaque position la dernière date connue, la date d’entrée et les deux dates qui définissent la cible.

## Résultats — le modèle retenu

Le *Temporal Fusion Transformer* (TFT) combine une sélection des variables (*Variable Selection Network*), des blocs résiduels à portes (*Gated Residual Network*), un encodeur LSTM et une attention à deux têtes. À ses côtés, un LSTM seul sert à examiner l’apport de cette architecture. DLinear décompose la séquence en tendance et résidu avant de leur appliquer deux projections linéaires. Il fournit ici le classement le plus favorable selon le Sharpe moyen affiché en test.

| Modèle | Paramètres | Précision | Sharpe moyen ± écart-type | Moyennes extrêmes par graine | z affiché |
|---|---:|---:|---:|---:|---:|
| DLinear | 122 | 53,6 % | 0,742 ± 1,201 | 0,617 à 0,854 | 1,33 |
| LSTM | 56 897 | 51,8 % | 0,607 ± 1,080 | 0,490 à 0,716 | −0,03 |
| TFT | 30 857 | 52,3 % | 0,656 ± 1,037 | 0,602 à 0,731 | 0,85 |

Le verdict final **`INCONCLUSIVE` concerne DLinear**, le meilleur des trois. Le modèle le plus simple, 122 paramètres, devance donc le TFT, qui en a 250 fois plus. Le carnet exige un score `z` supérieur à 2 pour conclure `BEATS`. Les trois écarts à BTC détenu, calculés avant arrondi, sont de +0,133, −0,003 et +0,047 dans l’ordre du tableau. Pour replacer les précisions autour de 53 % en contexte, calculez aussi la fréquence de victoire de BTC dans chaque fenêtre de test. La fréquence sur toute la série ne fournit pas ce témoin.

<details>
<summary>Vérifier le découpage chronologique et le calcul du score</summary>

Cinq fenêtres de test se déplacent vers l’avenir. La normalisation est ajustée sur les observations antérieures. Les séquences d’entraînement et de test sont formées séparément, ce qui retire les 60 premières observations de chaque segment comme dates de prédiction. La première fenêtre donne 673 séquences d’entraînement et 305 de test. Les modèles sont entraînés pendant 20 époques avec quatre graines (0, 7, 42 et 99), soit 60 combinaisons.

Le Sharpe utilise la moyenne et l’écart-type des rendements, annualisés sur 252 jours malgré les cotations quotidiennes. `cum_return` additionne les rendements. Pour retrouver la variation d’un capital réinvesti, il faudrait composer les facteurs journaliers. Le Sharpe de BTC détenu (0,610) est calculé sur toute la série, tandis que les modèles sont évalués sur les seules fenêtres de test.

Le carnet calcule pour chaque graine la moyenne des cinq Sharpe et lui soustrait le même témoin. Il divise la moyenne de ces quatre écarts par leur écart-type pour obtenir `z`. Les graines partagent les mêmes dates de marché. Cette dispersion mesure la sensibilité à l’initialisation. Le choix du modèle sur les tests eux-mêmes limite aussi la portée du résultat. Une comparaison indépendante demanderait une sélection préalable sur validation et un témoin aux mêmes dates, après alignement de la cible.

</details>

## Fichiers et reproductibilité

Le [carnet de recherche](research.ipynb) contient les sorties commentées ci-dessus. Le [générateur](_generate_research.py) écrit un nouveau `research.ipynb` sans sorties dans le dossier courant. Il diffère du carnet conservé sur plusieurs textes et sur les réglages de déterminisme de PyTorch, dont `CUBLAS_WORKSPACE_CONFIG`. Pour reproduire la lecture, partez du carnet enregistré et conservez sa version originale.

## Exécution locale

Ce projet se travaille avec Python 3.10 ou plus récent. Préparez un noyau Python équipé de PyTorch, NumPy, pandas, Matplotlib, scikit-learn et yfinance, ainsi que Papermill pour la commande suivante. La première cellule de code installe des dépendances et la collecte des cours nécessite le réseau. Depuis ce dossier, écrivez les nouvelles sorties dans un fichier distinct.

```bash
papermill research.ipynb output.ipynb
```

Pour une première vérification sans entraînement, reprenez `prepare_sequences` et `simulate_trading` sur les cours de l’exemple avec une probabilité de 0,51 pour BTC. Au pas suivant, fixez la probabilité à 0,5. Le passage à ETH doit déduire 0,001 du rendement de cet actif.

## Références

[Temporal Fusion Transformers for Interpretable Multi-horizon Time Series Forecasting](https://arxiv.org/abs/1912.09363) (Lim et al., 2021, *International Journal of Forecasting*) présente l’architecture dont s’inspire le classifieur. [La prédiction de direction par actif](../Mamba-Crypto-Ranking/README.md) autorise les deux positions à rester liquides. [Retour aux projets](../README.md).
