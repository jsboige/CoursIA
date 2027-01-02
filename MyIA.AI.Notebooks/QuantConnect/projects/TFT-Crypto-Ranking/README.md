# Classement BTC ou ETH — à quel jour appartient le rendement ?

Le bitcoin passe de 100 à 110 puis à 99. L’ether reste stable. Quel actif a gagné ? Au premier intervalle, le bitcoin devance l’ether de 10 points. Au second, il lui en cède 10. Une seule journée de décalage suffit donc à récompenser une prévision que le classement juge fausse. La première version de ce carnet portait ce décalage. Une fois les deux jours réunis, le modèle classé premier n’est plus le même.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Ce dossier est un travail de recherche : il contient un carnet et aucun algorithme à déployer sur QuantConnect. Ouvrez [research.ipynb](research.ipynb) et suivez une séquence de la [construction des variables](#objectif--comparer-deux-actifs-à-chaque-date) au [calcul du rendement](#une-prévision-un-seul-intervalle). Les [résultats enregistrés](#résultats--le-modèle-retenu) se lisent ensuite à deux niveaux, la justesse du classement et la performance de la position simulée.

## Objectif — comparer deux actifs à chaque date

Si les deux cours baissent, le modèle doit désigner celui qui recule le moins. La simulation reste investie dans un seul actif à la fois. Elle retient BTC si la probabilité prédite dépasse strictement 0,5 et ETH dans tous les autres cas. Le premier achat est gratuit dans le calcul. Un changement de position coûte dix points de base, soit 0,1 %.

Les séries BTC-USD et ETH-USD couvrent 2 610 jours communs du 9 novembre 2017 au 31 décembre 2024. Chaque actif apporte onze variables, dont les variations sur 5, 10 et 20 jours, la volatilité, la position dans la plage récente de prix et le rapport des moyennes à 20 et 50 jours. Quatre variables les relient directement, le logarithme du rapport des prix, les écarts de progression à 5 et 20 jours et la corrélation des rendements récents.

Après initialisation, le carnet conserve 2 560 observations à 26 variables et construit 2 559 cibles. BTC dépasse ETH dans 1 378 cas (53,8 %). Les 1 181 autres observations regroupent les cas où BTC ne le dépasse pas, égalités comprises.

### Une prévision, un seul intervalle

Prenez `t` comme indice dans les observations nettoyées. Les 60 observations fournies au modèle vont de `t−59` à `t`. La cible et le rendement de la position doivent ensuite porter sur le même jour.

| Étape du carnet | Indices utilisés | Intervalle correspondant |
|---|---|---|
| Dernière donnée vue, avec `X[t-seq_len+1:t+1]` | Observation `t` | Jusqu’à la clôture `t` |
| Cible `y[t]` | `btc_returns[t]` et `eth_returns[t]` | De la clôture `t` à la clôture `t+1` |
| Rendement encaissé, à partir de `ret_start = test_start + SEQ_LEN - 1` | Pour cette même séquence, rendement de rang `t` | De la clôture `t` à la clôture `t+1` |

Appliquez le tableau aux trois cours d’ouverture de cette page. À la première clôture, la cible désigne BTC, qui passe de 100 à 110, et une position en BTC encaisse 10 %. À la deuxième, la cible désigne ETH, et la même position perd 10 %. **La note et le gain parlent du même jour.**

Dans la première version, la cible comparait les rendements de l’intervalle qui suit celui de la simulation. Sur nos trois cours, annoncer BTC comptait comme une erreur, puisque BTC recule ensuite de 110 à 99, et rapportait pourtant la hausse de 100 à 110. Le modèle apprenait à prévoir le lendemain de la journée sur laquelle on le jugeait. L’issue [#36438](https://github.com/jsboige/CoursIA/issues/36438) retrace la correction.

Une cellule du carnet contrôle la cible sur trois cours choisis à la main (BTC 100, 110, 115 et ETH 100, 105, 115). BTC gagne la première date et ETH la seconde. Une cible décalée d’un jour changerait donc de réponse et arrêterait l’exécution. Ce contrôle ne va pas jusqu’à la simulation. Prolongez-le en passant les mêmes cours à `simulate_trading`, puis vérifiez la date du rendement encaissé.

Il reste une hypothèse favorable au modèle. La décision utilise la clôture `t`, et la position est prise à ce même cours. Sur un marché réel, l’ordre partirait un peu plus tard, à un prix différent.

## Résultats — le modèle retenu

Le *Temporal Fusion Transformer* (TFT) combine une sélection des variables (*Variable Selection Network*), des blocs résiduels à portes (*Gated Residual Network*), un encodeur LSTM et une attention à deux têtes. À ses côtés, un LSTM seul sert à examiner l’apport de cette architecture. DLinear décompose la séquence en tendance et résidu avant de leur appliquer deux projections linéaires. Le témoin détient du bitcoin sur les mêmes fenêtres de test que les modèles.

| Modèle | Paramètres | Précision | Sharpe moyen ± écart-type | Moyennes extrêmes par graine | Écart au témoin | z affiché |
|---|---:|---:|---:|---:|---:|---:|
| TFT | 30 857 | 52,9 % | 0,781 ± 0,969 | 0,694 à 0,826 | +0,073 | 1,20 |
| BTC détenu (témoin) | — | — | 0,708 | — | — | — |
| DLinear | 122 | 52,8 % | 0,676 ± 1,231 | 0,616 à 0,744 | −0,033 | −0,61 |
| LSTM | 56 897 | 51,6 % | 0,542 ± 1,118 | 0,512 à 0,578 | −0,166 | −6,02 |

Le verdict final **`INCONCLUSIVE` concerne le TFT**, le meilleur des trois. Le carnet exige un score `z` supérieur à 2 pour conclure `BEATS`, et le TFT obtient 1,20. Les deux autres modèles font moins bien que le bitcoin simplement détenu. Le TFT emploie 250 fois plus de paramètres que DLinear sans que cette mesure suffise à les justifier.

Avant la correction, les mêmes architectures et les mêmes graines plaçaient DLinear en tête avec 0,742, devant le TFT à 0,656. **Remettre les dates en accord a donc changé le vainqueur.**

Regardez aussi le témoin. Son Sharpe vaut 1,967 sur la première fenêtre, −1,304 sur la troisième et 1,003 sur la dernière. L’écart-type voisin de 1 des trois modèles reflète donc surtout la période. D’une graine à l’autre, leurs moyennes s’écartent de 0,13 au plus.

Les précisions demandent la même prudence. Répondre toujours « BTC » aurait raison dans 53,8 % des cas sur toute la série, davantage que chacun des trois modèles en test. Pour comparer aux mêmes dates, calculez cette fréquence dans chaque fenêtre de test. Le carnet ne l’affiche pas.

<details>
<summary>Vérifier le découpage chronologique et le calcul du score</summary>

Cinq fenêtres de test se déplacent vers l’avenir. La normalisation est ajustée sur les observations antérieures. Les séquences d’entraînement et de test sont formées séparément, ce qui retire les 59 premières observations de chaque segment comme dates de prédiction. La première fenêtre donne 675 séquences d’entraînement et 306 de test. Les modèles sont entraînés pendant 20 époques avec quatre graines (0, 7, 42 et 99), soit 60 combinaisons.

Le Sharpe utilise la moyenne et l’écart-type des rendements, annualisés sur 252 jours malgré les cotations quotidiennes. `cum_return` additionne les rendements. Pour retrouver la variation d’un capital réinvesti, il faudrait composer les facteurs journaliers. Le témoin est la moyenne des Sharpe de BTC détenu sur les cinq fenêtres de test. Calculé sur toute la série, comme dans la première version, il valait 0,610.

Le carnet calcule pour chaque graine la moyenne des cinq Sharpe et lui soustrait le même témoin. Il divise la moyenne de ces quatre écarts par leur écart-type pour obtenir `z`. Les graines partagent les mêmes dates de marché. Cette dispersion mesure la sensibilité à l’initialisation. Le score de −6,02 du LSTM signifie que ses quatre graines donnent presque le même retard sur le témoin. Il ne dit rien d’autres années. Le choix du modèle sur les tests eux-mêmes limite aussi la portée du résultat. Une comparaison indépendante demanderait une sélection préalable sur validation.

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
