# Mamba et les cryptoactifs — prévoir deux directions, construire un portefeuille

Le bitcoin et l’ether peuvent monter ensemble, baisser ensemble ou se séparer. Que doit faire un modèle qui anticipe deux baisses ? Dans cette expérience, la moitié du capital réservée au bitcoin et celle réservée à l’ether peuvent rester toutes les deux en liquidités. Cette liberté change la question posée au modèle et le choix du témoin auquel on le compare.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Dans [research.ipynb](research.ipynb), commencez par [suivre une journée](#objectif--suivre-une-journée-de-bout-en-bout). Pour examiner l’architecture, remontez au [contrôle des gradients](#fichiers-et-contrôle-du-modèle). La [comparaison par fenêtre](#résultats--du-choix-sur-validation-au-test) explique pourquoi le modèle retenu sur validation se retrouve derrière un autre en test.

## Objectif — suivre une journée de bout en bout

À la clôture du jour `d`, chaque séquence réunit les 21 dernières observations d’un seul actif, jour `d` inclus. La cible vaut un si son cours monte entre `d` et `d+1`. La simulation utilise le rendement simple de ce même intervalle. Le carnet construit séparément les séquences de BTC-USD et d’ETH-USD, puis les trie par date. Les deux actifs d’un même jour restent dans la même fenêtre d’évaluation.

Chaque séquence comprend neuf variables. Le rendement logarithmique du jour et ses cinq retards décrivent la trajectoire récente. Un RSI, un signal MACD et une position standardisée complètent cette description. Dans `compute_features`, ces indicateurs partent des rendements logarithmiques. Leur sens change si on les recalcule directement sur les prix.

Pour chaque actif, la simulation investit la part prévue si la probabilité de hausse dépasse strictement 0,5. Chaque changement de position coûte dix points de base, y compris le premier achat. Le rendement du jour est la moyenne des deux rendements nets. Une part restée liquide conserve donc son poids dans le calcul.

| Jour de décision | Probabilités BTC et ETH | Positions après décision | Effet sur le portefeuille |
|---|---|---|---|
| `d` | 0,51 et 0,50 | BTC seul | Si BTC gagne 10 %, sa moitié rapporte (10 % − 0,1 %) / 2, soit 4,95 % |
| `d+1` | 0,50 et 0,49 | Tout en liquidités | La vente de BTC coûte encore 0,05 % du portefeuille |

En composant les deux variations, la hausse atteint 4,897525 %. Cet exemple peut être vérifié directement dans `simulate_portfolio`. Le témoin utilise la même fonction avec deux signaux toujours positifs. Il moyenne donc chaque jour les rendements des deux actifs et paie les entrées au début de chaque fenêtre.

## Fichiers et contrôle du modèle

Le [carnet de recherche](research.ipynb) contient une version simplifiée de Mamba, un modèle d’espace d’état sélectif (Gu et Dao, 2023), en PyTorch, avec une couche, une représentation de dimension 64 et un état de dimension 8. Son bloc sélectif utilise l’entrée pour régler la mise à jour d’une mémoire. La position de `softplus` dans le calcul importe. Appliquée après la projection `dt_proj`, elle maintient le pas positif. Une projection placée après cette transformation pouvait réintroduire des valeurs négatives et faire diverger le calcul.

La cellule de contrôle examine les sorties et les gradients. L’écart-type des sorties atteint 0,6156 et les normes affichées sont finies. Ce contrôle permet de poursuivre l’entraînement. C’est ensuite sur des dates tenues à l’écart qu’il faut chercher si la mémoire du modèle aide à prévoir les cours.

Le [générateur](_generate_research.py) restitue les cellules sources et écrit `research.ipynb` sans résultats dans le dossier courant. Utilisez un répertoire distinct pour comparer une génération neuve au carnet accompagné de ses sorties.

## Résultats — du choix sur validation au test

Les données enregistrées vont du 9 novembre 2017 au 31 décembre 2024, soit 2 610 jours communs. Après préparation des variables et des cibles, 5 178 observations donnent 5 138 séquences, réparties également entre les deux actifs. Les dates de décision vont du 19 décembre 2017 au 30 décembre 2024. Les cibles positives représentent 51,2 % des séquences et le contrôle de concordance avec le signe du rendement futur affiche 1,0000.

À chaque étape, les derniers 15 % des dates d’apprentissage servent à la validation. Le programme ajuste la normalisation sur la partie qui précède cette réserve. Il arrête l’entraînement d’après la perte de validation et choisit ensuite l’architecture d’après son Sharpe moyen de validation. Ces deux choix portent sur des critères différents.

Les chiffres viennent d’une ré-exécution du 21 novembre 2026 (#26319). Aucun modèle ne bat le témoin sur les mêmes fenêtres de test.

| Modèle | Sharpe de validation | Sharpe de test | Écart au témoin | z | Fenêtres gagnées | Exposition |
|---|---:|---:|---:|---:|---:|---:|
| Mamba | 1,271 | 0,625 | −0,539 | −2,49 | 1 sur 5 | 50,4 % |
| DLinear | 0,464 | 0,375 | −0,789 | −2,03 | 0 sur 5 | 47,5 % |
| TFT-Lite | 1,145 | 0,864 | −0,301 | −1,24 | 1 sur 5 | 70,2 % |

**Mamba est retenu sur validation.** Son Sharpe moyen en test reste inférieur aux 1,164 du témoin, avec le verdict `NO BEATS`. Sa seule fenêtre gagnée couvre 2021–2022, quand le témoin perd près de 26 %. La faculté de rester liquide prend tout son sens pendant cette baisse. Dans les quatre autres fenêtres, conserver les deux expositions donne un meilleur résultat moyen.

<details>
<summary>Examiner les cinq fenêtres et les quatre initialisations</summary>

| Fenêtre de décision | Sharpe du témoin | Rendement composé du témoin |
|---|---:|---:|
| 20 février 2019 – 22 avril 2020 | 0,902 | +56,2 % |
| 23 avril 2020 – 24 juin 2021 | 2,440 | +589,4 % |
| 25 juin 2021 – 26 août 2022 | 0,028 | −25,9 % |
| 27 août 2022 – 28 octobre 2023 | 0,891 | +45,6 % |
| 29 octobre 2023 – 30 décembre 2024 | 1,561 | +128,8 % |

Le Sharpe utilise les rendements journaliers à taux nul et une annualisation sur 365 jours. Le tableau suivant donne, pour chaque initialisation, la moyenne des cinq Sharpe de test.

| Graine | Mamba | DLinear | TFT-Lite |
|---:|---:|---:|---:|
| 0 | 0,676 | 0,724 | 0,976 |
| 7 | 0,705 | −0,160 | 0,851 |
| 42 | 0,809 | 0,584 | 1,097 |
| 99 | 0,312 | 0,352 | 0,531 |

Le score `z` divise la moyenne des écarts au témoin par leur dispersion entre graines. Les quatre initialisations voient les mêmes marchés. Elles renseignent sur la stabilité de l’apprentissage et ne fournissent pas quatre histoires de marché indépendantes. Le carnet classe aussi DLinear en `NO BEATS` et TFT-Lite en `INCONCLUSIVE`. Le test supplémentaire prévu pour établir une supériorité prédictive n’y est pas calculé.

Pour TFT-Lite, six des vingt combinaisons donnent, au centième près, le Sharpe du témoin et deux donnent zéro. Une prédiction presque constante peut produire ces résultats. Examinez la fréquence des changements de classe avant d’interpréter son meilleur rang en test.

</details>

## Exécution locale

Ce dossier est un projet de recherche : il ne contient pas de `main.py`, ni algorithme déployable ni projet Cloud. La ligne de commande LEAN et QC Cloud ne s’y appliquent pas.

Le [carnet](research.ipynb) s’exécute sur processeur avec Python 3.10 ou plus récent, PyTorch, NumPy, pandas, scikit-learn, Matplotlib et yfinance. Le téléchargement des séries nécessite le réseau. Avec Papermill et un noyau Python correspondant, lancez depuis ce dossier une exécution qui préserve les sorties d’origine.

```bash
papermill research.ipynb output.ipynb
```

Les trois architectures disposent du même budget de 80 époques au maximum, avec des lots de 64 exemples, un taux d’apprentissage de 0,0001, dix époques de montée en régime et une patience de cinq époques. Sur les 60 entraînements enregistrés, les meilleures époques moyennes se situent à 12,1 pour Mamba, 23,8 pour DLinear et 19,7 pour TFT-Lite.

## Références

[Mamba, Linear-Time Sequence Modeling with Selective State Spaces](https://arxiv.org/abs/2312.00752), de Gu et Dao (2023), présente le modèle d’état sélectif. Dans [le classement relatif avec TFT](../TFT-Crypto-Ranking/README.md), il faut choisir l’un des deux actifs à chaque date. Avant de rapprocher les Sharpe, comparez le calendrier, le témoin et le traitement des liquidités.

[Retour aux projets](../README.md)
