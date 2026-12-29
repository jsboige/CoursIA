# Kit de Transition — Stratégies ML & Framework

Trois stratégies QuantConnect progressives pour la rotation sectorielle, validées sur backtests cloud (2015-2024).

Entre un prix observé et un ordre, quelqu'un a dû décider ce que l'on cherche à prévoir, quelle prévision mérite une position et quelle part du capital lui consacrer. Ce kit propose de refaire ce chemin : estimer d'abord la probabilité d'une hausse, puis son ampleur, et voir enfin ce qui se passe quand deux règles d'investissement réclament une part du même fonds.

## Objectif

Fournir 3 approches progressives de rotation sectorielle :

1. **ML RandomForest** (classification) — Introduction au ML appliqué
2. **ML XGBoost** (régression) — Modèle avancé avec plus de features
3. **Framework Composite** (alpha models) — Architecture QC Framework propre

Chaque stratégie inclut un notebook de recherche (QuantBook) documentant les itérations et le calibrage.

## Comment lire ce kit

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Suivez XLI dans le carnet de régression, puis XLU dans le partage du capital.
- **Licence** — Parcourez la table de haut en bas. Pour chaque ligne, confrontez la dernière cellule de calibration au programme qui applique la décision.
- **Recherche** — Reprenez les mesures historiques et concevez un test chronologique qui sépare l'effet d'une règle de celui d'un changement de paramètres.

Prérequis : savoir lire un tableau de prix en Python et calculer un rendement. Une première rencontre avec les arbres de décision aide à comprendre les modèles. Les sorties de recherche se lisent directement dans les carnets ; pour simuler des ordres et en mesurer les coûts, utilisez les programmes associés.

### Le parcours, carnet par carnet

| # | Carnet | Ce qu'on y apprend |
|---|---|---|
| 01 | [Une forêt pour prévoir le sens du mouvement](01-ML-RandomForest/QCPartner-01-Research-ML-RandomForest-Python.ipynb) | Former les étiquettes à vingt séances et comparer le classifieur à la réponse majoritaire. |
| 02 | [Estimer le rendement futur](02-ML-XGBoost/QCPartner-01-Research-ML-XGBoost-Python.ipynb) · [version anglaise](02-ML-XGBoost/QCPartner-01-Research-ML-XGBoost-Python_en.ipynb) | Mesurer l'erreur d'une régression et traduire une prévision en règle de sélection. |
| 03 | [Assembler deux stratégies](03-Framework-Composite/QCPartner-01-Research-Framework-Composite-Python.ipynb) | Distinguer une corrélation entre paniers, un signal actif et une cible de portefeuille. |

## Stratégies

### 01 — ML RandomForest Sector Rotation

| Paramètre | Valeur |
|-----------|-------|
| Univers | 9 ETF sectoriels (XLK..XLRE) |
| Features | 14 indicateurs techniques |
| Modèle | RandomForestClassifier |
| Arbres / Profondeur | 200 / 6 |
| Entraînement | Rolling 4 ans, ré-entraînement mensuel |
| Filtre baissier | SPY < SMA200 -> max 2 positions |
| Positions max | 4 (2 en marché baissier) |
| Allocation | 95 % |

**Backtest de référence** (étiquettes corrigées, graine 42) : Sharpe 0.387, CAGR 9.92 %, MaxDD 46.6 %. Sur les graines 0, 1, 7, 42 et 99 : Sharpe 0.334 à 0.453, CAGR 8.86 % à 11.52 %, MaxDD 46.5 % à 46.6 %.

`main.py` accepte deux paramètres optionnels :

| Paramètre | Défaut | Rôle |
|---|---|---|
| `label_mode` | `forward` | `forward` retire de l'entraînement les séances dont le rendement à 20 séances est inconnu ; `legacy` rétablit les anciennes étiquettes |
| `rf_seed` | `42` | graine de la forêt aléatoire |

Le programme ne retient que les fonds dont la probabilité de hausse dépasse strictement 0,55, dans la limite de quatre. Le filtre baissier ne change pas seulement le nombre de positions : il change la concentration. Le programme répartit 95 % du capital à parts égales entre les fonds retenus. Avec quatre positions, cela fait 23,75 % par fonds ; avec deux, 47,5 %. Passer en marché baissier double donc la part de chaque position conservée.

#### Étiquettes des 20 dernières séances : mesure QC Cloud (#22429), 2026-10-25

Le modèle apprend à prédire si le rendement à 20 séances sera positif. Pour les 20 dernières séances de chaque fenêtre d'entraînement, ce rendement n'existe pas encore. Comme `NaN > 0` vaut `False`, l'ancien code les étiquetait « baisse ». Sur l'ensemble des ré-entraînements, cela touche 2,0 % des exemples d'entraînement (21 300 sur 1 054 312). Le code corrigé retire ces exemples avant l'entraînement, et la part de cibles « hausse » passe de 61,35 % à 62,62 %.

La règle de mesure a été inscrite dans #22429 avant le premier backtest. Dix runs, sur la même compilation et le même jour, couvrent la fenêtre du kit, du 2015-01-01 au 2024-12-31 : les deux modes d'étiquetage, chacun sous les graines 0, 1, 7, 42 et 99.

**Non-régression.** En mode `legacy`, graine 42, le run retrouve la pire baisse publiée, 17,2 %, mais pas le Sharpe ni le CAGR : 0,604 et 12,25 %, contre 0,556 et 11,43 % publiés. Le code de négociation de ce mode est celui d'avant le correctif. L'écart reste inexpliqué : QC réécrit ses prix ajustés d'une date de mesure à l'autre, ce qui pourrait suffire, mais rien ne le démontre ici.

| Graine | Sharpe `legacy` | Sharpe `forward` | CAGR `legacy` | CAGR `forward` | Pire baisse `legacy` | Pire baisse `forward` |
|---|---|---|---|---|---|---|
| 0 | 0,245 | 0,423 | 6,76 % | 10,73 % | 50,7 % | 46,5 % |
| 1 | 0,634 | 0,334 | 12,51 % | 8,86 % | 17,9 % | 46,5 % |
| 7 | 0,275 | 0,453 | 7,46 % | 11,52 % | 50,7 % | 46,5 % |
| 42 | 0,604 | 0,387 | 12,25 % | 9,92 % | 17,2 % | 46,6 % |
| 99 | 0,223 | 0,368 | 6,30 % | 9,50 % | 50,7 % | 46,5 % |

Le Sharpe est celui affiché par QC.

**Lecture.**
- Le signe de l'effet n'est pas établi. La différence de Sharpe `forward` − `legacy` est positive pour 3 graines sur 5, avec une médiane de +0,145. La règle demandait le même signe sur les 5 graines : l'effet est donc non mesurable à cette résolution.
- La graine pèse plus que le correctif. En mode `legacy`, l'écart-type du Sharpe entre graines vaut 0,204, au-dessus de cette médiane.
- La pire baisse de 17,2 % publiée jusqu'ici dépendait de la graine. En mode `legacy`, les graines 1 et 42 ont leur pire baisse fin 2018, autour de 17 %. Les trois autres perdent 50,7 % pendant le krach de février-mars 2020. En mode `forward`, les cinq graines perdent 46,5 % à 46,6 % pendant ce même krach, plus que SPY détenu sur la fenêtre (−33,7 %, section 03).
- Une observation hors de la règle, donnée à titre descriptif : en mode `forward`, l'écart-type du Sharpe entre graines tombe à 0,046. Avec les étiquettes corrigées, le résultat dépend beaucoup moins de la graine. Ce mode passe aussi plus d'ordres : 625 à 638, contre 556 à 569.

Les traces des runs (plans, empreintes, graphiques, statistiques) sont conservées hors dépôt, sous `QC-traces/22429-kit-rf-labels/`.

#### Ce que mesure le carnet de recherche

Le carnet 01 travaille sur une fenêtre figée de quatre ans (2020-12-29 → 2024-12-31). Sur cette fenêtre, chaque fonds fournit 1 008 séances. Les vingt dernières de chaque fonds n'ont pas de rendement à vingt séances connu : elles sont écartées, soit 9 × 20 = 180 exemples. Il reste 9 × (1 008 − 20) = 8 892 exemples, dont 5 236 hausses. Répondre toujours « hausse » suffit donc pour obtenir 58,88 % de réponses justes. C'est la référence à battre, pas un résultat.

![Le rapport des moyennes à 20 et 50 séances arrive en tête, suivi du rendement à 50 séances et de la volatilité à 20 séances.](assets/readme/foret.png)

La forêt de 200 arbres de profondeur maximale six atteint 59,86 % en validation à cinq plis, soit 0,98 point de plus que la référence. L'écart reste faible devant la dispersion des plis (±0,0246) : il ne prouve pas un avantage stable.

Le carnet teste ensuite l'hypothèse « ne garder que les variables les plus importantes ». En retenant onze variables sur quatorze et en réduisant aussi la profondeur à quatre, l'exactitude tombe à 59,35 %, soit 0,52 point de moins qu'avant. Les deux changements sont menés ensemble : l'essai ne dit pas lequel des deux fait baisser le score. Le carnet retient en définitive la première version, plus simple.

La cellule de calibration du carnet annonce encore une enveloppe de 90 %, alors que `main.py` retient 95 %. Comme pour la stratégie 02, la correction suivra avec une ré-exécution du carnet sur QC Cloud.

### 02 — ML XGBoost Sector Rotation

| Paramètre | Valeur |
|-----------|-------|
| Univers | 9 ETF sectoriels (XLK..XLRE) |
| Features | 20 indicateurs techniques |
| Modèle | GradientBoostingRegressor |
| Arbres / Profondeur / LR | 100 / 4 / 0.05 |
| Entraînement | Rolling 3 ans, entraînement bi-hebdomadaire |
| Filtre baissier | SPY < SMA200 -> max 2 positions |
| Positions max | 4 (2 en marché baissier) |
| Allocation | 95 % |
| Seuil de prédiction | 0.01 |

Les lundis de traitement alternent apprentissage et rééquilibrage : un lundi apprend, le suivant rééquilibre. Pour reconstituer un ordre, relevez le modèle, la date du rééquilibrage, le seuil et le rang du fonds parmi ses concurrents.

**Backtest de référence** (graine 42, mesure du 2026-10-25) : Sharpe 0.66, CAGR 16.21 %, MaxDD 24.7 %, 837 ordres.

#### Paramètres du code et chiffres publiés : mesure sur QC Cloud (#22429), 2026-10-25

Le tableau des paramètres annonçait 5 positions au plus, alors que `main.py` en tient 4, avec une allocation de 95 % et un seuil de prédiction de 0.01. L'en-tête du fichier attribuait le chiffre affiché ici jusqu'alors (Sharpe 0.521, MaxDD 39.1 %) à une version antérieure : 5 positions, 90 %, seuil 0.005.

La règle de mesure a été écrite dans #22429 avant le premier backtest. Deux runs, le même jour, sur la fenêtre du kit (2015-01-01 au 2024-12-31) : A est le `main.py` actuel, inchangé ; B est le même fichier avec les trois constantes de la version antérieure. Le code actuel est retenu quel que soit le résultat : garder la version au meilleur backtest reviendrait à sélectionner sur la fenêtre d'évaluation.

| Version | Sharpe | CAGR | Drawdown max | Ordres |
|---|---|---|---|---|
| A : code actuel (4 positions, 95 %, seuil 0.01) | 0.66 | 16.21 % | 24.7 % | 837 |
| B : constantes antérieures (5 positions, 90 %, seuil 0.005) | 0.532 | 12.81 % | 36.0 % | 1109 |

Le Sharpe est celui affiché par QC.

**Lecture.**
- Le chiffre publié n'est pas reproduit. La règle demandait à B un Sharpe à trois centièmes près et un drawdown max à 2 points près. Le Sharpe et le CAGR concordent, mais le drawdown max s'écarte de 3.1 points. L'écart reste inexpliqué.
- L'en-tête notait aussi, pour le code actuel, Sharpe 0.442 et MaxDD 37.9 %. A ne le retrouve pas non plus.
- Le pire repli de A court de mai 2015 à février 2016 ; celui de B tombe pendant le krach de février-mars 2020.
- Un seul run par version, sous une seule graine : ces chiffres décrivent le code, ils ne comparent pas deux stratégies.

Les cellules CALIBRATION des carnets (RandomForest et XGBoost) annoncent encore les anciennes constantes. Ce sont des cellules de code, à ré-exécuter sur QC Cloud après modification : elles suivront dans une session QC (#22429).

#### Du rendement au seuil

Au 31 décembre 2024, dernière date de la fenêtre figée du carnet, le modèle de la seconde itération classe trois fonds en achat : XLRE (+3,15 % sur vingt séances), XLE (+2,84 %) et XLI (+0,39 %). Les six autres sont en maintien, avec des valeurs négatives.

XLI illustre le lien entre une prévision et un ordre. Le carnet l'affiche en achat, mais le programme ne retient pas une prévision positive : il en exige une supérieure à 1 %. Une prévision de +0,39 % ne devient donc pas un ordre.

L'erreur du modèle de régression donne la mesure de ce que vaut la prévision. Sur la fenêtre figée de trois ans (2021-12-29 → 2024-12-31), le carnet assemble 6 624 observations décrites par 20 variables ; les séances dont la cible à vingt séances est inconnue sont retirées. Avec 100 arbres, une profondeur de quatre et un taux d'apprentissage de 0,05, la racine de l'erreur quadratique moyenne atteint 5,53 points de rendement, contre 5,64 points pour l'écart-type de la cible elle-même. Le modèle ne réduit l'erreur que d'environ 2 % par rapport au plancher « prédire la moyenne ».

![Dans le modèle de régression, le rapport des moyennes à 10 et 50 séances devance de peu atr_ratio et mom_50.](assets/readme/regression.png)

La seconde variante du carnet garde huit variables sur vingt, porte le nombre d'arbres à 200, le taux d'apprentissage à 0,1 et la fraction de données à 0,7. Le $R^2$ moyen sur les plis passe de 0,0425 à −0,0230 : l'optimisation dégrade le modèle. C'est pourtant cette variante que le carnet interroge pour son dernier jour, et c'est donc elle qui produit le `BUY` sur XLI.

### 03 — Framework Composite

| Paramètre | Valeur |
|-----------|-------|
| Alpha 1 | SectorMomentum (SMA200 + momentum 126j) |
| Alpha 2 | Defensive (TLT, GLD, XLU quand SPY < SMA200) |
| PCM | MultiStrategyPCM (70 % momentum / 30 % defensive) |
| Risque | MaxDrawdownCircuitBreaker (15 %) |
| Exécution | ImmediateExecutionModel |

La stratégie 03 sépare la production des signaux, la construction du portefeuille, la gestion du risque et l'exécution : quatre modules de l'Algorithm Framework.

Le coupe-circuit n'est pas une garantie de baisse bornée. Il liquide les positions quand la perte depuis le sommet suivi dépasse 15 %, puis réinitialise ce sommet : des pertes successives peuvent donc porter la baisse cumulée au-delà de 15 %. Le graphique de baisse du carnet porte sur SPY ; il ne donne pas le nombre de déclenchements du programme.

**Meilleur backtest** : Sharpe 0.376, CAGR 7.60 %, MaxDD 20.6 %, Win Rate 80 %

`main.py` accepte deux paramètres optionnels, sans effet par défaut :

| Paramètre | Défaut | Rôle |
|---|---|---|
| `pcm_mode` | `base` | `base` garde le comportement d'origine ; `intent` additionne les deux tranches sur `XLU` (voir ci-dessous) |
| `trace` | `0` | `1` trace chaque séance la valeur du portefeuille et la clôture de SPY dans un graphique `shadow` (séries entrelacées `e0`..`e4` et `b0`..`b4`, format de la ligue de stratégies #19821) ; aucun ordre ne change |

#### `XLU` dans les deux tranches : mesure QC Cloud (#20188), 2026-10-10

`XLU` appartient aux deux tranches : `SectorMomentum` (70 %) et `Defensive` (30 %). Le modèle de construction de base de Lean ne transmet à `determine_target_percent` qu'un insight actif par titre. Une tranche peut donc masquer l'autre sur `XLU`.

La mesure montre que le masquage joue toujours dans le même sens. Les deux modèles émettent au même instant, et l'insight transmis pour `XLU` est, à chaque appel, celui de `Defensive`. En mode `base`, `XLU` ne reçoit donc que la part défensive : 10 % du portefeuille quand SPY est sous sa SMA200, rien sinon. Le vote de `SectorMomentum` sur `XLU` n'est jamais appliqué, alors qu'il est UP dans 68 % des appels. Sa part ne reste pas en liquidités pour autant : les 70 % de la tranche se répartissent sur les autres secteurs retenus.

Le mode `intent` reprend le correctif additif de #19740 : il reconstruit le dernier insight actif par couple (titre, tranche), puis additionne les poids par titre. La cible moyenne de `XLU` passe de 1,8 % à 10,5 % du portefeuille.

La règle de mesure a été inscrite dans #20188 avant le premier backtest. Trois runs couvrent la fenêtre du kit, du 2015-01-01 au 2024-12-31 :
- `orig` : le `main.py` d'avant ces paramètres ;
- `base` et `intent` : le nouveau `main.py`, avec `trace=1`.

**Non-régression.** `base` reproduit `orig` à l'identique : les 27 statistiques QC, dont la rotation cumulée, et les 2149 ordres, comparés un à un. Le résultat du kit se retrouve : Sharpe QC 0.377, CAGR 7.59 %, MaxDD 20.6 %.

| Run | Sharpe | CAGR | Pire baisse | Ordres | Frais cumulés, en % du capital de départ |
|---|---|---|---|---|---|
| `base` | 0,72 | 7,6 % | −20,6 % | 2149 | 3,0 % |
| `intent` | 0,71 | 7,4 % | −21,9 % | 2320 | 3,3 % |
| SPY détenu (référence, sans frais) | 0,78 | 13,0 % | −33,7 % | — | — |

Le Sharpe de ce tableau est calculé sur les rendements journaliers, à taux sans risque nul, annualisé sur 252 séances. Le Sharpe affiché par QC (0.377 pour `base`, 0.366 pour `intent`) retranche un taux sans risque.

| `intent` − `base`, différence de Sharpe | Écart | IC 95 % | p unilatérale | 2015-2018 | 2019-2021 | 2022-2024 |
|---|---|---|---|---|---|---|
| toute la fenêtre | −0,01 | [−0,21 ; 0,19] | 0,51 | +0,16 | −0,34 | +0,04 |

Le test est un bootstrap circulaire par blocs de 21 séances (10 000 tirages, graine 18921), donné à titre descriptif.

**Lecture.** Le défaut existe bien : en mode `base`, `XLU` est presque absent du portefeuille alors que la tranche momentum le retient. Son effet sur le résultat, en revanche, n'est pas mesurable sur cette fenêtre. L'écart de Sharpe est nul à l'échelle de son intervalle, et son signe change d'une sous-période à l'autre. Le correctif ajoute des ordres et des frais. Le défaut reste `pcm_mode=base` ; changer le défaut du kit relève d'une issue du kit.

Les traces des runs (plans, empreintes, graphiques, ordres, statistiques, `results.json`) sont conservées hors dépôt, sous `QC-traces/20188-kit03-xlu-shared/`.

#### Ce que dit le carnet sur les corrélations et l'allocation

Le carnet 03 compare deux paniers équipondérés, les secteurs et les actifs défensifs. Sur toute la période, leur corrélation vaut 0,357. Elle se sépare selon le régime : 0,254 en période haussière, 0,501 en période baissière. La diversification se dégrade donc au moment précis où l'on cherche une protection.

![Matrice des corrélations entre les rendements des fonds sectoriels, des actifs défensifs et de SPY. La ligne XLU figure une seule fois.](assets/readme/correlations.png)

Le carnet compare ensuite cinq répartitions entre les deux paniers. Le meilleur ratio de Sharpe du tableau revient à 80/20 (1,1732), presque égalé par 90/10 (1,1731) ; la répartition retenue par `main.py`, 70/30, donne 1,1630. Ce tableau est un proxy : il ne comporte ni frais ni sélection de signaux, et le carnet le présente comme un indicateur d'allocation, pas comme un arbitre.

Dans ce proxy, la bascule de régime est le mécanisme actif : en période baissière, `BEAR_TILT = 0.5` transfère la moitié du poids sectoriel vers le panier défensif, si bien qu'une répartition nominale de 70/30 devient 35/65 les jours baissiers.

#### Un titre partagé : deux répartitions possibles

Le programme composite applique une autre règle : il réserve des enveloppes fixes de 70 % et 30 %, et partage chacune à parts égales entre les signaux actifs de son panier. `XLU` appartient aux deux paniers.

Supposons que seuls XLK et XLU soient retenus côté secteurs et que les trois fonds défensifs (TLT, GLD, XLU) soient actifs.

| Mode de construction | XLK | XLU | TLT | GLD |
|---|---:|---:|---:|---:|
| `base`, consigne défensive conservée pour XLU | 70 % | 10 % | 10 % | 10 % |
| `intent`, contributions additionnées par titre | 35 % | 45 % | 10 % | 10 % |

En mode `base`, le constructeur ne voit qu'une consigne active par titre : le panier sectoriel n'en compte qu'une (XLK), d'où 70 % pour lui seul, et le panier défensif en compte trois (TLT, GLD, XLU), d'où 10 % chacun. Le vote sectoriel sur XLU disparaît.

En mode `intent`, le constructeur retrouve la dernière consigne active de chaque source pour chaque titre : le panier sectoriel en compte deux (XLK et XLU) et le panier défensif trois, d'où 35 % chacun côté sectoriel et 10 % côté défensif. Les deux contributions de XLU s'additionnent, soit 45 %. Le nom de la source qui porte la cible peut rester identique alors que le poids a changé. Le protocole de mesure de ces deux modes est détaillé plus bas, dans « Le partage de `XLU` entre les deux tranches — mesuré ».

## Structure

```
kit-transitoire/
  README.md
  01-ML-RandomForest/
    README.md
    main.py           # Stratégie QC Cloud
    QCPartner-01-Research-ML-RandomForest-Python.ipynb    # Notebook de recherche QuantBook
  02-ML-XGBoost/
    README.md
    main.py
    QCPartner-01-Research-ML-XGBoost-Python.ipynb
    QCPartner-01-Research-ML-XGBoost-Python_en.ipynb      # Jumeau anglais
  03-Framework-Composite/
    README.md
    main.py
    QCPartner-01-Research-Framework-Composite-Python.ipynb
  assets/readme/
    MANIFEST.md           # Provenance des figures de ce README
    foret.png
    regression.png
    correlations.png
```

Les figures de ce README sont reproduites à partir des sorties des carnets. Leur provenance, cellule par cellule, est détaillée dans [assets/readme/MANIFEST.md](assets/readme/MANIFEST.md).

## Exécution

### Backtests QC Cloud

Chaque `main.py` tourne directement sur QuantConnect Cloud :

1. Créer un projet QC
2. Uploader `main.py`
3. Compiler et lancer le backtest (2015-01-01 à 2024-12-31)

### Notebooks de Recherche

Les notebooks de recherche (`QCPartner-01-Research-ML-RandomForest-Python.ipynb`, `QCPartner-01-Research-ML-XGBoost-Python.ipynb`, `QCPartner-01-Research-Framework-Composite-Python.ipynb`) utilisent `QuantBook` et nécessitent l'environnement QC Lab. Le carnet XGBoost a un jumeau anglais, `QCPartner-01-Research-ML-XGBoost-Python_en.ipynb` :

1. Ouvrir le projet dans QC Lab
2. Créer un notebook dans le projet
3. Copier le contenu du notebook de recherche (`QCPartner-01-Research-*.ipynb`)
4. Exécuter cellule par cellule

Conservez avec le rapport les paramètres utilisés, la version des données, les ordres émis et les frais : sans eux, un backtest n'est pas comparable au suivant.

## Recherche — mettre vos hypothèses à l'épreuve

Un point sur les données, avant de comparer des chiffres. Les neuf fonds couvrent la fenêtre 2015-01-02 → 2024-12-31, sauf XLRE : sa première cotation dans l'historique chargé date du 8 octobre 2015. Après alignement des prix, la fenêtre commune des rendements journaliers est 2015-10-09 → 2024-12-31, soit 2 322 jours. Toute statistique qui croise deux fonds — performance annualisée, corrélation — se calcule sur cette fenêtre plus courte. Cette date de départ compte dès que vous comparez deux chiffres annualisés.

Les carnets assemblent les lignes par fonds, puis normalisent avant de valider à cinq plis. Ce découpage n'est pas chronologique : chaque pli rassemble surtout les lignes d'un ou deux fonds, et les cibles à vingt séances se chevauchent d'une ligne à l'autre. La validation mesure donc surtout la généralisation d'un fonds à un autre, pas la généralisation dans le temps.

Pour simuler la connaissance disponible à une date donnée :

1. gardez tous les fonds d'une même séance dans le même groupe ;
2. écartez de l'apprentissage les dates dont la cible à vingt séances empiète sur la période de test ;
3. ajustez la normalisation et la sélection des variables sur les seules données d'apprentissage ;
4. comparez ensuite le résultat hors échantillon à celui de la validation classique.

Deux questions restent alors ouvertes : quelle part du gain de 0,98 point d'exactitude mesuré en 01 survit à cette procédure, et quelle part survit aux frais et aux changements de portefeuille.

## Comparaison

| Aspect | RandomForest | XGBoost | Framework |
|--------|-------------|---------|-----------|
| Type | Classification | Régression | Alpha Models |
| Features | 14 | 20 | Indicateurs simples |
| Complexité | Moyenne | Moyenne | Haute (architecture) |
| Ré-entraînement | Mensuel | Bi-hebdomadaire | N/A (pas de ML) |
| Positions max | 4 (2 en baissier) | 4 (2 en baissier) | Dynamique |
| Apprentissage | Entraînement modèle | Entraînement modèle | Règles expertes |
| Sharpe | 0.387 | 0.66 | 0.376 |
| CAGR | 9.92 % | 16.21 % | 7.60 % |
| MaxDD | 46.6 % | 24.7 % | 20.6 % |

Les colonnes RandomForest et XGBoost reprennent les backtests de référence (graine 42, mesure du 2026-10-25). La colonne Framework reprend le meilleur backtest publié pour cette stratégie.

## Le partage de `XLU` entre les deux tranches — mesuré

`XLU` est dans les deux univers du kit 03 : c'est un secteur dans `sector_tickers` **et** un actif défensif dans `defensive_tickers`. Les deux tranches émettent donc leur insight sur le même titre, et le modèle de construction de portefeuille doit décider ce qu'il en fait. Cette décision est mesurable — elle a été mesurée sur QC Cloud.

**Le protocole.** Un projet cloud jetable (`nr20188-kit03-xlu`), deux backtests qui ne diffèrent que par le paramètre `pcm_mode` du carnet :

| Mode | Sémantique du `MultiStrategyPCM` |
|---|---|
| `base` | le modèle de base de Lean ne transmet que le **dernier** insight actif par titre : la tranche qui parle en dernier gagne, et la tranche qui perd son poids le **perd entièrement** |
| `intent` | les cibles sont **reconstruites** depuis l'insight actif le plus récent par `(symbole, source_model)`, puis **additionnées** par symbole : les deux tranches s'additionnent |

Même code, même fenêtre (2015-01-01 → 2024-12-31), même capital (100 000), même courtage : la seule variable est le mode.

**La mesure** (QC Cloud, 2026-11-11) :

| Mesure | `base` | `intent` | Écart |
|---|---|---|---|
| Ratio de Sharpe | 0,377 | 0,365 | **−0,012** |
| CAGR | 7,596 % | 7,434 % | −0,162 pt |
| Pire baisse | 20,700 % | 21,900 % | **+1,200 pt** |
| Valeur finale du portefeuille | 208 071,56 $ | 204 939,90 $ | −3 131,66 $ |
| Cas `XLU` (`both_up`) | 114 | 114 | 0 |
| Cible moyenne reçue par `XLU` | 0,0184 | **0,1052** | × 5,7 |

Le run `base` **reproduit la ligne publiée du kit** (Sharpe 0,376 ; CAGR 7,60 % ; pire baisse 20,6 %) : l'environnement de mesure est donc **fidèle**, et l'écart entre les deux colonnes porte bien sur le seul mode du PCM.

**Ce que les compteurs disent.** Les trois compteurs sont des *statistiques de runtime* du carnet : ils sont **lus sur le run**, pas déduits du code.

- **Les cas sont identiques** des deux côtés (`both_up=114`, `sector_up_only=588`, `defensive_up_only=77`, `none_up=259`) : le mode ne change pas le flux d'insights, seulement la répartition du poids. C'est un contrôle — les deux runs ont vu exactement les mêmes décisions.
- **La cible sur `XLU` change** : 0,0184 → 0,1052. En mode `base`, la tranche défensive porte `XLU` dans les 1 038 appels, et son poids sectoriel est donc **perdu entièrement** — y compris dans les 588 séances où la seule tranche sectorielle était active, où la cible reçue par `XLU` vaut zéro. En mode `intent`, le poids sectoriel sur `XLU` est conservé et **s'ajoute** à celui de la tranche défensive : `XLU` est targeted bien plus souvent et bien plus lourd.
- **`XLU passed = Defensive` dans les deux modes** : ce compteur nomme la source de l'insight qui **porte** la cible, pas le nombre de contributeurs. En mode `intent` la cible est une somme, mais elle reste portée par le même insight : l'amplitude se lit donc dans la cible moyenne, pas dans ce compteur.

**La lecture.** Le mode additif **n'est pas neutre** : sur ce consommateur, il change les chiffres. Il restaure le poids sectoriel sur `XLU` — c'est l'effet recherché de la sémantique `intent` — mais il **surcharge** `XLU` et coûte, sur cette fenêtre, **0,012 de Sharpe** et **1,2 point de pire baisse**. La ligne publiée du kit (Sharpe 0,376) correspond au mode `base`, c'est-à-dire au comportement « la dernière tranche gagne ».

Ce résultat complète la mesure du canonique (`SharedPCM/pouches_pcm.py`, défaut `additive`) : sur les consommateurs dont les tranches sont **disjointes**, les deux modes sont **indiscernables** (27 statistiques, 0 écart) ; ici, où `XLU` est partagé par les deux tranches, ils **ne le sont pas**. Le mode additif est donc une **décision par projet**, pas un détail global : chaque projet dont les tranches se recouvrent doit la mesurer.

---

## Ressources

- [Recherche avec QuantBook](https://www.quantconnect.com/docs/v2/research-environment) et [construction d'un portefeuille avec LEAN](https://www.quantconnect.com/docs/v2/writing-algorithms/algorithm-framework/portfolio-construction/key-concepts).
- [Validation chronologique dans scikit-learn](https://scikit-learn.org/stable/modules/generated/sklearn.model_selection.TimeSeriesSplit.html), pour organiser les fenêtres après regroupement par séance.
- [Parcours QuantConnect](../../README.md) et [provenance des figures](assets/readme/MANIFEST.md).

---

**Version anglaise (snapshot pré-bascule)** : [README.en.md](README.en.md)
