# Cloud-VolTargeting — combien de temps rester hors du marché ?

[↑ Projets QuantConnect](../README.md) · [Noyau de risque](../RiskKernel/README.md) · [Six fonds revus chaque semaine](../HAR-RV-Kelly/README.md)

Le premier jour de bourse du mois, la volatilité de SPY atteint 24 % en rythme annuel. Pour viser 12 %, la stratégie investit la moitié du portefeuille. Une semaine plus tard, une forte baisse déclenche la vente de cette unique ligne. La moitié du capital restée liquide est désormais rejointe par le produit de la vente. Quand reprendre position ?

Le choix entre le lundi suivant et le début du mois prochain peut peser autant que le seuil de vente. Pour comprendre pourquoi, il faut distinguer **la taille de la position à l’entrée** et **le temps que l’on passe sans position**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Refaites [le calcul mensuel](#objectif--passer-du-risque-au-poids) sur un fonds. Pour élargir l’univers, consultez [les fichiers de prévision](#fichiers-et-exécution). Pour étudier les sorties, allez aux [mesures du noyau](#noyau-de-risque-déterministe-24698).

## Objectif — passer du risque au poids

Dans la première variante, 21 clôtures de SPY donnent 20 rendements logarithmiques. Le programme multiplie leur écart type par la racine de 252. Il divise ensuite la cible de 12 % par cette volatilité annualisée (`allocation = self.target_vol / realized_vol`), puis borne le résultat entre `min_allocation = 0.30` et `max_allocation = 1.50`.

| Volatilité observée | Poids demandé en v1 sans protection | Ce qu'on y apprend |
|---|---:|---|
| 6 % | 150 % | Le rapport donnerait 200 %. Le plafond autorise encore du levier. |
| 24 % | 50 % | La moitié du capital reste disponible. |
| 60 % | 30 % | Le plancher maintient une exposition malgré la hausse du risque. |
| 0 % | 30 % | Le code choisit le plancher pour éviter la division par zéro. |

Une baisse brutale entre dans le calcul une fois les cours observés. Au rééquilibrage suivant, une réduction du poids peut donc arriver après la perte et avant le rebond. La volatilité réalisée monte en général après le début d’une baisse (krach de 2020, marché baissier de 2022) : la réduction arrive trop tard pour éviter la queue de perte, et à temps pour rater le rebond qui suit. Le choix du calendrier devient une hypothèse à tester. Le plafond de 150 % ajoute du levier quand la volatilité est basse, et le plancher de 30 % maintient une exposition minimale : la protection à la baisse reste partielle, et le rendement est amputé côté hausse.

## Fichiers et exécution

Le projet 30823587 démarre avec 100 000 sur un compte sur marge, avec le modèle de courtage Interactive Brokers. Dans un [espace LEAN](../../GETTING-STARTED.md), conservez ensemble [`main.py`](main.py) et [`risk_kernel.py`](risk_kernel.py), copie du module commun [`RiskKernel/risk_kernel.py`](../RiskKernel/risk_kernel.py), importé même avec `kernel=off`. Depuis le répertoire des projets, utilisez `lean backtest "Cloud-VolTargeting"`. Les paramètres `start` et `end` valent par défaut `2018-01-01` et `2025-01-01`, période alignée sur la baseline cross-stratégie (#1630). Le programme prépare 21 jours de données, attend la fin du préchauffage et vérifie les cours trente minutes après la première ouverture mensuelle de SPY. Une valeur de `fee_bps` remplace le modèle de frais par un taux en points de base du montant échangé.

### Exécution des trois variantes

- **`version=1`** suit SPY seul. C’est la seule variante qui accepte les protections du noyau.
- **`version=2`** répartit une cible de 10 % entre SPY, QQQ, IEF et GLD. Chaque poids vaut 2,5 % divisé par la volatilité du fonds, dans la limite de 50 %. Si la somme dépasse 100 %, elle est ramenée à 100 % proportionnellement. Avec un historique insuffisant ou une volatilité nulle, la v2 omet le fonds sans liquider explicitement sa position précédente. Les covariances entre fonds restent hors du calcul. On ne peut donc déduire de ces poids ni quatre contributions égales au risque du portefeuille ni une volatilité réalisée de 10 %.
- **`version=3`** garde les fonds en hausse entre la première et la dernière de 126 clôtures et calcule les poids avec les 21 dernières. À défaut de cible, elle demande 100 % sur IEF. Une ligne précédemment détenue puis écartée ne reçoit aucun ordre explicite de liquidation. Il faut relire les positions après exécution, y compris lors du repli sur IEF.

Les variantes v2 et v3 ne sont pas backtestées dans ce README : il documente la variante de base et son verdict, sans nouveau réglage. Ré-optimiser la cible de volatilité, la fenêtre de mesure ou les bornes d’allocation pour récupérer un Sharpe positif sur cette seule fenêtre serait du surapprentissage, jusqu’à preuve du contraire (EPIC #9768, D2 « fenêtre non figée »).

### Remplacer la mesure par une prévision

La v2 peut substituer à `vol_model=rv21` une série préparée hors de la plateforme. [Le calendrier et l’assemblage](vol_forecasts.py) réunissent les [première](vol_forecasts_part1.py), [deuxième](vol_forecasts_part2.py) et [troisième](vol_forecasts_part3.py) parties. Les 44 séries comportent chacune 236 valeurs positives et finies, du 3 janvier 2007 au 3 août 2026. Pour chaque fonds, on peut comparer `rv21_offqc`, `har` et `tsfm` à huit séries témoins `placebo_*`.

Le mois sert de clé. Si la série demandée manque pour ce mois, le programme s’arrête. Toute valeur de `vol_model` différente de `rv21` déclenche le chargement des quatre fichiers à l’initialisation. Seule la v2 consulte ensuite ces prévisions pour ses ordres.

## Mesures — isoler le premier mois

Le 20 octobre 2026, sur 1 761 dates négociables de début 2018 à début 2025, la v1 sans noyau affiche **84 ordres, un Sharpe de 0,438 et un recul maximal de 21,000 %**. SPY détenu avec dividendes réinvestis recule au pire de 33,717 %. Cette protection s’accompagne d’un rendement annuel composé de 10,845 % contre 13,731 %. Le verdict est `NO BEATS` : la v1 sur SPY seul ne bat pas SPY détenu, et ce qu’elle obtient n’est pas un meilleur rendement ajusté du risque mais un recul plus faible.

Sur les 1 756 séances communes de la comparaison appariée, les gains cumulés rapportés sont de 106,5 % contre 146,9 %. L’écart de Sharpe de −0,015 a un intervalle à 95 % allant de −0,374 à +0,307. Le test unilatéral donne 0,556 par rééchantillonnage circulaire de blocs de 21 séances, avec 10 000 tirages et la graine 18921. C’est l’instrument `voltarget_strategy_verdict.circular_block_diff` du dépôt. L’intervalle contient zéro. Le ratio de Sharpe probabiliste (PSR) de 3,263 % de la plateforme répond à une autre question, sur la stratégie prise isolément. Il donne la probabilité que le vrai Sharpe dépasse 1 : un vrai Sharpe supérieur à 1 est très improbable ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Ce chiffre ne teste ni un Sharpe nul, ni l’écart à SPY.

<details>
<summary>Suivre le calendrier, le préchauffage et les valeurs finales des simulations</summary>

Le relevé du 7 août 2026, `VolTargeting-v1-honest-read-2026-08`, comptait 54 ordres, un Sharpe de 0,207, un CAGR de 6,717 %, une baisse maximale de 38,200 %, un gain de 57,671 % et un PSR de 0,557 %. Passer du premier jour civil à la première séance du mois a porté le nombre d’ordres à 83 : avant ce correctif (#18941), le rééquilibrage `date_rules.month_start("SPY")` sautait les mois dont le premier jour n’est pas une séance de bourse. Les mesures suivantes isolent le préchauffage (#21585).

| Fenêtre | Run | Ordres | Sharpe | CAGR | Drawdown max | Profit net | PSR |
|---|---|---|---|---|---|---|---|
| 2018-2025, avant | `18941-v1-after-2018-2025` (`695126a305a6fc3e52191c81733958f3`) | 83 | 0,382 | 9,761 % | 20,900 % | 92,011 % (+92 010,66 $) | 2,227 % |
| 2018-2025, après | `21585-v1-warmup-2018-2025` (`cc01cc58067e2021aadfa3c1dbb3fb1c`) | **84** | 0,438 | 10,845 % | 21,000 % | 105,691 % (+105 691,36 $) | 3,263 % |
| 2007-2026, avant | `18941-v1-after-oos` (`eea534fd4d223287fd446db6b56befb8`) | 234 | 0,478 | 10,448 % | 31,200 % | 606,809 % (+606 809,12 $) | 0,197 % |
| 2007-2026, après | `21585-v1-warmup-oos` (`f3839e9e82a78d83bb45d37045864c6e`) | **235** | 0,488 | 10,630 % | 31,300 % | 630,024 % (+630 024,26 $) | 0,229 % |

Les deux lignes d’une même fenêtre ne diffèrent que par `set_warm_up(21, Resolution.DAILY)` et la garde `is_warming_up` dans `rebalance()`. Le correctif récupère un rééquilibrage par fenêtre, de 83 à 84 ordres et de 234 à 235. Sans cours au premier rééquilibrage, le premier ordre échouait. En janvier 2018, SPY gagnait 5,5 %. Sept ans plus tard, les capitaux finaux diffèrent encore, à 192 010,66 et 205 691,36 dollars. Le tableau inclut les gains latents, tandis que les seuls gains réalisés valent 65 999,11 et 77 750,40 dollars. L’écart entre le relevé d’août et les mesures suivantes est attribué aux correctifs, non à un nouveau réglage : les paramètres de la stratégie sont inchangés.

Les tests d’excédent de rendement de la plateforme avant préchauffage indiquaient 0,0594 puis 0,298. Les deux dépassent 0,05 : le verdict `NO BEATS` tenait déjà avant ce correctif. La série longue après préchauffage porte sur 4 946 dates. Elle ne contient pas la trace SPY nécessaire pour y refaire le test apparié. Le programme actuel ne fixe pas explicitement cet indice de référence. Il n’y a donc pas de verdict sur cette fenêtre longue : ni l’écart de Sharpe ni son test n’y sont calculés, et le PSR, 0,229 % sur cette série, ne les remplace pas.

</details>

## Approfondissements — Licence et Master

### Noyau de risque déterministe (#24698)

Avant d’étudier la sortie, ramenez le plafond de la v1 de 150 % à 90 %. Ce simple changement permet de comparer ensuite les stops à une stratégie qui a déjà renoncé au levier.

| `kernel` | Plafond d'exposition à 90 % | Stop à 2 ATR(14) | Coupe-circuit à −3 % |
|---|---|---|---|
| `off` (défaut) | non | non | non |
| `cap90` | oui | non | non |
| `kernel_nocb` | oui | oui | non |
| `kernel` | oui | oui | oui |

Le plafond borne l’allocation maximale à 90 % au lieu de 150 %. Le plafond porte sur les ordres. Les prix peuvent pousser l’exposition mesurée au-delà, jusqu’à environ 0,91 dans ces essais. À chaque rééquilibrage, le stop se place sous le cours du moment à deux fois l’amplitude vraie moyenne des 14 dernières séances (ordre `StopMarket`) ; une ligne vendue reste à plat jusqu’au rééquilibrage suivant. Une perte journalière d’au moins 3 % à la clôture déclenche la vente à l’ouverture suivante (`MarketOnOpen`) et la reprise de la cible à l’ouverture d’après. La taille reste celle du ciblage de volatilité. Le programme ne fixe pas la perte au stop à 0,5 % du capital.

Sur la fenêtre courte, le noyau complet réduit la baisse maximale de 21,0 % à 14,9 % et porte le Sharpe de 0,438 à 0,484. Le plafond seul atteint déjà 0,489. Le noyau échange donc du rendement contre du recul, et ce gain de Sharpe vient du retrait du levier de 150 %, pas du stop. Sur la fenêtre longue, ajouter les stops au plafond fait passer le rendement annuel de 8,828 % à 4,904 %. Ce compromis ne tient pas sur cette fenêtre : face à la stratégie sans noyau, le noyau complet divise par deux le rendement (4,904 % contre 10,557 %) et le Sharpe (0,224 contre 0,484), pour 6,4 points de recul en moins. Le plafond seul y fait déjà baisser le Sharpe, à 0,443. Le recul maximal passe de 31,1 % à 24,9 %. Une seule coupure générale intervient sur chaque fenêtre : le coupe-circuit est presque inerte, sans effet mesurable.

<details>
<summary>Examiner les huit simulations qui ajoutent les protections une à une</summary>

| Fenêtre | `kernel` | Backtest | Ordres | Sharpe | CAGR | Drawdown max | Profit net | PSR | Stops | Coupures | Exposition max |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2018-2025 | `off` | `d7aa7926dd36cb908c6a101c7ff7b432` | 84 | 0,438 | 10,845 % | 21,0 % | 105,691 % | 3,263 % | — | — | — |
| 2018-2025 | `cap90` | `e910e8e33a2f8b2246ec438e77e36128` | 71 | 0,489 | 10,461 % | 20,2 % | 100,750 % | 4,523 % | — | — | 0,9092 |
| 2018-2025 | `kernel_nocb` | `366d47e7c1db4178a01271e7f97fda8d` | 160 | 0,482 | 8,548 % | 14,9 % | 77,632 % | 4,389 % | 38 | — | 0,9105 |
| 2018-2025 | `kernel` | `c0887f433054d45a7d98a0ff631d7da5` | 161 | 0,484 | 8,578 % | 14,9 % | 77,978 % | 4,452 % | 38 | 1 | 0,9113 |
| 2007-2026 | `off` | `b441bfaae4140d22bacbe54943439dda` | 234 | 0,484 | 10,557 % | 31,3 % | 614,527 % | 0,220 % | — | — | — |
| 2007-2026 | `cap90` | `ba5c79b46623cd4ce63cba6179c2108b` | 196 | 0,443 | 8,828 % | 31,1 % | 424,642 % | 0,113 % | — | — | 0,9063 |
| 2007-2026 | `kernel_nocb` | `c1541a65d919a07d9f3846cc30dd28c3` | 446 | 0,224 | 4,904 % | 24,9 % | 155,499 % | 0,002 % | 113 | — | 0,9113 |
| 2007-2026 | `kernel` | `f9ef53eb3014eb4a7385be5c28334d08` | 449 | 0,225 | 4,916 % | 24,9 % | 156,084 % | 0,002 % | 113 | 1 | 0,9114 |

Projet 39144431, 9 novembre 2026, compilation `b4d8178a895d808ac50bddbeb4532c37-88b7c84ed7d03b2e16eb8f58353894be`, en `BuildSuccess`. Le modèle de frais de la stratégie est inchangé. Sur la fenêtre courte, `off` retrouve les résultats du 20 octobre : le code du noyau ne change rien quand il est désactivé. Du 1er janvier 2007 au 31 juillet 2026 demandé (`start=2007-01-01`, `end=2026-07-31`), le jeu disponible s’arrête plus tôt et compte 4 925 dates contre 4 946 en octobre. Il faut utiliser le témoin de la même série. Ces écarts entre modes ne disposent pas de test apparié.

</details>

### Attendre une semaine ou attendre un mois

Avec `kernel=kernel_nocb`, une vente sur seuil laisse tout le portefeuille en liquidités. Le retour mensuel par défaut (`reentry=month`) consomme ainsi près du tiers des séances. En reprenant la cible du mois au début de la semaine suivante (`reentry=week`), cette part tombe à environ un dixième. Cette seconde valeur est une variante diagnostique, réservée aux modes avec stop : elle mesure ce que coûte la durée passée à plat après une vente.

Sur la fenêtre courte, le retour hebdomadaire porte le Sharpe à 0,668 et limite la baisse à 11,6 % : le résultat dépasse alors celui de la variante sans noyau sur les trois mesures (Sharpe 0,668 contre 0,438, rendement 11,966 % contre 10,845 %, baisse 11,6 % contre 21,0 %). Cette variante a été imaginée après observation des résultats. Sur la fenêtre longue, le retour hebdomadaire récupère à peu près la moitié de l’écart de Sharpe et de rendement (0,375 et 7,343 %). Les 170 sorties s’accompagnent d’un recul de 31,0 %, proche des 31,3 % sans noyau. L’attente qui coûtait du rendement contribuait aussi à la protection.

<details>
<summary>Comparer les quatre calendriers de retour à règle de vente identique</summary>

| Fenêtre | `reentry` | Backtest | Ordres | Sharpe | CAGR | Drawdown max | Profit net | PSR | Stops | Séances à plat |
|---|---|---|---|---|---|---|---|---|---|---|
| 2018-2025 | `month` | `5a16563dfdb17b1c4387b6174fcbdd3c` | 160 | 0,482 | 8,548 % | 14,9 % | 77,632 % | 4,389 % | 38 | 549 / 1789 (31 %) |
| 2018-2025 | `week` | `dbaeecb82b62326152d7c6434bcd64c0` | 266 | 0,668 | 11,966 % | 11,6 % | 120,714 % | 12,032 % | 62 | 179 / 1789 (10 %) |
| 2007-2026 | `month` | `851ca512f0a435e836a8d8e1f895bbb5` | 446 | 0,224 | 4,904 % | 24,9 % | 155,499 % | 0,002 % | 113 | 1622 / 5003 (32 %) |
| 2007-2026 | `week` | `4c6260c64469e230ad65fb308d3f5d84` | 746 | 0,375 | 7,343 % | 31,0 % | 300,845 % | 0,033 % | 170 | 447 / 5003 (9 %) |

La compilation `4e7079a1fe14ff4974657dff33bbbfc0-08b43aaf8927e0b487cb8caaf234769d` reproduit sous `month` les mesures précédentes : le paramètre `reentry` ne change pas le comportement par défaut. Les dénominateurs sont les relevés de `on_data`, soit 1 789 et 5 003. Leur écart avec les dates négociables demeure inexpliqué. Le coût des allers-retours n’a pas été isolé.

</details>

### Verdict du noyau

Le verdict est `NO BEATS` : sous la variante v1, le noyau ne bat pas la stratégie sans noyau sur la fenêtre longue. Les simulations sont déterministes, sans graine ; aucun test apparié n’est calculé ici, et la lecture favorable de 2018-2025 ne survit pas à la fenêtre 2007-2026.

Le contraste avec `DeterministicRiskKernel-QC` mérite d’être noté : sur un portefeuille de dix ETF revu chaque semaine, l’ablation à 50 graines de #25221 trouve au contraire un gain de recul net à rendement presque inchangé, le coupe-circuit n’y apportant rien non plus. La différence tient à la structure du portefeuille : avec une seule ligne et un rééquilibrage mensuel, une vente vide tout le portefeuille pendant des semaines ; avec dix lignes revues chaque semaine, il n’en sort qu’une, et au plus jusqu’au rééquilibrage de la semaine suivante.

Suites possibles, non mesurées : le dimensionnement à risque fixe de Steward, un seuil de vente plus large, une re-entrée sur signal plutôt qu’au calendrier, et un test apparié des rendements entre `off` et `kernel`.

## Sources et prolongements

- [Production des prévisions](../../ML-Training-Pipeline/scripts/voltarget_forecasts.py) et [comparaison par blocs](../../ML-Training-Pipeline/scripts/voltarget_strategy_verdict.py) pour reconstituer les expériences.
- [Noyau partagé](../RiskKernel/README.md), [modèle de référence](https://arxiv.org/abs/2610.30557) et [expérience sur dix fonds](../DeterministicRiskKernel-QC/README.md) pour comprendre ce que change la vente d’une seule ligne parmi plusieurs.
- [Documentation QuantConnect](https://www.quantconnect.com/docs/) pour les événements de marché utilisés par le programme.
- EPIC de consolidation QC / Trading : #1621. Discipliné par l’EPIC #9768 (dérive des métriques de backtest à travers les révisions).
