# Paradox46VolScaledMomentum — quel fonds mérite de remplacer celui d’hier ?

[↑ Projets QuantConnect](../README.md) · [SPY, le 60/40 et les tests appariés](../Paradox46Benchmarks/README.md) · [Corrélations hebdomadaires](../Paradox46Correlation/README.md)

Deux fonds progressent. Sur trois horizons, le premier gagne en moyenne 6 %, avec des variations quotidiennes d’un écart type de 2 %. Le second gagne 4 % avec un écart type de 1 %. En divisant la hausse par la volatilité, on obtient 3 pour le premier et 4 pour le second. Le choix semble fait.

Il reste à examiner comment le second fonds est monté. Si son indice de force relative (RSI) atteint 80 et que le premier reste sous 70, le score de 4 est divisé par 1,5. Les positions s’inversent dans le classement. Et si les deux fonds cotent sous leur moyenne de cinquante séances, aucun des deux ne passe le filtre.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [la décision du jour](#objectif--passer-du-score-à-un-fonds-unique), puis [la vente et le nouvel achat](#exécution--sortir-avant-de-rentrer). Pour comprendre ce qui subsiste sans levier, examinez [les résultats corrigés](#résultats--le-rendement-et-la-profondeur-des-pertes) et [les tests appariés](../Paradox46Benchmarks/README.md).

## Objectif — passer du score à un fonds unique

Trente minutes après l’ouverture de SPY, le programme classe six fonds à partir de leurs dernières données journalières. L’écart type sert à choisir le fonds. La taille demandée au gagnant reste la même, quelle que soit sa volatilité.

| Étape | Réglage initial | Ce qu'on y apprend |
|---|---|---|
| Mesurer la hausse | `w_short=21`, `w_medium=63`, `w_inter=126` | Comparer la dernière clôture à trois clôtures antérieures puis faire la moyenne des trois rendements simples. |
| Tenir compte du risque | `vol_window=20` | Diviser la moyenne par l’écart type des vingt derniers rendements journaliers. Une volatilité nulle écarte le fonds. |
| Vérifier la tendance | `sma_days=50` | Exiger une clôture strictement au-dessus de la moyenne mobile. |
| Tempérer un mouvement rapide | `rsi_days=14` et `rsi_cap=70` | Au-dessus de 70, diviser le score par `1 + (RSI − 70)/20`. |
| Choisir | Meilleur score strictement positif | Détenir un fonds unique ou demander la liquidation quand il n’y a plus de candidat. |

Ces réglages ont été fixés avant tout calcul ([protocole #18906, point 5](https://github.com/jsboige/CoursIA/issues/18906)).

### Deux univers qui diffèrent aussi par leur composition

| Avec levier | Indice / secteur | Univers 1x |
|---|---|---|
| UPRO | S&P 500 | SPY |
| TQQQ | Nasdaq-100 | QQQ |
| UDOW | Dow 30 | DIA |
| TECL | Technologie | XLK |
| SOXL | Semi-conducteurs | SMH |
| USD | Semi-conducteurs avec levier double, face aux valeurs financières | XLF |

Les fonds des deux univers sont des ETF américains, sur des indices et sur des secteurs. Les deux univers suivent la même logique, les mêmes paramètres et les mêmes fenêtres : seuls les tickers changent.

L’univers `leveraged` comporte principalement des fonds à levier quotidien triple. **USD suit les semi-conducteurs avec un levier double**, tandis que XLF représente les valeurs financières. SOXL expose déjà le premier univers aux semi-conducteurs. La dernière paire modifie donc aussi le secteur représenté. Pour isoler le seul effet du levier, il faudrait contrôler cet écart de composition. Toutes les mesures ont été prises avec cet univers, et l’effet de l’écart sur la comparaison entre levier et 1x n’est pas mesuré.

## Fichiers et origine de la règle

[`main.py`](main.py) définit les deux univers, le calcul de `_stats`, la sélection dans `_rebalance` et le passage des ordres dans `_rotate_to`. [`config.json`](config.json) désigne le projet 37331100, créé le 4 octobre 2026.

Le projet réimplémente la description publique de la stratégie 46, *TheOmniscientParadox — Volatility-Scaled Daily Momentum ETF Rotation*, version 2.0.1 du 31 janvier 2026 (auteur affiché : Naitik Gupta, Desenyon Trade Club). La fiche ne détaillait pas les six paires et le code du projet source 27869458 n’était pas accessible pour contrôle. Les univers et les réglages ci-dessus sont ceux de cette expérience ; une vérification contre le code source reste possible s’il devient lisible. Les chiffres de la fiche, dont un Sharpe à un an de 2,13, restent à vérifier.

La question posée sur [#18906](https://github.com/jsboige/CoursIA/issues/18906) n’est pas de reproduire le chiffre affiché (croissance annuelle de 82,5 % sur cinq ans, pire baisse de 41 %, Sharpe à un an de 2,13), mais de savoir ce qu’il reste de la stratégie sans le levier. Un fonds à levier triple décroît mécaniquement dans les marchés agités, et une bonne part du rendement affiché peut venir du levier plutôt que de la sélection.

## Exécution — sortir avant de rentrer

Dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "Paradox46VolScaledMomentum"` depuis le dossier des projets. Le compte démarre avec 100 000 dollars et `fee_mult=1` conserve les frais du modèle Interactive Brokers (`InteractiveBrokersFeeModel`). Par défaut, `universe_mode=leveraged`, `start_date=2018-01-01` et `end_date=2026-09-25`. Pour retrouver la période des essais corrigés, fixez **`end_date=2026-06-30`** et comparez séparément `universe_mode=unlevered` et `universe_mode=leveraged`.

Le programme déduit les quantités en attente, calcule le besoin avant les ventes et limite l’achat selon la marge libre, le levier permis et le cours. Il envoie ensuite les ventes des autres lignes avant l’achat, par des appels à `market_order`. Les résultats sont mesurés sur une rotation corrigée ([#20388](https://github.com/jsboige/CoursIA/issues/20388)). Le journal d’exécution permet de vérifier le moment du remplissage. Le seul horaire de la décision ne le donne pas.

La cible est de 98 % du portefeuille ; les 2 % laissés en liquide couvrent le contrôle de marge à l’envoi. Si le fonds déjà détenu reste en tête et qu’il n’y a aucune autre ligne à vendre, le programme ne demande un complément qu’au-dessous de 97 %. Sur un compte de 100 000 dollars, une position de 97 500 dollars reste donc intacte. Une position de 96 000 dollars appelle un complément vers 98 000, dans la limite de la marge disponible. Vérifiez en fin de simulation les compteurs d’ordres invalides (`refused`) et d’ordres liés à un appel de marge (`margin_calls`).

## Résultats — le rendement et la profondeur des pertes

Les simulations v3 du 15 octobre 2026 portent sur les données disponibles jusqu’au 30 juin. Le compte rendu des onze essais rapporte au plus une ligne détenue à la clôture après relecture des ordres. Les compteurs de refus et d’appels de marge sont tous deux à zéro. À eux seuls, ces compteurs ne permettraient pas de vérifier les positions. Voici les statistiques natives de la plateforme du 1er janvier 2018 au 30 juin 2026.

| Portefeuille | Sharpe | Rendement annuel composé (CAGR) | Pire baisse |
|---|---:|---:|---:|
| Rotation sans levier | 0,632 | 16,905 % | 19,700 % |
| Rotation avec levier | 0,681 | 31,376 % | 59,600 % |
| SPY détenu | 0,496 | 13,856 % | 33,600 % |
| 60 % SPY et 40 % IEF | 0,397 | 9,048 % | 21,200 % |

La rotation sans levier dépasse les deux témoins en Sharpe et en croissance, avec un recul maximal plus faible. En passant à l’autre univers, le Sharpe augmente de 0,049 et le rendement annuel approche le double. La perte depuis un sommet triple presque. Un rendement annuel pris isolément cache l’essentiel du changement.

Face à SPY détenu, la rotation avec levier fait mieux en Sharpe (0,681 contre 0,496) et en croissance annuelle (31,376 % contre 13,856 %), mais sa pire baisse est presque le double (59,600 % contre 33,600 %).

<details>
<summary>Retrouver les onze simulations v3, les six témoins et les deux sous-périodes</summary>

Le projet 37847828 porte les simulations de la rotation et les projets 37848253 et 37848284 les témoins, construits avec le même code que [`Paradox46Benchmarks/`](../Paradox46Benchmarks/README.md). Leurs dates de fin reflètent la limite de disponibilité des données, environ 90 jours en arrière sur les machines utilisées.

| Réglage | Fenêtre | Sharpe | CAGR | Pire baisse | Profit net | Ordres | Simulation |
|---|---|---:|---:|---:|---:|---:|---|
| 1x (sans levier) | 2018-01-01 → 2026-06-30 | **0,632** | **16,905 %** | 19,700 % | 277,238 % | 858 | `0c1be9e27d5ee1980457b5fcd800843e` |
| Avec levier | 2018-01-01 → 2026-06-30 | 0,681 | 31,376 % | **59,600 %** | 917,266 % | 772 | `c24338824f1fd667eab70a97dda9084e` |
| 1x, départ octobre 2021 | 2021-10-01 → 2026-06-30 | 0,554 | 17,096 % | 19,700 % | 111,624 % | 446 | `bfbbc87c5b3da08ca45732285145b712` |
| Avec levier, départ octobre 2021 | 2021-10-01 → 2026-06-30 | 1,086 | **62,530 %** | 54,100 % | 904,364 % | 399 | `6caf058a3f831994b51376f364ffd11e` |
| 1x, frais x2 | 2018-01-01 → 2026-06-30 | 0,602 | 16,208 % | 19,900 % | 258,525 % | 859 | `dd1fe0fb93631297567781bcc200af7b` |
| 1x, momentum rapide 10/42/84 | 2018-01-01 → 2026-06-30 | 0,610 | 16,171 % | 20,100 % | 257,572 % | 785 | `a471c2c48c535735406fb4848874a2bd` |
| 1x, momentum lent 42/126/189 | 2018-01-01 → 2026-06-30 | 0,490 | 13,449 % | 20,700 % | 192,296 % | 771 | `393ac073ca24c3e865d85e83f855cfcf` |
| 1x, SMA 100 | 2018-01-01 → 2026-06-30 | 0,538 | 15,304 % | 23,800 % | 235,499 % | 773 | `2e7398da6893d8c20c541741efd12018` |
| 1x, SMA 200 | 2018-01-01 → 2026-06-30 | 0,616 | 17,572 % | 24,500 % | 295,909 % | 753 | `4bcb45503c0b27682f2eb62ada75aa00` |
| 1x, sous-période A | 2018-01-01 → 2022-06-30 | 0,545 | 11,824 % | 17,300 % | 65,308 % | 474 | `7fe208f2c0022b1a21320c63bb7db251` |
| 1x, sous-période B | 2022-07-01 → 2026-06-30 | 0,727 | 22,886 % | 14,100 % | 128,126 % | 387 | `7a5471e318899aca91d28f555530646e` |

| Témoin | Fenêtre | Sharpe | CAGR | Pire baisse | Simulation |
|---|---|---:|---:|---:|---|
| SPY détenu | 2018-01-01 → 2026-06-30 | 0,496 | 13,856 % | 33,600 % | `885bea6b0b699eee8c2fb3ea6e672efa` |
| 60/40 | 2018-01-01 → 2026-06-30 | 0,397 | 9,048 % | 21,200 % | `653697a28e863f06d3a419296ccb3c4d` |
| SPY détenu, sous-période A | 2018-01-01 → 2022-06-30 | 0,344 | 8,528 % | 33,600 % | `dbcdc4a945bb3f9efc496f2e5125a328` |
| 60/40, sous-période A | 2018-01-01 → 2022-06-30 | 0,330 | 6,104 % | 18,900 % | `d9718f07bfa5c21b8ca76a316c3f2ca5` |
| SPY détenu, sous-période B | 2022-07-01 → 2026-06-30 | 0,621 | 17,652 % | 18,700 % | `9c5bd7711b1fcf25c6671d755ae74132` |
| 60/40, sous-période B | 2022-07-01 → 2026-06-30 | 0,353 | 10,630 % | 13,400 % | `ffe78148e8a6b3e402fe6bd3c23bb1ea` |

Pour les essais commençant le 1er octobre 2021, la mesure corrigée s’arrête avant cinq années complètes. Le portefeuille avec levier atteint 62,530 % de croissance annuelle pour 54,100 % de baisse. La fiche annonçait 82,5 % et 41 % sur cinq ans. Les fenêtres et la composition exacte ne permettent pas une reproduction à l’identique.

</details>

## Approfondissements — Licence et Master

### Quand l’avance disparaît

Le [protocole](https://github.com/jsboige/CoursIA/issues/18906) demande de dépasser les deux témoins à la fois sur les trois critères. Outre la configuration initiale sans levier, les frais doublés, les fenêtres rapides (10, 42 et 84 séances) et la première sous-période y parviennent. Les quatre autres comparaisons indiquent où la conclusion devient fragile.

| Réglage | Critère défavorable |
|---|---|
| momentum lent | Sharpe et CAGR face à SPY (0,490 < 0,496 et 13,4 % < 13,9 %) |
| SMA 100 | pire baisse face au 60/40 (23,8 % > 21,2 %) |
| SMA 200 | pire baisse face au 60/40 (24,5 % > 21,2 %) |
| sous-période B | pire baisse face au 60/40 de la période (14,1 % > 13,4 %) |

La configuration de départ, ses frais doublés et les fenêtres rapides restent presque confondus : Sharpe entre 0,60 et 0,63, croissance annuelle entre 16,2 % et 16,9 %. Avec les frais doublés, les 461 changements de cible sont conservés et le Sharpe passe de 0,632 à 0,602. Avec la fenêtre lente (42, 126 et 189 séances), le Sharpe descend à 0,490. La seconde sous-période atteint 0,727, contre 0,545 pour la première, mais la baisse du 60/40 y est plus faible encore. Une période favorable à la stratégie peut donc renforcer aussi son témoin. Toutes les variantes sans levier devancent le 60/40 en Sharpe et en croissance annuelle. L’axe fragile reste la pire baisse face au 60/40.

### Ce que les mêmes séances permettent de conclure

Le 16 octobre, le [projet compagnon](../Paradox46Benchmarks/README.md) a comparé les traces quotidiennes de la v3 sans levier sur 2 134 séances communes. Avec un taux sans risque nul, l’avance en Sharpe est de 0,152 face à SPY et de 0,104 face au 60/40. Face à SPY, l’intervalle à 95 % va de −0,464 à +0,748. La plus petite p-valeur des six tests après correction de Holm est de 0,601.

Ces trois tests sont décrits dans le projet compagnon : écart de Sharpe avec l’erreur type de Ledoit et Wolf, intervalle obtenu par bootstrap stationnaire, écart de rendement moyen journalier avec variance de Newey-West.

La stratégie est déterministe : chaque configuration ne donne qu’une trajectoire. Le verdict reste **`INCONCLUSIVE`** au bar pré-engagé. Il remplace le **`NO BEATS`** de la v2, qui mesurait une rotation ne vendant pas la ligne précédente. Le résultat favorable de la configuration de départ ne s’étend pas à tous les réglages. Les tests appariés laissent subsister une forte incertitude sur l’avance mesurée. Le troisième test utilise la variance de Newey-West de `dm_test.py` : ce n’est pas un test de Diebold-Mariano au sens des erreurs de prévision, et aucun découpage successif d’apprentissage et d’évaluation n’a été mené.

### Pourquoi les versions antérieures sont conservées

Deux corrections ont été apportées successivement, chacune suivie d’un recalcul complet de la grille. Les mesures des versions 1 et 2 restent publiées, avec leur identifiant de simulation, comme mesures historiques ; les conclusions ne portent que sur la version corrigée. Aucun chiffre de la fiche n’est recopié comme mesure.

<details>
<summary>Vérifier le sens des rendements avec une suite de prix croissants, version 1</summary>

Sur des clôtures allant de 1 à 140, le rendement à 21 séances vaut `140 / 119 − 1`, soit environ 0,1765. L’ancienne indexation, `closes[-1-n]`, prenait une clôture comptée depuis le début de l’historique au lieu de la clôture d’il y a 21 séances, et donnait 5,3636. Sur cette même hausse continue, le RSI passait à zéro au lieu de 100. La révision `1d3584d8`, relevée par la revue adjointe [#19082](https://github.com/jsboige/CoursIA/issues/19082), a corrigé l’orientation des fenêtres et des rendements, ainsi que le calcul des paniers du projet de corrélation. Les relevés du 4 octobre 2026 ci-dessous précèdent ces corrections et comportent aussi le défaut de rotation décrit ensuite.

| Réglage | Fenêtre | Sharpe | CAGR | Pire baisse | Profit net | Ordres | Simulation |
|---|---|---:|---:|---:|---:|---:|---|
| 1x (sans levier) | 2018-01-01 → 2026-09-25 | **0,530** | **17,861 %** | 28,300 % | 320,411 % | 393 | `7f23d7139a0d124a31e7fdfb2e7eb80b` |
| Avec levier | 2018-01-01 → 2026-09-25 | 0,541 | 16,892 % | **85,700 %** | 291,169 % | 548 | `7a8780dd4cab74fb0558717cdbeea4a5` |
| 1x, départ octobre 2021 | 2021-10-01 → 2026-09-25 | 0,503 | 18,251 % | 27,000 % | 130,760 % | 243 | `87fec2f8d25d5c972098c6a6c2c3accf` |
| Avec levier, départ octobre 2021 | 2021-10-01 → 2026-09-25 | 0,917 | **49,810 %** | 70,400 % | 650,964 % | 258 | `7e8c00d480942dd31683264727b392ef` |
| 1x, frais x2 | 2018-01-01 → 2026-09-25 | 0,484 | 16,330 % | 34,200 % | 275,027 % | 395 | `2e77b4938e5d452c49ec3e0ab655f7a1` |
| 1x, momentum rapide 10/42/84 | 2018-01-01 → 2026-09-25 | **0,684** | **23,463 %** | 26,800 % | 530,825 % | 365 | `c19c59713588f5426d1518c75b3d5b3f` |
| 1x, momentum lent 42/126/189 | 2018-01-01 → 2026-09-25 | 0,320 | 10,781 % | 41,600 % | 144,662 % | 418 | `772871985f3a1a54cc27edb6a5dfaf6f` |
| 1x, SMA 100 | 2018-01-01 → 2026-09-25 | 0,534 | 19,167 % | 41,300 % | 362,928 % | 365 | `63bb437cdd6f09870686a80a88c2c93b` |
| 1x, SMA 200 | 2018-01-01 → 2026-09-25 | 0,572 | 20,361 % | 43,400 % | 405,044 % | 256 | `fb2f6a79029315c1bbf988117864030e` |
| 1x, sous-période A | 2018-01-01 → 2022-06-30 | 0,498 | 14,516 % | 28,300 % | 83,978 % | 180 | `00a567fff74ea02dfb37df074d44f197` |
| 1x, sous-période B | 2022-07-01 → 2026-09-25 | 0,554 | 20,851 % | 27,000 % | 123,231 % | 213 | `7a93a8774d2caa8e68d05bdb2ae8f55d` |

Dans la v1, la référence sans levier battait SPY détenu sur les trois critères (0,530 contre 0,499 de Sharpe, 17,861 % contre 13,907 % de croissance annuelle, 28,300 % contre 33,600 % de pire baisse) mais s’arrêtait au seuil du 60/40 sur l’axe du risque : le verdict v1 était `NO BEATS`. Dans la v2, la même référence perdait contre SPY sur les trois critères (0,291 contre 0,499 ; 9,920 % contre 13,907 % ; 45,300 % contre 33,600 %). La comparaison des versions montre que la perte de la v2 venait surtout de la rotation fautive, décrite dans le bloc suivant.

Sur la longue fenêtre, le portefeuille avec levier affichait un Sharpe voisin de celui de la référence (0,541 contre 0,530), une croissance annuelle plus faible et 85,700 % de pire baisse. Sur la fenêtre de cinq ans, la croissance annuelle passait de 18,251 % à 49,810 % pour 70,400 % de pire baisse : l’affichage de la fiche n’est pas reproduit. Les deux sous-périodes restaient proches (0,498 et 0,554).

La variante rapide faisait mieux que la référence sur les trois critères (0,684 de Sharpe ; 23,463 % de croissance annuelle ; 26,800 % de pire baisse) : le protocole ne postule pas la supériorité des réglages de la fiche. Doubler les frais faisait passer le Sharpe de 0,530 à 0,484, sans ruiner la rotation quotidienne.

</details>

<details>
<summary>Retrouver les mesures de la version 2 et les positions restées ouvertes</summary>

La v2 corrige le signal mais demande la nouvelle ligne par `set_holdings(cible, 1.0)` sans vendre l’ancienne. Aucun modèle de courtier n’étant fixé, le compte était en marge avec un levier actions de 2 : l’achat était financé à crédit, puis refusé faute de marge, et seuls les appels de marge vendaient. Sur l’univers avec levier, du 1er janvier 2018 au 30 juin 2026, le diagnostic constate jusqu’à trois lignes, au moins deux pendant 1 432 des 3 005 jours calendaires observés, 174 achats refusés et 192 ordres d’appel de marge. Même dans l’univers sans levier, le compte enregistre 178 achats refusés et 36 ordres d’appel de marge sur 2018–2024. Ce défaut, corrigé par [#20388](https://github.com/jsboige/CoursIA/issues/20388), faussait chaque ligne du tableau ci-dessous.

| Réglage | Fenêtre | Sharpe | CAGR | Pire baisse | Profit net | Ordres | Simulation |
|---|---|---:|---:|---:|---:|---:|---|
| 1x (sans levier) | 2018-01-01 → 2026-09-25 | **0,291** | **9,920 %** | 45,300 % | 128,540 % | 512 | `71a60f097050ec032241ef35325f4485` |
| Avec levier | 2018-01-01 → 2026-09-25 | 0,397 | 6,175 % | **84,200 %** | 68,818 % | 651 | `58cdef38fe6d0305857d25832d8d7890` |
| 1x, départ octobre 2021 | 2021-10-01 → 2026-09-25 | 0,226 | 9,223 % | 36,800 % | 55,280 % | 274 | `2469cbebb421e474753d018bb72b9fb5` |
| Avec levier, départ octobre 2021 | 2021-10-01 → 2026-09-25 | 0,609 | **22,510 %** | 77,500 % | 175,299 % | 321 | `6b0961ace579074348c57ef3511fac70` |
| 1x, frais x2 | 2018-01-01 → 2026-09-25 | 0,391 | 13,433 % | 36,900 % | 200,849 % | 498 | `f9c9f1f2a380f4ee185d09237eab0251` |
| 1x, momentum rapide 10/42/84 | 2018-01-01 → 2026-09-25 | **0,426** | **14,326 %** | 31,100 % | 222,179 % | 456 | `3dfc52636e590f8f1f1743d6eb9c8cb4` |
| 1x, momentum lent 42/126/189 | 2018-01-01 → 2026-09-25 | 0,386 | 13,349 % | 43,200 % | 198,917 % | 462 | `5a4660df999efaf20dcc403bc85f5caf` |
| 1x, SMA 100 | 2018-01-01 → 2026-09-25 | 0,416 | 14,664 % | 46,300 % | 230,615 % | 444 | `8f7f9fb754dcc398b7b5e25429f5f30c` |
| 1x, SMA 200 | 2018-01-01 → 2026-09-25 | 0,500 | 17,145 % | 48,100 % | 298,630 % | 431 | `520e061861b285bf2d68b2a84e8eddf3` |
| 1x, sous-période A | 2018-01-01 → 2022-06-30 | 0,222 | 5,423 % | 32,500 % | 26,810 % | 273 | `0b25c6dd52803c50f4d177ce91a6442b` |
| 1x, sous-période B | 2022-07-01 → 2026-09-25 | 0,306 | 12,774 % | 32,100 % | 66,485 % | 240 | `a76b157ab7079746c0f3f182b7f81881` |

Sur l’univers avec levier, la croissance annuelle tombait de 9,920 % à 6,175 % pour 84,200 % de pire baisse ; sur la fenêtre partant d’octobre 2021, elle montait de 9,223 % à 22,510 % pour 77,500 % de pire baisse. Le levier effectif restait proche de 2 pendant près de la moitié de la fenêtre, y compris dans l’univers sans levier : la stratégie mesurée n’était pas celle de la fiche. La référence sans levier était aussi le point faible de sa propre grille : 0,291 de Sharpe contre 0,426 pour les fenêtres rapides et 0,500 pour SMA 200. Ce SMA 200 égalisait le Sharpe de SPY détenu (0,500 contre 0,499) avec 48,100 % de pire baisse, sans franchir le bar : aucune variante ne le franchissait, et l’anti-cherry-pick tient dans les deux sens. Doubler les frais remontait le Sharpe de 0,291 à 0,391 : la trajectoire divergeait dès les premiers ordres changés, et ce résultat reflète la sensibilité chaotique de la rotation plutôt qu’un avantage réel du doublement des frais. Les deux sous-périodes restaient faibles, à 0,222 et 0,306 : aucun régime ne portait le résultat.

La série historique du 4 octobre 2026 va jusqu’en septembre. Sa référence sans levier donnait 0,291 de Sharpe et 45,3 % de baisse. La v3 modifie la rotation et s’arrête trois mois plus tôt. La différence brute entre les tableaux ne mesure donc pas le seul effet du changement de code.

</details>

## Sources et prolongements

[Programme des portefeuilles témoins](../Paradox46Benchmarks/main.py) · [Calcul des écarts et des intervalles](../Paradox46Benchmarks/significance.py) · [Mesure des corrélations hebdomadaires](../Paradox46Correlation/README.md) · [Protocole et verdict #18906](https://github.com/jsboige/CoursIA/issues/18906)
