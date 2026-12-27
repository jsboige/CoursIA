# SectorMomentum — quand faut-il quitter SPY ?

[↑ Projets QuantConnect](../README.md) · [Recherche locale](research.ipynb) · [Carnet QuantBook](quantbook.ipynb) · [Historique des variantes](ARCHIVE.md)

Lundi, le portefeuille choisit les actions. Une semaine plus tard, le cours de SPY redescend jusqu’à sa moyenne mobile sur 200 séances. Faut-il attendre le mois suivant pour sortir ? Et si les cours remontent dès demain, peut-on revenir aussi vite ?

Le programme autorise une sortie quotidienne mais réserve l’entrée à la décision mensuelle. Cette asymétrie rend le calendrier aussi important que la formule du signal. L’étude, [archivée en avril 2026](ARCHIVE.md), permet de suivre le chemin d’une décision jusqu’à l’ordre exécuté et de repérer les mois où ce chemin s’est interrompu.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Reconstituez [la décision de rotation](#objectif--passer-des-rendements-à-un-seul-fonds), puis [essayez un mois qui commence un samedi](#fichiers--deux-carnets-et-deux-calendriers). Les [résultats du programme](#résultats-du-programme-actuel) se lisent avec les contrôles du calendrier et des achats en fin de page.

## Objectif — passer des rendements à un seul fonds

[`main.py`](main.py) compare SPY pour les actions américaines, TLT pour les emprunts d’État à long terme et GLD pour l’or. Les rendements mesurés aux horizons de 21, 63, 126 et 252 séances comptent respectivement pour 40 %, 20 %, 20 % et 20 % du score. Les mouvements récents ont ainsi deux fois le poids de chacun des trois horizons plus lointains.

Pour entrer sur SPY, il faut un score positif, un cours strictement supérieur à la moyenne mobile simple sur 200 séances (SMA200) et un score supérieur à ceux de TLT et GLD. Si une seule condition manque, le programme choisit le mieux classé des deux autres fonds. TLT l’emporte en cas d’égalité, y compris si les deux scores sont négatifs.

Prenons des scores de 0,10 pour SPY et 0,05 pour chacun des autres fonds. À 101 pour une SMA200 de 100, SPY est admissible. Si son prix revient à 100 en cours de mois et que les deux scores défensifs sont toujours disponibles et égaux, le programme demande une rotation vers TLT. Une remontée à 101 le lendemain ne suffit pas pour revenir sur SPY si la décision mensuelle a déjà eu lieu.

### Du choix à l’ordre

`_rotate_to` calcule la quantité nécessaire pour atteindre 98 % du portefeuille, demande la liquidation des autres lignes, puis soumet l’ajustement si la quantité est non nulle. L’ordre des opérations compte sur un compte sur marge. Quand les ordres sont exécutés à l’ouverture suivante, la vente qui doit financer le nouvel achat peut encore être en attente.

Le drapeau `in_spy` traduit la décision du programme. Pour savoir si l’achat a abouti, rapprocher les messages `[RISK ON]`, `[RISK OFF]` et `[SMA200 EXIT]` des exécutions, des lignes `REFUSED` et du bilan `done refused=N`.

## Fichiers — deux carnets et deux calendriers

[`research.ipynb`](research.ipynb) utilise les cours ajustés de `yfinance`. Il compare les horizons, les replis sur TLT et GLD, l’ajout d’un quatrième actif et un filtre fondé sur la volatilité implicite (VIX). [`quantbook.ipynb`](quantbook.ipynb) reprend les comparaisons d’horizons et de replis sur les données QuantConnect. Les deux sorties enregistrées donnent les valeurs suivantes.

| Calcul de recherche | Données locales | QuantBook |
|---|---:|---:|
| Période chargée | 3 janvier 2005 au 30 décembre 2025 | 30 mai 2007 au 31 décembre 2025 |
| Séances dans la table de prix | 5 282 | 4 679 |
| Sharpe du signal sur douze mois | 0,301 | 0,334 |
| Sharpe du signal à quatre horizons | 0,409 | 0,338 |
| Pire baisse du signal à quatre horizons | −30,2 % | −30,4 % |
| Sharpe avec GLD pour seul repli | 0,434 | 0,515 |

Les deux fonctions divisent la croissance annuelle composée diminuée d’un taux fixe par la volatilité annualisée. Le carnet local retire quatre points, QuantBook trois. Même à données identiques, ce choix modifierait les chiffres.

Les deux carnets utilisent `resample('MS').first().index`. Le prix retenu vient bien de la première observation du mois, mais son étiquette est le **premier jour civil**. En juin 2024, le 1er tombe un samedi. La boucle ignore cette date absente des cotations et ne reporte aucune décision au lundi 3. QuantBook ramène les heures à minuit pour faire correspondre les dates, sans résoudre le cas des jours fermés.

Dans le programme LEAN, la décision mensuelle attend au contraire une barre de prix de SPY, TLT ou GLD. Le programme vérifie également chaque jour si SPY doit être vendu. Pour comparer une nouvelle courbe aux sorties du carnet, commencer par dresser la liste des jours où les poids ont réellement changé.

## Résultats du programme actuel

Les simulations QuantConnect ci-dessous tiennent compte des frais de courtage. Elles portent sur le code corrigé (#20264, #20286 et #20388). Le ratio de Sharpe du rapport QC utilise son propre taux sans risque. Le CAGR est la croissance annuelle composée.

| Fenêtre | Sharpe | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 (codée) | −0,014 | 1,88 % | 31,7 % | 118 | `823521a0e0b62048e9d70beab0e99e6d` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | 1,397 | 44,62 % | 18,8 % | 10 | `f20b86164adec7106643bc01483166d2` |
| 2015-01-01 → 2026-07-10 | 0,240 | 6,85 % | 31,7 % | 128 | `98cf0d0fb42825ff9885c93f56647ed8` |

Sur dix ans, le Sharpe est voisin de zéro. Sur la période suivante, dix ordres suffisent à produire un résultat très différent. La fenêtre longue qui recouvre les deux périodes ne fournit pas une troisième observation indépendante. Un Sharpe qui bouge de 0,37 pour un décalage d’un jour du calendrier ne décrit pas une stratégie robuste : ces chiffres mesurent les défauts, pas la stratégie, qui reste archivée. Le défaut de pouvoir d’achat est suivi dans #20388.

Le commentaire de la version 3.2 annonçait 0,555 de Sharpe, 13,0 % de croissance et 22,8 % de pire baisse pour 2015–2026. La révision `0d7487cec6` a donné 0,480, 11,48 % et 22,8 % jusqu’au 10 juillet 2026, puis 0,275, 6,85 % et 22,8 % sur 2015–2024. L’ancienne estimation d’un plafond autour de 0,56 pour une cible de 0,8 décrit les essais de l’époque. Ces rejeux ne permettent pas d’en faire une borne.

## Exécution

Après [configuration de LEAN](../../GETTING-STARTED.md), lancer depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/SectorMomentum"
```

Le programme fixe les dates du 1er janvier 2015 au 31 décembre 2024, le capital initial à 100 000 et le modèle de courtage à IBKR sur marge. Il demande 282 jours calendaires de préparation. [La configuration locale](config.json) ne fournit pas d’identifiant de projet Cloud. Les autres fenêtres des tableaux ont été mesurées en adaptant les dates du programme.

## Mesures de contrôle

Chaque comparaison ci-dessous reprend l’état précédent puis change un point précis du calcul. Les tableaux permettent de repérer le moment où les ordres divergent.

<details>
<summary>1. Attendre la première cotation au lieu de traiter un dividende à minuit</summary>

Dans la [comparaison de calendrier](https://github.com/jsboige/CoursIA/issues/20264), un avis de dividende de TLT pouvait arriver seul à minuit. Il consommait la décision du mois sur les cours de la veille. L’ordre s’exécutait à l’ouverture du jour même. En attendant une barre de marché, la décision passe à la clôture de la première séance, pour l’ouverture suivante. Le garde `rebalance_month` consommait le mois sur cette tranche : le correctif ne le consomme que sur une tranche qui porte une barre de SPY, TLT ou GLD. La sortie quotidienne SMA200 n’est pas touchée. La mesure est pré-enregistrée sur #20264 avant tout backtest : avant = `main` à `0d7487cec6`, après = ce correctif ; hors fenêtre codée, seules les deux lignes de date changent. Les six simulations ont été lues à `completed: true`.

| Fenêtre | Dates | Ordres de minuit avant → après | Ordres | Sharpe QC | CAGR | Pire baisse |
|---|---|---|---|---|---|---|
| codée | 2015-01-01 → 2024-12-31 | 71 (44 mois) → 0 | 95 → 111 | 0,275 → −0,096 | 6,85 → 0,53 % | 22,8 → 38,2 % |
| hors échantillon | 2025-01-01 → 2026-07-10 | 4 (3 mois) → 0 | 5 → 6 | 1,419 → 1,261 | 45,96 → 40,83 % | 19,2 → 19,2 % |
| du tableau historique | 2015-01-01 → 2026-07-10 | 75 (47 mois) → 0 | 100 → 118 | 0,480 → 0,157 | 11,48 → 5,26 % | 22,8 → 38,2 % |

Sur la fenêtre suivante, l’écart de Sharpe de −0,158 et la perte de 5,13 points de CAGR dépassent les seuils prédéfinis de −0,10 et −0,5 point. Le verdict de calendrier est `DEGRADATION`. Une difficulté d’exécution touche encore les deux versions. Les achats refusés passent de 8 à 10 sur 2015–2024, de 0 à 1 sur la période suivante et de 8 à 11 sur la période entière.

Une estimation sur clôtures ajustées attribue aux périodes involontairement en espèces 5,2 % de perte évitée avant correction et 14,8 % de gain manqué après correction sur 2015–2024, soit environ un tiers de l’écart de richesse finale. Sur la période suivante, un achat de SPY refusé le 1er mai 2026 suffit à manquer une progression estimée à 5,4 %.

| Fenêtre | Avant | Après |
|---|---|---|
| 2015–2024 | `f324e3f5b1ad19720069b8619e4c41f6` | `d1169673f6ec0f798cb1cd644de0993b` |
| 2025 au 10 juillet 2026 | `5df75d4a31c556aeca917cc0b0d2540e` | `db52460299013407854f1a83940d37fa` |
| Ensemble | `c696e01af0a4feb63ea32fac06fa8507` | `b307b836ccde0930031371b122fc3af8` |

</details>

<details>
<summary>2. Retrouver les lundis 3 juillet 2017 et 2023</summary>

Ces deux premières séances du mois se sont terminées à 13 h, heure de New York. Une demande à la clôture (`history()`) pouvait fournir environ 21 barres journalières de moins que prévu. Or le mois était déjà marqué comme traité quand le calcul abandonnait faute de 252 observations. Le calcul `_composite_momentum` demandait `max_lookback` barres (252) et rendait `None` en dessous : `on_data` sortait alors sans rien écrire dans le journal, et juillet 2017 comme juillet 2023 passaient sans rééquilibrage. La sortie quotidienne SMA200, qui appelle la même fonction pour TLT et GLD, était reportée à la séance suivante. La [comparaison des historiques](https://github.com/jsboige/CoursIA/issues/20286#issuecomment-6117521094) demande 504 barres et conserve les 252 dernières ; sur une séance pleine, ce sont les mêmes barres qu’avant. Le protocole est fixé avant les backtests.

| Fenêtre | Variante | Mois rééquilibrés | Sharpe | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 (codée) | avant | 118 / 120 | −0,096 | 0,53 % | 38,2 % | 111 | `d1169673f6ec0f798cb1cd644de0993b` |
| | après | 120 / 120 | −0,081 | 0,78 % | 38,2 % | 112 | `a90623a7e25fe53321d26d9228d4a3a1` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 19 / 19 | 1,261 | 40,83 % | 19,2 % | 6 | `db52460299013407854f1a83940d37fa` |
| | après | 19 / 19 | 1,261 | 40,83 % | 19,2 % | 6 | `bbf4f63bc43a7e460835b39057542615` |
| 2015-01-01 → 2026-07-10 (tableau historique) | avant | 137 / 139 | 0,157 | 5,26 % | 38,2 % | 118 | `b307b836ccde0930031371b122fc3af8` |
| | après | 139 / 139 | 0,169 | 5,49 % | 38,2 % | 119 | `c62cedc7e6b7a29582d9a3c6bb2fb933` |

Les deux lundis reviennent sur les calendriers concernés. En 2017, SPY est déjà en portefeuille. En 2023, un achat de SPY refusé le 1er juin avait laissé le portefeuille en espèces. Le rééquilibrage récupéré avance au 3 juillet le rachat qui attendait le 1er août.

Les 38 ordres antérieurs au 3 juillet 2017 concordent et les onze dates de sortie sur SMA200 restent identiques. Les écarts de Sharpe de +0,015 sur la période codée et de +0,012 sur la période entière restent sous le seuil de 0,05. Les refus d’achat restent au nombre de 10, 1 et 11. Sur la période suivante, aucun mois ne commence par une demi-séance et les valeurs concordent au centime.

</details>

<details>
<summary>3. Soumettre les ventes avant l’achat et laisser une marge de 2 %</summary>

Sur le compte à levier 2 de la [comparaison des ordres](https://github.com/jsboige/CoursIA/issues/20388#issuecomment-6145097278), un ordre à l’ouverture (`MarketOnOpen`) est contrôlé à l’envoi puis à l’exécution. Vendre d’abord tout en visant 100 % laissait quatre achats refusés lors de sorties de GLD sur chacune des fenêtres longues. À l’envoi, il manquait moins de 1 % de la marge demandée. La cible de 98 % supprime les refus observés. Ce second bras était prévu par le protocole, et la mesure a été fixée avant les backtests. Dans le code d’origine, `set_holdings(cible, 1.0)` partait avant les `liquidate` : à l’ouverture, l’achat était contrôlé contre l’ancienne ligne, pas encore vendue, et refusé (« Insufficient buying power »). Le livre restait en espèces jusqu’au rééquilibrage suivant, alors que `in_spy` le croyait investi.

| Fenêtre | Variante | Achats refusés | Sharpe | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| codée | avant | 10 | −0,081 | 0,78 % | 38,2 % | 112 | `a90623a7e25fe53321d26d9228d4a3a1` |
| | ventes d'abord, 1,0 | 4 | −0,084 | 0,65 % | 40,0 % | 111 | `d7d9a30a98027647d70ced57b03a2898` |
| | ventes d'abord, 0,98 | 0 | −0,014 | 1,88 % | 31,7 % | 118 | `823521a0e0b62048e9d70beab0e99e6d` |
| hors échantillon | avant | 1 | 1,261 | 40,83 % | 19,2 % | 6 | `bbf4f63bc43a7e460835b39057542615` |
| | ventes d'abord, 1,0 | 0 | 1,406 | 45,57 % | 19,2 % | 5 | `54920a832f63325978f8961b64ad08ca` |
| | ventes d'abord, 0,98 | 0 | 1,397 | 44,62 % | 18,8 % | 10 | `f20b86164adec7106643bc01483166d2` |
| tableau historique | avant | 11 | 0,169 | 5,49 % | 38,2 % | 119 | `c62cedc7e6b7a29582d9a3c6bb2fb933` |
| | ventes d'abord, 1,0 | 4 | 0,186 | 5,83 % | 40,0 % | 117 | `7467a7cf8f77510757fe72be1c35d815` |
| | ventes d'abord, 0,98 | 0 | 0,240 | 6,85 % | 31,7 % | 128 | `98cf0d0fb42825ff9885c93f56647ed8` |

Les trois calendriers conservent 120, 19 et 139 rendez-vous, et tous les ordres restent des `MarketOnOpen`. Sur la fenêtre codée, 19 ordres exécutés portent sur dix parts au plus, contre dix auparavant. Le gain de 0,067 de Sharpe dépasse le seuil de 0,05. Sur la période suivante, le verdict `NO DEGRADATION` correspond à +0,136 de Sharpe, +3,79 points de croissance et 0,4 point de baisse maximale en moins. Ce contrôle porte sur l’exécution des ordres. La stratégie reste archivée.

</details>

## Références

- *Dual Momentum Investing* (2014), pour l’articulation des signaux absolu et relatif.
- *A Quantitative Approach to Tactical Asset Allocation* (2007), pour la place du filtre de tendance.
- [Historique des essais](ARCHIVE.md), pour relire les variantes dans leur contexte.
