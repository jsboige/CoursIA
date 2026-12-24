# RegimeSwitching — que reste-t-il à investir quand le marché se retourne ?

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](quantbook.ipynb) · [Programme LEAN](main.py)

Le portefeuille détient 70 % de QQQ quand le marché devient baissier. Le signal de vente n’est pas encore venu. Pour se protéger, la stratégie demande pour moitié de l’or et pour moitié des obligations. La moitié de quoi ?

Si chaque achat représente 50 % du capital, l’exposition atteint 170 %. Sur un compte sur marge, le courtier peut financer la différence. Si l’on partage les 30 % restants du budget d’exposition, GLD et IEF reçoivent chacun 15 %. Le même diagnostic sur le marché conduit à deux prises de risque très différentes.

La stratégie travaille sur quatre ETF américains : SPY et QQQ pour les actions, IEF pour les obligations et GLD pour l’or.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une décision de portefeuille](#objectif--changer-de-règle-en-cours-de-position), puis comparez [les prix et les signaux du carnet](#fichiers--retrouver-la-part-de-chaque-fonds). Les [résultats](#résultats--le-coût-du-changement-de-régime) se lisent à la lumière du [journal des ordres](#deux-façons-de-vendre-trop-ou-dacheter-trop).

## Objectif — changer de règle en cours de position

Le programme compare le prix de SPY et sa moyenne mobile sur 50 séances à la moyenne sur 200 séances. Quand les deux sont strictement au-dessus, le marché est haussier. Quand les deux sont strictement au-dessous, il est baissier. Les autres configurations, égalités comprises, définissent un marché latéral.

En **hausse**, la stratégie vend les fonds défensifs. Pour SPY et QQQ, elle compare la dernière clôture à la plus ancienne des 63 dernières, soit un écart de 62 séances. Elle divise ce rendement par la volatilité annualisée si celle-ci dépasse 1 %. Cette volatilité utilise tout l’historique obtenu, jusqu’à 68 cours. Le mieux classé reçoit 70 % et l’autre 30 %.

En **baisse ou en marché latéral**, elle cherche un rebond. Le RSI sur 14 séances mesure l’importance relative des hausses et des baisses récentes. Si au moins un des deux fonds d’actions passe sous 30, les fonds survendus se partagent 30 % du portefeuille. Une autre position en actions peut subsister. Dans l’exemple initial, si SPY devient survendu et que QQQ conserve ses 70 %, il ne reste rien pour GLD et IEF.

C’est seulement en l’absence de survente que le programme examine les sorties sur RSI supérieur à 50. En baisse, il répartit le solde à parts égales entre GLD et IEF. En marché latéral, le panier à financer inclut aussi SPY, avec des proportions de 35 %, 35 % et 30 %. Il faut donc distinguer un titre conservé à son poids courant d’un titre dont le panier fixe déjà la cible.

## Fichiers — retrouver la part de chaque fonds

Ouvrir [QuantBook](quantbook.ipynb) à la table des cours. Après le chargement de 8 246 observations, il reste 3 717 dates du 23 mars 2011 au 31 décembre 2025 et deux colonnes, QQQ et SPY. Les derniers RSI de SPY et QQQ sont indéfinis (`NaN`). Pourtant, la table des cibles indique 30 % de SPY, 35 % d’IEF et 35 % de GLD.

Dans `backtest_regime_switching`, un fonds absent de la table des rendements ne contribue rien. Les jours de révision, le calcul applique en outre les poids du jour à la variation qui vient de les déterminer. Pour mesurer l’effet de cette anticipation, décaler les signaux d’une séance après avoir contrôlé la couverture des quatre séries.

Le carnet révise ses poids toutes les cinq séances après 252 observations. Il affiche une croissance annualisée de 7,6 %, une volatilité de 10,5 %, un recul maximal de −20,4 % et un Sharpe de 0,436 calculé en retranchant 3 % à la croissance annualisée avant division par la volatilité. Ces chiffres ne permettent pas de reconstituer les quatre lignes de [la simulation LEAN](main.py).

## Exécution — suivre les ordres dans LEAN

Depuis la racine du dépôt, avec [LEAN et les données locales](../../GETTING-STARTED.md) disponibles, lancer la simulation.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/RegimeSwitching"
```

Pour une exécution à distance, copier `main.py` dans un projet de mesure. Le dossier n’a pas d’identifiant cloud permanent.

| Paramètre | Valeurs | Défaut |
|-----------|---------|--------|
| `mode` | `strategy` (la stratégie) / `spy` (SPY 100 % détenu) / `6040` (SPY 60 % / BND 40 %) / `ew4` (SPY, QQQ, IEF, GLD à poids égal) | `strategy` |
| `fix` | `on` (les deux correctifs) / `room` (premier correctif seul) / `off` (code d'origine) | `on` |
| `start_date`, `end_date` | dates `AAAA-MM-JJ` | `2015-01-01`, `2024-12-31` |

Ces paramètres, les modes de référence et la correction de l’exécution viennent du protocole [#23221](https://github.com/jsboige/CoursIA/issues/23221), livré par la [PR #23224](https://github.com/jsboige/CoursIA/pull/23224).

Après 210 séances d’initialisation, relever la date choisie par `month_start("SPY", 1)`. La stratégie et les références partagent ce décalage d’un jour de bourse et révisent leurs poids 30 minutes après l’ouverture. Chaque jour, la stratégie vérifie le régime à la 31ᵉ minute et intervient aussi s’il a changé. À la 45ᵉ minute, elle demande la liquidation d’une ligne d’actions en recul de plus de 10 % depuis son sommet de suivi. Chaque rééquilibrage réinitialise ce sommet pour les positions détenues. Une ligne déjà détenue dont l’écart à sa cible reste inférieur à cinq points n’est pas négociée.

### Deux façons de vendre trop ou d’acheter trop

**Le budget.** Le compte est déclaré sur marge (`AccountType.MARGIN`) : LEAN exécute en empruntant tout ordre qui dépasse les liquidités, alors que la stratégie ne déclare aucun levier. Avec `fix=room`, `_fit_to_room` retranche les positions risquées conservées et les 30 % éventuellement destinés aux titres survendus. Si le panier demandé dépasse la place restante, le programme réduit toutes ses composantes dans le même rapport.

**Le délai d’exécution.** Le 30 novembre 2018, SPY franchit le seuil de sortie en marché latéral. Une première instruction demande de tout vendre (`liquidate`). La suivante demande de ramener SPY à 30 % (`set_holdings`) alors que la vente attend encore son exécution. Elle calcule donc une seconde vente sur la position initiale. À la clôture, il reste −252 parts avec `fix=off` et −234 avec `room`. Avec `fix=on`, le programme laisse au seul ajustement de poids le soin de ramener SPY à sa cible. Le même mécanisme a été mesuré sur MeanReversion ([#23199](https://github.com/jsboige/CoursIA/issues/23199)).

Les deux correctifs ne touchent ni les règles de signal (régime, RSI, momentum), ni le stop, ni le seuil de 5 points, ni la cadence.

<details>
<summary>Vérifier l’exposition brute et les ordres exécutés sur les deux fenêtres</summary>

À l’ouverture de SPY, diviser la somme des valeurs absolues des lignes par la valeur du portefeuille. Comparer les statistiques `gross_max`, `gross_max_day`, `gross_over_1005` et `gross_months` au relevé des transactions.

| Bras | Exposition brute max (jour) | Séances > 1,005 | Positions à découvert | Ventes et achats du même titre le même jour |
|------|-----------------------------|-----------------|-----------------------|----------------------------------------------|
| w1, `fix=off` (code d'origine) | 1,981 (2016-01-20) | 224 (22 mois) | 1 (SPY, 2018-11-30) | 0 (deux ventes le 2018-11-30) |
| w1, `fix=room` | 1,090 (2018-12-03) | 46 (6 mois) | 1 (SPY, 2018-11-30) | 4 |
| **w1, `fix=on`** | **1,016 (2023-03-02)** | **43 (5 mois)** | **0** | **0** |
| w2, `fix=off` | 1,318 (2025-04-07) | 49 (6 mois) | 0 | 0 |
| w2, `fix=room` | 1,012 (2025-01-15) | 20 (2 mois) | 0 | 0 |
| **w2, `fix=on`** | **1,012 (2025-01-15)** | **20 (2 mois)** | **0** | **0** |

Contrôle d’innocuité : sur 2015–2024, le code d’origine a tourné sans modification, et le code de la PR #23224 en `fix=off`, sur la même fenêtre et le même jour. Les deux journaux sont identiques : les 263 ordres du mode `off` coïncident avec ceux de la version initiale en date, symbole, quantité et statut. Aucune statistique QC ne diffère.

Même en mode `on`, le maximum atteint 101,6 %. Ce dépassement, au plus 1,6 % au-dessus de 1, n’implique ni position à découvert ni double ordre. Il n’a pas été attribué ordre par ordre. Une ligne déjà positive peut conserver un écart inférieur à cinq points et les prix peuvent évoluer avant exécution. La part de chaque effet dans ce dépassement reste à établir.

</details>

## Résultats — le coût du changement de régime

De 2015 à 2024, la stratégie corrigée subit un recul maximal plus faible que SPY, 26,2 % contre 33,7 %. Sa croissance annuelle est aussi plus faible. Le léger avantage en Sharpe QC, 0,556 contre 0,542, reste **non concluant** (`INCONCLUSIVE`). Cette fenêtre a servi à tous les réglages : son verdict n’est qu’indicatif. À partir de 2025, le Sharpe tombe à 0,275 contre 0,619. La règle de comparaison classe cette seconde fenêtre **`NO BEATS`**. C’est elle qui tranche.

Pour isoler l’apport du signal, comparer aussi la stratégie à `ew4`. Ce portefeuille détient les mêmes instruments à parts égales. Il obtient un meilleur Sharpe sur les deux fenêtres, sans que les tests établissent un écart significatif. La bascule de régime n’ajoute rien de mesurable à la simple détention de son univers. Le choix d’IEF en remplacement de TLT tient lui-même compte des performances observées jusqu’en 2026. La seconde fenêtre est postérieure à la période de réglage, avec seulement 373 rendements : sa puissance est faible, et elle porte en plus cette réserve sur le choix des actifs.

<details>
<summary>Comparer la croissance annualisée (CAGR), le recul maximal, le Sharpe et les ordres</summary>

Les simulations QC achevées le 29 octobre 2026 partent de 100 000 avec les frais du modèle de courtage de LEAN. La stratégie mesurée est le code de la PR #23224 en `fix=on` ; les références sont le même code en mode `spy`, `6040` et `ew4`. L’empreinte SHA-256 du programme mesuré commence par `dd78d4640e34`. La version `cb2ad1684e8a` ne diffère que par un titre de section de la docstring, corrigé par [#23253](https://github.com/jsboige/CoursIA/issues/23253) : les lignes hors commentaires sont identiques, et les ordres et les mesures restent ceux de l’empreinte `dd78d4640e34`.

**w1** couvre le 1ᵉʳ janvier 2015 au 31 décembre 2024, soit 2 516 dates négociables.

| Bras | Sharpe QC | CAGR | Drawdown max | PSR | Profit net | Ordres |
|------|-----------|------|--------------|-----|------------|--------|
| **`strategy`, `fix=on`** | **0.556** | **11.95 %** | **26.2 %** | 3.7 % | 209.4 % | 259 |
| `strategy`, `fix=off` (code d'origine) | 0.596 | 12.97 % | 26.3 % | 5.1 % | 239.0 % | 263 |
| `spy` (référence) | 0.542 | 13.18 % | 33.7 % | 3.3 % | 245.1 % | 2 |
| `6040` (référence) | 0.454 | 8.55 % | 21.4 % | 1.6 % | 127.3 % | 202 |
| `ew4` (diagnostic) | 0.611 | 10.38 % | 21.6 % | 5.7 % | 168.7 % | 372 |

**w2** va du 1ᵉʳ janvier 2025 au 1ᵉʳ juillet 2026, avec 374 dates négociables dans le relevé, dont la dernière est le 30 juin.

| Bras | Sharpe QC | CAGR | Drawdown max | PSR | Profit net | Ordres |
|------|-----------|------|--------------|-----|------------|--------|
| **`strategy`, `fix=on`** | **0.275** | **9.96 %** | **15.1 %** | 13.7 % | 15.3 % | 39 |
| `strategy`, `fix=off` (code d'origine) | 0.285 | 10.23 % | 15.7 % | 14.0 % | 15.7 % | 41 |
| `spy` (référence) | 0.619 | 17.89 % | 18.6 % | 25.6 % | 28.0 % | 2 |
| `6040` (référence) | 0.548 | 12.80 % | 11.2 % | 22.9 % | 19.8 % | 25 |
| `ew4` (diagnostic) | 0.978 | 20.73 % | 9.7 % | 43.3 % | 32.6 % | 47 |

Le registre citait 4 593 jours, un Sharpe de 0,540 et un profit net de 627,9 %. Ces chiffres portent sur une fenêtre d’environ 12,6 ans que le code ne contient pas : il va de 2015 à 2024. Cette série n’a pas été reproduite. La docstring de `main.py` a aussi annoncé une transition progressive des poids sur trois jours et un filtre causal, jamais implémentés : le code n’en contient ni l’un ni l’autre. Les paramètres n’ont pas été réglés une seconde fois sur ces résultats : un ajustement rétrospectif serait du surapprentissage (EPIC [#9768](https://github.com/jsboige/CoursIA/issues/9768)).

</details>

## Références — choisir le bon témoin

SPY mesure le coût de sortir du marché actions. Le portefeuille 60/40 introduit des obligations via BND, distinct d’IEF. Le panier `ew4` permet d’étudier la répartition des poids à univers constant. Pour refaire les [tests de significativité](../Paradox46Benchmarks/significance.py), partir des valeurs quotidiennes du graphique `shadow` à l’ouverture. Les tests emploient un taux nul alors que QC déduit un taux sans risque.

<details>
<summary>Lire les écarts de Sharpe à taux nul et les probabilités corrigées</summary>

| Fenêtre | Comparaison | Sharpe à taux nul (stratégie / bras) | p de Holm, écart de Sharpe (Ledoit-Wolf / bootstrap) |
|---------|-------------|---------------------------------------|------------------------------------------------------|
| w1 | vs `spy` | 0.86 / 0.80 | 1.0 / 1.0 |
| w1 | vs `6040` | 0.86 / 0.82 | 1.0 / 1.0 |
| w1 | vs `ew4` | 0.86 / 1.01 | 1.0 / 1.0 |
| w2 | vs `spy` | 0.69 / 1.01 | 1.0 / 1.0 |
| w2 | vs `6040` | 0.69 / 1.16 | 1.0 / 1.0 |
| w2 | vs `ew4` | 0.69 / 1.55 | 0.29 / 0.31 |

La correction de Holm regroupe les comparaisons à SPY et au 60/40. Le diagnostic `ew4` est traité séparément. Le protocole [#23012](https://github.com/jsboige/CoursIA/issues/23012), repris dans #23221, donne `BEATS` seulement si l’écart de Sharpe est positif et reste significatif après Holm face aux deux références. Un Sharpe inférieur à SPY donne `NO BEATS`. Les autres cas restent indécis.

À taux nul, la version initiale et la version corrigée donnent respectivement 0,90 et 0,86 sur w1, puis 0,695 et 0,695 sur w2, avec une corrélation journalière rapportée de 0,99. Cette proximité peut masquer le recours à l’emprunt que révèle le journal des ordres : la version initiale empruntait jusqu’à 98 % du portefeuille, et ce levier non déclaré gonfle le rendement d’une période haussière. Ses chiffres ne mesurent pas la stratégie telle qu’elle est décrite.

</details>

Pour retrouver le même problème de budget lorsque deux modèles demandent le même fonds, poursuivre avec [MomentumRegime-AdaptiveWeights](../MomentumRegime-AdaptiveWeights/README.md).
