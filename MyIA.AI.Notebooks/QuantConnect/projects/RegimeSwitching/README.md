# RegimeSwitching — que reste-t-il à investir quand le marché se retourne ?

[↑ Projets QuantConnect](../README.md) · [Carnet de recherche](quantbook.ipynb) · [Programme LEAN](main.py)

Le portefeuille détient 70 % de QQQ quand le marché devient baissier. Le signal de vente n’est pas encore venu. Pour se protéger, la stratégie demande pour moitié de l’or et pour moitié des obligations. La moitié de quoi ?

Si chaque achat représente 50 % du capital, l’exposition atteint 170 %. Sur un compte sur marge, le courtier peut financer la différence. Si l’on partage les 30 % restants du budget d’exposition, GLD et IEF reçoivent chacun 15 %. Le même diagnostic sur le marché conduit à deux prises de risque très différentes.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Suivez [une décision de portefeuille](#objectif--changer-de-règle-en-cours-de-position), puis comparez [les prix et les signaux du carnet](#fichiers--retrouver-la-part-de-chaque-fonds). Les [résultats](#résultats--le-coût-du-changement-de-régime) se lisent à la lumière du [journal des ordres](#deux-façons-de-vendre-trop-ou-dacheter-trop).

## Objectif — changer de règle en cours de position

Le programme compare le prix de SPY et sa moyenne mobile sur 50 séances à la moyenne sur 200 séances. Quand les deux sont strictement au-dessus, le marché est haussier. Quand les deux sont strictement au-dessous, il est baissier. Les autres configurations, égalités comprises, définissent un marché latéral.

En **hausse**, la stratégie vend les fonds défensifs. Pour SPY et QQQ, elle compare la dernière clôture à la plus ancienne des 63 dernières clôtures. Elle divise ce rendement par la volatilité annualisée si celle-ci dépasse 1 %. Cette volatilité utilise tout l’historique obtenu, jusqu’à 68 cours. Le mieux classé reçoit 70 % et l’autre 30 %.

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

Après 210 séances d’initialisation, relever la date choisie par `month_start("SPY", 1)`. La stratégie et les références partagent ce décalage d’un jour de bourse et révisent leurs poids 30 minutes après l’ouverture. Chaque jour, la stratégie vérifie le régime à la 31ᵉ minute et intervient aussi s’il a changé. À la 45ᵉ minute, elle demande la liquidation d’une ligne d’actions en recul de plus de 10 % depuis son sommet de suivi. Chaque rééquilibrage réinitialise ce sommet pour les positions détenues.

### Deux façons de vendre trop ou d’acheter trop

**Le budget.** Avec `fix=room`, `_fit_to_room` retranche les positions risquées conservées et les 30 % éventuellement destinés aux titres survendus. Si le panier demandé dépasse la place restante, le programme réduit toutes ses composantes dans le même rapport.

**Le délai d’exécution.** Le 30 novembre 2018, SPY franchit le seuil de sortie en marché latéral. Une première instruction demande de tout vendre. La suivante demande de ramener SPY à 30 % alors que la vente attend encore son exécution. Elle calcule donc une seconde vente sur la position initiale. À la clôture, il reste −252 parts avec `fix=off` et −234 avec `room`. Avec `fix=on`, le programme laisse au seul ajustement de poids le soin de ramener SPY à sa cible.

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

Sur 2015–2024, les 263 ordres du mode `off` coïncident avec ceux de la version initiale en date, symbole, quantité et statut. Les statistiques QC concordent également.

Même en mode `on`, le maximum atteint 101,6 %. Une ligne déjà positive peut conserver un écart inférieur à cinq points et les prix peuvent évoluer avant exécution. La part de chaque effet dans ce dépassement reste à établir.

</details>

## Résultats — le coût du changement de régime

De 2015 à 2024, la stratégie corrigée subit un recul maximal plus faible que SPY, 26,2 % contre 33,7 %. Sa croissance annuelle est aussi plus faible. Le léger avantage en Sharpe QC, 0,556 contre 0,542, reste **non concluant** (`INCONCLUSIVE`). À partir de 2025, le Sharpe tombe à 0,275 contre 0,619. La règle de comparaison classe cette seconde fenêtre **`NO BEATS`**.

Pour isoler l’apport du signal, comparer aussi la stratégie à `ew4`. Ce portefeuille détient les mêmes instruments à parts égales. Il obtient un meilleur Sharpe sur les deux fenêtres, sans que les tests établissent un écart significatif. Le choix d’IEF en remplacement de TLT tient lui-même compte des performances observées jusqu’en 2026. La seconde fenêtre est postérieure à la période de réglage, avec seulement 373 rendements et cette réserve sur le choix des actifs.

<details>
<summary>Comparer la croissance annualisée (CAGR), le recul maximal, le Sharpe et les ordres</summary>

Les simulations QC achevées le 29 octobre 2026 partent de 100 000 avec les frais du modèle de courtage de LEAN. L’empreinte SHA-256 du programme mesuré commence par `dd78d4640e34`. La version `cb2ad1684e8a` diffère par un commentaire.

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

L’ancienne série de 4 593 jours, avec un Sharpe de 0,540 et un profit net de 627,9 %, n’a pas été reproduite sur la fenêtre programmée. Le code n’applique ni transition progressive sur trois jours ni filtre causal supplémentaire.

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

La correction de Holm regroupe les comparaisons à SPY et au 60/40. Le diagnostic `ew4` est traité séparément. Le verdict `BEATS` exige un avantage significatif face aux deux références. Un Sharpe inférieur à SPY donne `NO BEATS`. Les autres cas restent indécis.

À taux nul, la version initiale et la version corrigée donnent respectivement 0,90 et 0,86 sur w1, puis 0,695 et 0,695 sur w2, avec une corrélation journalière rapportée de 0,99. Cette proximité des rendements peut masquer le recours à l’emprunt que révèle le journal des ordres.

</details>

Pour retrouver le même problème de budget lorsque deux modèles demandent le même fonds, poursuivre avec [MomentumRegime-AdaptiveWeights](../MomentumRegime-AdaptiveWeights/README.md).
