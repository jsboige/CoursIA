# Crypto-MultiCanal

**Classe d'actifs :** Crypto (BTC)
**ID projet Cloud :** 30750734

## Description

Stratégie ZigZag multi-canal sur Bitcoin. Utilise 3 canaux ZigZag imbriqués (court/moyen/long) pour identifier la structure de tendance à plusieurs échelles.

Le ZigZag ne garde d'une courbe que ses creux et ses sommets, appelés **pivots**. Un canal est formé de deux droites : le support passe sous les creux, la résistance au-dessus des sommets. Les trois canaux s'emboîtent par leurs **dates** (toute la fenêtre, puis une partie récente, puis une plus récente encore) ; rien n'oblige les droites du plus court à rester entre celles du plus long.

### Un creux ne se connaît qu'après coup

Un pivot n'est confirmé que lorsque le cours s'est retourné d'au moins le seuil choisi, 5 % ici. Le creux est daté du jour du plus bas, mais personne ne pouvait le placer ce jour-là. Sur un graphique terminé, ce délai ne se voit plus ; dans une simulation, acheter « au creux » reviendrait à connaître l'avenir. Le dernier point du tracé reste provisoire : `_classic_chart_zigzag` l'ajoute sans attendre de confirmation.

Le seuil décide aussi de ce que l'on appelle une tendance. Sur les 750 jours du carnet [research.ipynb](research.ipynb) (14 mai 2024 au 2 juin 2026) :

| Seuil de retournement | 3 % | 5 % | 8 % | 10 % | 15 % |
|---|---:|---:|---:|---:|---:|
| Pivots | 98 | 54 | 34 | 23 | 12 |

À 5 %, le canal long monte (support +17,3 $ par jour, résistance +25,0 $) pendant que le canal récent descend (−286,9 $ et −277,1 $). Les deux lectures sont justes, à deux échelles.

### Les règles d'achat et de vente (v17)

Pas d'achat si le cours est sous sa moyenne à 50 jours, ou si les deux droites du canal long descendent. Sinon, la stratégie examine les canaux du plus court au plus long et prend le premier signal :

| Signal | Condition | Limite de perte de départ |
|---|---|---|
| Rebond sur le canal court | cours à ±2 % du support, canal moyen non baissier | 6 % sous le cours |
| Rebond sur le canal moyen ou long | cours à ±3 % du support | 6 % sous le cours |
| Cassure du canal moyen ou long | cours plus de 0,5 % au-dessus de la résistance, canal long haussier | 2 % sous la résistance |

- **Taille** : la perte prévue vaut 3 % des liquidités, avec 95 % engagés au plus. Pour un rebond, cela revient à engager la moitié du disponible (3 % / 6 %).
- **Gain visé** : 2,5 fois la distance jusqu'à la limite de perte, par un ordre limite.
- **Limite de perte** : contrôlée à la clôture, puis exécutée au marché ; le prix obtenu peut être plus bas. Dès 3 % de gain, elle remonte à 0,5 % au-dessus du prix d'entrée.

## Comment exécuter

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-MultiCanal"`

**QC Cloud :** Déployée comme projet 30750734.

## Métriques de backtest

| Métrique | Valeur |
|----------|--------|
| Méthode | ZigZag multi-canal (3 canaux imbriqués : macro / meso / micro) |
| Univers | BTCUSDT (Binance, daily) |
| Période | 2015-01-01 → 2024-12-31 (10 ans stricts) |
| Brokerage | Binance real fees (default) |

### Backtest c.800 (tracker #7575 tranche 2/9 — re-execution 2026-07-22)

QC Cloud project **30750734** — backtest id **`d8bf46d13a8871e4dea0c7b2286e2919`** (Completed, 3653 tradeable dates, 69 orders, ~instantané).

| Métrique | Valeur c.800 |
|----------|--------------|
| **Sharpe Ratio** | 0.333 |
| **CAGR** | 4.589% |
| **Max Drawdown** | 14.100% |
| **Total Net Profit** | 56.704% |
| **Net Profit ($USDT)** | $5,904.50 |
| **Total Orders** | 69 |
| **Tradeable Dates** | 3653 |
| **Version** | v17 (v15 base + trail 3%) |

**Comparaison avec prior backtest `82fae2cde69e476ec3671b6603a300ac`** (2026-06-14, baseline post-2801) : **résultats identiques** (Sharpe 0.333 / CAGR 4.589% / MaxDD 14.100% / TotalNetProfit 56.704% / 69 orders / 3653 dates). La seule différence marginale est `Probabilistic Sharpe Ratio` (12.951% → 1.551%, recalculé car basé sur distributions d'essais aléatoires). La cohérence confirme la **reproductibilité déterministe** de la stratégie v17 sur QC Cloud Lean Engine (même code + mêmes hyperparams + même période).

**Lire ces chiffres avec deux réserves.**

- Les 3 653 dates sont des jours de calendrier, pas des jours de cotation. Binance n'a ouvert qu'à l'été 2017 : la stratégie ne pouvait rien acheter pendant les deux premières années et demie, et le rendement annuel est pourtant calculé sur dix ans.
- Il manque le rendement du bitcoin simplement conservé **sur la même période**. Sans lui, on ne peut pas dire ce qu'apportent les canaux. Celui du carnet ci-dessous porte sur d'autres dates.

**Preuves d'exécution** : `c800-cloud-id-30750734.json` (compile_id `0d55c270...` BuildSuccess + backtest_id `d8bf46d1...` Completed + paramètres + delta_vs_prior structuré).

## Le second carnet n'achète jamais : pourquoi ?

Le carnet [quantbook.ipynb](quantbook.ipynb) simule une version simplifiée, du 2 janvier 2020 au 1er janvier 2026. Il trouve 214 pivots à 5 %, puis affiche partout 0 : Sharpe 0,000, rendement 0,0 %, perte maximale 0,0 %. Le bitcoin conservé y gagne 56,0 % par an, avec une perte maximale de 76,6 %.

Ce zéro ne mesure pas la stratégie. Il vient de deux étapes qui s'enchaînent :

1. Le carnet ajuste une droite aux creux et une autre aux sommets, puis les refuse si plus de 10 % des points s'en écartent trop. Sur six ans de bitcoin, les deux sont refusées (`slope=N/A`).
2. Le calcul remplace alors le support par 90 % du cours du jour. L'achat demande un cours au plus 2 % au-dessus du support, soit 91,8 % du cours du jour : le cours n'est jamais inférieur à lui-même, donc la condition n'est jamais remplie.

La ligne « Meilleure SMA : 30j (Sharpe=0.000) » compare donc trois zéros. C'est un bon réflexe à prendre : devant un résultat nul, compter les ordres avant de commenter la performance.

**Pour aller plus loin** : retirer la dernière clôture de la série, recalculer les pivots, et regarder quel signal était vraiment visible la veille. Les tests de [géométrie](tests/test_channel_helpers.py) montrent comment isoler ce calcul.

## Fichiers

- main.py - Stratégie (v17 dans main.py, README référence v18 par convention ; channel_helpers inlinés pour la compatibilité QC Cloud)
- channel_helpers.py - Helpers d'origine (conservés pour l'usage Lean CLI local / notebook de recherche)
- visualize_channels.py - Tracé local des canaux, à partir de channel_helpers.py
- research.ipynb - Pivots et canaux à plusieurs seuils
- quantbook.ipynb - Simulation simplifiée, sans aucun achat (voir plus haut)
