# Stoploss-Benchmark-FixedPercentage (HandsOn Ex08/01) — à quelle distance du prix faut-il sortir ?

[↑ Projets QuantConnect](../README.md) · [Le stop appris par un modèle](../Stoploss-Volatility-ML/README.md) · [La couverture par option](../Stoploss-Put-Hedge/README.md)

**Classe d'actifs :** actions américaines (KO, Coca-Cola)
**ID projet Cloud :** 37362370 (grille) et 37363104 (référence, achat conservé)

## Description

Un **stop de vente** est un ordre qui attend : si le cours descend jusqu'au seuil choisi, le titre est vendu. Placé loin, il laisse passer de grosses pertes. Placé trop près, il vend au moindre recul et fait manquer le rebond. Où le mettre ?

C'est la première partie de l'exemple 08, chapitre 06, de *Hands-On AI Trading*. On achète KO chaque semaine avec un stop, on recommence avec vingt distances différentes, et on compare à un achat unique conservé jusqu'au bout.

### Une semaine, pas à pas

1. Le premier jour de bourse de la semaine, 30 minutes avant l'ouverture, le programme demande la vente de ce qui reste. Elle s'exécute à l'ouverture.
2. À 9 h 32, il place 100 % du portefeuille sur KO.
3. Au même moment, il pose un stop de vente sur toute la quantité achetée.
4. Si le stop est touché, le portefeuille reste en liquide jusqu'à la semaine suivante.

`stop_loss_percent` est **la part du prix que l'on garde**, pas la perte acceptée : pour un achat à 100 $, `0.95` pose le stop à 95 $ et `0.99` à 99 $. Un stop touché devient un ordre au marché ; le prix obtenu peut donc être plus bas que le seuil, par exemple si le titre ouvre en forte baisse.

**Attention à la valeur par défaut** : sans paramètre, `main.py` prend `0.99`, l'un des trois réglages perdants de la grille. Le réglage publié dans le livre est `0.95`.

### La grille

D'après les notes du livre : `stop_loss_percent` de 0,900 à 0,995 par pas de 0,005, soit vingt valeurs. Période du 31 décembre 2018 au 1er avril 2024, 100 000 $ au départ, prix non ajustés (`RAW`).

## Comment exécuter

**Lean CLI**, depuis la racine du dépôt :

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Benchmark-FixedPercentage" --parameter stop_loss_percent 0.95
```

**QC Cloud** : projet 37362370, un backtest par valeur de `stop_loss_percent` ; projet 37363104 pour la référence (`buyhold.py`).

## Métriques de backtest

Trois lignes à regarder d'abord :

| `stop_loss_percent` | Ce qu'elle montre |
|---|---|
| 0,950 | Le choix du livre : Sharpe 0,405 contre 0,264 pour l'achat conservé, et une perte maximale de 21,9 % au lieu de 36,1 %. |
| 0,975 | Le meilleur Sharpe de la grille (0,461). Il a été choisi **après** avoir vu les vingt résultats : il faudrait le vérifier sur une autre période. |
| 0,985 | Un demi-point plus près que 0,980, et le Sharpe devient négatif (−0,072). |

Une protection plus serrée ne protège pas toujours mieux. La perte maximale diminue de 31,3 % à 19,8 % quand le stop se rapproche jusqu'à 0,975, puis **remonte** : 24,4 %, 28,9 % et 30,8 % pour 0,980, 0,985 et 0,990. Une suite de petites ventes à perte finit par creuser presque autant qu'une grosse baisse.

| `stop_loss_percent` | Sharpe | CAGR | Perte maximale | Profit net | Écart de Sharpe |
| --- | ---: | ---: | ---: | ---: | ---: |
| conservation | 0,264 | 7,679 % | 36,100 % | 47,533 % | référence |
| 0,900 | 0,272 | 7,983 % | 31,300 % | 49,740 % | +0,008 |
| 0,905 | 0,284 | 8,286 % | 30,300 % | 51,956 % | +0,020 |
| 0,910 | 0,281 | 8,196 % | 29,500 % | 51,299 % | +0,017 |
| 0,915 | 0,286 | 8,306 % | 28,700 % | 52,105 % | +0,022 |
| 0,920 | 0,306 | 8,800 % | 27,900 % | 55,787 % | +0,042 |
| 0,925 | 0,336 | 9,501 % | 25,400 % | 61,141 % | +0,072 |
| 0,930 | 0,360 | 10,073 % | 24,200 % | 65,615 % | +0,096 |
| 0,935 | 0,374 | 10,382 % | 23,100 % | 68,072 % | +0,110 |
| 0,940 | 0,418 | 11,392 % | 22,700 % | 76,318 % | +0,154 |
| 0,945 | 0,433 | 11,706 % | 22,300 % | 78,943 % | +0,169 |
| 0,950 | 0,405 | 10,984 % | 21,900 % | 72,950 % | +0,141 |
| 0,955 | 0,404 | 10,908 % | 21,400 % | 72,321 % | +0,140 |
| 0,960 | 0,380 | 10,250 % | 21,000 % | 67,015 % | +0,116 |
| 0,965 | 0,422 | 11,130 % | 20,600 % | 74,146 % | +0,158 |
| 0,970 | 0,453 | 11,494 % | 20,200 % | 77,166 % | +0,189 |
| 0,975 | 0,461 | 11,518 % | 19,800 % | 77,364 % | +0,197 |
| 0,980 | 0,296 | 7,843 % | 24,400 % | 48,722 % | +0,032 |
| 0,985 | −0,072 | 1,101 % | 28,900 % | 5,927 % | −0,336 |
| 0,990 | −0,301 | −1,853 % | 30,800 % | −9,366 % | −0,565 |
| 0,995 | −0,481 | −2,741 % | 24,900 % | −13,593 % | −0,745 |

## Comparaison avec le livre

| Ce que dit le livre | Mesuré sur QC Cloud | Verdict |
| --- | --- | --- |
| 17 stops sur 20 battent l'achat conservé de KO | **17 sur 20** (tous sauf 0,985, 0,990 et 0,995) | reproduit exactement |
| Sharpe de l'achat conservé : 0,263 | **0,264** | reproduit (arrondi) |
| Le Sharpe s'effondre pour les stops plus serrés que 0,985 | 0,985 est déjà négatif (−0,072) ; 0,990 et 0,995 descendent encore (−0,301 et −0,481) | reproduit ; le seuil est **0,985 inclus** |
| Paramètre publié : 0,95 | Sharpe 0,405, CAGR 10,984 %, perte maximale 21,9 %, +0,141 par rapport à la référence | reproduit |

Le meilleur niveau mesuré est **0,975** (Sharpe 0,461, perte maximale 19,8 %), au-dessus du 0,95 publié. Le livre présente 0,95 comme un choix, pas comme un optimum. De 0,940 à 0,975, le Sharpe reste entre 0,380 et 0,461 : l'écart n'est pas une contradiction.

## Notes de méthode

- Un backtest par niveau de stop, lancés l'un après l'autre sur le nœud QC Cloud partagé (l'organisation n'a qu'un nœud gratuit, les essais ne se font donc pas en parallèle). La référence est un projet séparé.
- Un essai (stop 0,990) s'est d'abord terminé avec un **résultat vide** : 0 ordre, toutes les statistiques à « - ». Relancé au même niveau, il a rendu une ligne complète (656 ordres), et c'est elle qui figure plus haut. Ce vide vient de QuantConnect, pas du niveau de stop ; aucune ligne du tableau ne vient d'un rendu vide.
- `main.py` est l'algorithme du livre à l'octet près (commit source `e025f21`) ; `stop_loss_percent` y est lu par `get_parameter`. `buyhold.py` est le `main.py` du projet de référence.
- La comparaison mesure **toute la règle hebdomadaire** : le stop, mais aussi la vente et le rachat de chaque semaine.
- Le projet voisin a aussi un [mode à stop fixe](../Stoploss-Volatility-ML/README.md), qui affiche un Sharpe de 0,266 pour 0,95. Ce n'est pas le même calendrier de vente : ne pas comparer ce chiffre à la ligne 0,950 d'ici.

## Fichiers

- main.py - Algorithme du livre, inchangé (commit e025f21) ; grille pilotée par paramètre
- buyhold.py - Référence : achat de KO conservé (main.py du projet Cloud 37363104)

## Références

- *Hands-On AI Trading*, chapitre 06, exemple 08, partie 01 (Benchmark - Fixed Percentage Stop Loss)
- [Correspondance avec le livre](../../BOOK_MAPPING.md), ligne 08/01
