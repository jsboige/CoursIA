# Crypto-MultiCanal — Quand un creux devient-il visible ?

Le creux est daté du mardi. Il a fallu attendre le rebond du jeudi pour savoir où le placer. Auquel de ces deux cours aurait-on pu acheter ? Sur un graphique achevé, la ligne qui relie les creux efface ce délai. Pour en retrouver la trace, on peut arrêter la série de clôtures de BTC à différentes dates et regarder bouger le dernier segment du ZigZag.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Le [carnet de visualisation](research.ipynb) montre comment la tendance change avec l’échelle. Le [carnet de simulation](quantbook.ipynb) fournit une énigme plus précise. Pourquoi son portefeuille demeure-t-il liquide malgré les 214 pivots détectés ? Pour passer de ces deux expériences aux ordres de la stratégie, suivez la décision dans [main.py](main.py).

## Objectif — Lire trois horizons sur les mêmes clôtures

Le ZigZag conserve un extrême tant que le mouvement se prolonge. Un retournement suffisamment ample permet de confirmer cet extrême. Le tracé inclut aussi un dernier point provisoire. Sur les 750 barres du 14 mai 2024 au 2 juin 2026 enregistrées dans le premier carnet, le seuil de retournement ramène le nombre de pivots de 98 à 54 puis à 12 quand on passe de 3 à 5 puis à 15 %.

À 5 %, regardez les pentes plutôt que le nombre de points. À grande échelle, le support monte de 17,3 dollars par jour et la résistance de 25. Sur la partie plus récente, les deux descendent, respectivement de 286,9 et 277,1 dollars par jour. Un repli local et une hausse de fond peuvent donc décrire le même marché. La comparaison avec SPY a été sautée faute de données.

### Pourquoi le second carnet ne prend aucune position

Du 2 janvier 2020 au 1er janvier 2026, le second carnet ajuste séparément une droite aux creux et une autre aux sommets. Il rejette une droite si plus de 10 % des points s’en écartent de plus de 20 % du mauvais côté. À 5 % de retournement, les deux ajustements donnent `N/A`.

Suivez alors `support_val` dans `backtest_zigzag_channel`. Pour un cours de 100, le support de remplacement vaut 90. La zone d’achat s’arrête à 90 × 1,02 = 91,80. Comme le support de remplacement se déplace avec le cours, **le cours ne peut jamais entrer dans la zone**. Les moyennes mobiles de 30, 50 et 100 jours aboutissent toutes à un Sharpe nul. La première place affichée pour 30 jours tient à cette égalité. Le BTC conservé affiche ici une croissance annualisée de 56 % et un Sharpe de 0,906.

## Fichiers — Du dessin à l’ordre

Dans [main.py](main.py), la version v17 redemande jusqu’à 500 clôtures journalières de BTCUSDT et cherche des enveloppes à partir des pivots à 5 %. Le canal macro utilise toute la fenêtre. La troisième ancre chronologique du canal macro, lorsqu’elle existe, marque le départ du méso. Le micro applique la même règle au méso. On emboîte ainsi des **intervalles de temps** sans imposer que les droites du canal le plus court restent entre celles du plus long.

Le calcul tolère 20 % de violations pour le macro et le méso, 10 % pour le micro. Le paramètre `recency_alpha` vaut zéro et le calcul des enveloppes ne fait pas intervenir cette pondération. La stratégie intègre ses propres fonctions de géométrie. Pour examiner les tracés localement, [visualize_channels.py](visualize_channels.py) importe les fonctions de [channel_helpers.py](channel_helpers.py).

<details>
<summary>Suivre une entrée et ses deux sorties possibles</summary>

Si le cours est sous sa moyenne à 50 jours ou si les deux pentes macro sont négatives, la stratégie écarte l’achat. Elle examine ensuite les canaux du plus court au plus long et retient le premier signal admissible.

| Signal | Condition supplémentaire | Seuil de sortie initial |
|---|---|---|
| Rebond micro | Cours à ±2 % du support et méso non baissier | 6 % sous le cours du signal |
| Rebond méso ou macro | Cours à ±3 % du support | 6 % sous le cours du signal |
| Cassure méso ou macro | Deux pentes macro positives et cours supérieur à 100,5 % de la résistance | 2 % sous la résistance |

Le budget de risque vaut 3 % des liquidités, avec un plafond d’engagement de 95 %. Sur un rebond, une distance de risque de 6 % conduit donc à engager environ la moitié du disponible. Après exécution de l’achat, un ordre limite vise un gain de 2,5 fois cette distance.

Le moteur contrôle la perte à la clôture journalière. Dès que la hausse atteint 3 % par rapport au cours du signal, il relève le seuil au moins à ce cours majoré de 0,5 %. Si la clôture atteint ou franchit le seuil à la baisse, il demande l’annulation des ordres en attente et vend au marché. Le prix obtenu peut donc s’écarter du seuil.

</details>

## Mesures — Ce que les deux simulations v17 permettent de comparer

Le [relevé du projet 30750734](c800-cloud-id-30750734.json) couvre la période demandée du 1er janvier 2015 au 31 décembre 2024. Avec un capital initial de 10 000 USDT et le modèle de frais par défaut, il indique 3 653 dates négociables et 69 ordres. Le nombre de dates du moteur ne garantit pas une cotation disponible à chacune d’elles.

| Mesure publiée | 14 juin 2026 | 22 juillet 2026 |
|---|---:|---:|
| Sharpe QC | 0,333 | 0,333 |
| Croissance annualisée | 4,589 % | 4,589 % |
| Recul maximal | 14,100 % | 14,100 % |
| Profit net relatif | 56,704 % | 56,704 % |
| Profit absolu, champ `net_profit_absolute_usd` | 5 904,50 | 5 904,50 |
| Sharpe probabiliste | 12,951 % | 1,551 % |

Les simulations `82fae2cde69e476ec3671b6603a300ac` et `d8bf46d13a8871e4dea0c7b2286e2919` concordent sur les principaux agrégats arrondis. Le relevé seul ne permet de vérifier ni l’identité des ordres ni l’origine de l’écart de Sharpe probabiliste. Pour mesurer la valeur ajoutée des canaux, il faudrait aussi le rendement de BTC conservé sur cette même fenêtre. Celui du second carnet porte sur d’autres dates.

## Exécution

Avec [LEAN et les données journalières disponibles](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-MultiCanal"
```

Pour isoler la construction des canaux, consultez les tests de [géométrie](tests/test_channel_helpers.py) et de [visualisation](tests/test_visualize_channels.py). Un exercice consiste à retirer la dernière clôture, à recalculer les ancres, puis à vérifier quel signal aurait effectivement été observable la veille.

[Retrouver les projets](../README.md) · [Étudier un autre déclencheur de rebond](../Crypto-ShortTermReversion/README.md)
