# Template Starter : Croisement EMA sur BTCUSDT

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le programme](main.py)

## Description

Ce template implémente une stratégie de **croisement de moyennes mobiles exponentielles (EMA)** sur le Bitcoin (BTCUSDT) via Binance.

**Principe :**
- Quand l'EMA rapide (12 périodes) passe **au-dessus** de l'EMA lente (26 périodes), c'est un **golden cross** : on achète.
- Quand l'EMA rapide passe **en dessous** de l'EMA lente, c'est un **death cross** : on vend.

Le backtest couvre la période du 1er janvier 2023 au 31 décembre 2024, avec un capital initial de 10 000 USDT et des données horaires.

## Comment lire ce README

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir la règle**, jouez les quatre observations du tableau ci-dessous à la main.
- **Pour lire le code**, retrouvez les conditions qui empêchent une décision, puis celles qui provoquent un ordre.
- **Pour comparer deux idées**, ajoutez la mémoire de l'heure précédente dans une copie et étudiez les entrées qui changent.

## Utilisation

1. Connectez-vous à [QuantConnect](https://www.quantconnect.com/)
2. Create a new Python project in your course organization
3. Copiez le contenu de `main.py` dans le fichier principal du projet
4. Lancez un backtest pour observer les résultats
5. Analysez les métriques : Sharpe Ratio, drawdown, nombre de trades

## Concepts QC couverts

| Concept | Description | Ligne(s) |
|---------|-------------|----------|
| `AddCrypto` | Ajouter un actif crypto avec marché et résolution | `Initialize` |
| `Resolution.Hour` | Granularité des données (ici bougies horaires) | `Initialize` |
| `self.EMA(...)` | Créer un indicateur Moyenne Mobile Exponentielle | `Initialize` |
| `SetWarmUp` | Préchauffer les indicateurs avant de trader | `Initialize` |
| `SetHoldings` | Allouer un pourcentage du portefeuille à un actif | `OnData` |
| `Liquidate` | Vendre toute la position sur un actif | `OnData` |
| `Portfolio[symbol].Invested` | Vérifier si on détient une position | `OnData` |
| `SetBenchmark` | Définir un indice de référence pour comparer la performance | `Initialize` |
| `OnOrderEvent` | Recevoir les notifications d'exécution des ordres | `OnOrderEvent` |

## Ce que le premier ordre démontre — règle de niveau et règle de franchissement

Une moyenne mobile exponentielle (EMA) accorde davantage de poids aux prix récents. Celle calculée sur 12 périodes réagit plus vite que celle à 26 périodes. Supposez qu'à la première heure où le programme est prêt, la rapide vaille 101 et la lente 100, avec un portefeuille vide. Le programme demande un achat. Peut-on en déduire que les deux courbes viennent de se croiser ? Non. Leur écart dit laquelle est au-dessus de l'autre à cet instant ; pour dater un croisement, il faut aussi connaître leur position à l'heure précédente.

Le code teste les valeurs actuelles : il achète quand la rapide est au-dessus de la lente et qu'aucune position n'est détenue, et il vend quand la rapide est en dessous et qu'une position est détenue. L'égalité ne déclenche aucune action. C'est une règle de niveau, pas une règle de franchissement. Supposons que les indicateurs soient prêts, que les cours soient présents et que chaque demande soit exécutée avant la ligne suivante. Les valeurs sont fictives.

| Heure | EMA 12 | EMA 26 | Position au début | Demande du programme |
|---|---|---|---|---|
| 1 | 101 | 100 | Vide | Viser 100 % du portefeuille sur l'actif |
| 2 | 101 | 100 | Investi | Conserver la position |
| 3 | 100 | 100 | Investi | Conserver la position |
| 4 | 99 | 100 | Investi | Liquider la position |

Pour la première ligne, imaginez que la moyenne rapide valait déjà 101 avant la fin du préchauffage. La règle d'entrée reste satisfaite. Une stratégie qui attend un nouveau franchissement aurait laissé le portefeuille vide.

Notez l'écart `rapide − lente`. Un franchissement haussier peut se définir par un écart précédent inférieur ou égal à zéro suivi d'un écart strictement positif. Voici les décisions d'entrée pour un portefeuille vide et des indicateurs prêts.

```python
for avant, maintenant in [(1, 1), (-1, 1), (0, 1), (1, 0)]:
    au_dessus = maintenant > 0
    franchissement = avant <= 0 and maintenant > 0
    print(avant, maintenant, au_dessus, franchissement)
```

Le premier couple distingue les règles. Dans le programme fourni, `OnData` lit uniquement les valeurs actuelles. Si vous ajoutez une mémoire, décidez quand enregistrer le premier écart valide. Attendre deux observations après le préchauffage peut décaler la première entrée par rapport à une variante qui conserve la dernière observation du préchauffage.

## Installation — Retrouver la première décision

L'exemple précédent utilise uniquement Python. Pour simuler la stratégie, ouvrez un projet Python LEAN dans l'environnement du cours et copiez [main.py](main.py). Vérifiez la disponibilité des données horaires de BTCUSDT, y compris les 26 observations de préchauffage demandées par le code. Le capital initial est fixé par `SetCash(10000)`, sans préciser de devise : LEAN tient alors le compte en dollars américains, tandis que la paire est cotée en USDT.

Lancez un test historique. Comparez le premier message de `OnData` au message de `OnOrderEvent` portant le statut `Filled`. Le premier décrit une allocation demandée. Le second permet de vérifier le prix et la quantité exécutés. Le dossier ne contient aucun résultat de simulation préenregistré.

## Modifications suggérées

Voici des pistes pour améliorer et personnaliser cette stratégie :

### Niveau 1 - Paramétrage
- Changer les périodes EMA : essayer (5, 20), (20, 50) ou (50, 200)
- Modifier la résolution : `Resolution.Daily` au lieu de `Resolution.Hour`
- Tester un autre actif : remplacer `"BTCUSDT"` par `"ETHUSDT"` ou `"SOLUSDT"`

### Niveau 2 - Filtres supplementaires
- Ajouter un **filtre RSI** : ne pas acheter si RSI > 70 (suracheté), ne pas vendre si RSI < 30 (survendu)
  ```python
  self.rsi = self.RSI(self.btc, 14, Resolution.Hour)
  # Dans OnData : ajouter "and self.rsi.Current.Value < 70" a la condition d'achat
  ```
- Ajouter un **filtre de volume** : ne trader que si le volume est supérieur à la moyenne
- Implémenter un **stop-loss** à -5% pour limiter les pertes

### Niveau 3 - Gestion de position
- Utiliser `SetHoldings(self.btc, 0.5)` pour n'investir que 50% du capital
- Trader sur **plusieurs cryptos** en même temps (BTC + ETH + SOL)
- Ajouter un **trailing stop** qui suit le prix à la hausse

### Niveau 4 - Evaluation
- Comparer les résultats avec différents paramètres dans un tableau
- Analyser le **Sharpe Ratio** et le **Maximum Drawdown** de chaque variante
- Expliquer pourquoi certains paramètres fonctionnent mieux que d'autres

## Pour aller plus loin — Recherche

Conservez les mêmes cours, frais et dates pour comparer la règle actuelle à celle du franchissement. Comptez les opérations puis mesurez le recul maximal du portefeuille depuis un sommet. Si la seule différence survient à la première entrée, que se passe-t-il quand vous déplacez la date de départ ? Réservez ensuite une période distincte pour tester d'autres longueurs de moyenne.

Le [gabarit intermédiaire](../intermediate/README.md) sépare la production du signal, la taille de la position et l'exécution. On peut alors modifier une décision sans réécrire les autres.

Le cours [QC-Py-11 - Technical Indicators](../../../Python/QC-Py-11-Technical-Indicators-Python.ipynb) détaille la mise en route des indicateurs et la lecture des moyennes.
