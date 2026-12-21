# HAR-RV-J-Kelly — que vaut un poids que le compte ne peut pas financer ?

[↑ Projets QuantConnect](../README.md) · [HAR sur six fonds](../HAR-RV-Kelly/README.md) · [Cible de risque sur le bitcoin](../BTC-VolTarget-QC/README.md)

Le lundi, le portefeuille doit vendre une partie de ses bitcoins pour acheter une autre devise. Les deux quantités sont connues. Une inconnue demeure au moment d’envoyer les ordres. Quand le produit de la vente sera-t-il disponible ?

La réponse change le classement de deux règles de taille. Sur l’ancien compte simulé, la règle prudente devançait la règle fondée sur les gains récents. Une fois les achats financés, **la seconde passe devant en Sharpe et subit la plus forte baisse des trois variantes**. Pour comprendre ce renversement, il faut suivre à la fois le risque prévu, le montant demandé et la quantité effectivement achetée.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [les trois règles](#objectif--faire-varier-la-taille-à-signal-constant). Reconstituez ensuite [le calendrier des ordres](#exécution--attendre-le-produit-des-ventes). Les [mesures comparées](#résultats-sur-le-compte-au-comptant) séparent les versions du programme.

## Objectif — faire varier la taille à signal constant

Le projet suit BTCUSDT, ETHUSDT, LTCUSDT et BCHUSDT. Pour retenir une devise, il exige un momentum positif sur cinq jours. Le modèle HAR estime le risque à partir des variations récentes sur un jour, une semaine et un mois. La lettre J désigne les sauts. Elle ajoute à ces trois horizons la part de la variation que deux rendements consécutifs laissent difficilement prévoir.

Conservez `use_jumps=1` et changez seulement `sizing_mode`. Vous comparez alors trois façons de transformer les mêmes informations de marché en positions.

| Mode | Décision par ligne | Plafond | Ce qu'on y apprend |
|---|---|---|---|
| `0`, par défaut | Prendre le quart de l’espérance annualisée divisée par la variance annualisée, au minimum zéro. | 30 % | Distinguer une direction favorable à cinq jours d’une moyenne positive sur vingt jours. |
| `1` | Après 40 observations du rendement réparti entre les devises détenues, appliquer 1,5 fois la formule du Kelly discret. Jusque-là, appliquer le mode 0. | 30 % | Voir comment les exécutions passées influencent la décision suivante. |
| `2` | Réduire le quart de Kelly brut dans le rapport de 40 % à la volatilité prévue si celle-ci dépasse 40 %, puis plafonner. | 20 % | Séparer la réduction liée au risque du plafond fixe. |

À 80 % de volatilité prévue, le dernier mode divise par deux la proposition initiale. Un quart de Kelly brut de 30 % donne 15 %. S’il valait 60 %, la réduction donnerait 30 %, puis le plafond ramènerait la ligne à 20 %.

## Fichiers et paramètres

Dans [`main.py`](main.py), `on_data` construit les séries, `_fit` ajuste le modèle sur 500 observations et `rebalance` choisit le montant chaque semaine. Pour isoler la contribution des sauts, conservez cette fois un seul mode de taille et passez `use_jumps` de `1` à `0`. La régression passe de six variables à trois.

Pour reproduire la comparaison documentée dans le projet 31650567, simulez séparément les modes 0, 1 et 2 du 1er janvier 2018 au 1er juin 2025 avec 100 000 USDT, les frais du compte au comptant, des barres journalières et 250 jours de préchauffage. Relevez les compteurs d’ordres et les lignes `REFUSED` avec les performances. Le préchauffage ne suffit pas à lui seul à fournir les 500 observations du modèle.

## Exécution — attendre le produit des ventes

Dans les journaux de cette simulation, les ordres planifiés le lundi à minuit, heure de New York, sont contrôlés à la barre quotidienne suivante, vers minuit UTC. En une vingtaine d’heures, le cours peut avoir changé. L’ancienne boucle demandait les achats et les ventes devise par devise. Un achat refusé laissait parfois les liquidités inutilisées pour la semaine.

Le programme actuel limite la somme des cibles à 98 % et fixe toutes les quantités avant d’envoyer les ventes. À réception des barres, `_buy_toward_targets` déduit du solde les achats encore ouverts. Il consacre au plus 97 % du disponible aux achats au prix vendeur courant. Avec 1 000 USDT libres et un prix de 100 USDT, il peut demander au maximum 9,7 unités avant arrondi.

La marge de 3 % seule avait laissé quatre refus dans les essais des modes 0 et 1. Les variations observées entre décision et exécution pouvaient atteindre 8 à 20 % en une journée. Le moment auquel on mesure le disponible importe donc autant que la marge ménagée.

## Résultats sur le compte au comptant

Les valeurs ci-dessous proviennent des simulations rapportées avec ventes préalables. Le CAGR mesure le rendement annuel composé, Max DD le recul maximal depuis un sommet et le PSR le ratio de Sharpe probabiliste.

| Variante | Sharpe | CAGR | Max DD | PSR | Ordres | Achats refusés | Backtest ID |
|----------|--------|------|--------|-----|--------|----------------|-------------|
| HAR-RV-J **mode 0** | **0.527** | **14.36 %** | 43.3 % | **7.07 %** | 649 | 0 | `fd288f63...` |
| HAR-RV-J **mode 1** | 0.475 | 12.04 % | 47.9 % | 6.07 % | 390 | 0 | `88d53bee...` |
| HAR-RV-J **mode 2** | 0.445 | 10.97 % | **32.4 %** | 5.19 % | 620 | 0 | `ead87b26...` |

Le quart de Kelly conserve le meilleur Sharpe et le rendement annuel le plus élevé. La règle prudente réduit la perte maximale de 10,9 points par rapport à ce témoin, au prix d’un rendement annuel inférieur. Ce tableau ne mesure ni la contribution propre des sauts ni la capacité de ces classements à se maintenir hors période.

## Approfondissements — Licence et Master

### Deux mémoires différentes

Pour un rendement logarithmique `r` et son prédécesseur `s`, la composante de saut vaut `max(r² − π |r| |s| / 2, 0)`. Cette approximation journalière par variation bipuissance devient positive lorsque le mouvement du jour est grand devant le précédent. Pour un horizon réglé à cinq, la boucle de `_forecast` ajoute quatre prédictions, prolonge les sauts par leur moyenne mensuelle et rend une moyenne géométrique de variances. Le code multiplie cette moyenne par 252/5 avant de prendre la racine. Cette convention est commune aux trois essais.

Le mode 1 possède une autre mémoire. Il attribue le rendement du portefeuille entre deux rééquilibrages à parts égales aux devises détenues à l’un ou l’autre des deux relevés. Deux devises dont les mouvements s’opposent peuvent ainsi recevoir le même gain. Sur les 40 dernières observations, si `p` est la fréquence de gain et `b` le gain moyen divisé par la perte moyenne en valeur absolue, la proposition vaut `1,5 × (p − (1 − p)/b)`, bornée entre 0 et 0,30. Une devise rarement détenue attendra plus de 40 semaines avant d’utiliser cette formule.

<details>
<summary>Comparer la nouvelle exécution à celle du 15 octobre 2026 sur l’ancien code</summary>

Les témoins portent les identifiants courts `3d827605`, `82e90653` et `8cc9551b`.

| Mode | Achats refusés, avant → actuel | Sharpe, avant → actuel | Max DD, avant → actuel |
|---|---|---|---|
| 0 | 70 → 0 | 0.533 → 0.527 | 35.5 % → 43.3 % |
| 1 | 17 → 0 | 0.368 → 0.475 | 38.0 % → 47.9 % |
| 2 | 0 → 0 | 0.447 → 0.445 | 32.3 % → 32.4 % |

L’écart entre les modes 0 et 1 passe de 0,165 à 0,052. Le second gagne 0,107 de Sharpe en même temps que ses 17 refus disparaissent. Une modification de l’historique attribué aux devises pourrait y contribuer. Il faudrait rejouer le calcul à historique fixé pour distinguer cet effet du surcroît d’exposition.

</details>

<details>
<summary>Retrouver les mesures antérieures et calculer ce que rapporte un ordre en moyenne</summary>

Cette autre série sur l’ancienne boucle inclut elle aussi des achats refusés. Ses identifiants permettent de la distinguer de la comparaison du 15 octobre.

| Variante | Sharpe | CAGR | Max DD | PSR | Ordres | Backtest ID |
|----------|--------|------|--------|-----|--------|-------------|
| HAR-RV-J **mode 0** | **0.531** | **14.25 %** | 35.5 % | **7.40 %** | 620 | `da6a20c9...` |
| HAR-RV-J **mode 1** | 0.365 | 8.73 % | 38.0 % | 3.43 % | 292 | `db7508e3...` |
| HAR-RV-J **mode 2** | 0.445 | 11.05 % | **32.3 %** | 5.18 % | 641 | `fccfd1f5...` |

| Grandeur dérivée du bilan | Mode 0 | Mode 1 | Mode 2 |
|---|---:|---:|---:|
| Profit net en USDT | 168 810,65 | 86 198,70 | 117 707,99 |
| Profit net par ordre en USDT | 272,28 | 295,20 | 183,63 |
| Profit net par jour sur 2 709 jours, soit environ 7,42 ans | 62,31 | 31,82 | 43,45 |
| Profit net rapporté aux 100 000 USDT initiaux | 1,69 | 0,86 | 1,18 |

Avec 292 ordres contre 620, le mode 1 répartit un profit inférieur sur environ 2,1 fois moins d’ordres. Cette division ne renseigne ni sur le résultat de chaque position clôturée ni sur le capital moyen engagé. Pour retrouver l’exposition, il faut les quantités et leur valorisation au fil des jours.

Un bilan encore antérieur donnait pour le mode 0 un Sharpe de 0,524, un CAGR de 14,08 %, un recul de 37,1 %, un PSR de 10,69 % et 165 831 USDT de gain (+165,9 %). Les 168 811 USDT arrondis du tableau (+168,8 %) représentent 2 980 USDT de plus. Les hypothèses de coûts et les relevés d’ordres diffèrent entre les deux séries. Cet écart ne permet pas de départager les formules.

</details>

## Sources et limites de la comparaison

- *A Simple Approximate Long-Memory Model of Realized Volatility* (2009) et *Roughing It Up* (2007) pour les horizons et la composante de saut.
- [*A New Interpretation of Information Rate*, section 3](https://archive.org/details/bstj35-4-917) (1956), [version PDF](https://www.princeton.edu/~wbialek/rome/refs/kelly_56.pdf) et [critère de Kelly](https://en.wikipedia.org/wiki/Kelly_criterion) pour relier les deux formulations.
- *Kelly Criterion Applications in Trading Systems* (étude préliminaire 18312) compare, sur IBM et SHY de 2014 à 2024 sans frais, la formule discrète à une allocation binaire. Les Sharpe annoncés passent de 0,183 à 0,262 et 38,5 % des combinaisons essayées dépassent le témoin. Le marché, les frais et surtout la règle témoin changent ici.
