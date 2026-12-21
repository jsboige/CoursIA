# Stop fixe — à quelle distance du prix faut-il sortir ?

[↑ Projets QuantConnect](../README.md) · [Le stop appris](../Stoploss-Volatility-ML/README.md) · [La couverture par option](../Stoploss-Put-Hedge/README.md)

À 100 dollars, un seuil de 95 dollars laisse au titre une marge de 5 %. À 99 dollars, le moindre recul peut provoquer la sortie. Si le cours remonte aussitôt, la protection a aussi privé le portefeuille du rebond. **En rapprochant le stop, que gagne-t-on sur les pertes et que perd-on sur les reprises ?**

La première partie de l’exemple 08 du chapitre 06 de *Hands-On AI Trading* fait varier une seule valeur dans la règle hebdomadaire. En parallèle, une seconde simulation achète le même titre, KO, et le conserve.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour comprendre le paramètre, [suivez une semaine](#objectif--suivre-une-semaine). Comparez ensuite [la référence et trois seuils](#résultats--trois-repères) avant de parcourir [la grille complète](#mesures-sur-les-vingt-seuils). Les [conditions d’exécution](#exécution-et-sources) permettent de distinguer deux essais souvent confondus.

## Objectif — suivre une semaine

Le premier jour de bourse de la semaine, [`main.py`](main.py) demande la liquidation de la position restante trente minutes avant l’ouverture. Deux minutes après l’ouverture, à 9 h 32 lors d’une séance ordinaire, il vise une position de 100 % sur KO. Le stop de vente porte sur la quantité demandée à l’achat.

Le paramètre `stop_loss_percent` représente **la fraction du prix courant que l’on conserve pour calculer le seuil**. Le programme multiplie le prix par cette fraction et arrondit au centime. À 100 dollars, `0.95` donne 95 dollars et `0.975` donne 97,50 dollars. Un franchissement déclenche un ordre au marché. Le prix réellement obtenu peut être inférieur au seuil.

### Fichiers à comparer

Dans [`buyhold.py`](buyhold.py), l’achat n’a lieu qu’une fois, le 31 décembre 2018, deux minutes après l’ouverture. La comparaison avec cette référence mesure l’effet de toute la règle hebdomadaire, y compris les sorties et les nouvelles entrées.

## Résultats — trois repères

Le tableau de l’expérience donne un ratio de Sharpe de **0,264** à la conservation, très proche du 0,263 cité dans le livre. Ce ratio rapporte l’excédent de rendement à sa variabilité. Sur la même période, 17 seuils sur 20 dépassent la référence.

| Fraction | À 100 dollars | Ce qu'on y apprend |
|---|---|---|
| 0,950 | 95,00 | Le choix présenté dans le livre atteint un Sharpe de 0,405 et une baisse maximale de 21,9 %. |
| 0,975 | 97,50 | Le meilleur Sharpe de la grille, 0,461, s’accompagne d’une baisse maximale de 19,8 %. Le choix de ce point après examen de la grille demanderait une validation sur une autre période. |
| 0,985 | 98,50 | Le Sharpe est déjà négatif, à −0,072. Un seuil plus proche du cours peut aller de pair avec une baisse maximale plus forte. |

## Approfondissements — Licence et Master

### Mesures sur les vingt seuils

Le rendement annualisé composé décrit le rythme de croissance du capital. La baisse maximale mesure la plus grande perte depuis un sommet. La dernière colonne soustrait au Sharpe de chaque essai celui de la conservation. Essayez de classer les seuils par baisse maximale, puis par profit net. Les deux classements désignent-ils le même réglage ?

| Fraction | Sharpe | Rendement annualisé | Baisse maximale | Profit net | Écart de Sharpe |
|---|---:|---:|---:|---:|---:|
| Conservation | 0,264 | 7,679 % | 36,100 % | 47,533 % | Référence |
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
| 0,985 | -0,072 | 1,101 % | 28,900 % | 5,927 % | -0,336 |
| 0,990 | -0,301 | -1,853 % | 30,800 % | -9,366 % | -0,565 |
| 0,995 | -0,481 | -2,741 % | 24,900 % | -13,593 % | -0,745 |

### Exécution et sources

Les deux projets utilisent 100 000 dollars au départ, des prix KO non ajustés (`RAW`) et la période du 31 décembre 2018 au 1er avril 2024. Depuis la racine du dépôt, avec [LEAN et les données de marché](../../GETTING-STARTED.md), la commande suivante lance la stratégie. Le code prend **0,99 par défaut**. Pour retrouver le point du livre, fournissez explicitement le paramètre.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Benchmark-FixedPercentage" --parameter stop_loss_percent 0.95
```

Le projet Cloud `37362370` a été exécuté séparément pour chaque valeur de 0,900 à 0,995, par pas de 0,005. Le projet `37363104` utilise `buyhold.py` comme point d’entrée. Pour 0,990, le premier relevé était vide. La ligne conservée provient du second essai, qui compte 656 ordres. Les journaux bruts ne figurent pas dans ce dossier.

### Sources de la comparaison

La [correspondance avec le livre](../../BOOK_MAPPING.md) identifie la source `e025f21` et une autre mesure à 0,95. Dans le [mode fixe du projet voisin](../Stoploss-Volatility-ML/README.md), la position est soldée en fin de semaine. Le Sharpe de 0,266 obtenu dans cette variante appartient à un calendrier différent.
