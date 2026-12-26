# Stop appris — passer d’une prévision à un ordre de vente

[↑ Projets QuantConnect](../README.md) · [Grille de stops fixes](../Stoploss-Benchmark-FixedPercentage/README.md) · [Couverture par option](../Stoploss-Put-Hedge/README.md)

Le titre ouvre à 100 dollars. Une régression estime que le plus bas se situera 2 % sous cette ouverture. À quel prix placer le stop si `stop_loss_buffer` vaut `0.01` ? La réponse du programme est **97,99 dollars**. Le modèle prévoit un rendement, le programme le traduit en prix, puis retire un centime.

C’est cette chaîne de décisions que l’exemple 06/08/02 de *Hands-On AI Trading* permet de démonter. Le [carnet de recherche](research.ipynb) sert à explorer le lien entre volatilité et creux de la semaine. Le [programme de simulation](main.py) montre quelles observations deviennent disponibles avant de passer un ordre. Les deux expériences emploient des calendriers et des variables différents.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer, [suivez une entrée](#objectif--comparer-deux-prix-de-sortie). Pour reprendre les calculs, [confrontez le carnet au programme](#fichiers--du-carnet-au-moteur). Pour juger les chiffres, [retrouvez la période de chaque essai](#résultats-et-conditions-de-comparaison).

## Objectif — comparer deux prix de sortie

Le premier jour de bourse de la semaine, deux minutes après l’ouverture, la stratégie vise 100 % du portefeuille sur KO. Le choix du mode détermine comment elle calcule le prix de déclenchement de l’ordre de vente au marché.

| Mode | Calcul | Ce qu'on y apprend |
|---|---|---|
| `fixed` | Prix courant × `stop_loss_percent`, arrondi au centime | À 100 dollars, le réglage publié de 0,95 donne 95 dollars. La valeur par défaut de 0,99 donne 99 dollars. |
| `ml`, par défaut | Ouverture × (1 + rendement prédit) − `stop_loss_buffer`, arrondi au centime | Le modèle ajuste le seuil à chaque entrée. Le tampon reste un montant fixe, même si le cours double. |

Le paramètre `mode` vaut `'ml'` par défaut, et ce comportement est inchangé. La variante de référence du livre s’obtient par `mode=fixed` : elle achète 100 % de KO à l’entrée hebdomadaire, puis pose un stop market à `round(prix × stop_loss_percent, 2)`. La liquidation, elle, reste la même dans les deux modes : le point fixe conserve la liquidation de fin de semaine, alors que le livre liquide à l’ouverture de la semaine suivante. C’est un écart assumé et écrit, pour isoler le stop dans la comparaison à trois.

Dans les deux modes, la liquidation est programmée cinq minutes avant la clôture du dernier jour de bourse de la semaine. Dans la [grille de référence](../Stoploss-Benchmark-FixedPercentage/README.md), elle est demandée avant l’ouverture de la semaine suivante. Un mouvement entre ces deux instants peut suffire à changer le bilan d’un même seuil.

## Approfondissements — Licence et Master

### Fichiers — du carnet au moteur

| Étape | [`research.ipynb`](research.ipynb) | [`main.py`](main.py) |
|---|---|---|
| Décrire le marché | Volatilités des rendements de KO sur 30, 60 et 90 séances, dispersion à 22 séances, volatilité de SPY. | Volatilité réalisée des rendements de SPY, amplitude vraie moyenne (ATR) de KO et écart-type des **prix de clôture** de KO. Fenêtre par défaut de 22 séances. |
| Définir la cible | Dans chaque semaine finissant le vendredi, comparer la plus basse clôture à la première clôture. | Dans six barres quotidiennes glissantes, comparer le plus bas à l’ouverture de la première barre. Rattacher la cible à des facteurs antérieurs. |
| Ajuster le modèle | Décaler la cible d’une semaine. Standardiser les variables et choisir la pénalisation par validation chronologique avec `LassoCV`. | À chaque entrée, réajuster `Lasso` avec au moins dix lignes étiquetées parmi les 800 dernières lignes de facteurs. Le réglage `alpha_exponent=4` donne une pénalisation de 0,0001. |
| Observer une sortie | Compter les franchissements, étudier le retour après une baisse et faire varier la distance de 2 à 14 %. | Soumettre l’ordre au moteur, qui distingue le seuil de déclenchement du prix d’exécution. |

Le carnet porte huit compteurs d’exécution et **aucune sortie enregistrée**. Le carnet a été exécuté sur QuantConnect Cloud le 11 mai 2026, dans le projet `29463529` ; ni la date ni le projet ne sont vérifiables depuis le dépôt. Pour le reprendre, ouvrez-le dans un environnement QuantBook avec les historiques de KO et SPY. Les cinq années demandées se terminent le 31 décembre 2024. Le programme utilise des cours bruts en séance et des historiques `SCALED_RAW` pour l’amorçage. La volatilité observée de SPY remplace le VIX de l’exemple d’origine. Elle renseigne sur les variations réalisées du marché, tandis que le VIX provient de prix d’options.

### Éprouver le calcul du carnet

Le modèle du carnet prédit sur les lignes utilisées pour l’ajustement. La standardisation précède le découpage temporel et les rendements hebdomadaires sont ensuite rapprochés par position. Pour une évaluation prospective, ajustez la transformation dans chaque période d’apprentissage, réservez des semaines ultérieures pour le test et vérifiez les dates communes après les fenêtres glissantes.

Examinez aussi la colonne `max_drawdown` de la dernière cellule. Pour deux rendements successifs de +10 % puis −5 %, la somme cumulée descend de 10 % à 5 %. Son minimum est positif alors que le capital vient de perdre 5 % depuis son sommet. Pour mesurer cette baisse, composez les rendements et rapportez la valeur du portefeuille à son plus haut précédent.

### Résultats et conditions de comparaison

La [table de correspondance avec le livre](../../BOOK_MAPPING.md) sépare les résultats historiques des reprises sur la période du 31 décembre 2018 au 1er avril 2024, avec 100 000 dollars au départ. Le point fixe emploie 0,95. Les reprises du modèle utilisent les paramètres publiés, dont trois mois d’indicateurs. Le point fixe est la mesure jumelle de #18960, sur le projet `29463529` en édition de déploiement ; la grille de vingt seuils du [projet de référence](../Stoploss-Benchmark-FixedPercentage/README.md) relève de #19177. Le détail et le verdict de cette ligne se lisent dans `BOOK_MAPPING.md`, ligne 08/01.

| Simulation rapportée | Sharpe | Rendement annualisé | Baisse maximale | Profit net | Ordres | PSR |
|---|---:|---:|---:|---:|---:|---:|
| Ancienne mesure du modèle, période non précisée dans le relevé | 0,291 | 7,83 % | 20,0 % | — | — | — |
| Stop fixe du projet `29463529` | 0,266 | 7,57 % | 22,5 % | 46,7 % | 809 | 2,0 % |
| Stop appris du projet `37309010` | 0,240 | 6,87 % | 20,5 % | 41,8 % | 746 | 1,7 % |
| Stop appris, contrôle du projet `29463529` | 0,217 | 6,41 % | 20,1 % | 38,6 % | 743 | 1,4 % |

Les deux reprises du modèle retrouvent un Sharpe positif. Elles restent sous celui du mode fixe et leur ratio de Sharpe probabiliste (PSR) est faible. Le livre rapporte trente combinaisons à Sharpe positif, dont vingt-huit au-dessus du 0,263 de la conservation de KO. Les deux reprises confirment le signe du Sharpe pour le réglage choisi. Elles ne suffisent pas à reconstituer ce balayage.

### Exécution locale

Depuis la racine du dépôt, après [configuration de LEAN](../../GETTING-STARTED.md), changez le mode en gardant la même période pour les deux essais.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Volatility-ML" --parameter mode fixed --parameter stop_loss_percent 0.95
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Volatility-ML" --parameter mode ml --parameter indicator_lookback_months 3
```

Le code fixe les dates du **1er janvier 2015 au 1er mars 2026** et un compte sur marge avec le modèle de courtage IBKR. Les commandes gardent ces dates. Pour comparer aux reprises du tableau, ajustez d’abord la fenêtre dans une copie de travail.

### Sources des simulations

Les lignes 08/01 et 08/02 de [`BOOK_MAPPING.md`](../../BOOK_MAPPING.md) permettent de retrouver les trois simulations.

| Essai | Projet | Identifiant du test historique |
|---|---|---|
| Fixe | 29463529 | `a7433eb7aad818f0ffb53d4588c19361` |
| Appris | 37309010 | `3e0d8c17982c9acc9d544fccf9260a09` |
| Appris, contrôle | 29463529 | `d449f8898623481f736d3755c58c57c2` |
