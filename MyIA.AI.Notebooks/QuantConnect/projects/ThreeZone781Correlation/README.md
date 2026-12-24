# ThreeZone781Correlation — pourquoi deux paniers ont la même corrélation

[↑ Projets QuantConnect](../README.md) · [Rotation en trois zones](../ThreeZoneSPYDrawdownRotation/README.md) · [SPY et le 60/40](../ThreeZone781Benchmarks/README.md)

Deux portefeuilles donnent exactement le même coefficient, **0,7395**, à quatre décimales près. L’un porte le nom d’une allocation diversifiée, l’autre celui d’une stratégie qui sélectionne aussi des actions. Avant d’y voir deux confirmations indépendantes, ouvrez le dictionnaire `baskets`. Les deux lignes contiennent les mêmes fonds, avec les mêmes poids.

Cette égalité offre un moyen de vérifier ce que l’on compare. Le programme fait tourner la stratégie 781 dans le simulateur. En parallèle, il calcule la valeur théorique de trois paniers à partir des prix des fonds, sans passer d’ordres pour ces paniers.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Repérez [les positions représentées](#objectif--identifier-les-portefeuilles-comparés), puis [suivez un vendredi](#exécution--le-relevé-du-vendredi). Les [résultats](#résultats-sur-la-période-commune) se lisent à la lumière du mode de calcul.

## Objectif — identifier les portefeuilles comparés

| Panier | Poids appliqués chaque semaine | Ce qu'on y apprend |
|---|---|---|
| `VT2` | SPY, QQQ, IEF et GLD à 25 % chacun | Isoler l’univers de la [variante 2 de Cloud-VolTargeting](../Cloud-VolTargeting/README.md). Le calcul ERC de la variante est remplacé ici par quatre parts égales, proxy déclaré. |
| `AW` | SPY, IEF et GLD à 30 % chacun, XLP à 10 % | Suivre l’allocation cible de [AllWeather](../AllWeather/README.md) v5.0. |
| `TW` | Mêmes quatre positions que `AW` | Étudier uniquement la composante diversifiée de [Framework_Composite_TrendWeather](../Framework_Composite_TrendWeather/README.md). La sélection d’actions qui représente 75 % de la stratégie complète reste hors du calcul. |

Si seul SPY gagne 4 % pendant la semaine, `VT2` gagne 1 % et les deux autres paniers 1,2 %. La semaine suivante, le programme réutilise les pondérations du tableau. Il ignore la dérive des poids entre deux rééquilibrages mensuels et n’impute aucun ordre à ces portefeuilles théoriques.

## Fichiers et paramètres

Le [protocole #18905, point 3](https://github.com/jsboige/CoursIA/issues/18905) rattache ce projet à [ThreeZoneSPYDrawdownRotation](../ThreeZoneSPYDrawdownRotation/). Les corrélations hebdomadaires de Pearson sont calculées en fin de backtest sur la période pleine et par année civile. Le programme principal exécute la rotation 781 ; sa série de rendements hebdomadaires vient de la valeur de son portefeuille. Les trois allocations sont des portefeuilles ombres à poids cibles, sans ordres pour ces paniers.

Dans [`main.py`](main.py), la sélection, la lecture des dividendes et la rotation reprennent les règles du [projet principal](../ThreeZoneSPYDrawdownRotation/README.md). Les méthodes `_sample_week` et `on_end_of_algorithm` ajoutent la comparaison. [La configuration](config.json) indique l’identifiant local `37320712`.

La période commune va du 1er janvier 2018 au 31 décembre 2024. Elle se trouve à l’intersection des périodes documentées pour VT2 (2018–2025), AW (2015–2024) et TW (2015–2025). Le programme conserve les seuils de recul de 5 % et 10 %, vingt actions au plus, un rendement du dividende d’au moins 3 %, une distribution estimée entre 5 % et 80 % et dix années civiles d’historique à examiner.

## Exécution — le relevé du vendredi

Depuis le dossier des projets dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "ThreeZone781Correlation"`. Les paramètres `start_date` et `end_date` acceptent le format `AAAA-MM-JJ`. Laissez `fee_mult=1` pour la rotation de référence.

La rotation a lieu en début de semaine. Le relevé est programmé une minute avant la fermeture de SPY et ne retient que le vendredi. Il lit le dernier cours disponible dans `close`. Pour la stratégie, il calcule la variation de la valeur du compte entre deux relevés. Pour chaque panier, il applique la somme pondérée des rendements à une valeur initialisée à un.

En fin de simulation, cherchez `CORR-RESULT` dans le journal. Le programme tente aussi d’écrire `781_corr.json` dans l’Object Store et de publier `corr_VT2`, `corr_AW` et `corr_TW`. Le JSON distingue la fenêtre (`window`), le nombre de relevés retenus (`weeks`), les coefficients globaux (`corr`) et les valeurs annuelles (`corr_by_year`).

## Résultats sur la période commune

Le [bilan de la rotation](../ThreeZoneSPYDrawdownRotation/README.md) rapporte la simulation `781-corr-2018-2024-v4-fix-dividend` (`28a33e39`). La version corrigée affiche un Sharpe de 0,42, un gain cumulé de 110,0 %, une baisse maximale de 27,7 % et 1 772 ordres.

| Panier | Corrélation v4 | Corrélation v2 (invalidée) |
|--------|---------|---------------------|
| VT2 (SPY/QQQ/IEF/GLD, poids égaux) | **0,8025** | 0,5989 |
| AW (AllWeather v5.0) | 0,7395 | 0,5006 |
| TW (part diversifiée de TrendWeather) | 0,7395 | 0,5006 |

Dans la v2, la lecture des dividendes échouait et la part destinée aux actions individuelles restait en liquidités. Une fois les actions effectivement détenues, la corrélation linéaire des rendements hebdomadaires avec chacun des paniers est plus élevée. Le dossier fournit le programme. Les coefficients annuels et le fichier JSON de cette simulation n’y sont pas joints.

## Approfondissements — Licence et Master

Le premier vendredi initialise les prix. Au suivant, le programme peut calculer les rendements des fonds et mémoriser une première valeur du compte. Il lui faut encore un relevé pour enregistrer le premier rendement de la stratégie. Au moment du calcul de Pearson, il reconstruit les rendements des paniers à partir des valeurs accumulées. La première observation de chaque série reconstruite est fixée à zéro, y compris en début d’année pour les calculs annuels.

Le calcul global exige au moins quatre relevés hebdomadaires enregistrés. Une année en exige dix. La fonction de Pearson exige trois observations. Une série constante donne un coefficient indéfini. Avant d’interpréter un décalage entre deux années, vérifiez les vendredis disponibles et l’effet de cette première valeur nulle. Enfin, la corrélation mesure la covariation linéaire des rendements. Elle ne donne ni l’ampleur des pertes communes ni celle des gains cumulés.

## Sources

[Protocole de la rotation 781](https://github.com/jsboige/CoursIA/issues/18905) · [Programme de sélection des actions](../ThreeZoneSPYDrawdownRotation/main.py) · [Témoins de rendement et de baisse](../ThreeZone781Benchmarks/README.md)
