# Rotation entre classes d’actifs — quand couvrir les quatre premiers ?

Quatre fonds occupent chacun un quart du portefeuille. Ils représentent des marchés différents et pourtant, depuis un mois, ils tendent à évoluer ensemble. Si ce rapprochement se généralise aux autres fonds de l’univers, la stratégie garde ses quatre positions et en ouvre une cinquième, vendeuse. Elle réduit ainsi son exposition nette tout en augmentant les montants engagés. Reste à savoir si cette assurance joue son rôle quand le marché baisse.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Refaites le classement](#objectif--deux-horloges-pour-une-décision) sur un mois, puis [comparez la stratégie à elle-même sans couverture](#mesures--isoler-leffet-de-la-vente-à-découvert). Les relevés détaillés permettent de distinguer l’influence du calendrier, des prix et du choix des témoins.

## Objectif — deux horloges pour une décision

[Le programme](main.py) suit treize fonds cotés, SPY, IWM, EFA, EEM, IYR, QQQ, LQD, IEF, TIP, GLD, USO, DBC et FXE. Le premier jour de cotation du mois, il additionne pour chacun les variations relatives sur 63, 126, 189 et 252 séances. La somme donne le même classement que la moyenne (ROC) sur trois, six, neuf et douze mois. Les quatre premiers reçoivent chacun 25 %, même si tous les scores sont négatifs.

La seconde comparaison porte sur les rendements journaliers des **treize** fonds. On peut les associer en 78 paires distinctes. Si la moyenne de leurs corrélations sur 20 séances dépasse strictement celle sur 250 séances, le programme vend à découvert le dernier du classement à hauteur de 30 % du capital. À égalité, la couverture reste inactive et le portefeuille est acheteur à 100 %.

Pour 100 de fonds propres, les positions visées représentent alors 100 à l’achat et 30 à la vente, soit 70 en différence et 130 en valeur absolue (130 % brut, 70 % net), sur un compte déclaré sur marge. Les témoins, eux, sont sans levier. Ces cibles sont calculées à 8 h. L’exposition peut s’en écarter dès l’exécution à l’ouverture, puis dériver jusqu’à la révision suivante. Si le fonds vendu remonte pendant que les quatre autres baissent, les fonds propres diminuent et la couverture peut peser de plus en plus lourd.

## Mesures — isoler l’effet de la vente à découvert

Le protocole a été écrit dans #22828 avant le premier backtest, sur le modèle de #21594. En mode `strategy`, la décision du code ne change pas, et les témoins tournent dans le même algorithme, sous le même modèle de courtage.

Dans les simulations rapportées, la version sans couverture (`nohedge`) conserve le classement et les quatre achats. Sur la première fenêtre, la couverture ramène le recul maximal de 23,9 % à 21,8 %, mais le Sharpe à taux nul passe de 0,792 à 0,767. Sur la seconde, les deux reculs maximaux valent 14,6 % et le Sharpe descend de 1,057 à 0,703. **Aucun gain de Sharpe lié à la couverture n’est établi.**

Le verdict compare quant à lui la stratégie complète à deux placements détenus, SPY et un portefeuille à 60 % de SPY et 40 % de BND. La trace `shadow` relève la valeur à chaque ouverture de SPY. Les trois Sharpe ci-dessous utilisent un taux sans risque nul.

| Fenêtre | Séances | Sharpe stratégie (taux nul) | SPY détenu (taux nul) | 60/40 (taux nul) | p Holm (LW, SPY / 60/40) | Verdict |
|---|---|---|---|---|---|---|
| 1, 2016-01-04 → 2024-12-31 | 2264 | 0,767 | 0,856 | 0,868 | 1,0 / 1,0 | **NO BEATS** |
| 2, 2025-01-02 → 2026-07-01 | 374 | 0,703 | 1,080 | 1,224 | 1,0 / 1,0 | **NO BEATS** |

`NO BEATS` signifie ici que le Sharpe estimé reste sous celui de SPY ; il reste aussi sous celui du 60/40. Aucun écart n’est significatif : la probabilité corrigée vaut 1,0 pour les six tests de chaque fenêtre. La mesure ne sépare donc pas la stratégie de SPY détenu, et rien n’indique qu’elle fasse mieux. L’incertitude est large dans les deux sens. Sur la première fenêtre, l’intervalle à 95 % de l’écart à SPY va de −0,80 à +0,52. La seconde ne couvre que 374 séances, jusqu’au 1er juillet 2026 inclus : elle a peu de puissance. Elle va bien jusqu’à sa date codée, sans être atteinte par la coupure d’environ 90 jours que les nœuds QC utilisés appliquent à la fin des backtests.

Pourquoi couper au 1er janvier 2025 ? Les paramètres du code (univers, horizons, quatre lignes, couverture de 30 %) viennent de publications de 2025 et 2026, et la seconde fenêtre est la seule qui leur soit postérieure. Cela ne garantit aucune indépendance vis-à-vis des données utilisées par ces publications : leur date de fin n’a pas été vérifiée.

<details>
<summary>Comparer le classement, la couverture et les intervalles</summary>

Le portefeuille `ew13` répartit le capital à parts égales entre tous les fonds. Il permet de comparer la règle complète à la détention du même univers. Sur la première période, il se situe en dessous de la stratégie (0,684 contre 0,767), contrairement à l’hypothèse initiale, sans que l’écart soit significatif : l’apport de la sélection reste une question ouverte. Sur la seconde, la stratégie fait moins bien que les deux diagnostics. Seul `nohedge` isole le changement de couverture.

| Fenêtre | Diagnostic | Sharpe du diagnostic (taux nul) | Écart stratégie − diagnostic | Intervalle bootstrap 95 % | p Holm (LW) | Corrélation | Lecture |
|---|---|---|---|---|---|---|---|
| 1 | 13 ETF à poids égal | 0,684 | +0,083 | −0,62 à +0,71 | 1,0 | 0,53 | question ouverte |
| 1 | sans couverture | 0,792 | −0,025 | −0,34 à +0,30 | 1,0 | 0,89 | rien de mesurable |
| 2 | 13 ETF à poids égal | 1,905 | −1,202 | −2,65 à −0,12 | 0,35 | 0,74 | rien de mesurable |
| 2 | sans couverture | 1,057 | −0,355 | −0,77 à −0,034 | 0,35 | 0,97 | rien de mesurable |

Le [protocole statistique](../Paradox46Benchmarks/significance.py) combine un test d’écart de Sharpe (Ledoit-Wolf, noté LW), un rééchantillonnage stationnaire et un test d’écart de moyennes corrigé de la dépendance temporelle (Newey-West). La correction de Holm porte sur six tests par fenêtre pour le verdict et séparément sur six pour les diagnostics. Il faut deux écarts positifs avec p corrigée LW inférieure à 0,05 pour conclure `BEATS`. Hors de ce cas et du classement sous SPY, le verdict reste `INCONCLUSIVE`. Sur la seconde période, les deux intervalles des diagnostics excluent zéro, mais les probabilités corrigées de 0,35 restent au-dessus du seuil choisi.

Le protocole contenait aussi des prédictions, écrites avant la mesure :

- contrôle d’innocuité tenu : juste ;
- première fenêtre, `NO BEATS` : juste ;
- diagnostic `nohedge` non significatif sur la première fenêtre : juste ;
- diagnostic `ew13` sur la première fenêtre, Sharpe de la stratégie inférieur ou égal à celui des treize fonds : faux ;
- premier rééquilibrage dès janvier : faux (voir les ordres, plus bas) ; le code n’a pas été modifié ;
- seconde fenêtre : pas de prédiction.

</details>

<details>
<summary>Vérifier les ordres, l’exposition et les statistiques QC</summary>

Le moteur utilise ses propres séries journalières et déduit un taux sans risque. Ses Sharpe se lisent séparément des mesures à l’ouverture, et le verdict ne se lit que sur ces dernières.

| Fenêtre | Mode | Sharpe QC (taux de QC, autre échelle) | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|
| 1 | stratégie | 0,465 | 10,51 % | 21,8 % | 527 | `46b23b6b8607e483221b21709cff63e1` |
| 1 | SPY détenu | 0,588 | 14,53 % | 33,7 % | 2 | `d20feef76234d6d0e0e345883e276672` |
| 1 | 60/40 | 0,487 | 9,35 % | 21,7 % | 180 | `e0babc33c2cbfb371d56e1fffb924487` |
| 1 | 13 ETF à poids égal | 0,327 | 7,16 % | 24,4 % | 612 | `5955c0b00c8e157b8feb459e6b85c99d` |
| 1 | sans couverture | 0,476 | 10,40 % | 23,9 % | 431 | `661e2fab1bad5e9bf309f2a206fce76c` |
| 2 | stratégie | 0,214 | 8,89 % | 14,6 % | 85 | `ae51567f9786bb3c66cacef577d1016c` |
| 2 | SPY détenu | 0,665 | 18,96 % | 18,7 % | 2 | `2e871480e0c462a0c01c1b672b4e630d` |
| 2 | 60/40 | 0,590 | 13,37 % | 11,2 % | 30 | `ce4cc6f98c8d3d03b5466dfcd912e116` |
| 2 | 13 ETF à poids égal | 1,118 | 19,27 % | 9,7 % | 114 | `93453db9be92018414e0c310e5cfab24` |
| 2 | sans couverture | 0,516 | 14,64 % | 14,6 % | 78 | `baf94c84c9f8f53b0b88f7697e7ca65c` |

Les cibles de la stratégie sont soumises à 8 h à New York pour l’ouverture (`MarketOnOpen`). Les témoins détenus passent leurs ordres à 9 h 31 pour la clôture (`MarketOnClose`). Les premiers ordres de la stratégie datent du 1er février 2016 et du 3 février 2025. En janvier, elle reste en liquidités alors que SPY perd 3,5 % dans le premier cas et gagne 2,9 % dans le second. Aucun ordre à minuit n’est rapporté.

L’exposition brute culmine à 1,612 début avril 2020 (1,139 à l’achat et 0,474 à la vente, chiffres arrondis), puis à 1,374 début février 2026 sur la deuxième période. La couverture apparaît sur 1 530 des 3 289 points du graphique d’exposition, puis sur 216 des 548 points. Ces décomptes de points diffèrent des nombres de séances.

Sur la fenêtre par défaut, le contrôle du 27 octobre 2026 retrouve à l’identique les 621 ordres, les 27 statistiques QC et les 8 mesures d’exécution, sans écart de date, de symbole ni de quantité, entre la version initiale (projet 38506493, `a2c56fc272de5fa96e3b880df7a92b09`) et la version instrumentée (38506496, `c9684d2b09bfad9f16a5387c6bab1dae`).

</details>

## Fichiers et indicateurs

Dans [main.py](main.py), suivez `_rebalance` pour la décision et `_avg_pairwise_correlation` pour les deux moyennes. Le même fichier porte le paramètre `mode` et la trace `shadow` de la mesure #22828. Les indicateurs utilisent l’initialisation automatique (`automatic_indicator_warm_up`), sans période de préchauffage. La corrélation se calcule par `history()` sur tous les titres abonnés, soit les treize fonds en mode `strategy`. BND n’est chargé qu’en mode `6040`, ce qui le tient hors du calcul des corrélations.

## Exécution

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/AssetClassMomentum-QC"
```

Le projet Cloud de référence porte le numéro `33209767` (`AssetClassMomentum-QC-baseline`). Gardez `start_date` et `end_date` identiques entre les essais (par défaut `2016-01-01` et `2026-07-01`). Faites varier `mode` entre `strategy`, `nohedge`, `ew13`, `spy` et `6040`. Comparez d’abord les dates des premiers ordres.

## Références et périodes de comparaison

La version 2 reprend *Cross-Asset ETF Momentum with a Correlation-Based Short Hedge* (Derek Melchin, recherche QC #21050, juillet 2026) et sa source primaire, Pauchlyová et Vojtko (2025), [Refining ETF Asset Momentum Strategy](https://ssrn.com/abstract=5095447), Quantpedia / SSRN 5095447. Suivi : #14091 (verdict de consolidation), #11698. De juillet 2007 à juin 2026, l’article rapporte un Sharpe de 0,498 avec couverture, de 0,451 sans couverture et de 0,407 pour SPY. Les simulations du projet commencent en 2016, après la crise de 2008 : elles ne contredisent pas l’article sur sa période. Sur celle du code, la couverture n’ajoute rien de mesurable.

<details>
<summary>Retrouver les mesures antérieures au changement de fenêtres</summary>

La version 1 (#1621) était une copie de la bibliothèque de stratégies QC. Elle retenait trois fonds parmi cinq sur douze mois, sans couverture. Sur 2018–2025, son Sharpe était de 0,22, sa croissance annualisée de 6,64 %, son recul maximal de 28,1 % et son PSR de 3,8 %. La version 2 change à la fois l’univers, les horizons, les positions et la couverture. Elle améliore le recul maximal (28,1 % → 21,8 %) et le Sharpe pleine période (0,22 → 0,42, sur des fenêtres différentes), dans le sens de l’article. **Mais les années 2022-2026 ne confirment pas d’avantage** : Sharpe de 0,035 et PSR de 0,65 %. Le régime de taux ouvert en 2022, défavorable au momentum entre classes d’actifs, frappe aussi la version couverte.

| Mesure | Développement 2016-2021 | Évaluation 2022-2026 | Ensemble 2016-2026 |
|--------|---------------|---------------|----------------|
| Sharpe | **0.712** | **0.035** | **0.423** |
| CAGR | 13.596 % | 6.212 % | 10.535 % |
| Recul maximal | 21.800 % | 19.800 % | 21.800 % |
| Gain net | 114.996 % (USD 82 103) | 31.159 % (USD 29 062) | 186.431 % (USD 181 895) |
| PSR | 16.961 % | 0.646 % | 0.981 % |

Une nouvelle simulation du même code le 27 octobre 2026 rapporte un Sharpe QC de 0,44 et un gain net de 186,470 %. Les prix ajustés ont pu être révisés entre les simulations. Le découpage en 2022 ne sert pas au verdict ci-dessus : la mesure contre références détenues (#22828) remplace le statut d’alors, « à améliorer », par `NO BEATS` sur les deux fenêtres.

</details>

Pour voir ce que change un mois écarté du calcul, poursuivez avec [le momentum à cinq horizons](../MultiHorizonMomentum676/README.md) ou revenez aux [projets](../README.md).
