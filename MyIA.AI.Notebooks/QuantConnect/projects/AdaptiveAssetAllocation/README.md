# Allocation adaptative — quatre places, combien de lignes ?

Sur dix fonds, les quatre qui ont le plus progressé entrent dans le calcul du portefeuille. Imaginons que deux suivent presque le même mouvement, l’un avec une amplitude beaucoup plus forte. Même classé premier, le plus volatil peut ressortir du calcul avec un poids nul. L’allocation adaptative sépare ainsi deux questions. Quels titres ont le vent en poupe ? Une fois réunis, quel risque ajoutent-ils les uns aux autres ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par [reconstruire la décision](#objectif--du-classement-aux-poids), puis ouvrez le [carnet](quantbook.ipynb) pour changer un réglage à la fois. Les [mesures](#mesures--un-classement-sensible-au-taux) montrent pourquoi même l’ordre des stratégies dépend du taux retenu. La [variante Framework](#une-cible-nulle-doit-faire-vendre) suit un titre qui sort de la sélection.

## Objectif — du classement aux poids

Le premier jour de cotation du mois, [main.py](main.py) compare les clôtures ajustées de SPY, EFA, EEM, VNQ, GLD, DBC, TLT, IEF, TIP et HYG. À chaque titre il associe le rapport des cours aux rangs `-1` et `-126`, diminué de un. Ce mouvement sur environ six mois départage les fonds, même si les dix reculent. Les quatre premiers restent en lice.

Le risque se lit sur deux durées. Les 60 derniers rendements journaliers donnent une volatilité par titre. Les corrélations, estimées sur les 126 derniers rendements disponibles au plus, décrivent les mouvements communs. Multiplier chaque corrélation par les deux volatilités correspondantes donne une case de la matrice de covariance. Le programme inverse cette matrice, somme chaque ligne de l’inverse puis normalise ces sommes pour obtenir les poids de variance minimale.

Une vente à découvert pourrait réduire la variance. Pour rester acheteur, le programme ramène les poids négatifs à zéro et répartit à nouveau la totalité du capital entre les poids restants. Cet écrêtage peut laisser une à quatre lignes et ne garantit plus le minimum exact sous contrainte de positivité. Si l’inversion échoue, chaque finaliste reçoit un quart.

## Fichiers et expérience sur cinq titres

Dans [quantbook.ipynb](quantbook.ipynb), regardez les colonnes disponibles avant les graphiques. Du 2 janvier 2008 au 31 décembre 2025, la sortie compte 4 529 séances pour **AAPL, GOOGL, IWM, QQQ et SPY**. Choisir quatre titres ici n’en élimine qu’un. Le programme à dix fonds en écarte six dès le classement.

| Expérience du carnet | Réglage | Sharpe affiché |
|---|---|---:|
| Point commun aux trois essais | 4 titres, 6 mois, 60 jours | 0,758 |
| Nombre de titres | 3 | 0,822 |
| Durée du classement | 3 mois | 0,798 |
| Fenêtre de volatilité | 20 jours | 0,793 |

Chaque ligne après la première donne le meilleur résultat d’un balayage distinct. Assembler ces trois valeurs créerait une nouvelle expérience. À départ commun le 13 février 2009, les quatre titres donnent 16,7 % de croissance annualisée et −33,6 % de recul maximal. Le Sharpe est voisin de celui des cinq titres à parts égales (0,756), entre SPY (0,702) et QQQ (0,843). Pour apprécier l’effet de la sélection sur les dix fonds, il faut passer au témoin `ew10`.

## Mesures — un classement sensible au taux

Sur 2015–2024, les simulations rapportées pour les dix fonds montrent un compromis. La croissance annuelle composée passe de 12,97 % pour SPY à 6,73 % pour la stratégie, le recul maximal de 33,7 % à 18,7 %. La volatilité annuelle descend de 14,6 % à 7,1 %. Retrancher le même taux sans risque au rendement avant de le diviser par la volatilité pénalise donc environ deux fois plus le portefeuille adaptatif en unités de Sharpe.

À taux nul, la stratégie devance de peu SPY sur la trace quotidienne. Avec la convention du moteur QC, elle se retrouve derrière (0,379 contre 0,533). Les deux séries et les conventions de calcul doivent rester identifiées. Sur la seconde fenêtre, l’écart à taux nul semble beaucoup plus large, mais les 389 séances laissent une forte incertitude. **Les deux comparaisons restent indécises**, y compris sur l’apport de la sélection face à `ew10`.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW, p Holm) | 60/40 (écart, p LW, p Holm) | `ew10`, diagnostic (écart, p LW, p Holm) | Verdict |
|---|---|---|---|---|---|---|
| 2015-01-02 → 2024-12-31 | 2516 | 0,809 | 0,786 (+0,023 · 0,944 · 1,0) | 0,802 (+0,007 · 0,983 · 1,0) | 0,562 (+0,247 · 0,404 · 1,0) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | 1,974 | 1,057 (+0,916 · 0,191 · 1,0) | 1,171 (+0,803 · 0,236 · 1,0) | 1,816 (+0,158 · 0,780 · 1,0) | `INCONCLUSIVE` |

<details>
<summary>Lire les tests, les dates effectives et les statistiques du moteur</summary>

La trace `shadow` relève la valeur à l’ouverture de chaque séance de SPY, en alternant les séries `e0` à `e4`. La seconde simulation demandait le 21 octobre 2026 comme borne finale. La trace disponible s’arrête le 23 juillet. L’ajout de la mesure a été contrôlé sur la première période en comparant dates, symboles et quantités des 443 ordres, tous exécutés, et les 27 statistiques du moteur. Tous sont rapportés identiques.

Dans le [module statistique](../Paradox46Benchmarks/significance.py), le test LW porte sur l’écart de Sharpe, complété par un rééchantillonnage stationnaire et un test d’écart de moyennes tenant compte des dépendances temporelles. L’écart se lit stratégie moins témoin. Après correction de Holm sur six tests, `BEATS` exige deux écarts positifs avec p corrigée inférieure à 0,05 contre SPY et le 60/40. Sous SPY, le protocole conclut `NO BEATS`. Les autres cas donnent `INCONCLUSIVE`. Les trois tests de `ew10` forment un diagnostic séparé.

| Mode | Fenêtre | Sharpe QC | CAGR | Recul maximal | Ordres |
|---|---|---|---|---|---|
| stratégie | 2015-2024 | 0,379 | 6,73 % | 18,7 % | 443 |
| SPY détenu | 2015-2024 | 0,533 | 12,97 % | 33,7 % | 1 |
| 60/40 | 2015-2024 | 0,442 | 8,41 % | 21,7 % | 201 |
| `ew10` | 2015-2024 | 0,179 | 4,70 % | 19,1 % | 574 |
| stratégie | 2025-01 → 2026-07-23 | 1,225 | 20,42 % | 7,1 % | 62 |
| SPY détenu | 2025-01 → 2026-07-23 | 0,601 | 17,39 % | 18,7 % | 2 |
| 60/40 | 2025-01 → 2026-07-23 | 0,499 | 12,06 % | 11,2 % | 30 |
| `ew10` | 2025-01 → 2026-07-23 | 0,976 | 16,24 % | 7,1 % | 90 |

</details>

## Une cible nulle doit faire vendre

Dans [main_framework.py](main_framework.py), le modèle [alpha_model.py](alpha_model.py) envoie au constructeur de portefeuille un signal par titre. Quand un fonds quitte la sélection, `FLAT` sans poids est ignoré par `InsightWeightingPortfolioConstructionModel`. La cible acheteuse précédente subsiste. En répétant ce geste, l’ancienne version a cumulé jusqu’à dix lignes et une exposition brute de 2,06 fois les fonds propres. **Un poids explicite de zéro** donne au constructeur l’instruction de solder la ligne.

La date de la décision importe aussi. Un avis de dividende arrivé seul à minuit suffisait autrefois à consommer la décision mensuelle, dans 110 mois sur 120. Le modèle attend désormais au moins une barre de cours et demande le double de l’historique avant de garder les observations utiles, pour couvrir les demi-séances. En données journalières, sa décision à la clôture conduit à une exécution à la séance suivante. Le programme autonome décide à 10 h, heure de New York, pour une exécution à la clôture du jour.

<details>
<summary>Examiner le levier, les refus et les ordres entre deux sélections</summary>

La comparaison ci-dessous utilise le Sharpe QC. La seconde fenêtre s’arrête en juin et a été tenue à l’écart du choix des corrections. Le recul du rendement après correction s’accompagne de la disparition du levier involontaire.

| Variante | Fenêtre | Sharpe | CAGR | Recul maximal | Ordres | Achats refusés | Exposition brute max |
|----------|---------|--------|------|--------------|--------|----------------|----------------------|
| Framework avant correctif | 2015-2024 | 0,347 | 6,97 % | 26,0 % | 3874 | 2361 | 2,06 |
| Framework corrigée | 2015-2024 | 0,302 | 6,01 % | 22,2 % | 1588 | 0 | 1,00 |
| `main.py` | 2015-2024 | 0,379 | 6,73 % | 18,7 % | 443 | 0 | 1,00 |
| Framework avant correctif | 2025-01 → 2026-06 | 1,478 | 20,49 % | 3,9 % | 578 | 412 | 2,06 |
| Framework corrigée | 2025-01 → 2026-06 | 0,705 | 13,97 % | 7,0 % | 257 | 0 | 1,00 |
| `main.py` | 2025-01 → 2026-06 | 0,978 | 17,47 % | 7,1 % | 58 | 0 | 1,00 |

Le constructeur ramène chaque jour les lignes vers leur cible. Limiter cette intervention aux changements de signaux donne, sur la première période, 602 ordres, des frais divisés par 1,8, un Sharpe de 0,305, une croissance de 6,05 % et un recul de 22,3 %. L’effet sur le Sharpe reste faible.

Le paramètre `insight_bars` règle la durée des signaux. Même remplacé, un signal peut déclencher une révision à son expiration. Dans l’essai mensuel, dix ordres à minuit tombent 30 séances après l’avant-dernière émission. Aux durées de 30 et 45 séances, les comparaisons rapportent 46 et 51 écarts de date ou d’une part sur environ 1 590 ordres, sans changement du résultat au millième. En réglage courant, un ordre nocturne de deux parts subsiste après 33 séances, contre 508 ordres nocturnes avant correction. Sa cause reste incertaine.

</details>

## Exécution

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la simulation par défaut, du 1er janvier 2015 au 31 décembre 2024.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/AdaptiveAssetAllocation"
```

Pour une comparaison, gardez les mêmes bornes `start_date` et `end_date` au format `AAAAMMJJ`. Faites varier `mode` entre `strategy`, `spy`, `6040` (60 % SPY et 40 % BND) et `ew10`. Les témoins sont recalés une minute après l’ouverture de la première séance du mois.

Pour la variante, utilisez [la configuration dédiée](config_framework.json) et copiez `main_framework.py` sous le nom `main.py` à côté de `alpha_model.py` dans un projet distinct. Dans ce dossier source, `python -m pytest tests/test_adaptive_asset_allocation_alpha_model.py -q` exerce [les contrats du modèle](tests/test_adaptive_asset_allocation_alpha_model.py) avec des doublures, sans moteur ni données de marché.

## Références

[Adaptive Asset Allocation, A Primer](https://ssrn.com/abstract=2328254) introduit la démarche. [La rotation entre classes d’actifs](../AssetClassMomentum-QC/README.md) offre une autre lecture de la corrélation, où elle commande une couverture. [Retour aux projets](../README.md).
