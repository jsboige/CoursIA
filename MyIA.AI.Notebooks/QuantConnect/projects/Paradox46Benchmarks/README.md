# Paradox46Benchmarks — comparer deux rendements le même jour

[↑ Projets QuantConnect](../README.md) · [La stratégie de momentum](../Paradox46VolScaledMomentum/README.md) · [Deux autres témoins SPY et IEF](../ThreeZone781Benchmarks/README.md)

La stratégie démarre le lundi à 100 et atteint 102 le mercredi. Son témoin vaut 100 le lundi, 101 le mardi et 102 le mercredi. Les valeurs finales coïncident. Peut-on comparer les risques quotidiens ? Il manque la valeur du mardi pour la première série. Entre 100 et 102, elle a pu suivre le même chemin que le témoin ou traverser une chute brutale.

C’est la première question que pose [`significance.py`](significance.py) aux simulations de la stratégie 46 ([protocole #18906, point 4](https://github.com/jsboige/CoursIA/issues/18906)). Il vérifie l’égalité des calendriers avant de mesurer l’écart de Sharpe. L’exemple conduit à un refus explicite.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Identifiez [les deux témoins](#objectif--mesurer-la-valeur-du-choix-quotidien). Pour refaire le contrôle, consultez [les fichiers](#fichiers-et-traces) et [les commandes](#exécution). Pour interpréter une avance de 0,152 en Sharpe, allez à [la comparaison appariée](#résultats--les-séances-communes).

## Objectif — mesurer la valeur du choix quotidien

La [stratégie 46](../Paradox46VolScaledMomentum/README.md) peut changer de fonds chaque jour. Les deux témoins commencent avec les mêmes 100 000 dollars et appliquent le même barème de frais IBKR que la stratégie (`InteractiveBrokersFeeModel`, `fee_mult=1`). Ils demandent leurs cibles trente minutes après la première ouverture mensuelle de SPY. La mesure appariée porte sur la stratégie en mode `universe_mode = "unlevered"` (sans levier).

| Mode | Position demandée | Ce qu'on y apprend |
|---|---|---|
| `spy`, par défaut | 100 % de SPY | Comparer la sélection quotidienne à la simple détention du marché américain. |
| `6040` | 60 % de SPY et 40 % d’IEF | Comparer la sélection à une règle qui rétablit une part obligataire chaque mois. |

Sur la fenêtre par défaut, du 1er janvier 2018 au 25 septembre 2026, les simulations du 4 octobre 2026 couvrent 2 195 dates. Les valeurs suivantes utilisent les conventions de la plateforme. Le CAGR est le rendement annuel composé.

| Témoin | Sharpe | CAGR | Pire baisse | Profit net | Ordres | Simulation |
|---|---:|---:|---:|---:|---:|---|
| SPY détenu | 0,499 | 13,907 % | 33,600 % | 212,007 % | 1 | `3f8ffd4c12fb0e621eb29feac8dd194a` |
| 60/40 (SPY 60 % / IEF 40 %, mensuel) | 0,383 | 8,858 % | 21,200 % | 109,950 % | 173 | `54418ac625203c9cad5f7e8afade7578` |

L’étude appariée s’arrête le **30 juin 2026**. Il faut prendre les témoins mesurés jusqu’à cette date pour interpréter ses résultats.

## Fichiers et traces

- [`main.py`](main.py) enregistre dans `on_data` une valeur du compte lorsqu’une barre de SPY est disponible. La séance de rang `k` alimente la série `e{k % 5}` du graphique `shadow`. Le compteur commence à zéro.
- Le graphique consigne aussi les frais cumulés rapportés au capital initial (`fees`) et la somme des montants exécutés rapportés à la valeur du compte au moment de chaque exécution (`turnover`).
- [`significance.py`](significance.py) reconstitue les séries avec `shadow_replay.qc_daily_equity` ([le module](../../ML-Training-Pipeline/scripts/shadow_replay.py)), contrat de rejeu en ombre de #18923. Les huit [tests locaux](tests/test_significance.py) fabriquent leurs propres graphiques. [La configuration](config.json) désigne le projet 37331102, créé le 4 octobre 2026.

Dans la campagne publiée, la v3 sans levier de la stratégie a reçu une sonde supplémentaire, greffée sur son programme par un script rangé avec les traces. Le programme de la stratégie livré dans le dépôt ne contient pas cette greffe. Les graphiques, les identifiants, les empreintes des sources, les ordres, les journaux et le fichier `significance_results.json` de l’expérience sont conservés séparément sous `QC-traces/18906-p46-significance/`, hors du dépôt.

## Exécution

Dans un [espace LEAN](../../GETTING-STARTED.md), lancez `lean backtest "Paradox46Benchmarks"` depuis le dossier des projets. Pour la comparaison appariée, passez `start_date=2018-01-01` et `end_date=2026-06-30` et exécutez séparément `mode=spy` et `mode=6040`. Vérifiez la présence d’IEF dans le second cas. Le code retient SPY seul pour toute chaîne différente de `6040`.

Depuis ce projet, les tests se lancent sans LEAN ni accès réseau, dans un environnement Python avec NumPy, SciPy, pandas et pytest.

```bash
python -m pytest tests/test_significance.py -q
```

Pour une comparaison sur vos propres traces, exportez les trois graphiques `shadow`. La commande suivante suppose que vous les avez nommés `strategie.json`, `spy.json` et `6040.json`.

```bash
python significance.py --strategy strategie.json --bench spy=spy.json --bench 6040=6040.json --out significance_results.json
```

## Résultats — les séances communes

La campagne du 16 octobre 2026, lancée sur des nœuds QC, couvre 2 134 séances du 2 janvier 2018 au 30 juin 2026, avec le modèle de frais de la stratégie. La première vérification porte sur les simulations avec et sans sonde. Le profit net et le nombre d’ordres coïncident dans les trois cas.

| Portefeuille | Profit net | Ordres | Identique à la simulation sans sonde |
|---|---:|---:|---|
| Stratégie 46 sans levier | 277,238 % | 858 | oui |
| SPY détenu | 201,329 % | 1 | oui |
| 60/40 | 108,816 % | 168 | oui |

Sur ces dates, le Sharpe recalculé à taux sans risque nul vaut **0,930** pour la stratégie sans levier, contre **0,778** pour SPY et **0,826** pour le 60/40. Le calcul annualise le Sharpe quotidien en le multipliant par la racine de 252. Les statistiques natives du premier tableau utilisent un taux sans risque et une autre date de fin.

| | contre SPY | contre 60/40 |
|---|---:|---:|
| Sharpe de la stratégie (taux nul) | 0,930 | 0,930 |
| Sharpe du témoin (taux nul) | 0,778 | 0,826 |
| Écart de Sharpe | +0,152 | +0,104 |
| Corrélation des rendements | 0,503 | 0,499 |
| Erreur type de l'écart (Ledoit-Wolf) | 0,309 | 0,321 |
| p Ledoit-Wolf | 0,623 | 0,745 |
| IC 95 % bootstrap de l'écart | [−0,464 à +0,748] | [−0,501 à +0,702] |
| p bootstrap (bilatérale) | 0,557 | 0,687 |
| Écart de rendement moyen | +1,03 pb/jour | +3,22 pb/jour |
| t et p de l'écart moyen | t = 0,47, p = 0,639 | t = 1,64, p = 0,100 |

L’avance de 0,152 sur SPY est inférieure à son erreur type de 0,309. Les deux intervalles à 95 % incluent zéro. Après correction de Holm, la plus petite p-valeur est de 0,601 et concerne le rendement moyen face au 60/40. Les six comparaisons restent au-dessus de 0,05, même avant correction. **La mesure est indécise** (`INCONCLUSIVE`), comme avant la campagne. L’incertitude reste compatible avec une avance ou un retard de la stratégie. Les prédictions consignées avant les simulations tiennent toutes. Le test le plus proche d’un rejet est l’écart de rendement moyen contre le 60/40 : la stratégie gagne davantage en moyenne, mais elle porte aussi plus de risque, et l’écart de Sharpe correspondant n’est pas significatif.

## Approfondissements — Licence et Master

### Trois tests par témoin

Le programme calcule les rendements simples entre valeurs successives. Le [module de comparaison des Sharpe](../../ML-Training-Pipeline/scripts/m11c_sharpe_test.py) fournit l’erreur type de Ledoit et Wolf (2008), robuste à l’hétéroscédasticité et à l’autocorrélation, puis un bootstrap stationnaire avec 2 000 tirages, des blocs de longueur moyenne 10 et la graine 0. Le retard retenu pour les corrections de dépendance vaut la partie entière de la racine quatrième du nombre de rendements, soit six ici. Les trois tests sont calculés par ces modules de `ML-Training-Pipeline/scripts`, pas par du code propre à ce projet.

L’écart de rendement moyen fait appel à la [variance de Newey-West](../../ML-Training-Pipeline/scripts/dm_test.py). Pour comparer les six p-valeurs sur une même convention bilatérale, le code double la plus petite des deux probabilités de queue du bootstrap avant d’appliquer Holm. Cette convention a été choisie après les [prédictions consignées avant la simulation](https://github.com/jsboige/CoursIA/issues/20388#issuecomment-6210870458). La plus petite p-valeur unilatérale rapportée atteignait déjà 0,28.

### Quelle avance pouvait-on détecter ?

À une erreur type proche de 0,31, un test bilatéral à 5 % et de puissance 80 % demanderait un écart d’environ 2,80 × 0,31, soit 0,87. C’est plus de cinq fois l’écart observé. Pour rendre détectables des écarts de l’ordre de 0,15 face à SPY et 0,10 face au 60/40, l’étude donne des ordres de grandeur de 30 et 75 fois la durée observée. Ces extrapolations supposent une dynamique stationnaire. Elles expliquent les limites d’une fenêtre de 8,5 ans.

## Sources et prolongement

[Protocole de la stratégie 46](https://github.com/jsboige/CoursIA/issues/18906) · [Significativité de l’écart (#20388)](https://github.com/jsboige/CoursIA/issues/20388) · [Construction du score et choix du fonds](../Paradox46VolScaledMomentum/main.py) · [Comparaison avec un multiplicateur de risque variable](../VolTarget-Momentum/README.md)
