# Risque conforme — une prévision incertaine doit-elle peser moins lourd ?

[↑ Projets QuantConnect](../README.md) · [Programme de la stratégie](main.py) · [Comparer des portefeuilles](../Paradox46Benchmarks/README.md)

Deux titres ont le même signal de tendance positif et le modèle leur accorde la même confiance. Pour le premier, la largeur de l’intervalle de prévision vaut 4 %. Pour le second, elle vaut 8 %. Avant normalisation, la stratégie donne au second la moitié du poids du premier.

Une fois les titres choisis, **cette règle apporte-t-elle quelque chose de plus qu’une répartition à parts égales ?** On peut poser la question sans changer de données, en faisant tourner le même programme avec quatre règles d’allocation. L’une d’elles permet de séparer le choix des titres de la manière de les pondérer.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour découvrir la stratégie, [suivez un poids](#objectif--du-mouvement-des-prix-au-poids-du-titre). Pour juger la performance, [choisissez le portefeuille de comparaison](#résultats--le-choix-de-la-référence). Pour examiner le mécanisme de correction, [faites varier une seule erreur](#la-largeur-après-une-erreur).

## Objectif — du mouvement des prix au poids du titre

Le [programme](main.py) suit quinze actions américaines, trois dans chacun de cinq secteurs. Tous les 21 jours de bourse, il combine les rendements sur 21, 63 et 126 séances avec des poids de 20 %, 30 % et 50 %. L’horizon le plus long compte donc pour moitié. L’accord des signes avec celui de la fenêtre courte et la volatilité récente modulent la confiance accordée au signal.

Pour chaque titre, la stratégie multiplie le signal par cette confiance puis divise par la largeur de l’intervalle de prévision, avec un plancher de 0,01 au dénominateur. Elle ramène les propositions négatives à zéro. Si toutes sont nulles, elle revient à l’équipondération. Sinon, elle répartit le capital au prorata des scores positifs.

Le programme applique ensuite des limites de concentration puis estime la volatilité du portefeuille. Une volatilité estimée à 20 % pour une cible de 15 % conduit à multiplier les poids par 0,75. Le solde reste en liquidités. En sens inverse, le facteur ne dépasse jamais un.

## Résultats — le choix de la référence

| Mode | Ce que le portefeuille détient | Ce qu'on y apprend |
|---|---|---|
| `strategy` | Les quinze titres selon les poids calculés, avec une part variable de liquidités. | Observer la stratégie complète, y compris son démarrage en liquidités. |
| `spy` | 100 % de SPY. | Comparer au marché actions détenu dans le même moteur. |
| `6040` | 60 % de SPY et 40 % de BND. | Comparer à une allocation diversifiée entre actions et obligations. |
| `ew15` | Les quinze mêmes actions à parts égales. | Examiner l’apport de la pondération à univers constant. |

Le [protocole de comparaison](https://github.com/jsboige/CoursIA/issues/21469) retient SPY et le portefeuille 60/40 pour le verdict. Il a été écrit avant le premier backtest, sur le modèle de #21329. La valeur de chaque portefeuille est relevée à l’ouverture de SPY. Le ratio de Sharpe est calculé avec un taux sans risque nul sur les séries appariées.

| Fenêtre observée | Séances | Stratégie | SPY | 60/40 | Valeurs p corrigées pour les deux écarts de Sharpe | Verdict |
|---|---:|---:|---:|---:|---|---|
| Du 2 janvier 2015 au 31 décembre 2025 | 2 766 | 0,888 | 0,803 | 0,837 | 1,0 et 1,0 | `INCONCLUSIVE` |
| Du 2 janvier au 21 juillet 2026, hors échantillon | 137 | 0,198 | 1,255 | 1,173 | 1,0 et 1,0 | `NO BEATS` |

Sur la première fenêtre, la stratégie affiche une volatilité annualisée de 15,3 % contre 17,8 % pour SPY et un rendement moyen annualisé de 13,6 % contre 14,3 %. Son avantage apparent en Sharpe reste incertain. Face à SPY, la valeur p brute est de 0,69 et l’intervalle à 95 % de l’écart va de −0,36 à +0,49.

Sur la seconde fenêtre, la demande allait jusqu’au 19 octobre 2026, mais les relevés s’arrêtent le 21 juillet. La stratégie engage ses premiers ordres à la 21e séance. Les références investissent dès la première. Cette différence pèse davantage sur 137 séances que sur onze ans. Les nœuds QC utilisés coupent les backtests environ 90 jours avant la date du jour, d’où l’arrêt au 21 juillet. Aucun paramètre n’a été réglé sur cette période.

**Revenons aux quinze titres.** À parts égales, leur Sharpe à taux nul atteint 1,161 sur la première fenêtre et 1,529 sur la seconde. Sur la première, l’écart de Sharpe avec la stratégie reste incertain (valeur p corrigée de 0,33, intervalle de −0,70 à +0,09). L’écart de rendement moyen, 22,6 % contre 13,6 % par an, est significatif dans cette comparaison (0,016 après correction). Le choix rétrospectif des titres favorise potentiellement les survivants. Ce diagnostic ne permet pas d’attribuer séparément le résultat au signal de tendance, à l’intervalle ou à la réduction de volatilité. La règle écrite avant la mesure dit qu’un Sharpe inférieur à celui de `ew15` signifie que la surcouche, momentum et intervalle conforme, n’ajoute rien de mesurable au choix des titres. C’est le cas sur les deux fenêtres.

## Approfondissements — Licence et Master

### La largeur après une erreur

La méthode s’inspire de l’inférence conforme adaptative. Le projet vise une couverture de 90 %. Dans `_update_aci`, chaque rendement quotidien est comparé à la dernière prévision, qui combine des horizons de plusieurs semaines et reste fixe entre deux rééquilibrages. Le programme conserve les 60 dernières erreurs absolues. Dans `_compute_prediction_interval`, il les trie avec le même poids pour chaque observation. Avec moins de dix scores, la largeur totale vaut 0,10.

Supposons que le rendement sorte de l’intervalle et que `alpha` vaille 0,10. Le code ajoute `0,05 × (1 − 0,10)`. Le paramètre passe à **0,145**. Pour une observation dans l’intervalle, il aurait diminué de 0,005. Les bornes sont 0,01 et 0,50.

À scores inchangés, le quantile demandé descend de 90 % à 85,5 %. Avec 60 erreurs distinctes, on passe de la 54e à la 52e valeur triée. La largeur, calculée comme deux fois cette valeur multipliée par `1 + 1/√60`, diminue. En pratique, l’erreur récente entre aussi dans la fenêtre et peut déplacer le quantile. Il faut donc mesurer la proportion de rendements effectivement couverts avant d’affirmer que la cible est tenue.

### Vérifier les limites de poids

`_apply_sector_constraints` réduit les secteurs au-delà de 30 %, borne chaque titre à 15 %, puis renormalise. Imaginez trois titres de secteurs distincts recevant 80 %, 10 % et 10 %, les autres ayant un poids nul. Après écrêtage, les poids valent 15 %, 10 % et 10 %. La renormalisation porte le premier à **15/35, soit 42,9 %** avant ciblage de volatilité. Contrôlez les poids finaux pour savoir quelles limites sont effectivement respectées.

Le calcul de volatilité suppose une corrélation commune de 0,4. Vérifiez aussi que chaque titre fournit assez de clôtures. Si seule une partie des historiques est exploitable, le vecteur de volatilités peut être plus court que celui des poids.

### Exécution et mesure statistique

Depuis la racine du dépôt, après [configuration de LEAN](../../GETTING-STARTED.md), lancez une simulation par mode. Le programme démarre avec 100 000 dollars et applique le modèle de courtage IBKR sur marge (`set_brokerage_model(IBKR, MARGIN)`). Les dates au format `AAAAMMJJ` valent par défaut `20150101` et `20260101`. Les dates se passent au backtest par les paramètres `start_date` et `end_date` (format `%Y%m%d`).

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Adaptive-Conformal-Risk" --parameter mode strategy
```

Les références rééquilibrent en début de mois, une minute après l’ouverture. La stratégie prend ses décisions dix minutes après l’ouverture. Dans les deux fenêtres rapportées, ses ordres ont été soumis à 9 h 40, heure de New York, et exécutés à la clôture ; aucun n’est passé à minuit. Les séries `e0` à `e4` du graphique `shadow` répartissent les relevés quotidiens entre cinq courbes.

### Fichiers et calcul du verdict

Le [script de comparaison](../Paradox46Benchmarks/significance.py) apparie les dates, teste l’écart de Sharpe, estime un intervalle par rééchantillonnage stationnaire et teste l’écart de moyennes en tenant compte de la dépendance temporelle. La correction de Holm porte sur les six valeurs p des deux comparaisons. Le diagnostic `ew15` est traité séparément sur trois valeurs p.

La règle exige un écart de Sharpe positif et significatif au seuil corrigé de 5 % face aux deux références pour conclure `BEATS`. Un Sharpe inférieur à celui de SPY donne `NO BEATS`. Les autres cas restent `INCONCLUSIVE`.

### Mesures de la plateforme et provenance

Les simulations du projet `38121196` conservent aussi les statistiques calculées par la plateforme à partir de ses propres séries quotidiennes et de son taux sans risque. Le Sharpe de 0,583 ci-dessous et celui de 0,888 dans le protocole précédent décrivent la même stratégie avec deux conventions différentes.

| Fenêtre | Mode | Sharpe plateforme | Rendement annualisé | Pire baisse | Ordres | Simulation |
|---|---|---:|---:|---:|---:|---|
| Codée | stratégie | 0,583 | 13,15 % | 30,9 % | 1533 | `393e73a6fca6edabf1585e275381b055` |
| Codée | SPY détenu | 0,535 | 13,39 % | 33,7 % | 1 | `596d95b8eae1a9062771402d3dc65eed` |
| Codée | 60/40 | 0,451 | 8,86 % | 21,7 % | 221 | `c7a90f1e38874b2ca7785c11df233d38` |
| Codée | 15 titres à poids égal | 0,891 | 22,88 % | 35,1 % | 1196 | `732abf4b8de0080d5c3cfcb02a93c6d2` |
| Hors échantillon | stratégie | −0,086 | 3,49 % | 8,5 % | 69 | `362eada8ff0d63be8eaaecad9f281ab7` |
| Hors échantillon | SPY détenu | 0,865 | 19,08 % | 8,9 % | 1 | `a2e3ad4f1e1b41015b9c49aed0a43ad0` |
| Hors échantillon | 60/40 | 0,570 | 11,30 % | 5,8 % | 12 | `f141c04c23d40f7658d40e4c5153f665` |
| Hors échantillon | 15 titres à poids égal | 1,108 | 22,20 % | 8,4 % | 81 | `6a9dee5d757418e42233aec2799a88dc` |

Sur la fenêtre initiale, le contrôle publié contre le projet `38121126`, simulation `319338b45cae70aabe773a57cc0777b0`, retrouve 1 533 ordres de mêmes dates, symboles et quantités ainsi que les 27 statistiques de la plateforme. Ce rapprochement vérifie l’effet de l’ajout des références sur le parcours de la stratégie.

Le programme vient d’un projet étudiant du cours ECE (El Bakkali, groupe 02), repris pour le vivier ESGF (issue #238).

Les [comparaisons antérieures](../../../../docs/qc/qc-comparative-backtests.md) donnent un Sharpe de 0,604 avec frais négligeables sur 2015–2026 (projet `29841071`, la version d’origine de l’étude, sans frais) et de 0,449 sur 2018–2025 avec le modèle IBKR (projet `33278416`, `1630-baseline-AdaptiveConformalRisk`). Dans ce second essai, la croissance annualisée atteint 11,5 %, la pire baisse 22,5 % et le Sharpe probabiliste 12,5 % (probabilité que le vrai Sharpe dépasse 1, [lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). La période et les frais changent ensemble, ce qui empêche d’isoler le coût du courtage.

Le second essai porte une réserve (#1630, vérifiée le 23 juin 2026) : l’univers est lourd en Mag7, avec cinq des sept valeurs dominantes de la décennie, si bien que le Sharpe tient pour l’essentiel à leur dérive. L’analyse complète est le constat n° 38 des [comparaisons antérieures](../../../../docs/qc/qc-comparative-backtests.md). Le diagnostic `ew15` de #21469 mesure ce constat : détenus à poids égal, les mêmes quinze titres ont un Sharpe plus élevé que la stratégie.

### Références

Pour comparer la règle programmée aux méthodes dont elle s’inspire, lire [*Adaptive Conformal Inference Under Distribution Shift*](https://arxiv.org/abs/2106.00170) de Gibbs et Candès (2021) et [*Conformalized Quantile Regression*](https://arxiv.org/abs/1905.03222) de Romano, Patterson et Candès (2020).
