# Rotation sectorielle — une moyenne franchie suffit-elle ?

SPY cote 100. Sa moyenne sur 200 séances vaut 101, celle sur 20 séances vaut 99. La tendance longue paraît fragile, mais le mouvement récent tient encore. Faut-il abandonner les secteurs de tête pour la consommation courante et les services collectifs ? Dans cette stratégie archivée, le filtre de marché attend que SPY passe **sous les deux moyennes à la fois**. La sélection des secteurs peut toutefois mener au même repli par un autre chemin.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Refaites la décision mensuelle](#objectif--du-marché-aux-secteurs) avant de comparer [les deux carnets](#fichiers--deux-expériences-sur-les-mêmes-secteurs). Les [mesures](#mesures--deux-débuts-de-mois-manquants) montrent comment deux demi-séances modifient une trajectoire de dix ans. Le [rapport d’archivage](ARCHIVE.md) replace ces essais dans leur contexte.

## Objectif — du marché aux secteurs

[main.py](main.py) suit onze fonds sectoriels, XLK, XLF, XLE, XLV, XLI, XLY, XLP, XLU, XLB, XLRE et XLC. SPY sert de baromètre. Une fois les deux moyennes disponibles, le programme classe les secteurs au changement de mois. Il lui faut au moins quatre scores valides pour aller jusqu’à la décision d’allocation.

Le score divise une variation de cours par la volatilité journalière récente. Deux secteurs qui progressent autant peuvent donc changer de rang si l’un des deux subit davantage de secousses. Pour reconstituer le chiffre exact dans `_momentum_score`, regardez les indices. Avec `lookback=252` et `skip_days=21`, le programme garde jusqu’à 257 clôtures, compare la première à celle de rang `-21` et estime l’écart-type sur les rendements des 63 dernières clôtures. Sur une fenêtre complète, ce sont les cours de rangs `-257` et `-21`, puis 62 variations journalières pour le risque.

| Situation à la révision | Cible |
|---|---|
| SPY sous les deux moyennes | 50 % XLP et 50 % XLU |
| SPY au moins au niveau de l’une des moyennes | Parmi les quatre premiers, parts égales entre ceux qui ont une progression brute strictement positive |
| Aucun des quatre ne progresse | 50 % XLP et 50 % XLU |

Dans l’exemple d’ouverture, un seul secteur en hausse peut donc recevoir 100 %. Si SPY passe à 98, les deux moyennes dominent le cours et imposent les deux fonds défensifs. Ce repli conserve une exposition aux actions.

Sur les lignes suivies, une perte **strictement supérieure à 10 %** par rapport au prix d’entrée mémorisé déclenche une demande de vente. Pour une entrée à 100, un cours de 90 ne franchit pas le seuil, 89 le franchit. Le contrôle utilise le prix disponible lors de l’appel quotidien. Le prix d’exécution peut être plus bas. Les quatre paramètres réglables sont groupés dans `main.py:53-57` : `top_n = 4`, `lookback = 252`, `skip_days = 21` et `stop_loss_pct = -0.10`.

## Fichiers — deux expériences sur les mêmes secteurs

Dans [research.ipynb](research.ipynb), la première grille retient deux secteurs et 252 séances avec un Sharpe de 0,153. Gardez cette sélection et changez la destination du repli. Le chiffre passe de 0,153 avec TLT à 0,393 en liquidités puis à 0,450 avec XLP. Une dernière expérience affiche 0,612 pour le seul horizon de douze mois, mais sa fonction composite sélectionne trois secteurs et révise les positions toutes les 21 séances. Les deux valeurs à douze mois répondent à des questions différentes.

Dans [quantbook.ipynb](quantbook.ipynb), les 1 895 séances communes vont du 19 juin 2018 au 31 décembre 2025. Avec quatre secteurs, le Sharpe affiché vaut 0,273 et le recul maximal 21,8 %. Avec cinq, ils passent à 0,309 et 22,4 %. Dans deux essais séparés, une fenêtre de volatilité de 20 séances donne 0,357 et la suppression du filtre de marché donne 0,319.

Ces sorties demandent quelques précautions. Le carnet calcule le signal par décalages de 21 et 252 observations, conserve les meilleurs scores sans le second filtre de progression positive et n’applique pas le paramètre `stop_loss`. Sa boucle vérifie aussi la présence du premier **jour civil** dans l’index. Quand ce jour tombe un samedi, comme le 1er juillet 2023, elle saute la révision. Après le décalage d’une séance des poids, les rendements peuvent rester nuls dès la deuxième séance du mois.

## Mesures — deux débuts de mois manquants

Le moteur a rencontré une autre difficulté ces mêmes jours de calendrier. Les lundis 3 juillet 2017 et 2023, premières séances du mois, les marchés américains fermaient à 13 h. La [sonde d’historique](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6187771409), issue #20264, a relevé 213 barres sur 257 demandées par secteur, soit 44 de moins ; #20286 l’avait estimé à environ 21 sur un autre projet. Faute de 252 observations par titre, le programme n’obtenait pas les quatre scores requis. Sur la clôture d’une demi-séance, `history()` rend ainsi moins de barres journalières que demandé. `_momentum_score` demandait `lookback + 5` barres et rejetait le titre sous `lookback` : il restait moins de `top_n` scores, et le mois passait sans rééquilibrage. Juillet 2017 et juillet 2023 passaient ainsi sans rééquilibrage : 118 mois rééquilibrés sur 120 de 2015 à 2024.

Doubler la demande puis conserver la fin de l’historique a rétabli ces deux décisions. Les ordres antérieurs au 3 juillet 2017 sont identiques. À partir de cette date, les positions de départ des révisions ultérieures peuvent changer. Le Sharpe QC passe de 0,501 à 0,516. Cet écart de 0,015 reste sous le seuil de 0,05 prévu pour le contrôle. Sur la période suivante, aucune première séance écourtée ne distingue les deux versions. Le journal de `main.py` ne montre pas l’historique court : la cause se déduit du code, et le retour des mois manquants avec ce seul changement la confirme. La sonde de #20264 l’a depuis lu directement. Le chiffre de v4.0 du tableau des essais n’est pas réécrit. Ce n’est pas un verdict : la stratégie reste archivée.

<details>
<summary>Comparer le nombre de mois rééquilibrés et les simulations QC</summary>

Le [protocole des demi-séances](https://github.com/jsboige/CoursIA/issues/20286#issuecomment-6115594357), issue #20286, inclut les frais de courtage et était fixé avant les simulations. Les Sharpe sont ceux du moteur avec son taux sans risque. Les quatre prédictions fixées d’avance ont tenu : les rééquilibrages du 3 juillet 2017 et du 3 juillet 2023 reviennent, et leurs ordres partent à la clôture de 13 h ; avant le 3 juillet 2017, les ordres sont identiques en date, titre et quantité ; les dates de rééquilibrage sont celles d’avant, plus les deux lundis ; hors échantillon, aucun mois ne commence par une demi-séance, et les deux variantes sont identiques au centime.

| Fenêtre | Variante | Mois rééquilibrés | Sharpe | CAGR | Pire baisse | Ordres | Backtest |
|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 | avant | 118 / 120 | 0,501 | 11,177 % | 25,8 % | 460 | `b583034cbc894ea49c2a1731cc957676` |
| | après | 120 / 120 | 0,516 | 11,471 % | 25,8 % | 471 | `0037e172a9db4f2df5e400c71ce3add3` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | avant | 19 / 19 | 0,050 | 5,961 % | 12,6 % | 85 | `c37efdbb5015a261ee967300dff55a0d` |
| | après | 19 / 19 | 0,050 | 5,961 % | 12,6 % | 85 | `8393d375f5277864dbe2e8ad386bae2b` |

</details>

### Pourquoi tant d’ordres pour une sélection mensuelle ?

Dans [la variante Framework](main_framework.py), [SectorMomentumAlpha](alpha_model.py) traduit les décisions en signaux. Un recensement de cette variante, issue #20264, y avait trouvé trois défauts : les sorties sans poids que ce modèle de construction ignore, l’arrêt à -10 % qui ne s’armait que sur les lignes achetées dans le mois, et l’alpha qui gardait le défaut des demi-séances. Un signal `FLAT` sans poids était ignoré et les lignes s’accumulaient sur marge. Les sorties portent désormais un poids nul (`weight=0`) et durent aussi longtemps que le signal mensuel, soit 30 séances dans la mesure rapportée. L’exposition brute maximale retombe à 1,003 fois les fonds propres et les 396 appels de marge disparaissent.

Le constructeur ramène par défaut le portefeuille vers ses cibles à chaque séance. Sur 2015–2024, il passe ainsi 2 261 ordres contre 471 en direct, pour des Sharpe QC de 0,511 et 0,516. La période suivante donne respectivement 0,033 et 0,050. Limiter les ajustements aux changements de signaux ramène le nombre d’ordres à 743 sur la première période. Même remplacé après environ 21 séances, un signal peut encore provoquer un ajustement à son expiration.

<details>
<summary>Vérifier les sorties, les frais et les différences entre les deux programmes</summary>

Quand aucun secteur ne progresse, le programme autonome cible XLP et XLU sans enregistrer de nouveaux prix d’entrée dans cette branche. Le Framework arme aussi le contrôle de perte sur ces lignes et prend le prix moyen d’une position déjà détenue si son prix d’entrée manque. Dans les [résultats détaillés](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6215340530), les 16 arrêts sont suivis d’une sortie à la séance suivante. Un lundi férié porte une attente à quatre jours civils au lieu des trois anticipés.

| Fenêtre | Variante | Sharpe | CAGR | Pire baisse | Ordres | Achats refusés | Backtest |
|---|---|---|---|---|---|---|---|
| 2015-01-01 → 2024-12-31 | Framework avant correctif | 0,468 | 14,217 % | 45,0 % | 5051 | 2098 | `d1b3fbf68553744d02178e220d5cd97d` |
| | Framework corrigé (`main_framework.py`) | 0,511 | 11,388 % | 25,8 % | 2261 | 0 | `ed4ddbc7d41d175ded7d87bc2f67f2b9` |
| | Framework corrigé, rééquilibrage aux seuls changements d'insights | 0,514 | 11,436 % | 25,7 % | 743 | 0 | `16b787c2052b7910cd3a39124624c45c` |
| | autonome (`main.py`) | 0,516 | 11,471 % | 25,8 % | 471 | — | `0037e172a9db4f2df5e400c71ce3add3` |
| 2025-01-01 → 2026-07-10 (hors échantillon) | Framework corrigé (`main_framework.py`) | 0,033 | 5,696 % | 12,6 % | 417 | 0 | `7eafc11c63cdaca93d1297d426360474` |
| | autonome (`main.py`) | 0,050 | 5,961 % | 12,6 % | 85 | — | `8393d375f5277864dbe2e8ad386bae2b` |

Le réglage expérimental `InsightWeightingPortfolioConstructionModel(lambda t: None)` divise les frais par 1,7. Les 743 ordres dépassent les 610 initialement attendus, notamment à cause des expirations. Le programme conserve le réglage quotidien. Sur les sept prédictions [fixées avant les backtests](https://github.com/jsboige/CoursIA/issues/20264#issuecomment-6215021287), cinq ont tenu : la prédiction sur l’arrêt est fausse telle qu’écrite, et celle sur l’ablation est fausse sur le nombre d’ordres. Comme pour les demi-séances, ce n’est pas un verdict : la stratégie reste archivée.

</details>

## Exécution et statut de l’archive

Depuis la racine du dépôt, après la [configuration de LEAN](../../GETTING-STARTED.md), lancez le programme autonome avec [sa configuration](config.json).

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/MomentumStrategy"
```

Pour comparer les exécutions, copiez `main_framework.py` sous le nom `main.py` à côté de `alpha_model.py` dans [le projet distinct](config_framework.json). Le courtage par défaut est celui d’IBKR sur compte marge, avec le barème de frais d’IBKR ; le paramètre `brokerage=none` laisse LEAN à son modèle par défaut. Depuis le dossier source, `python -m pytest tests/test_momentum_strategy_alpha_model.py -q` exerce les [tests du modèle](tests/test_momentum_strategy_alpha_model.py) avec des doublures de LEAN. Contre l’ancien alpha, 7 des 10 tests échouent.

<details>
<summary>Relire les huit essais historiques sur 2015–2024</summary>

Le [rapport du 21 avril 2026](ARCHIVE.md) conserve les essais locaux. Leur meilleur Sharpe proche de 0,48 décrit cette exploration. Les mesures QC ultérieures montrent pourquoi il serait imprudent d’y voir une limite théorique. Le projet reste [archivé](../../../../docs/qc/qc-strategies-status.md), reclassé hors du bucket Vivant.

Les valeurs du tableau viennent des exécutions LEAN locales consignées dans le rapport d’archivage et dans le commentaire de `main.py` ; le registre ne portait aucun run Cloud pour cette stratégie. Une version antérieure de ce README citait des fourchettes de Sharpe de 0,8 à 1,0 et de croissance de 11 à 14 % sur 2018-2023, avec un univers de vingt grandes capitalisations. Ces chiffres décrivent une autre stratégie, la sélection d’univers actions de [QC-Py-05-Universe-Selection-Python](../../Python/QC-Py-05-Universe-Selection-Python.ipynb) : aucun paramètre ni exécution de ce projet ne les porte, et le filtrage `num_coarse=500` / `num_fine=20` cité alors n’existe pas dans ce code.

Les risques documentés dans le rapport, section « Why Expansion Doesn't Improve » : plafond d’univers, onze ETF sectoriels fortement corrélés limitent la diversification ; alternatives de repli épuisées, TLT, le couple XLP et XLU et les espèces ont tous été testés ; sensibilité paramétrique, `top_n=2` maximise la grille mais surajuste, `top_n=4` est retenu pour sa robustesse ; arbitrage de l’ajustement de volatilité, qui pénalise les secteurs volatils XLE et XLF, souvent les plus forts en momentum absolu.

| Version | Sharpe | CAGR | MaxDD | Changement | Verdict |
|---------|--------|------|-------|------------|---------|
| v1.0 | 0.216 | 6.5 % | 29.9 % | Rotation mensuelle initiale | |
| v2.1 | 0.411 | 10.8 % | 30.1 % | Mois écarté et ajustement au risque | En hausse |
| v3.0 | 0.459 | 11.5 % | 30.0 % | Filtre double régime SMA200+SMA20 | En hausse |
| **v4.0** | **0.472** | **11.1 %** | **25.8 %** | + stop-loss -10 % | **Retenu** |
| v5.0 | 0.398 | — | — | Poids proportionnels | Écarté |
| v6.0 | 0.441 | — | — | Arrêt suiveur | Écarté |
| v6.1 | 0.460 | — | — | Repli sur TLT | Écarté |
| v6.2 | 0.395 | — | — | Cible de volatilité et filtre SMA50 | Écarté |

Les fonds d’un même marché peuvent évoluer ensemble. Le classement ajusté au risque pénalise les secteurs volatils, même en forte hausse. Un réglage retenu sur une seule grille, en particulier le nombre de secteurs, mérite donc d’être éprouvé sur une période distincte.

</details>

## Références

*Returns to Buying Winners and Selling Losers*, de Jegadeesh et Titman (1993), fournit le point de départ du classement relatif. Le commentaire de `main.py` cite aussi Faber (2007) et Asness (2013). [La rotation entre classes d’actifs](../AssetClassMomentum-QC/README.md) élargit l’univers et mesure directement les corrélations. [Retour aux projets](../README.md).
