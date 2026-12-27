# PCA-StatArbitrage

**Classe d'actifs :** Actions US (top 100 par volume en dollars)
**ID projet Cloud :** `33281920` (`1630-baseline-PCAStatArbitrage`, IBKR + aligné 2018-2025 ; `main.py` = canonique + paramétrage des dates uniquement)

## Description

Arbitrage statistique par PCA compatible QC Cloud utilisant la PCA de sklearn au lieu de numpy/scipy. Ajuste les composantes principales sur le panneau des log-prix d'un univers top 100 actions US, régresse chaque titre sur les facteurs PCA, et trade les z-scores résiduels comme signal contrarien de retour à la moyenne (long sur la queue z<-1.5, pondérations proportionnelles à la déviation du z, rotation mensuelle complète via `set_holdings(liquidate=True)`).

**Consolidé depuis PCA-StatArb** (version statsmodels, non compatible QC Cloud) et **ML-PCA-StatArb** (code identique avec commentaires supplémentaires).

## Comment exécuter

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage"`
**QC Cloud :** Déployé (voir ID projet Cloud ci-dessus). Le `main.py` commité ici est la copie canonique avec `set_brokerage_model(IBKR, MARGIN)` (frais réels) ; les dates 2015-2024 codées en dur sont celles par défaut de l'auteur.

## Métriques de backtest

| Métrique | Valeur | Fenêtre / frais |
|----------|--------|-----------------|
| Méthode | sklearn PCA + OLS résiduel mean-reversion | — |
| Rééquilibrage | Mensuel (rotation complète, `set_holdings liquidate=True`) | — |
| Univers | Top 100 actions US par volume en dollars | — |
| Sharpe | **0.205** | 2018-2025, IBKR frais réels (#1630-aligné) |
| CAGR | 6.76 % | 2018-2025, IBKR |
| MaxDD | 31.8 % | 2018-2025, IBKR |
| PSR | 1.4 % (probabilité que le vrai Sharpe dépasse 1, [lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)) | 2018-2025, IBKR |
| Sharpe (précédent) | 0.399 | 2015-2024, IBKR (fenêtre auteur) |
| Sharpe (contrôle sans frais) | 0.205 (byte-identical) | 2018-2025, sans brokerage |

**Caveat #1630 (vérifié 2026-06-23).** Le 0.40 du catalogue ne survit pas à l'alignement #1630 : 0.399 -> **0.205** (-49 %, PSR 1.4 %). Deux constats : **(a) la chute est un effet de FENÊTRE, pas de frais** — le 0.399 du README était déjà un chiffre IBKR, donc la dégradation vient de la montée en momentum Mag7 2024-25 de la fenêtre alignée, structurellement hostile à la mean-reversion PCA contrarienne (les noms résiduels oversold continuent de tomber, les gagnants continuent de gagner) ; **(b) la stratégie est IMMUNE aux frais** — un clone sans brokerage codé en dur de la logique identique (backtest `63fce57d`) retourne un 0.205 byte-identical, donc retirer le brokerage ne change rien à 3 décimales près. Ceci réfute la prédiction pré-run « rotation mensuelle complète => vulnérable aux frais » et étend la classe regime-3 near-immune du discriminateur #1630 (l'homogénéité des frais du panier actions US domine sur le turnover par événement ; cf EMA-Cross-Stocks IBKR 0.991 = no-brokerage 0.991). Analyse complète : `docs/qc/qc-comparative-backtests.md` finding #40 (See #1630).

## Variantes de recherche (issue #31791)

Le calcul des résidus, les extracteurs et l'allocation vivent dans `residuals.py`, importé par `main.py`. Ces variantes reprennent, en version réduite, les éléments du papier de Guijarro-Ordonez, Pelger et Zanotti, *Deep Learning Statistical Arbitrage* (arXiv:2106.04028). Avec les valeurs par défaut, l'algorithme passe les mêmes ordres que la version d'origine : les tests le vérifient, et le backtest par défaut redonne à chaque tranche 2 973 ordres et un Sharpe de 0,201.

| Paramètre QC | Valeurs | Rôle |
|---|---|---|
| `extractor` | `zscore` (défaut), `fourier`, `conv_transformer` | z-score d'origine, filtre de Fourier du papier, ou son transformer convolutionnel (tranche 3a, plus bas) |
| `fourier_window`, `fourier_keep` | 30, 3 | fenêtre du filtre et nombre de basses fréquences gardées |
| `signal_input` | `residuals` (défaut), `raw` | résidus d'ACP, ou log-prix bruts centrés (contraste du papier) |
| `permute_seed` | −1 (défaut, inactif), entier ≥ 0 | témoin négatif : ordre temporel de la fenêtre mélangé |
| `allocation` | `long` (défaut), `long_short`, `beta_neutral` | long seul ; neutre en dollars (jambes de 0,5) ; bêta face au panier équipondéré de l'univers annulé |
| `start_date`, `end_date` | `2015-01-01`, `2024-01-01` (défaut) | fenêtre du backtest, au format `AAAA-MM-JJ` ; une date mal formée ou une fenêtre vide arrête l'algorithme |

Backtests 2015-2024 (projet QC 40940629, compte IB sur marge, capital fictif de backtest, frais du courtier comptés) :

| Variante | Sharpe | CAGR | MaxDD |
|---|---|---|---|
| Long seul, z-score sur résidus (défaut) | 0,201 | 5,4 % | 31,9 % |
| Témoin permuté du défaut (5 graines) | moyenne 0,129, écart-type 0,146 | — | — |
| `long_short` | 0,190 | 5,1 % | 34,6 % |
| `beta_neutral` | 0,006 | 1,9 % | 29,3 % |
| `beta_neutral` + Fourier | −0,074 | 1,2 % | 30,5 % |
| `beta_neutral` + log-prix bruts | −0,017 | 1,4 % | 49,5 % |
| `beta_neutral` + Fourier sur log-prix bruts | 0,684 | 15,5 % | 23,3 % |
| Témoin permuté de `beta_neutral` (5 graines) | moyenne −0,266, écart-type 0,217 | — | — |
| Témoin permuté de Fourier sur bruts (5 graines) | moyenne −0,405, écart-type 0,176 | — | — |

**Lecture.** Une fois le bêta neutralisé, le z-score sur résidus tombe à un Sharpe de 0,006 : le 0,201 du long seul tenait donc pour l'essentiel à l'exposition au marché. La neutralité en dollars seule laisse le Sharpe presque inchangé (0,190). Une seule variante se détache : le filtre de Fourier sur log-prix bruts, à 0,684, qui était déjà la meilleure en long seul (0,377). Ce n'est pas encore un résultat : elle est retenue après coup parmi quatre configurations, sur une seule fenêtre, sans validation hors échantillon. Les témoins permutés des modes neutres sont négatifs (9 runs sur 10) au lieu de rester près de zéro ; tant que la cause n'est pas établie, une variante se juge contre zéro, pas contre son témoin.

### Hors échantillon, 2024-01-01 → 2026-12-01 (tranche 2c)

Le candidat a ensuite été confronté à 35 mois qu'aucun run n'avait vus. La grille et la règle de décision ont été publiées sur l'issue avant le premier backtest. Le candidat survivait si trois conditions tenaient ensemble : un Sharpe positif, supérieur au meilleur de ses cinq témoins permutés et supérieur au Fourier sur résidus.

| Variante | Sharpe | CAGR | MaxDD | Ordres |
|---|---|---|---|---|
| Long seul, z-score sur résidus (défaut) | 0,070 | 4,8 % | 36,8 % | 858 |
| `beta_neutral` | 0,030 | 5,7 % | 28,7 % | 1 773 |
| `beta_neutral` + Fourier | −0,394 | −1,5 % | 20,0 % | 1 842 |
| `beta_neutral` + Fourier sur log-prix bruts (le candidat) | **−0,475** | −15,2 % | 59,1 % | 1 281 |
| Témoin permuté du candidat (5 graines) | moyenne −0,303, écart-type 0,617 (de −1,069 à 0,564) | — | — | 291 à 463 |

**Lecture.** Le candidat n'est **pas confirmé** : les trois conditions échouent. Son Sharpe passe de 0,684 en échantillon à −0,475. Il reste sous le meilleur témoin (0,564) et sous le Fourier sur résidus (−0,394). Parmi ses cinq témoins, trois font mieux et deux font moins bien : il ne s'en distingue pas.

Une seule fenêtre ne départage pas les deux explications du 0,684 de 2015-2024 :

- il tenait au choix fait après coup sur cette fenêtre, le surapprentissage par sélection que la pré-inscription devait détecter ;
- le régime 2024-2026 est hostile à la stratégie.

Aucune des quatre variantes ne dépasse un Sharpe de 0,1 hors échantillon.

Trois limites :

- sur 35 mois, l'erreur type d'un Sharpe vaut environ 0,6, et les témoins s'étalent d'autant ;
- les témoins passent trois à quatre fois moins d'ordres que le candidat, ils ne contrôlent donc pas la rotation ;
- la pire baisse du candidat (59 %) va dans le sens du constat #1630 plus haut, une fenêtre 2024-2025 tirée par le momentum et hostile au retour à la moyenne, mais le mécanisme n'est pas mesuré ici.

### Transformer convolutionnel (tranche 3a)

`extractor=conv_transformer` remplace le z-score par l'extracteur du papier : une convolution causale à deux couches sur les résidus cumulés des 30 dernières séances, un transformer à une couche et 4 têtes, puis une couche d'allocation entraînée à maximiser un Sharpe. Le réseau apprend sur les 500 dernières séances, avec un objectif à 21 séances de détention, et se ré-entraîne tous les 6 mois. Il ne lit rien après la séance courante. Les poids sont neutres en dollars et d'exposition brute 1 ; `allocation` et `z_score_threshold` ne sont pas lus dans ce mode. La grille et la règle de décision ont été publiées sur l'issue avant le premier backtest : le signal est **présent à une graine** si le Sharpe de R1 est positif, supérieur à celui du même réseau sur log-prix bruts (R2) et supérieur à celui du même réseau sur résidus permutés (R3).

| Run | Variante | Sharpe | CAGR | MaxDD | Ordres |
|---|---|---|---|---|---|
| R0 | Long seul, z-score sur résidus (défaut, non-régression) | 0,201 | 5,4 % | 31,9 % | 2 973 |
| R1 | Transformer convolutionnel sur résidus | −0,184 | 1,2 % | 15,8 % | 13 119 |
| R2 | Idem, log-prix bruts (`signal_input=raw`) | −0,327 * | −1,1 % * | 21,1 % * | 12 356 * |
| R3 | Idem, résidus permutés (`permute_seed=0`) | −1,006 | −4,1 % | 39,0 % | 13 111 |

**Lecture.** Le signal n'est **pas établi** à cette graine : la première condition échoue, R1 finit avec un Sharpe de −0,184 (1,2 % par an). Il fait mieux que R2 (−0,327) et que R3 (−1,006), mais ces deux contrastes ne valent rien sans la première condition. Le témoin permuté est de nouveau négatif, comme ceux des modes neutres plus haut : le battre ne montre pas un signal. Sur la même fenêtre, le z-score neutre en dollars (`long_short`, 0,190) fait mieux que le réseau ; cette comparaison n'était pas pré-inscrite. Le réseau passe plus de quatre fois plus d'ordres que le défaut, frais du courtier comptés.

\* R2 s'est arrêté le 3 juillet 2023, pendant un ré-entraînement, sur la limite de QC de 10 minutes par pas de temps : ses chiffres couvrent janvier 2015 à juillet 2023. L'arrêt ne change pas le verdict, que la première condition tranche seule.

Cinq limites :

- une seule graine (`ct_seed=0`) : un écart entre R1, R2 et R3 peut tenir à l'initialisation du réseau ; la tranche 3b passe à 5 graines et au test de Diebold-Mariano ;
- un panel de 100 titres au lieu de 550, et une séance sur 5 dans l'échantillon d'entraînement (`ct_stride=5`), pour borner le temps d'entraînement sur QC ;
- une seule fenêtre, 2015-2024, sans période hors échantillon ;
- R1 est neutre en dollars : R0, long seul, n'est pas son comparateur, il ne sert qu'à vérifier que le chemin par défaut n'a pas bougé ;
- la limite de QC de 10 minutes par pas de temps borne chaque entraînement, et R2 l'a dépassée ; piste pour la tranche 3b : le déplacer dans `self.train(...)`, l'entraînement planifié de LEAN qu'utilise déjà `ML-Temporal-CNN`.

### Entraînement planifié et cinq graines (tranche 3b)

L'entraînement du réseau passe dans `self.train(...)`, l'entraînement planifié de LEAN. Il a lieu à 8 h (heure de New York) à chaque date de rééquilibrage, avant l'ordre de 9 h 31 ; il devait ainsi échapper à la limite de 10 minutes par pas de temps, ce que les résultats démentent en partie (plus bas). Le pas de temps de l'ordre ne fait plus que lire le dernier réseau entraîné. Trois effets sont à connaître, et ils interdisent de comparer les chiffres de la tranche 3a à ceux de cette tranche :

- avant l'ouverture, aucune cotation du jour n'est connue : l'entraînement lit toute la sélection du mois, et non les seuls titres cotés à l'heure de l'ordre ;
- si un entraînement est sauté (moins de 10 titres, historique trop court), le réseau précédent continue de servir ; tant qu'aucun réseau n'existe, aucun ordre n'est passé ;
- en mode permuté, l'entraînement et l'ordre tirent chacun leur permutation dans le même générateur.

**Pré-inscription**, publiée sur l'issue avant tout backtest de la tranche. La grille croise R1, R2 et R3 avec les graines `ct_seed` 0 à 4 ; le témoin R3 prend `permute_seed` égal à `ct_seed`. La fenêtre est 2015-2024, et les autres paramètres gardent leur valeur par défaut. R0 tourne une fois, pour la non-régression du chemin par défaut. Le signal est **établi** si les deux conditions tiennent :

1. le Sharpe de R1 est positif à au moins 4 graines sur 5 ;
2. le rendement quotidien moyen des 5 graines de R1 bat celui de R2, et celui de R3, au test de Diebold-Mariano unilatéral au seuil de 5 %.

Sinon, il est **non établi**. Pour le test, la perte d'un jour est le rendement quotidien changé de signe : le test compare donc des rendements moyens. Les rendements viennent de la courbe de capital de chaque backtest. Le calcul reprend le module `dm_test` de `ML-Training-Pipeline`, avec la correction de Harvey, Leybourne et Newbold et un retard de n^(1/3).

**Résultats (21/12/2026) : non établi.** 11 des 16 backtests ont tourné ; la grille s'est arrêtée sur une règle publiée sur l'issue avant les résultats qui l'ont déclenchée.

| Run | Graine | Fin | Sharpe (QC) | Sharpe sans taux sans risque | CAGR | MaxDD |
|---|---|---|---|---|---|---|
| R0 | — | 29/12/2023 | 0,201 | 0,331 | 5,3 % | 31,8 % |
| R1 | 0 | 29/12/2023 | −0,178 | 0,236 | 1,2 % | 16,3 % |
| R1 | 1 | 01/07/2022 * | −0,513 | −0,305 | −2,0 % | 18,5 % |
| R1 | 2 | 29/12/2023 | −0,325 | 0,019 | −0,1 % | 23,8 % |
| R1 | 3 | 01/07/2022 * | −0,334 | −0,115 | −1,0 % | 23,8 % |
| R1 | 4 | 29/12/2023 | −0,163 | 0,220 | 1,2 % | 18,5 % |
| R2 | 0 | 03/01/2023 * | −0,158 | 0,062 | 0,2 % | 21,2 % |
| R2 | 1 | 03/07/2023 * | −0,283 | −0,026 | −0,5 % | 20,3 % |
| R2 | 2 | 01/07/2022 * | −0,231 | −0,090 | −1,4 % | 26,5 % |
| R3 | 0 | 03/01/2023 * | −0,656 | −0,415 | −2,4 % | 21,4 % |
| R3 | 1 | 03/01/2023 * | −0,661 | −0,387 | −2,0 % | 17,8 % |

\* Run arrêté en erreur à cette date (voir plus bas). Le Sharpe de QC déduit un taux sans risque ; les trois colonnes suivantes sont calculées sur la courbe de capital quotidienne, jusqu'à la fin du run, d'où un léger écart avec le CAGR et le drawdown affichés par QC.

- **Condition 1, non tenue.** La pré-inscription ne disait pas quel Sharpe compte. Les deux lectures ont été posées sur l'issue avant les graines 2 à 4 de R1, et elles concluent pareil : le Sharpe de QC de R1 n'est positif à aucune graine, le Sharpe sans taux sans risque l'est à 3 graines sur 5 (0, 2 et 4). Il en fallait 4.
- **Condition 2, non tenue.** Sur la fenêtre commune à tous les runs, du 1er janvier 2015 au 1er juillet 2022, testée sur les points quotidiens de la courbe de capital, un par jour de semaine, jours fériés compris à rendement nul (n = 1957), la moyenne des 5 graines de R1 ne bat ni celle des 3 graines de R2 (p = 0,517), ni celle des 2 graines de R3 (p = 0,289). Sur les seules séances (n = 1888), les p-values sont 0,517 et 0,290. En Sharpe sans taux sans risque sur cette fenêtre, la moyenne de R1 fait −0,113 et celle de R2 −0,083.
- **Lecture.** L'écart entre graines de R1 (Sharpe sans taux sans risque de −0,305 à 0,236 selon la graine, sur des fenêtres inégales qui vont jusqu'à la fin propre de chaque run ; de −0,305 à 0,048 sur la fenêtre commune) dépasse de loin l'écart entre R1 et R2 : l'initialisation du réseau pèse plus que l'entrée qu'on lui donne, résidus ou log-prix bruts. Les trois graines positives de la condition 1 (0, 2 et 4) sont les trois runs complets. Le témoin permuté R3 a des Sharpe ponctuels plus bas, comme en 3a, mais sans différence significative au test de Diebold-Mariano (p = 0,289, 2 graines) ; le battre ne montre pas un signal. R0, long seul, garde le meilleur Sharpe, mais il n'est pas un comparateur de R1, qui est neutre en dollars.
- **Arrêt de la grille.** Après les graines 0 et 1, la condition 1 était déjà en doute. La règle publiée alors sur l'issue : terminer R1, laisser finir la graine 2 de R2 déjà lancée, et ne lancer les graines 2 à 4 de R2 et de R3 que si la condition 1 tenait encore en lecture sans taux sans risque. Elle est tombée avec la graine 3 de R1. Les graines 3 et 4 de R2 et 2 à 4 de R3 n'ont donc pas tourné : elles ne pouvaient plus changer le verdict, que la condition 1 tranche seule. C'est un écart au protocole, et c'est pourquoi la condition 2 compare 5 graines de R1 à 3 de R2 et 2 de R3.
- **Les arrêts en erreur.** Sept runs du réseau sur dix se sont arrêtés sur la limite de QC de 10 minutes par pas de temps, tous à 8 h un jour d'entraînement (1er juillet 2022, 3 janvier 2023 ou 3 juillet 2023), alors que le message d'erreur donne une minute pour le pas de temps lui-même. `self.train(...)` n'a donc pas levé la limite comme prévu. La documentation de QC borne le temps d'entraînement planifié par un seau percé de 120 minutes ; elle ne dit pas s'il est compté par backtest ou pour l'ensemble des backtests, ni s'il se remplit en temps simulé ou en temps d'horloge. Ces arrêts tardifs sont compatibles avec un seau épuisé, mais la cause n'est pas établie. Les runs concernés ne couvrent que la période qui précède leur arrêt, d'où le test sur la fenêtre commune.

## Fichiers

- `main.py` — Stratégie (sklearn PCA + OLS mean-reversion, consolidé depuis PCA-StatArb + ML-PCA-StatArb, brokerage IBKR).
- `residuals.py` — Résidus d'ACP, extracteurs (z-score, Fourier), contrôles (log-prix bruts, permutation) et allocation (long, neutre en dollars, neutre en bêta), fenêtre de backtest ; numpy, pandas et scikit-learn, importable hors LEAN (issue #31791).
- `conv_transformer.py` — Extracteur transformer convolutionnel du papier (CNN causal à 2 couches, transformer à une couche, objectif de Sharpe) ; numpy, pandas et PyTorch, importé par `main.py` dans ce seul mode (issue #31791, tranche 3a).
- `placebo.py` — Témoin à rotation cible constante (permutation des étiquettes de poids).
- `tests/` — Tests pytest de `residuals.py`, `placebo.py` et `conv_transformer.py` (95 tests ; ceux du transformer sont sautés sans PyTorch) : `python -m pytest MyIA.AI.Notebooks/QuantConnect/projects/PCA-StatArbitrage/tests` depuis la racine du dépôt.

## Références

- Avellaneda, M. & Lee, J.-H. (2010), *Statistical Arbitrage in the US Equities Market*. (Framework de mean-reversion résiduelle PCA.)
