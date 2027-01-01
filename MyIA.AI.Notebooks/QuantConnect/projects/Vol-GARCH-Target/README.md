# Vol-GARCH-Target

**Classe d'actifs :** Multi-actifs (Actions, Obligations, Matières premières)

**Cloud project ID :** `33245149` (voir `config.json`, local-id : `818573377`)

## Description

Stratégie de vol-targeting GARCH(1,1) sur six actifs (SPY, EFA, EEM, TLT, GLD, DBC). Chaque lundi, un actif au-dessus de sa moyenne à 200 jours (SMA200) reçoit le poids `min(10 % / volatilité annualisée prévue, 30 %)` ; en dessous, il sort du portefeuille (poids nul). Quand la somme des poids dépasse 1, ils sont divisés par cette somme. Le modèle GARCH est ré-estimé tous les 22 jours de bourse sur une fenêtre d'apprentissage de 500 jours.

**Ce que la règle fait en pratique (#34690).** Le plafond de 30 % s'applique dès que la volatilité prévue est sous 33,3 %, ce qui est presque toujours le cas de ces six ETF. Sur les nœuds QC, le plafond fixe 99,4 % des poids non nuls dans le backtest 2018-01 → 2025-01, et 97,5 % dans le backtest 2023-11 → 2026-07-28 (après l'alignement de la vraisemblance, #34782 ; 98,5 % et 97,0 % avant). Le portefeuille est alors un panier à poids égaux des actifs au-dessus de leur SMA200 : 30 % chacun jusqu'à trois actifs, 1/k au-delà. Ce sont donc le filtre de tendance et le plafond qui décident des poids, pas la prévision de variance : un témoin sans aucune prévision (mode `flat`) a des rendements journaliers corrélés à 0,998 et 0,999 avec ceux de la stratégie, selon la fenêtre (mesure #34690, avant l'alignement). La mesure est dans les sections « Ce que décide la prévision » et « Vraisemblance GARCH alignée ».

## Comment exécuter

### Lean CLI
```bash
lean backtest --algorithm Vol-GARCH-Target/main.py
```

### QC Cloud
Ouvrir le projet cloud (project-id : `33245149`), compiler et lancer un backtest.

### Paramètres de `main.py` (#21778, #34690)

Sans paramètre, `main.py` exécute la stratégie sur sa fenêtre codée (2018-01-01 → 2025-01-01). Trois paramètres de backtest servent à la mesurer, sans toucher à sa décision :

- `mode` : `strategy` (défaut), `spy` (SPY détenu), `6040` (SPY 60 %, BND 40 %), `rv21`, `flat`, `portfolio` ou `portfolio-rv21`. `rv21` est la stratégie elle-même, à une différence près : la variance prévue est celle des 21 derniers rendements journaliers, au lieu de la prévision GARCH. Les références `spy` et `6040` se rééquilibrent le premier jour de cotation de chaque mois, une minute après l'ouverture ; BND n'est abonné qu'en mode `6040` ;
- `start_date` et `end_date` (format `%Y%m%d`) : remplacent les bornes de la fenêtre.

Les trois derniers modes isolent ce que la prévision de variance décide (#34690) :

- `flat` : 30 % par actif au-dessus de sa SMA200, divisés par leur somme quand elle dépasse 1. Aucune prévision de variance. C'est le témoin du plafond ;
- `portfolio` : poids inverses à la volatilité prévue par GARCH parmi les actifs au-dessus de leur SMA200, puis un seul facteur `min(10 % / volatilité prévue du portefeuille, 1)`. La corrélation est celle des 500 derniers rendements journaliers. Pas de plafond par actif, pas d'emprunt : la somme des poids vaut ce facteur ;
- `portfolio-rv21` : la même règle, avec la variance des 21 dernières séances.

Chaque mode trace aussi `shadow` : la valeur du portefeuille à l'ouverture de chaque séance de SPY, répartie sur les séries e0 à e4 (contrat #18923). Hors `spy` et `6040`, chaque backtest écrit en fin de course une ligne de journal `mesure-34690` : nombre de lundis décidés, de poids non nuls, de poids au plafond, de lundis où la somme dépasse 1. Ces compteurs ne passent aucun ordre.

`seed_initial_prices` n'est armé qu'en modes `spy` et `6040`, comme dans les projets voisins, et il est sans effet ici. Dans tous les modes, `rebalance`, `_rebalance_reference` et `_trace` ne font rien tant que dure le préchauffage de 250 séances, qui donne un prix à chaque titre abonné. Le mode `strategy` garde ainsi le chemin du code d'origine, que le contrôle d'innocuité compare ordre par ordre.

## Métriques de backtest

| Méthode | Rebalance | Paramètres clés |
|---------|-----------|-----------------|
| Vol-targeting GARCH(1,1) | Hebdomadaire (lundi) | Vol target 10 %, plafond de 30 % par actif, tendance SMA200, fenêtre 500 jours, ré-estimation tous les 22 jours |

### Baseline alignée (2018-2025)

Vérifiée sur QC Cloud (projet 33245149, backtest `a0f7a5b59e878becd574612b85791d51`).

| Période | Sharpe | CAGR | MaxDD | PSR |
|---------|--------|------|-------|-----|
| 2018-2025 (alignée) | 0.325 | 6.97 % | 10.80 % | 14.9 % |

La force de la stratégie est le contrôle du risque, pas le rendement. Un MaxDD de 10.80 % est le plus serré des baselines dorsales à ce jour (cf GlobalMacro-Regime 22.8 %, HAR-RV-J-Kelly 37.1 %, Cloud-VolTargeting mono-actif 38.2 %) — ce sont le filtre de tendance SMA200 et le plafond de 30 % par actif qui contiennent les drawdowns : le témoin sans prévision de variance (mode `flat`, #34690) a un drawdown maximal de 10,9 %, contre 10,9 % pour la stratégie après l'alignement de la vraisemblance (#34782 ; 10,6 % avant). Le Sharpe de 0.325 est positif mais modeste, et le PSR de 14.9 % rend peu probable un vrai Sharpe supérieur à 1 ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Notablement, elle bat Cloud-VolTargeting (mono-actif SPY, vol réalisée, clamp 150 %) à la fois sur le Sharpe (0.325 vs 0.207) et le MaxDD (10.8 % vs 38.2 %). Cet écart ne s'attribue pas à la prévision GARCH : le témoin `flat` s'en passe, sans écart de Sharpe établi avec la stratégie (#34690). Restent la diversification sur six actifs, le filtre de tendance et l'absence de levier, que cette comparaison ne sépare pas. Promue Tier 4 (Untested) vers Tier 2 (Historique). Voir le doc comparative-backtests pour la table cross-strategy.

## Mesure contre des références détenues (#21778)

`main.py` est mesuré contre deux références détenues, avec les paramètres décrits plus haut : SPY détenu et le 60/40 (SPY 60 %, BND 40 %). Le protocole est écrit dans #21778 avant le premier backtest. Chaque backtest tourne sur les nœuds QC. Les tests viennent de `Paradox46Benchmarks/significance.py`, à taux sans risque nul : écart de Sharpe de Ledoit-Wolf, bootstrap stationnaire et écart de moyennes de Newey-West.

- **Verdict.** Il compare la stratégie à SPY détenu et au 60/40, avec une correction de Holm sur six p-valeurs. `BEATS` exige un écart de Sharpe positif et une p de Holm (Ledoit-Wolf) inférieure à 0,05 contre les deux références. `NO BEATS` signifie un Sharpe inférieur à celui de SPY détenu. Tous les autres cas sont `INCONCLUSIVE`.
- **Diagnostic.** `rv21` passe dans une exécution séparée, avec Holm sur trois p-valeurs. Il demande si la prévision GARCH apporte quelque chose par rapport à une volatilité réalisée sur 21 séances, toutes choses égales par ailleurs, et ne change pas le verdict. La mesure #34690 a montré depuis que cette comparaison ne peut pas répondre à la question : dans les deux modes, le plafond de 30 % fixe presque tous les poids, quelle que soit la variance prévue (section « Ce que décide la prévision »).

**Contrôle d'innocuité : tenu.** En mode `strategy`, sur la fenêtre codée, le code instrumenté reproduit le backtest du `main.py` d'origine : 825 ordres sur 825 identiques (date, symbole, quantité) et 27 statistiques QC sur 27. Tous les ordres sont remplis, aucun n'est refusé. Le compte est déclaré sur marge ; les poids visés somment au plus à 100 %, sans emprunt voulu. Tous sont créés à 10:00, heure de New York, 30 minutes après l'ouverture.

**Fenêtres.** La stratégie n'investit qu'après avoir accumulé 500 rendements, alors que son préchauffage n'en fournit qu'environ 250.

- **Fenêtre codée.** Son premier ordre date du 2018-12-31. Elle passe donc toute l'année 2018 en liquidités, quand SPY détenu y perd 6,0 % et le 60/40 3,4 % (mesurés sur les traces). Cette année est comprise dans la mesure : elle épargne à la stratégie la baisse de 2018, et elle compte aussi des séances à rendement nul dans son Sharpe.
- **Après la fenêtre codée.** Les backtests partent du 2023-11-01, et le premier ordre de la stratégie tombe le 2024-11-04. Les traces des quatre modes sont coupées à la première séance de 2025, pour une mesure sur des portefeuilles déjà investis. La fenêtre s'arrête au 2026-07-23 : les nœuds QC ont coupé le backtest demandé jusqu'au 2026-10-21, et la fin a été lue sur la trace.

Sharpe annualisé de la trace `shadow`, taux sans risque nul. L'écart est celui de la stratégie moins la référence.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW, p Holm) | 60/40 (écart, p LW, p Holm) | Verdict |
|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | 1761 | 0,809 | 0,758 (+0,050 ; 0,894 ; 1,0) | 0,751 (+0,058 ; 0,880 ; 1,0) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | 1,580 | 1,047 (+0,533 ; 0,412 ; 1,0) | 1,164 (+0,416 ; 0,509 ; 1,0) | `INCONCLUSIVE` |

Diagnostic contre `rv21`, même convention.

| Fenêtre | Stratégie | `rv21` | Corrélation journalière | Écart | p LW | p Holm (3 tests) |
|---|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | 0,809 | 0,787 | 0,998 | +0,021 | 0,339 | 0,678 |
| 2025-01-02 → 2026-07-23 | 1,580 | 1,666 | 0,999 | −0,086 | 0,021 | 0,059 |

Les trois p brutes du diagnostic (Ledoit-Wolf, bootstrap, écart moyen) valent 0,339, 0,215 et 0,641 sur la fenêtre codée, puis 0,021, 0,051 et 0,020 après elle. Holm les range par ordre croissant, multiplie la plus petite par 3, la suivante par 2 et la dernière par 1, puis reporte à chaque rang le maximum déjà atteint. Sur la fenêtre codée, la p de Ledoit-Wolf est au deuxième rang : 2 × 0,339 = 0,678 dépasse 3 × 0,215 = 0,645. Après elle, la plus petite est celle de l'écart moyen (0,0198) : 3 × 0,0198 = 0,059, et ce maximum s'impose aussi à la p de Ledoit-Wolf, dont le produit seul vaudrait 2 × 0,0207 = 0,041.

Volatilité annualisée, rendement annualisé et drawdown maximal des mêmes traces :

| Mode | Fenêtre | Volatilité | Rendement annualisé | Drawdown max |
|---|---|---|---|---|
| stratégie | 2018-2024 | 8,9 % | 7,0 % | 10,8 % |
| SPY détenu | 2018-2024 | 19,4 % | 13,7 % | 33,7 % |
| 60/40 | 2018-2024 | 12,1 % | 8,7 % | 21,7 % |
| `rv21` | 2018-2024 | 9,0 % | 6,9 % | 11,0 % |
| stratégie | 2025-01 → 2026-07-23 | 11,7 % | 19,5 % | 10,3 % |
| SPY détenu | 2025-01 → 2026-07-23 | 17,6 % | 18,3 % | 18,7 % |
| 60/40 | 2025-01 → 2026-07-23 | 10,8 % | 12,8 % | 11,2 % |
| `rv21` | 2025-01 → 2026-07-23 | 11,8 % | 20,9 % | 10,3 % |

Statistiques QC des mêmes backtests. Le Sharpe QC déduit un taux sans risque, celui de la trace non : les deux tableaux ne se comparent pas colonne à colonne. Pour la seconde fenêtre, les statistiques QC portent sur tout le backtest, du 2023-11-01 au 2026-07-23, donc sur l'année passée en liquidités par la stratégie et `rv21`.

| Mode | Backtest | Sharpe QC | CAGR | Drawdown max | Ordres |
|---|---|---|---|---|---|
| stratégie | 2018-2024 | 0,329 | 6,98 % | 10,8 % | 825 |
| SPY détenu | 2018-2024 | 0,496 | 13,58 % | 33,7 % | 3 |
| 60/40 | 2018-2024 | 0,378 | 8,66 % | 21,7 % | 147 |
| `rv21` | 2018-2024 | 0,316 | 6,87 % | 11,0 % | 817 |
| stratégie | 2023-11 → 2026-07-23 | 0,238 | 9,06 % | 10,3 % | 291 |
| SPY détenu | 2023-11 → 2026-07-23 | 0,965 | 24,13 % | 18,7 % | 2 |
| 60/40 | 2023-11 → 2026-07-23 | 0,845 | 16,52 % | 11,2 % | 56 |
| `rv21` | 2023-11 → 2026-07-23 | 0,299 | 9,77 % | 10,3 % | 274 |

**Lecture.** Sur la fenêtre codée, la stratégie rend environ deux fois moins que SPY détenu (7,0 % contre 13,7 % par an), avec une volatilité deux fois plus faible et un drawdown trois fois plus faible. Par unité de risque, à taux nul, elle fait jeu égal avec SPY détenu et le 60/40 ; aucun écart n'est mesurable, et l'année 2018 passée en liquidités pèse dans les deux sens. Après la fenêtre codée, la stratégie rend autant que SPY détenu avec deux tiers de sa volatilité ; ses écarts de Sharpe sont larges en point, mais 389 séances ne suffisent pas à les distinguer de zéro.

**La prévision GARCH n'apporte rien de mesurable.** Sur les deux fenêtres, la stratégie et `rv21` ont des rendements journaliers corrélés à 0,998 ou plus. Sur la fenêtre codée, GARCH fait mieux en point, sans écart significatif. Après elle, c'est la volatilité réalisée sur 21 séances qui fait mieux : l'écart de Sharpe est significatif sans correction (p = 0,021), et à la limite après Holm (0,059). Le bootstrap place son intervalle à 95 % entièrement sous zéro. Cet écart venait en partie de la récursion de la prévision GARCH, décrite plus bas : une fois celle-ci corrigée, il se réduit de moitié et n'est plus significatif (p de Ledoit-Wolf 0,160, p de Holm 0,479, intervalle bootstrap contenant zéro ; section « Significativité de la version corrigée »). Cette corrélation ne dit rien de la qualité des deux prévisions. Sur le code corrigé par #21782, 97,0 à 98,5 % des poids non nuls de la stratégie et 93,8 à 98,5 % de ceux de `rv21` sont au plafond de 30 %, donc indépendants de la variance prévue (#34690, section « Ce que décide la prévision ») ; pour la stratégie, la part passe à 97,5 et 99,4 % après l'alignement de la vraisemblance (#34782). Cette part n'a pas été mesurée sur le code d'avant la correction.

**La convention de Sharpe change le classement.** Sous la convention QC, la stratégie reste derrière SPY détenu (0,329 contre 0,496) ; à taux nul, elle le dépasse en point (0,809 contre 0,758). La stratégie est deux fois moins volatile (8,9 % contre 19,4 % par an sur les traces) : la même déduction du taux sans risque pèse environ deux fois plus sur son Sharpe. La prédiction écrite dans #21778 plaçait la stratégie sous SPY détenu à taux nul ; la mesure l'a réfutée. Les autres prédictions tiennent : contrôle tenu, verdict `INCONCLUSIVE`, corrélation avec `rv21` au-dessus de 0,9.

**Écart avec la baseline ci-dessus.** Le backtest de contrôle donne un Sharpe QC de 0,329 et un PSR de 1,5 %, là où la baseline publie 0,325 et 14,9 % pour le même code et la même fenêtre. Le Sharpe, le CAGR et le drawdown concordent, pas le PSR. Le PSR de 14,9 % n'est pas reproduit. LEAN soustrait le taux sans risque dans le PSR depuis juillet 2026 : cela peut expliquer une partie de l'écart, non vérifié ici.

**Propriétés du code, gardées telles quelles dans cette mesure.** Les deux défauts ci-dessous sont ceux du code que #21778 a mesuré ; ils sont corrigés depuis #21782, et la correction est mesurée dans la section suivante.

- **Récursion GARCH.** Entre deux ré-estimations, `_garch_forecast` met à jour la variance conditionnelle avec le seul dernier rendement, puis la prévision applique ce même rendement une seconde fois. Le rendement de la veille du rééquilibrage compte donc deux fois, et ceux des quatre séances précédentes ne comptent pas.
- **Rendement journalier.** Il est calculé dans `on_data` à partir de `self.history(sym, 2, Resolution.DAILY)`. Cette mesure n'a pas vérifié si l'avant-dernière barre de cette requête est la veille de la barre courante. Un éventuel décalage toucherait `strategy` et `rv21` de la même façon.

## Correction de la récursion GARCH (#21782)

Les deux propriétés ci-dessus sont corrigées ; la correction est mesurée sur les mêmes fenêtres et contre les mêmes références.

- **Récursion.** `cond_var` tient désormais la prévision du prochain rendement non observé. Entre deux ré-estimations, la variance avance d'un pas par rendement reçu depuis le dernier appel — les compteurs absolus `return_count` / `folded_count` portent cette position, la fenêtre glissante du `deque` ne permettant pas d'indexer un rendement de façon stable — et la prévision n'est appliquée qu'une fois.
- **Rendement journalier.** `_daily_log_return` aligne la paire de clôtures sur `bar.end_time` (un historique LEAN inclut ou non la séance courante selon l'heure de l'appel), et écarte une paire non finie, non positive, ou séparée de plus de quatre jours calendaires. Sur 2023-11 → 2026-07-23, le filtre calendaire a écarté 24 rendements en 129 rééquilibrages sans changer une seule statistique publiée ci-dessous, et les garde-fous de finitude n'ont rien écarté : cette partie est une robustesse, pas un correctif de performance.

### Ce que la correction change

Backtests QC Cloud, mêmes paramètres que #21778 (projet 38215259, copie instrumentée).

| Fenêtre | Version | Ordres | Sharpe QC | CAGR | Drawdown max |
|---|---|---|---|---|---|
| 2018-01 → 2025-01 | #21781 (publiée) | 825 | 0,329 | 6,977 % | 10,80 % |
| 2018-01 → 2025-01 | corrigée | 831 | 0,325 | 6,939 % | 10,60 % |
| 2023-11 → 2026-07-23 | #21781 (publiée) | 291 | 0,238 | 9,057 % | 10,30 % |
| 2023-11 → 2026-07-23 | corrigée | 276 | 0,269 | 9,418 % | 10,30 % |
| 2023-11 → 2026-07-23 | `rv21` | 274 | 0,299 | 9,766 % | 10,30 % |

Sharpe annualisé à taux nul, sur les traces `shadow` coupées à la première séance de 2025, soit 388 séances du 2025-01-02 au 2026-07-23 :

| Version | Sharpe à taux nul | Rendement annualisé | Volatilité | Corrélation à `rv21` |
|---|---|---|---|---|
| #21781 (publiée) | 1,575 | 19,4 % | 11,8 % | 0,999 |
| corrigée | 1,617 | 20,1 % | 11,8 % | 0,999 |
| `rv21` | 1,661 | 20,8 % | 11,8 % | — |

La ligne #21781 reproduit le 1,580 publié et la ligne `rv21` le 1,666 publié, aux arrondis et à la convention de découpe près.

**Prédiction et verdict.** La prédiction écrite avant la mesure annonçait moins de 5 % d'écart sur le nombre d'ordres, un mouvement de Sharpe inférieur à ±0,05, et un `rv21` qui garde l'avantage en voyant l'écart se réduire sans changer de signe. Il en va ainsi, sauf sur le premier point, dépassé de peu : 291 → 276 ordres, soit −5,2 % sur la seconde fenêtre, et +0,7 % sur la fenêtre codée. Le Sharpe à taux nul gagne 0,042, l'écart à `rv21` passe de 0,086 à 0,044 sans changer de signe : la correction rapproche GARCH de la volatilité réalisée, elle ne le fait pas passer devant.

### Significativité de la version corrigée

Les tests du protocole #21778 sont rejoués sur le `main.py` corrigé, avec le même instrument (`Paradox46Benchmarks/significance.py`, taux sans risque nul) et les mêmes séances que #21781 : 1761 sur la fenêtre codée, 389 du 2025-01-02 au 2026-07-23 après elle. Huit backtests QC Cloud (quatre modes, deux fenêtres), lus à `completed: true`. La prédiction a été écrite sur #21782 avant le premier backtest.

**Les références n'ont pas bougé.** Les traces `spy` et `6040` reproduisent celles de #21781 à l'identique sur les deux fenêtres (écart relatif maximal nul). Seul le code corrigé par #22013 diffère entre les deux mesures, et les modes `spy` et `6040` n'y passent pas.

**Verdict.** Il reste `INCONCLUSIVE` sur les deux fenêtres. Les six p de Holm valent 1,0 sur chacune.

| Fenêtre | Séances | Stratégie | SPY détenu (écart, p LW) | 60/40 (écart, p LW) | Verdict |
|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | 1761 | 0,803 | 0,758 (+0,045 ; 0,905) | 0,751 (+0,053 ; 0,890) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | 389 | 1,622 | 1,047 (+0,575 ; 0,371) | 1,164 (+0,459 ; 0,462) | `INCONCLUSIVE` |

**Diagnostic contre `rv21`.** L'écart significatif d'avant la correction disparaît.

| Fenêtre | Version | Stratégie | `rv21` | Corrélation | Écart | p LW | IC 95 % bootstrap | p Holm (3 tests) |
|---|---|---|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | #21781 | 0,809 | 0,787 | 0,998 | +0,021 | 0,339 | — | 0,678 |
| 2018-01-02 → 2024-12-31 | corrigée | 0,803 | 0,783 | 0,998 | +0,020 | 0,299 | [−0,010 ; +0,052] | 0,598 |
| 2025-01-02 → 2026-07-23 | #21781 | 1,580 | 1,666 | 0,999 | −0,086 | 0,021 | sous zéro | 0,059 |
| 2025-01-02 → 2026-07-23 | corrigée | 1,622 | 1,666 | 0,999 | −0,044 | 0,160 | [−0,120 ; +0,033] | 0,479 |

Après la fenêtre codée, les trois p brutes (Ledoit-Wolf, écart moyen, bootstrap) valent 0,160, 0,176 et 0,288. Holm multiplie la plus petite par 3, ce qui donne 0,479 ; ce maximum s'impose aux deux autres. Sur la fenêtre codée, les p brutes valent 0,299, 0,573 et 0,189, et les p de Holm 0,598, 0,598 et 0,567.

**Ce que la correction touche.** Sur la seconde fenêtre, la trace `rv21` est identique à celle de #21781 : la correction n'y déplace que la stratégie. Sur la fenêtre codée, elle déplace aussi `rv21`, dont le Sharpe à taux nul passe de 0,787 à 0,783 : le calcul du rendement journalier (`_daily_log_return`) est commun aux deux modes, et 1510 des 1761 séances diffèrent, d'au plus 0,8 % ; son backtest passe de 817 à 824 ordres. Le diagnostic de la fenêtre codée compare donc deux séries modifiées, celui de la seconde fenêtre une série modifiée à une série inchangée.

**Prédiction et mesure.** Les quatre points écrits avant la mesure tiennent. Après la fenêtre codée, la p de Ledoit-Wolf passe au-dessus de 0,05 et la p de Holm au-dessus de 0,10, l'intervalle bootstrap contient zéro et la corrélation reste au-dessus de 0,99. Sur la fenêtre codée, l'écart garde son signe et sa p de Holm dépasse 0,5. Le verdict reste `INCONCLUSIVE`, et les références ne bougent pas. Le déplacement de `rv21` sur la fenêtre codée n'était pas prédit.

**Lecture.** L'avantage de `rv21` sur la seconde fenêtre tenait en partie au défaut de récursion. Une fois celle-ci corrigée, la prévision GARCH et la volatilité réalisée sur 21 séances ne se distinguent plus, sur aucune des deux fenêtres : le diagnostic ne permet pas de dire que la prévision GARCH apporte quelque chose, ni qu'elle coûte quelque chose. La mesure #34690 en donne la raison : dans les deux modes, presque tous les poids sont au plafond de 30 %, et les deux prévisions rendent alors le même portefeuille. Ce diagnostic ne compare donc pas deux prévisions ; la section suivante le remplace par un témoin sans prévision (`flat`) et par une règle où la prévision décide des poids (`portfolio`).

**Statistiques QC des huit backtests.** Les nœuds QC coupent un backtest 90 jours avant la date du jour. Les backtests de la seconde fenêtre s'arrêtent donc au 2026-07-28, trois séances plus tard que ceux de #22013 (2026-07-23). Leurs statistiques QC portent sur ces trois séances de plus et ne se comparent pas à celles du tableau précédent. Les traces, elles, sont coupées au 2026-07-23 dans les deux mesures. Sur la fenêtre codée, la stratégie reproduit exactement la ligne « corrigée » du tableau précédent.

| Mode | Backtest | Sharpe QC | CAGR | Drawdown max | Ordres |
|---|---|---|---|---|---|
| stratégie | 2018-01 → 2025-01 | 0,325 | 6,94 % | 10,6 % | 831 |
| SPY détenu | 2018-01 → 2025-01 | 0,496 | 13,58 % | 33,7 % | 3 |
| 60/40 | 2018-01 → 2025-01 | 0,378 | 8,66 % | 21,7 % | 147 |
| `rv21` | 2018-01 → 2025-01 | 0,312 | 6,83 % | 11,1 % | 824 |
| stratégie | 2023-11 → 2026-07-28 | 0,195 | 8,57 % | 10,3 % | 280 |
| SPY détenu | 2023-11 → 2026-07-28 | 0,969 | 24,15 % | 18,7 % | 2 |
| 60/40 | 2023-11 → 2026-07-28 | 0,855 | 16,61 % | 11,2 % | 56 |
| `rv21` | 2023-11 → 2026-07-28 | 0,225 | 8,91 % | 10,3 % | 276 |

Sur la seconde fenêtre, le Sharpe QC de la stratégie passe de 0,269 à 0,195 avec ces trois séances, qui lui font perdre 1,6 %. Avec un taux sans risque déduit et une volatilité d'environ 11 %, un écart de CAGR de 0,85 point suffit à le déplacer de 0,07. Ce chiffre tient à la date de fin du backtest, pas à un écart de performance de la stratégie.

## Ce que décide la prévision : plafond, témoin `flat` et règle `portfolio` (#34690)

**Alignement postérieur.** Les chiffres de cette section ont été mesurés sur le code d'avant l'alignement de la vraisemblance GARCH (#34782). Ce qui bouge pour `strategy` et `portfolio` est mesuré dans la section « Vraisemblance GARCH alignée » ; `rv21`, `flat` et `portfolio-rv21` n'appellent pas l'estimation et ne bougent pas.

La règle de `main.py` donne à chaque actif retenu le poids `min(10 % / volatilité prévue, 30 %)`. Cette section répond à deux questions : combien de poids le plafond de 30 % fixe-t-il à la place de la prévision, et que devient le portefeuille quand la prévision décide vraiment des poids ?

**Protocole.** Il est écrit dans #34690 avant le premier backtest. Ses prédictions suivent une pré-mesure locale, faite sur des clôtures publiques, hors nœuds QC et sans simuler de rendement de portefeuille : elles ne sont donc pas aveugles sur les poids (part au plafond, facteur, exposition), seulement sur les performances. Les tests sont ceux de #21778 (`Paradox46Benchmarks/significance.py`, taux sans risque nul), sur les mêmes séances : 1761 sur la fenêtre codée, 389 du 2025-01-02 au 2026-07-23 après elle. Tous les backtests tournent sur les nœuds QC le même jour (2026-12-25, projet 41647186) et sont lus à `completed: true` : quatre avec le `main.py` d'avant cette mesure (modes `strategy` et `rv21`), quatorze avec le `main.py` actuel (sept modes, une seule compilation), et quatre hors protocole, qui rejouent le `main.py` mesuré par #21782.

### Contrôles

**`strategy` et `rv21` rendent ce qu'ils rendaient.** Dans les deux modes et sur les deux backtests, le `main.py` actuel passe les mêmes ordres que celui d'avant : même horodatage, même symbole, même quantité, au même rang. Les 20 statistiques QC relevées sont identiques, et la valeur du portefeuille est la même à chaque séance tracée. Le protocole demandait le nombre d'ordres et la valeur ; la comparaison ordre par ordre s'y ajoute.

| Backtest | Mode | Ordres avant | Ordres après | Identiques au même rang | Statistiques QC identiques | Séances tracées | Écart absolu max de la valeur |
|---|---|---|---|---|---|---|---|
| 2018-01 → 2025-01 | `strategy` | 825 | 825 | 825 | 20 sur 20 | 1761 | 0,00 |
| 2018-01 → 2025-01 | `rv21` | 821 | 821 | 821 | 20 sur 20 | 1761 | 0,00 |
| 2023-11 → 2026-07-28 | `strategy` | 275 | 275 | 275 | 20 sur 20 | 685 | 0,00 |
| 2023-11 → 2026-07-28 | `rv21` | 275 | 275 | 275 | 20 sur 20 | 685 | 0,00 |

Le premier ordre date du 2019-01-07 dans le premier backtest et du 2024-11-04 dans le second.

**Les chiffres de cette section ne sont pas ceux de #21782.** Le `main.py` d'avant cette mesure passe aujourd'hui 825 ordres sur la fenêtre codée, là où #21782 en publiait 831. Pour savoir d'où vient l'écart, le fichier mesuré par #21782 a été rejoué tel quel : même empreinte SHA-256 que dans ses backtests d'alors, mêmes paramètres.

| Backtest | Mode | Ordres publiés par #21782 | Même fichier, rejoué aujourd'hui | `main.py` d'avant cette mesure, aujourd'hui | Écart relatif max à la trace de #21782 |
|---|---|---|---|---|---|
| 2018-01 → 2025-01 | `strategy` | 831 | 825 | 825 | 0,035 % |
| 2018-01 → 2025-01 | `rv21` | 824 | 821 | 821 | 0,078 % |
| 2023-11 → 2026-07-28 | `strategy` | 280 | 275 | 275 | 0,039 % |
| 2023-11 → 2026-07-28 | `rv21` | 276 | 275 | 275 | 0,032 % |

Le même fichier ne rend plus le même backtest. L'écart vient donc de ce que les nœuds QC rendent aujourd'hui, pas du code du dépôt. Les deux correctifs fusionnés entre-temps (#23219, #23505) ne changent rien à ces quatre backtests : les deux fichiers passent aujourd'hui les mêmes ordres, un à un, et rendent la même valeur de portefeuille à chaque séance tracée. Les références bougent du même ordre. Sur la fenêtre codée, SPY détenu passe de 3 à 2 ordres et le 60/40 de 147 à 144 ; dans le second backtest, SPY détenu garde ses 2 ordres et le 60/40 passe de 56 à 52. Leurs traces s'écartent de celles de #21782 d'au plus 0,098 %. Le code qu'elles exécutent (`_rebalance_reference`, `_trace`) est pourtant le même dans les trois fichiers ; elles n'ont pas été rejouées avec l'ancien fichier.

**Ce qui a changé : les prix ajustés.** Un backtest QC garde le prix d'exécution de chacun de ses ordres, et tous les ordres relus ici déclarent des prix ajustés. Les ordres des backtests de #21782 (créés le 2026-10-26) et ceux d'aujourd'hui ont été comparés à séance et fonds identiques, pour la stratégie et les deux références, sur les deux backtests. Le tableau donne, par fonds, le rapport du prix d'aujourd'hui au prix d'alors.

| Fonds | Séances comparées | Première | Dernière | Rapport le plus bas | Rapport le plus haut | Baisse des prix ajustés |
|---|---|---|---|---|---|---|
| GLD | 200 | 2019-01-07 | 2026-06-08 | 1,000000 | 1,000000 | 0,00 % |
| SPY | 227 | 2018-01-02 | 2026-07-27 | 0,996745 | 0,996797 | 0,32 % |
| EFA | 186 | 2019-03-04 | 2026-07-27 | 0,993843 | 0,993843 | 0,62 % |
| BND | 94 | 2018-01-02 | 2026-07-01 | 0,989188 | 0,989188 | 1,08 % |
| TLT | 160 | 2019-01-07 | 2026-07-06 | 0,987824 | 0,987825 | 1,22 % |
| EEM | 175 | 2019-01-28 | 2026-07-27 | 0,986154 | 0,986154 | 1,38 % |
| DBC | 164 | 2019-04-15 | 2026-07-27 | 0,970370 | 0,970370 | 2,96 % |

Le rapport d'un fonds est le même à toutes ses séances comparées, de 2018 à 2026 : à la sixième décimale près pour six fonds, à 0,005 % près pour SPY. Une même séance lue dans deux backtests différents rend le même rapport. GLD ne verse aucune distribution : il sert de témoin. Son rapport attendu, 1,000000, a été écrit avant la lecture des ordres de la stratégie, les seuls où il figure, et il tient sur ses 200 séances. La même note annonçait un rapport constant et inférieur à 1 pour TLT, EFA et EEM, sans rien prédire pour DBC. L'historique de chaque fonds qui distribue a donc été multiplié par un facteur constant entre les deux dates de mesure. C'est ce que fait un ajustement rétroactif : à chaque détachement, tous les prix antérieurs du fonds sont réduits dans la même proportion.

**Chaque facteur se recalcule depuis le calendrier public des distributions.** À un détachement, l'ajustement rétroactif multiplie tous les prix antérieurs du fonds par (clôture de la veille − distribution) / clôture de la veille. Le tableau applique cette formule aux détachements tombés entre les deux lancements, du 2026-10-27 au 2026-12-25. Les montants viennent des données S&P Global Market Intelligence affichées par stockanalysis.com, les clôtures non ajustées de Yahoo Finance ; les deux ont été lus le 2026-12-25 et aucun ne passe par QC.

| Fonds | Détachements entre les deux lancements (date : montant par part) | Facteur calculé | Rapport mesuré (médiane) | Écart |
|---|---|---|---|---|
| GLD | aucun | 1,000000 | 1,000000 | 0,000000 |
| SPY | 2026-12-18 : 2,33653 | 0,996751 | 0,996751 | 0,000000 |
| EFA | 2026-12-15 : 0,60051 | 0,993843 | 0,993843 | 0,000000 |
| BND | 2026-11-02 : 0,2568 ; 2026-12-01 : 0,25434 ; 2026-12-17 : 0,264 | 0,989188 | 0,989188 | 0,000000 |
| TLT | 2026-11-02 : 0,34318 ; 2026-12-01 : 0,32528 ; 2026-12-18 : 0,32564 | 0,987825 | 0,987825 | 0,000000 |
| EEM | 2026-12-15 : 0,78172 | 0,986154 | 0,986154 | 0,000000 |
| DBC | 2026-12-21 : 0,8643 | 0,970370 | 0,970370 | 0,000000 |

Les sept facteurs calculés tombent sur les rapports mesurés à la sixième décimale : le plus grand écart est de 0,00000006, pour dix détachements. GLD n'a aucun détachement et son facteur calculé vaut 1 : le témoin tient dans les deux sens. Pour SPY, le facteur calculé est celui de toutes les séances depuis 2022 ; avant, le rapport mesuré s'en écarte d'au plus 0,000046, ce qui n'est pas expliqué. Un contrôle inverse, ajouté à la seconde passe, échoue comme attendu : compter en plus le dernier détachement d'avant le 2026-10-27 (SPY du 2026-09-18, BND et TLT du 2026-10-01) écarte le facteur de 0,0025 à 0,0040, soit 12 à 20 fois la tolérance de 0,0002 fixée avant le premier calcul. Les prix lus par #21782 portaient donc déjà les distributions de septembre et de début octobre, et pas encore celles de novembre et de décembre.

Ce rapprochement a demandé deux passes, et la première a échoué pour deux fonds. Avec Yahoo Finance comme seule source, cinq fonds sur sept tombaient dans la tolérance (écart d'au plus 0,000005) ; BND et DBC en sortaient, de 0,0037 et de 0,0296. Yahoo ne portait pas, le 2026-12-25, le détachement de BND du 2026-12-17 ni celui de DBC du 2026-12-21, alors qu'il en liste un à la même période chaque année de 2022 à 2025. La seconde source les porte, et ses montants vont jusqu'à cinq décimales, contre trois. Une source de distributions peut donc avoir quelques jours de retard : en croiser deux avant de conclure qu'un facteur ne s'explique pas.

Un facteur constant ne change ni les rendements d'un fonds ni la position de son cours par rapport à sa moyenne mobile. La volatilité prévue, le filtre de tendance et les poids visés n'en dépendent donc pas ; c'est une déduction de la règle de `main.py`, les journaux de #21782 ne portant pas les poids. Ce qui change, c'est le nombre entier de titres que le moteur achète pour un même poids visé. Le premier ordre de SPY détenu le montre sur la fenêtre codée : 426 titres à 235,3581 dans le backtest de #21782, 428 titres à 234,6043 aujourd'hui, soit un montant investi supérieur de 0,148 %. Les traces portent le même écart : en 2018, le rendement journalier de cette référence vaut aujourd'hui 1,00148 fois celui d'alors (médiane des séances dont le rendement dépasse 0,2 %). Dans le second backtest, 247 titres deviennent 248, soit 0,079 % de plus, et le rapport médian des rendements de 2023 est de 1,00076.

Les ordres de la stratégie disent la même chose. Sur la fenêtre codée, 807 ordres se retrouvent dans les deux backtests, même séance et même fonds : 399 portent la même quantité, et l'écart médian de quantité est d'un titre. Restent 24 ordres de #21782 sans jumeau aujourd'hui et 18 ordres d'aujourd'hui sans jumeau alors : tous sont petits, de 1 à 9 titres, dont 16 et 9 d'un seul titre. Dans le second backtest, 273 ordres sont communs, 147 de même quantité, et 7 puis 2 restent sans jumeau (de 1 à 16 titres). Qu'un ajustement de quelques titres passe ou non selon la taille minimale d'ordre du moteur est une supposition : ce mécanisme n'a pas été mesuré.

Un backtest en prix ajustés ne se rejoue donc pas à l'identique une fois passée la distribution suivante d'un de ses fonds. Une comparaison avant/après se fait le même jour, comme dans les contrôles ci-dessus, et les tableaux de cette section ne se comparent pas, au dernier chiffre, à ceux des sections précédentes.

### Part des poids au plafond

Compteurs écrits par chaque backtest dans sa ligne de journal `mesure-34690`. Ils portent sur tout le backtest, pas seulement sur les séances comparées. Un lundi est « décidé » quand au moins un actif a ses 500 rendements et sa SMA200 ; il est « investi » quand au moins un poids visé est non nul. Un poids est compté au plafond quand `10 % / volatilité prévue` atteint 30 %, avant la division par la somme. L'exposition moyenne visée est la moyenne, sur les lundis décidés, de la somme des poids visés.

| Backtest | Mode | Lundis décidés | Lundis investis | Poids non nuls | Au plafond | Part au plafond | Hors plafond | Lundis où la somme dépasse 1 | Exposition moyenne visée |
|---|---|---|---|---|---|---|---|---|---|
| 2018-01 → 2025-01 | `strategy` | 281 | 275 | 1098 | 1082 | 98,5 % | 16 | 191 (68,0 %) | 0,870 |
| 2018-01 → 2025-01 | `rv21` | 281 | 275 | 1098 | 1081 | 98,5 % | 17 | 191 (68,0 %) | 0,869 |
| 2018-01 → 2025-01 | `flat` | 281 | 275 | 1098 | — | — | — | 191 (68,0 %) | 0,873 |
| 2023-11 → 2026-07-28 | `strategy` | 84 | 84 | 404 | 392 | 97,0 % | 12 | 71 (84,5 %) | 0,967 |
| 2023-11 → 2026-07-28 | `rv21` | 84 | 84 | 404 | 379 | 93,8 % | 25 | 71 (84,5 %) | 0,964 |
| 2023-11 → 2026-07-28 | `flat` | 84 | 84 | 404 | — | — | — | 71 (84,5 %) | 0,967 |

Un lundi où tous les poids sont au plafond, la prévision ne change rien : chaque actif retenu vaut 30 %, ou 1/k quand la somme dépasse 1. En mode `strategy`, 16 poids non nuls sur 1098 échappent au plafond dans le premier backtest, et 12 sur 404 dans le second. La prévision n'a donc pu déplacer le portefeuille que sur 16 lundis investis au plus sur 275 (5,8 %), puis 12 au plus sur 84 (14,3 %). Le témoin `flat` porte le même nombre de poids non nuls que la stratégie, sur les mêmes nombres de lundis.

### La règle `portfolio`

Dans `portfolio`, les poids sont inverses à la volatilité prévue, puis un seul facteur ramène la volatilité prévue du portefeuille à 10 % sans jamais dépasser 1. La somme des poids vaut ce facteur.

| Backtest | Mode | Lundis investis | Facteur inférieur à 1 | Part | Plus gros poids au-dessus de 30 % | Plus gros poids au-dessus de 50 % | Exposition moyenne visée |
|---|---|---|---|---|---|---|---|
| 2018-01 → 2025-01 | `portfolio` | 275 | 141 | 51,3 % | 33,8 % | 4,7 % | 0,840 |
| 2018-01 → 2025-01 | `portfolio-rv21` | 275 | 117 | 42,5 % | 36,4 % | 6,9 % | 0,862 |
| 2023-11 → 2026-07-28 | `portfolio` | 84 | 42 | 50,0 % | 17,9 % | 0,0 % | 0,881 |
| 2023-11 → 2026-07-28 | `portfolio-rv21` | 84 | 40 | 47,6 % | 20,2 % | 1,2 % | 0,885 |

Les parts sont rapportées aux lundis investis. Avec la prévision GARCH, la cible de 10 % réduit l'exposition un lundi investi sur deux. Dans ces quatre backtests, les six actifs ont reçu le même nombre de rendements (2005, puis 931) et aucune séance n'en a servi qu'une partie : les corrélations de `portfolio` portent sur des séries alignées.

### Les sept modes sur les deux fenêtres

Les quatre premières colonnes de mesure viennent de la trace `shadow` : Sharpe annualisé à taux sans risque nul, volatilité (écart-type des rendements journaliers × √252), rendement annualisé géométrique sur 252 séances par an, drawdown maximal. Les trois dernières sont les statistiques QC du backtest entier. Le Sharpe QC déduit un taux sans risque, celui de la trace non : les deux ne se comparent pas.

Fenêtre codée : traces du 2018-01-02 au 2024-12-31, backtest 2018-01 → 2025-01.

| Mode | Séances | Sharpe à taux nul | Volatilité | Rendement annualisé | Drawdown max | Ordres | Sharpe QC | CAGR QC | Drawdown QC |
|---|---|---|---|---|---|---|---|---|---|
| `strategy` | 1761 | 0,804 | 8,9 % | 7,0 % | 10,6 % | 825 | 0,325 | 6,94 % | 10,6 % |
| `rv21` | 1761 | 0,784 | 9,0 % | 6,9 % | 11,1 % | 821 | 0,312 | 6,83 % | 11,1 % |
| `flat` | 1761 | 0,786 | 9,0 % | 6,9 % | 10,9 % | 813 | 0,317 | 6,91 % | 10,9 % |
| `portfolio` | 1761 | 0,668 | 8,4 % | 5,4 % | 14,8 % | 1134 | 0,184 | 5,34 % | 14,8 % |
| `portfolio-rv21` | 1761 | 0,684 | 9,0 % | 5,9 % | 16,2 % | 1098 | 0,224 | 5,86 % | 16,2 % |
| SPY détenu | 1761 | 0,758 | 19,4 % | 13,7 % | 33,6 % | 2 | 0,495 | 13,57 % | 33,6 % |
| 60/40 | 1761 | 0,751 | 12,1 % | 8,7 % | 21,7 % | 144 | 0,378 | 8,66 % | 21,7 % |

Après la fenêtre codée : traces du 2025-01-02 au 2026-07-23, backtest 2023-11 → 2026-07-28. Les statistiques QC y portent sur tout le backtest, donc aussi sur l'année que les cinq premiers modes passent en liquidités.

| Mode | Séances | Sharpe à taux nul | Volatilité | Rendement annualisé | Drawdown max | Ordres | Sharpe QC | CAGR QC | Drawdown QC |
|---|---|---|---|---|---|---|---|---|---|
| `strategy` | 389 | 1,620 | 11,8 % | 20,2 % | 10,3 % | 275 | 0,195 | 8,56 % | 10,3 % |
| `rv21` | 389 | 1,663 | 11,8 % | 20,9 % | 10,3 % | 275 | 0,224 | 8,90 % | 10,3 % |
| `flat` | 389 | 1,676 | 12,0 % | 21,3 % | 10,3 % | 263 | 0,243 | 9,13 % | 10,3 % |
| `portfolio` | 389 | 1,497 | 9,8 % | 15,2 % | 10,1 % | 409 | 0,019 | 6,66 % | 10,1 % |
| `portfolio-rv21` | 389 | 1,635 | 9,9 % | 16,9 % | 9,9 % | 382 | 0,082 | 7,26 % | 9,9 % |
| SPY détenu | 389 | 1,047 | 17,6 % | 18,3 % | 18,7 % | 2 | 0,969 | 24,17 % | 18,7 % |
| 60/40 | 389 | 1,162 | 10,8 % | 12,7 % | 11,2 % | 52 | 0,853 | 16,58 % | 11,2 % |

### Verdicts et questions

**Verdicts contre SPY détenu et le 60/40.** Même règle que #21778, avec Holm sur six p-valeurs par mode. Le protocole demande le verdict des trois nouveaux modes ; `strategy` et `rv21` sont relus ici à titre de comparaison. Les p de Holm de Ledoit-Wolf valent toutes 1,000.

| Fenêtre | Mode | Sharpe | SPY détenu (écart, p LW) | 60/40 (écart, p LW) | Verdict |
|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | `strategy` | 0,804 | 0,758 (+0,046 ; 0,904) | 0,751 (+0,053 ; 0,890) | `INCONCLUSIVE` |
| 2018-01-02 → 2024-12-31 | `rv21` | 0,784 | 0,758 (+0,026 ; 0,945) | 0,751 (+0,033 ; 0,931) | `INCONCLUSIVE` |
| 2018-01-02 → 2024-12-31 | `flat` | 0,786 | 0,758 (+0,028 ; 0,939) | 0,751 (+0,036 ; 0,925) | `INCONCLUSIVE` |
| 2018-01-02 → 2024-12-31 | `portfolio` | 0,668 | 0,758 (−0,090 ; 0,824) | 0,751 (−0,083 ; 0,839) | `NO BEATS` |
| 2018-01-02 → 2024-12-31 | `portfolio-rv21` | 0,684 | 0,758 (−0,074 ; 0,855) | 0,751 (−0,067 ; 0,870) | `NO BEATS` |
| 2025-01-02 → 2026-07-23 | `strategy` | 1,620 | 1,047 (+0,573 ; 0,372) | 1,162 (+0,458 ; 0,462) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | `rv21` | 1,663 | 1,047 (+0,617 ; 0,339) | 1,162 (+0,501 ; 0,423) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | `flat` | 1,676 | 1,047 (+0,629 ; 0,323) | 1,162 (+0,513 ; 0,405) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | `portfolio` | 1,497 | 1,047 (+0,450 ; 0,508) | 1,162 (+0,335 ; 0,611) | `INCONCLUSIVE` |
| 2025-01-02 → 2026-07-23 | `portfolio-rv21` | 1,635 | 1,047 (+0,588 ; 0,381) | 1,162 (+0,472 ; 0,467) | `INCONCLUSIVE` |

**Trois questions.** Q1 : la prévision pèse-t-elle dans `strategy` ? Q2 : une règle où la prévision décide fait-elle mieux ? Q3 : GARCH fait-il mieux que 21 séances là où la prévision décide ? Pour chacune, Holm porte sur les trois p de la comparaison (Ledoit-Wolf, bootstrap, écart moyen) ; un écart de Sharpe n'est dit établi que si sa p de Holm de Ledoit-Wolf passe sous 0,05. L'écart est celui du premier mode moins le second. Le diagnostic `strategy` contre `rv21` est hors de la liste du protocole.

| Fenêtre | Question | Comparaison | Sharpe | Corrélation | Écart | p LW | IC 95 % bootstrap | p écart moyen | p Holm (LW) | Écart de Sharpe |
|---|---|---|---|---|---|---|---|---|---|---|
| 2018-01-02 → 2024-12-31 | Q1 | `strategy` contre `flat` | 0,804 / 0,786 | 0,9978 | +0,017 | 0,447 | [−0,017 ; +0,054] | 0,927 | 0,894 | non établi |
| 2018-01-02 → 2024-12-31 | Q2 | `portfolio` contre `flat` | 0,668 / 0,786 | 0,9530 | −0,119 | 0,333 | [−0,355 ; +0,112] | 0,150 | 0,665 | non établi |
| 2018-01-02 → 2024-12-31 | Q3 | `portfolio` contre `portfolio-rv21` | 0,668 / 0,684 | 0,9808 | −0,016 | 0,816 | [−0,142 ; +0,117] | 0,395 | 1,000 | non établi |
| 2018-01-02 → 2024-12-31 | diagnostic | `strategy` contre `rv21` | 0,804 / 0,784 | 0,9983 | +0,020 | 0,311 | [−0,010 ; +0,052] | 0,592 | 0,621 | non établi |
| 2025-01-02 → 2026-07-23 | Q1 | `strategy` contre `flat` | 1,620 / 1,676 | 0,9986 | −0,056 | 0,124 | [−0,126 ; +0,002] | 0,053 | 0,242 | non établi |
| 2025-01-02 → 2026-07-23 | Q2 | `portfolio` contre `flat` | 1,497 / 1,676 | 0,9576 | −0,178 | 0,434 | [−0,531 ; +0,261] | 0,029 | 0,580 | non établi |
| 2025-01-02 → 2026-07-23 | Q3 | `portfolio` contre `portfolio-rv21` | 1,497 / 1,635 | 0,9880 | −0,137 | 0,205 | [−0,366 ; +0,108] | 0,199 | 0,598 | non établi |
| 2025-01-02 → 2026-07-23 | diagnostic | `strategy` contre `rv21` | 1,620 / 1,663 | 0,9990 | −0,043 | 0,159 | [−0,118 ; +0,032] | 0,181 | 0,478 | non établi |

Aucune p corrigée par Holm ne passe sous 0,05, dans aucune de ces comparaisons ni dans les verdicts. La plus petite vaut 0,086 : c'est l'écart de moyennes de `portfolio` contre `flat` sur la seconde fenêtre (p brute 0,029), où `portfolio` rend moins (15,2 % contre 21,3 % par an) avec moins de volatilité (9,8 % contre 12,0 %).

### Prédictions et mesures

Les six prédictions du protocole, dans l'ordre fenêtre codée puis seconde fenêtre.

| Prédiction écrite avant le premier backtest | Mesure | Tenue |
|---|---|---|
| Part des poids au plafond : au moins 95 % pour `strategy`, au moins 90 % pour `rv21` | 98,5 % et 97,0 % ; 98,5 % et 93,8 % | oui |
| `strategy` après rejoue `strategy` avant à l'identique | mêmes ordres, même valeur à chaque séance | oui |
| `flat` contre `strategy` : corrélation d'au moins 0,99, écart de Sharpe non établi, drawdown maximal à moins de 1,5 point | 0,9978 et 0,9986 ; non établi ; 0,33 et 0,00 point | oui |
| `portfolio` : facteur inférieur à 1 sur 40 à 60 % des lundis investis, exposition moyenne visée entre 0,80 et 0,92, plus d'ordres que `strategy` | 51,3 % et 50,0 % ; 0,840 et 0,881 ; 1134 contre 825, 409 contre 275 | oui |
| `portfolio` contre `portfolio-rv21` : corrélation entre 0,95 et 0,998, écart de Sharpe non établi | 0,9808 et 0,9880 ; non établi | oui |
| Aucun `BEATS` ; `flat` `INCONCLUSIVE` sur les deux fenêtres ; `portfolio` `INCONCLUSIVE` ou `NO BEATS` | aucun `BEATS` ; `flat` `INCONCLUSIVE` deux fois ; `portfolio` `NO BEATS` puis `INCONCLUSIVE` | oui |

Ces prédictions suivaient la pré-mesure locale : leur tenue montre surtout que les nœuds QC rendent ce que des clôtures publiques laissaient attendre.

### Lecture

Ce qui est mesuré :

- **Le plafond et le filtre de tendance décident des poids.** En mode `strategy`, le plafond fixe 98,5 % puis 97,0 % des poids non nuls. Le témoin `flat`, sans aucune prévision, a des rendements journaliers corrélés à 0,998 puis 0,999 avec ceux de la stratégie. Son Sharpe est plus bas de 0,017 sur la fenêtre codée et plus haut de 0,056 après elle : le signe change et aucun écart n'est établi. Son drawdown maximal est le même à 0,33 point près.
- **Quand la prévision décide, le résultat n'est pas meilleur.** `portfolio` a un Sharpe plus bas que `flat` sur les deux fenêtres (−0,119 et −0,178), sans écart établi. Sur la fenêtre codée, son drawdown est plus profond (14,8 % contre 10,6 % pour la stratégie) et son Sharpe passe sous celui de SPY détenu, d'où le `NO BEATS`. Il passe aussi plus d'ordres que la stratégie : 37,5 % de plus dans le premier backtest, 48,7 % dans le second.
- **GARCH ou 21 séances : pas d'écart établi**, même là où la prévision décide. `portfolio` est sous `portfolio-rv21` sur les deux fenêtres (−0,016 et −0,137).

Ce qui est supposé, sans être mesuré : le plafond sert aussi de réserve de liquidités quand peu d'actifs sont en tendance, puisque chaque actif retenu ne reçoit alors que 30 %. `portfolio` perd cette réserve, et concentre davantage : son plus gros poids dépasse 30 % sur un tiers des lundis investis du premier backtest. Cela pourrait expliquer son drawdown plus profond.

Ce que la mesure ne dit pas : elle ne juge pas la prévision GARCH elle-même, seulement ce que deux règles de poids en font. Un défaut de la vraisemblance dans `_garch_loglik`, trouvé pendant la pré-mesure, est corrigé par #34790 et mesuré dans la section « Vraisemblance GARCH alignée » (#34782).

**Conséquence.** `strategy` reste le mode par défaut et aucun des trois nouveaux modes n'est promu. Le projet se lit désormais comme un panier à poids égaux des actifs en tendance, plafonné à 30 % par actif ; la prévision GARCH y est calculée, mais elle ne déplace presque aucun poids.

## Vraisemblance GARCH alignée (#34782)

`_garch_loglik` mettait la variance à jour avec le rendement du jour avant de noter ce même rendement : la variance « connaissait » le rendement qu'elle notait, ce qui favorisait toujours l'alpha le plus haut de la grille. Depuis #34790, `rets[i]` est noté avec la variance connue avant lui, puis la variance est mise à jour, dans le même ordre que `_cond_var_series`. `Vol-Ensemble-Conservative` portait le même défaut dans `_garch_ll` ; il est corrigé par #35605.

**Protocole.** Écrit sur #34782 avant le premier backtest. Dix backtests sur les nœuds QC, lancés le 2026-12-25 de 19:48Z à 20:05Z : `strategy` et `portfolio`, avant et après, sur les deux fenêtres de #34690 (2018-01-01 → 2025-01-01 et 2023-11-01 → 2026-07-28). Avant : `main.py` de #34803 plus un journal de fin de backtest ; après : le même, plus le changement de #34790. Avant et après ont tourné l'un derrière l'autre sur la même base de prix : leurs écarts se lisent entre eux, pas contre les tableaux des sections précédentes.

**Contrôles.** Le code « avant » rejoue les backtests de #34803 ordre pour ordre, prix compris. Avant correctif, toutes les estimations retiennent le couple (0,20 ; 0,75). Le mode `rv21`, qui n'appelle pas l'estimation, ne bouge pas après correctif : mêmes ordres, mêmes statistiques.

### Couples retenus, mode `strategy`

| Couple (alpha ; bêta) | Persistance | 2018-01 → 2025-01 avant | après | 2023-11 → 2026-07-28 avant | après |
|---|---:|---:|---:|---:|---:|
| (0,05 ; 0,75) | 0,80 | 0 | 28 | 0 | 6 |
| (0,05 ; 0,80) | 0,85 | 0 | 3 | 0 | 0 |
| (0,05 ; 0,85) | 0,90 | 0 | 5 | 0 | 5 |
| (0,05 ; 0,90) | 0,95 | 0 | 90 | 0 | 33 |
| (0,10 ; 0,75) | 0,85 | 0 | 9 | 0 | 17 |
| (0,10 ; 0,80) | 0,90 | 0 | 19 | 0 | 5 |
| (0,10 ; 0,85) | 0,95 | 0 | 72 | 0 | 10 |
| (0,15 ; 0,75) | 0,90 | 0 | 21 | 0 | 18 |
| (0,15 ; 0,80) | 0,95 | 0 | 42 | 0 | 20 |
| (0,20 ; 0,75) | 0,95 | 384 | 95 | 114 | 0 |
| **Estimations** | | 384 | 384 | 114 | 114 |
| **Couples distincts** | | 1 | 10 | 1 | 8 |
| **Au bord alpha + bêta = 0,95** | | 384 (100,0 %) | 299 (77,9 %) | 114 (100,0 %) | 63 (55,3 %) |
| **Alpha moyen** | | 0,200 | 0,117 | 0,200 | 0,097 |
| **Persistance moyenne** | | 0,950 | 0,930 | 0,950 | 0,915 |

Avant correctif, la recherche ne choisissait rien : elle rendait toujours le couple de plus grand alpha, (0,20 ; 0,75). Après, dix couples sont retenus sur la première fenêtre et huit sur la seconde. La grille reste contraignante : 77,9 % puis 55,3 % des estimations tombent encore sur la persistance la plus haute que la grille admet (alpha + bêta = 0,95).

### Statistiques QC et de trace

La seconde fenêtre porte ses statistiques de trace et son test sur les séances du 2025-01-02 au 2026-07-23, comme dans #34690.

| Fenêtre | Mode | Code | Ordres | Sharpe QC | Rendement annuel QC | Drawdown QC | PSR | Sharpe de trace (taux nul) | Volatilité | Rendement annualisé | Drawdown max | Séances |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2018-01 → 2025-01 | `strategy` | avant | 825 | 0,325 | 6,941 % | 10,600 % | 1,422 % | 0,804 | 8,87 % | 6,97 % | 10,61 % | 1761 |
| 2018-01 → 2025-01 | `strategy` | après | 824 | 0,315 | 6,879 % | 10,900 % | 1,318 % | 0,785 | 9,03 % | 6,90 % | 10,94 % | 1761 |
| 2018-01 → 2025-01 | `portfolio` | avant | 1134 | 0,184 | 5,345 % | 14,800 % | 0,433 % | 0,667 | 8,35 % | 5,36 % | 14,78 % | 1761 |
| 2018-01 → 2025-01 | `portfolio` | après | 1113 | 0,169 | 5,188 % | 14,100 % | 0,377 % | 0,651 | 8,34 % | 5,21 % | 14,09 % | 1761 |
| 2023-11 → 2026-07-28 | `strategy` | avant | 275 | 0,195 | 8,565 % | 10,300 % | 5,103 % | 1,618 | 11,81 % | 20,21 % | 10,28 % | 389 |
| 2023-11 → 2026-07-28 | `strategy` | après | 276 | 0,207 | 8,702 % | 10,300 % | 5,343 % | 1,632 | 11,85 % | 20,48 % | 10,28 % | 389 |
| 2023-11 → 2026-07-28 | `portfolio` | avant | 409 | 0,019 | 6,658 % | 10,100 % | 2,343 % | 1,495 | 9,79 % | 15,20 % | 10,08 % | 389 |
| 2023-11 → 2026-07-28 | `portfolio` | après | 400 | 0,088 | 7,321 % | 10,300 % | 3,227 % | 1,601 | 10,04 % | 16,84 % | 10,33 % | 389 |

### Compteurs du journal

Les compteurs de `strategy` portent sur les lundis investis (275 sur 281 décidés sur la première fenêtre, 84 sur 84 sur la seconde) ; pour `portfolio`, les deux dernières colonnes de poids sont des décomptes de lundis sur ces mêmes lundis investis.

| Fenêtre | Mode | Code | Poids non nuls | Au plafond de 30 % | Lundis où la somme dépasse 1 | Facteur `portfolio` < 1 | Plus gros poids au-dessus de 30 % | Plus gros poids au-dessus de 50 % | Exposition moyenne |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 2018-01 → 2025-01 | `strategy` | avant | 1098 | 1082 (98,5 %) | 191 (68,0 %) | — | — | — | 86,96 % |
| 2018-01 → 2025-01 | `strategy` | après | 1098 | 1091 (99,4 %) | 191 (68,0 %) | — | — | — | 87,19 % |
| 2018-01 → 2025-01 | `portfolio` | avant | 1098 | — | — | 141 (51,3 %) | 93 | 13 | 83,97 % |
| 2018-01 → 2025-01 | `portfolio` | après | 1098 | — | — | 173 (62,9 %) | 78 | 7 | 82,62 % |
| 2023-11 → 2026-07-28 | `strategy` | avant | 404 | 392 (97,0 %) | 71 (84,5 %) | — | — | — | 96,67 % |
| 2023-11 → 2026-07-28 | `strategy` | après | 404 | 394 (97,5 %) | 71 (84,5 %) | — | — | — | 96,67 % |
| 2023-11 → 2026-07-28 | `portfolio` | avant | 404 | — | — | 42 (50,0 %) | 15 | 0 | 88,07 % |
| 2023-11 → 2026-07-28 | `portfolio` | après | 404 | — | — | 50 (59,5 %) | 9 | 0 | 88,16 % |

### Ordres, traces et écart de Sharpe

| Fenêtre | Mode | Ordres avant | Ordres après | Ordres communs | Premier écart | Écart max des traces | Écart final |
|---|---|---:|---:|---:|---|---:|---:|
| 2018-01 → 2025-01 | `strategy` | 825 | 824 | 510 | 2020-03-09 (rang 180) | 1,12 % | −0,41 % |
| 2018-01 → 2025-01 | `portfolio` | 1134 | 1113 | 82 | 2019-01-07 (rang 1) | 2,24 % | −1,02 % |
| 2023-11 → 2026-07-28 | `strategy` | 275 | 276 | 198 | 2025-10-27 (rang 151) | 0,35 % | 0,35 % |
| 2023-11 → 2026-07-28 | `portfolio` | 409 | 400 | 19 | 2024-11-04 (rang 1) | 1,78 % | 1,71 % |

Test de l'écart de Sharpe après contre avant (Ledoit-Wolf, bootstrap stationnaire, écart moyen ; Holm sur les trois p) :

| Fenêtre | Mode | Séances | Sharpe après | Sharpe avant | Écart | Corrélation des rendements | Ledoit-Wolf p (Holm) | Bootstrap IC 95 % (p Holm) | Écart moyen p (Holm) | Rejet à 5 % |
|---|---|---:|---:|---:|---:|---:|---:|---|---:|---|
| 2018-01 → 2025-01 | `strategy` | 1761 | 0,785 | 0,804 | −0,019 | 0,9983 | 0,370 (0,740) | [−0,052 ; +0,013] (0,681) | 0,810 (0,810) | non |
| 2018-01 → 2025-01 | `portfolio` | 1761 | 0,651 | 0,668 | −0,017 | 0,9917 | 0,734 (1,000) | [−0,108 ; +0,071] (1,000) | 0,719 (1,000) | non |
| 2023-11 → 2026-07-28 | `strategy` | 389 | 1,634 | 1,620 | +0,014 | 0,9999 | 0,124 (0,247) | [−0,001 ; +0,032] (0,247) | 0,059 (0,177) | non |
| 2023-11 → 2026-07-28 | `portfolio` | 389 | 1,603 | 1,497 | +0,106 | 0,9956 | 0,154 (0,307) | [−0,058 ; +0,268] (0,307) | 0,077 (0,231) | non |

Les Sharpe de ce tableau sont ceux de l'organe `significance.py` ; ceux du tableau de statistiques viennent du script d'analyse et diffèrent d'au plus 0,002 (le dénominateur de l'écart-type n'est pas le même).

### Prédictions et lecture

Les quatre prédictions du protocole, écrites avant la mesure, tiennent : plusieurs couples distincts sur les deux fenêtres, avec alpha moyen 0,117 et 0,930 de persistance sur la première (0,11 et 0,93 annoncés) et 0,097 et 0,915 sur la seconde (plus bas que l'annonce) ; les ordres changent en mode `strategy` ; la part des poids au plafond monte de moins d'un point ; l'écart maximal des traces est plus grand en mode `portfolio` qu'en mode `strategy` sur les deux fenêtres.

**Ce que le correctif change.** Le plafond de 30 % lie encore plus de poids qu'avant : 99,4 % au lieu de 98,5 % sur la première fenêtre, 97,5 % au lieu de 97,0 % sur la seconde. En mode `strategy`, la stratégie par défaut change peu : les traces s'écartent d'au plus 1,12 % et 0,35 %, le premier ordre qui diffère vient bien après le début des deux backtests, et aucun écart de Sharpe n'est établi entre avant et après, sur aucune des quatre comparaisons. En mode `portfolio`, où la prévision décide des poids, l'effet est plus grand : écart maximal des traces de 2,24 % et 1,78 %, et le premier ordre diffère déjà. Le facteur `portfolio` inférieur à 1 passe de 51,3 % à 62,9 % des lundis investis sur la première fenêtre, et de 50,0 % à 59,5 % sur la seconde.

**Ce que la mesure ne dit pas.** Elle ne porte que sur `Vol-GARCH-Target` ; `Vol-Ensemble-Conservative` est corrigé par #35605, sans nouvelle mesure QC. Les modes `spy`, `6040`, `flat` et `portfolio-rv21` n'ont pas été rejoués après correctif : ils n'appellent pas l'estimation. « Non établi » n'est pas « nul » : sur la seconde fenêtre, le test de l'écart de rendement moyen donne p = 0,059 (mode `strategy`) et 0,077 (mode `portfolio`) avant correction de Holm, sur 389 séances. Enfin, les comparaisons ne valent que pour la soirée du 2026-12-25 : les prix ajustés QC bougent à chaque distribution, et ces tableaux ne se comparent pas, au dernier chiffre, à ceux des sections précédentes.

## Fichiers

| Fichier | Description |
|---------|-------------|
| `main.py` | Vol-targeting GARCH(1,1) avec filtre de tendance SMA200 sur 6 ETF multi-actifs |
| `config.json` | Configuration du projet (local-id) |
| `research.ipynb` | Notebook de recherche avec analyse du modèle GARCH et exploration des paramètres |

## Références

- Bollerslev, T. (1986). *Generalized Autoregressive Conditional Heteroskedasticity*. Journal of Econometrics.
- [Documentation QuantConnect](https://www.quantconnect.com/docs/)
