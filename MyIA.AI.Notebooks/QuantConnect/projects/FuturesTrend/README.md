# FuturesTrend (Multi-Asset Trend Following v3.1)

Stratégie de **suivi de tendance multi-actifs** sur 6 ETF diversifiés (SPY, GLD, EFA, VNQ, DBC, XLE), basée sur un breakout Donchian filtré par tendance. Malgré son nom historique, l'algorithme courant (`main.py`, classe `FuturesTrendFollowing`) trade des **ETF actions/matières premières** — non des contrats futures.

## Résumé

| Paramètre | Valeur |
|-----------|--------|
| **Instrument** | 6 ETF (SPY, GLD, EFA, VNQ, DBC, XLE) |
| **Univers** | Actions US, or, intl, immobilier, matières, énergie |
| **Signal** | Breakout Donchian (20j) + filtre tendance SMA50 |
| **Entry** | Clôture > Max(High, 20 jours) ET prix > SMA50 |
| **Exit** | Clôture < Min(Low, 10 jours) |
| **Position Sizing** | 33 % de poids fixe par position |
| **Max positions** | 3 (concentrées sur les meilleures dynamiques) |
| **Benchmark** | SPY |

## Métriques de backtest (2015-2024)

| Métrique | Valeur |
|----------|--------|
| Sharpe Ratio | 0.07 |
| CAGR | 4.170% |
| Max Drawdown | 15.500% |
| Net Profit | 60.618% |
| Total Orders | 463 |
| Probabilistic Sharpe Ratio | 0.007% |

> **Provenance** : backtest QC Cloud `b869c19d1320401e3c3a84ae7037abc4` (2026-08-05),
> projet 28657834, IBKR margin, 2913 jours tradeables (2015-2024), $100k initial.
> Re-exécuter via QC Cloud ou `lean backtest` pour recalculer.
>
> **Lecture honnête** : un Sharpe de 0,07 est **quasi nul**, et le PSR de 0,007 % dit qu'un
> vrai Sharpe supérieur à 1 est extrêmement improbable
> ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). Rien n'indique
> que la stratégie batte le buy-and-hold de SPY ; l'écart n'a pas été testé. La docstring du
> `main.py` épingle v3.1 = Sharpe 0,301 / CAGR 8,0 %, mesurés sur une fenêtre plus étroite
> (antérieure à l'extension 2015-2024) ; sur la période complète, l'edge de trend-following
> s'érode (0,301 → 0,07). C'est un contre-exemple pédagogique : une logique de suivi de
> tendance séduisante en sample ne conserve pas son edge hors-échantillon. Les valeurs
> `~0.5-0.8` auparavant inscrites en prose ici étaient **surévaluées** (de ~5-10x).

## Fichiers

- `main.py` - Stratégie `FuturesTrendFollowing` v3.1 (breakout Donchian + filtre SMA50)
- `research.ipynb` - Analyse des tendances, optimisation des paramètres
- `quantbook.ipynb` - Notebook de recherche QuantConnect

## Logique

### Entry
- **Long** : sur les ETF en **tendance haussière** (prix > SMA50) dont la clôture casse le **Max(High, 20 jours)** (breakout Donchian).
- Les candidats sont triés par momentum (prix / entry_high) ; seuls les **3 meilleurs** entrent (concentration sur les tendances les plus fortes).

### Exit
- **Long exit** : clôture < **Min(Low, 10 jours)** (canal Donchian de sortie).

### Position Sizing
- **Poids fixe de 33 %** par position (`set_holdings(symbol, 0.33)`), jusqu'à **3 positions** simultanées (99 % max investis). Pas de sizing par risque/ATR (testé en v4.0, régressif — coupait les gagnants trop tôt).

## Configuration

```python
self.entry_period = 20      # Canal Donchian d'entrée (high breakout)
self.exit_period = 10       # Canal Donchian de sortie (low breakdown)
self.trend_sma_period = 50  # Filtre de tendance long-terme
self.weight = 0.33          # Poids fixe par position
self.max_positions = 3      # Concentration maximale
```

## Risques

- **Whipsaws** : faux signaux en marchés range-bound (le breakout Donchian génère de nombreuses petites pertes en consolidation).
- **Low Win Rate** : beaucoup de petites pertes, peu de grosses tendances gagnantes (profil asymétrique du trend-following).
- **Drawdown** : 15,5 % observés sur 2015-2024 (le filtre SMA50 les atténue sans les éliminer).
- **Regime dependency** : l'edge s'érode hors des régimes de tendance forte (cf. écart 0,301 → 0,07 entre fenêtre étroite et période complète).

## Améliorations possibles

- Filtre de volatilité (ATR) pour réduire les whipsaws.
- Trailing stop (testé en v4.0 = régressif, à reprendre différemment).
- Pyramiding (ajouter sur confirmation de tendance).
- Dynamisation de l'univers (rotation sectorielle).

## Variante Carver #13 (portage substantiel — issue #15549)

Le fichier `main_carver13.py` (classe `CarverThirteen`) est un **portage local** de la
stratégie n° 13 de Robert Carver (*Advanced Futures Trading Strategies*, Harriman House
2023, ISBN 9780857199683), telle que recréée dans l'article QuantConnect
*Futures Trend Following and Carry in Different Risk Regimes* (#15989, Derek Melchin,
2026-01-02). Cette variante coexiste avec `main.py` v3.1 sans le modifier — v3.1
reste la **baseline ETF** à laquelle Carver #13 sera comparé.

**QC Cloud n'exécute que `main.py`** — comportement documenté de la plateforme
(documentation QuantConnect, section *Project Structure*,
<https://www.quantconnect.com/docs/v2>), et **constaté firsthand** ce cycle : le
projet dédié 36488678, dont `main.py` porte le code Carver, a produit un run sur la
fenêtre Carver (2763 séances, 2016-2026) tandis que `breadth_multiplier.py`, présent
dans le même projet, n'en était pas le point d'entrée. Un portage posé à côté sous un
autre nom n'est donc **jamais** exécuté. Mesurer la jambe Carver #13 impose un
**projet QC séparé** portant le portage en `main.py` — ce qui a été fait
(`FuturesTrend-Carver13`, 36488678) précisément pour ne pas écraser le point d'entrée
de la baseline, c'est-à-dire l'un des deux bras de la comparaison.

**Précision sur une observation antérieure de ce dossier** : l'énumération « 17
backtests, aucun Carver » dans le projet 28657834 n'est **pas** une preuve de cette
règle — vérifié ce cycle, `main_carver13.py` n'a **jamais été uploadé** dans ce projet
(fichiers présents : `main.py`, `research.ipynb`, `quantbook.ipynb`), donc l'absence
de run Carver y est triviale et ne dit rien des points d'entrée. La règle repose sur
la doc plateforme et le constat positif ci-dessus, pas sur cette énumération. Voir
« Résultat mesuré de la comparaison » ci-dessous.

| Composant | v3.1 (ETF, baseline) | Carver #13 (c.1109) |
|-----------|----------------------|---------------------|
| Univers | 6 ETF (SPY/GLD/EFA/VNQ/DBC/XLE) | 19 futures continus (ES/NQ/YM/ZN/ZB/ZF/6E/6B/6J/CL/NG/RB/GC/SI/HG/ZC/ZW/ZS/SB) |
| Signal entrée | Donchian 20j + filtre SMA50 | 6 horizons EWMAC (Carver pairs 8/32, 16/64, 32/128, 64/256, 16/48, 32/96) avec scalaire per-horizon `sqrt(slow/32)` (c.1063 increment) |
| Carry factor | absent | **désactivé** (voir note ci-dessous ; c.1107 + c.1109) |
| Multiplicateur régime | absent | vol-régime borné [0.5, 2] |
| FDM (Forecast Diversification Multiplier) | absent | **requalifié honnêtement** en *breadth multiplier* sign-invariant (effective breadth of absolute magnitudes / INVERSE concentration), clip [1, 2] (c.1109 REPAIR-3 + c.1111 REPAIR-5 + c.1113 REPAIR-7, voir note) |
| Cap forecasts | n/a | +/-20 par forecast |
| Position sizing | fixe 33% par position (max 3) | vol-scaled, sign-normalisé, retarget du **delta** (pas d'aller-retour fabriqué, c.1109) |
| Fenêtre de backtest | 2015-2024 | 2016-2026 (acceptance #15549) |
| **Backtest mesuré (2026-09-13, pré-fix)** | **Sharpe 0,07 / CAGR 4,170 % / MaxDD 15,500 % / PSR 0,007 % / 463 ordres / 2913 séances** | **0 ordre — Sharpe/CAGR/MaxDD/PSR n/a (indéfinis : aucune série de rendements) / $0,00 / 2763 séances** |

### Mesure historique pré-fix (2026-09-13, acceptance #15549) — artefact daté

> **Statut de cette sous-section** : elle enregistre la mesure **telle qu'elle a été faite le 2026-09-13**, avant les réparations `#16003` / `#16051`. Le verdict `INCONCLUSIVE` qui suit est **borné à cet artefact** (backtest `b7b7217ee540757f3d78167ab9eeea2e`) et **ne décrit plus l'état courant** du bras — voir « Post-fix » plus bas.

Les deux bras ont été mesurés dans QC Cloud. La baseline est relue **firsthand**
(backtest `b869c19d1320401e3c3a84ae7037abc4`, projet 28657834) et non reprise de la
prose. La jambe Carver #13 a été **exécutée pour la première fois** : projet QC dédié
`FuturesTrend-Carver13` (36488678, créé pour ne pas écraser le point d'entrée de la
baseline), compile `BuildSuccess` 0 erreur, backtest
`b7b7217ee540757f3d78167ab9eeea2e`.

**Provenance exacte du bras baseline, champ par champ** (payload `read_backtest`
relecture du 2026-09-13 ; run « FuturesTrend v3.1 real metrics 2015-2024 », créé
2026-08-05) : `sharpeRatio: "0.07"`, `compoundingAnnualReturn: "4.170%"`,
`drawdown: "15.500%"`, `totalNetProfit: "60.618%"`,
`probabilisticSharpeRatio: "0.007%"`, `netProfitAbsolute: "$61,146.46"`,
`tradeableDates: 2913`, `totalOrders: 463`. Fenêtre du code (`main.py`) :
2015-01-01 → 2024-12-31, capital initial $100 000.

**Non-réconciliation arithmétique de ce payload, portée sans masquage** :
$61 146,46 / $100 000 = **+61,146 %**, alors que le même run rapporte
`totalNetProfit: "60.618%"` ; et 1,0417^10 = 1,504 → **+50,4 %** sur la fenêtre de
10,0 ans, incompatible avec +60,618 %. La base du champ pourcent de QC n'est pas
documentée dans le payload. Les valeurs de ce README sont une **transcription exacte
du payload, champ par champ** — pas des valeurs recalculées — afin que tout lecteur
puisse refaire l'arithmétique et trancher lui-même.

| Métrique | Baseline ETF v3.1 (2015-2024) | Carver #13 (2016-2026) |
|---|---|---|
| Sharpe | 0,07 | **n/a** |
| CAGR | 4,170 % | **n/a** |
| Max drawdown | 15,500 % | **n/a** |
| PSR | 0,007 % | **n/a** |
| Net profit | +60,618 % ($61 146,46) | **$0,00** |
| Ordres | 463 | **0** |
| Séances négociables | 2913 | 2763 |

**Sur les `n/a` de la colonne Carver** : pour un run à 0 ordre, Sharpe / CAGR / MaxDD /
PSR sont **indéfinis** — il n'existe aucune série de rendements, et le « 0 » affiché
par le payload QC est une valeur par défaut, pas une mesure. Les zéros réellement
mesurés sont : **0 ordre**, **$0,00** de profit, **2763 séances** négociables, compile
0 erreur. Écrire « Sharpe 0 » dans les mêmes cases numériques que la baseline
inviterait précisément la lecture « Carver sous-performe » que le verdict interdit.

**Verdict de cet artefact : `INCONCLUSIVE` — et le motif n'est pas une faiblesse d'edge.**
Sur le run du 2026-09-13, la jambe Carver #13 n'émet **aucun ordre** sur 2763 séances :
elle ne perd pas contre la baseline, elle ne trade pas du tout. Un bras à 0 ordre ne peut
ni battre ni perdre, donc `BEATS` / `NO BEATS` est **indécidable pour ce run**.

**Ce que ce verdict ne dit pas** : il ne dit **pas** que le bras est non fonctionnel par
nature. La cause du silence a été trouvée et réparée depuis (section « Post-fix » ci-dessous) ;
l'`INCONCLUSIVE` est donc **borné au run pré-fix daté**, il ne qualifie plus l'état courant.

**Ce résultat reproduit une observation antérieure** (préflight adjoint po-2025 :
« 0 orders + Sharpe 0 / 2762 dates ») — il la corrobore désormais par une exécution
indépendante et datée, avec le backtestId à l'appui.

**Caveat de fenêtre, non effacé** : la baseline est mesurée sur 2015-2024 et la jambe
Carver sur 2016-2026 (dates fixées en dur dans chaque `initialize()`). Les deux
colonnes ne sont donc pas alignées à la séance près ; l'écart est porté ici plutôt
que suppose neutre. Il est **secondaire** devant le fait mesuré (0 ordre), qui rend
la comparaison sans objet **pour ce run** (le bras n'ayant rien négocié).

### Post-fix : la cause du 0 ordre, mesurée et réparée

**La cause est connue et n'est plus ouverte.** Elle n'est pas dans la stratégie mais dans
la **cible d'ordre** : `set_holdings` visait le **symbole continu canonique**
(`/ES`, non négociable) au lieu du **contrat mappé**. Une cible canonique est acceptée par
l'appel puis **avalée par LEAN** — zéro ordre matérialisé, sans erreur remontée.

La sonde décisive est **à capital constant** (run `07ca3d10db1abcd18c11cc4b87ea4c35`,
projet 36488678, $2 M, même appel planifié, **seule variable = le symbole cible**) :

```
sent=['ES/canonical->/ES', 'NQ/mapped->NQ WSVU0MELFS3L', 'CL/chain=SKIPPED']
orders_count=2   events={'NQ WSVU0MELFS3L': {'SUBMITTED': 1, 'FILLED': 2}}
notes={'ES/canonical': 'is_canonical=True',
       'NQ/mapped': 'Mapped=NQ WSVU0MELFS3L is_canonical=False',
       'CL/chain': 'chain-empty'}
```

`ES` canonique → **zéro événement d'ordre** ; `NQ` mappé → `SUBMITTED` puis `FILLED` ;
`CL` chaîne → `SKIPPED` (`chain-empty`). C'est donc le **symbole**, pas le capital, qui
décide de l'aboutissement de l'ordre.

**Réparations mergées sur `main`** : `#16003` (commit `a3a30c1b5f3e47445ba8b51a6788bc69eeb0c20a`)
et `#16051` (commit `821487a8cd5bc86afc2f5917f3cf2e10b79c8104`). Le canal de diagnostic qui
manquait a été obtenu en **levant** le payload depuis `on_end_of_algorithm`
(`raise RuntimeError(payload)`, `main.py:642`) plutôt que dans des runtime logs non rendus :

```
CARVER13: Final=$3,843.29, Return=-96.16%, Breadth-multiplied forecasts=19 | REPAIR-9 INSTRUMENTATION: rebalance_calls=3368, completed_calls=2759 (with_orders=2759, no_order=0), early_returns=609+0+0+0 (warming_up/bulk_empty/no_forecasts/abs_sum_zero), bulk_shape=rows=10617, unique_syms=18, ORDER-PATH: mapped_resolved=49662 unmapped_skipped=2759 orders_count=1447
  at on_end_of_algorithm
    raise RuntimeError(payload)
 in main.py: line 642
```

Le `early_returns=609+0+0+0` se recoupe arithmétiquement avec la même ligne :
`rebalance_calls=3368 − completed_calls=2759 = 609` — ce sont les appels sortis **avant**
d'atteindre le chemin d'ordre (`warming_up` / `bulk_empty` / `no_forecasts` / `abs_sum_zero`).

À travers les deux runs, `with_orders=2759 / no_order=0` : la stratégie a émis un
`set_holdings` à **chaque** appel complété dans les deux cas. Le chemin d'appel est
identique ; ce qui change est que l'ordre **aboutisse ou soit avalé**.

**Résultat post-fix le plus récent disponible** — run d'acceptation
`dc7663525ef3068b4edaee6fec457e29`, contrat mappé, fenêtre 2016-2026, capital $100 k :

| | baseline (cible canonique) `0b4b9d52af476d8c36bc5b5e5798406e` | post-fix (contrat mappé) `dc7663525ef3068b4edaee6fec457e29` |
|---|---|---|
| capital | $2 000 000 | $100 000 |
| `totalOrders` | **0** | **1447** |
| net P&L | `$0.00` | `$-96 156,71` (**-96,16 %**) |
| Sharpe | `0` (défaut) | **-0,168** |
| CAGR | — | **-26,247 %** |
| MaxDD | — | **98,0 %** |

⚠️ **Ce run n'est pas une comparaison scientifique finale**, et il ne doit pas être lu
comme telle : (a) les deux exécutions **ne partagent pas le capital** ($2 M vs $100 k) ;
(b) le sizing et le sur-levier n'y sont **pas contrôlés** — 19 contrats futurs sur $100 k
produisent un levier que le run ne neutralise pas, ce qui suffit à expliquer l'ampleur du
drawdown ; (c) le run est **instrumenté** (porteur de diagnostic `raise` en
`on_end_of_algorithm`, donc `Runtime Error` **par construction**, après tout le trading) ;
(d) les fenêtres des deux bras restent désalignées (2015-2024 vs 2016-2026).
La conclusion `BEATS` / `NO BEATS` reste donc **non tranchée** — mais pour une raison
**différente** de celle du run pré-fix : ce n'est plus un bras muet, c'est une comparaison
dont les conditions ne sont pas encore appariées.

**Ce qui reste ouvert, désormais** : apparier la comparaison (capital, sizing, fenêtre,
levier) avant tout verdict d'edge. La cause du 0 ordre, elle, est close.

**Correction d'une affirmation fausse de ce dépôt.** Le `config.json` et cette section
présentaient le portage comme reconnu par QC Cloud « sans modifier la baseline » :
c'est **faux** — QC n'exécute que `main.py` (doc plateforme + constat firsthand sur
36488678, détail en tête de section). Mesurer la jambe Carver impose soit un
projet dédié (ce qui a été fait), soit d'écraser `main.py` — donc de détruire le point
d'entrée de la baseline, c'est-à-dire l'un des deux bras de la comparaison. Le
précédent inversé était faux avec la même force d'affirmation et sans source nommée ;
cette correction cite les siennes.

### Note — Carry désactivé sur cette implémentation (c.1107)

Le carry proxy front-only initialement livré (c.1106) réduisait à la pente
`EWMA(8,32)` sur la même série de closes — formule bit-identique au signal
`EWMAC(8,32)` déjà inclus dans la moyenne des 6 horizons EWMAC. Le blend 60/40
trend+carry était donc un forecast 100% trend avec un coefficient 0.4 sur un
signal dupliqué. Pour éviter de livrer une stratégie qui se présente à tort
comme un blend trend+carry, l'implémentation c.1107 fait **trend-only** :
`_carry_forecast(front, deferred)` reste défini comme stub utilisable mais
n'est plus appelé depuis `_rebalance` ; le forecast est `trend_component` pur
(moyenne des 6 EWMAC, capée à +/-20).

Le carry **proprement dit** (rapport front/deferred via l'API `Future` chain)
est documenté comme follow-up de l'acceptance #15549 : il demande la
disponibilité de la chain API (présent en QC Cloud, pas en local sans
credentials). La méthode `_carry_forecast(front_close, deferred_close)`
reste l'interface prévue — l'appelant futur (lane QC équipée) n'a qu'à passer
les deux closes réelles.

**Addendum 2026-09-22 (semis #17320, tranche 2) — le stub ci-dessus est
remplacé par la formule Carver #11 exacte.** Le port de la stratégie #11
(*Combined Carry and Trend*, article QC #16001, parent direct de notre #13)
est engagé sur ce projet (verdict de catégorie : CONSOLIDATION — lecture
analytique 5-axes et acceptance dans l'issue #17320). La tranche 2 livre :

- `carry_forecast.py` — module **pur numpy** (patron `breadth_multiplier.py`,
  REPAIR-8 c.1115 : pas de duplication formule test/production) implémentant
  la formule exacte de l'article : `(near − further)` annualisé par l'écart
  d'expiry (`round(days/30)` mois), risk-ajusté, lissé EWMA sur les spans
  5/20/60/120 (`min_periods=span` : un span sans historique est omis),
  scalé par le scalaire Carver **30** (p.216), capé ±20 ;
- `tests/test_carry_forecast.py` — 15 tests CPU (exemple dollar/an de
  l'article, contango/backwardation, gap nul → None, cap symétrique,
  `min_periods`, décroissance géométrique d'un choc ancien, sémantique
  `ewm(span, adjust=True)` sur constante et 2 points) ;
- dans `main_carver13.py`, le stub c.1107 (ratio front/deferred,
  annualisation ×4 « mild ») est **remplacé** par `_annualized_carry(near,
  further, near_exp, further_exp)` + `_carry_forecast(history)` qui
  délèguent au module pur — **toujours pas appelés depuis `_rebalance`**
  (`CARVER_CARRY_WEIGHT = 0.0` inchangé) : l'activation du blend 60/40 est
  la tranche 3, avec les closes et expirys réels de la chain API QC Cloud
  et les backtests dev/OOS ≥ 2016-2026 de l'acceptance #17320.

La phrase historique ci-dessus (« passer les deux closes réelles ») décrivait
l'interface du stub ratio-based ; la formule Carver-true exige **aussi les
deux expirys** (l'annualisation en dépend). Le choix FDM-Table-52-vs-breadth
et l'harmonisation des scalaires trend (approximation sqrt du #13 vs
Table 29) sont explicitement reportés à la tranche 3, à trancher sur
mesure (acceptance #17320).

**Addendum 2026-09-22 (semis #17320, tranche 3) — le blend 60/40 est ACTIF.**
`CARVER_CARRY_WEIGHT = 0.4`. Câblage livré :

- `on_data` accumule par ticker une historique bornée (`CARRY_HISTORY_MAX =
  130` barres) d'observations carry **risk-ajustées** : pour chaque symbole
  continu, la chaîne (`data.future_chains`) est triée par expiry, la paire
  near/further est pricée sur les bars daily, et l'observation est
  `risk_adjusted_carry(near−further annualisé, closes du continu)` — le
  dénominateur étant le risque quotidien en price terms (EWMA_32 des
  |retours| × dernier prix, × √256), les deux jambes du ratio en $/an ;
- le filtre d'univers passe de 0-90 à **0-200 jours** : les contrats
  trimestriels ont leurs expiries successives à ~90 jours d'écart, un
  filtre à 90 jours exclut le contrat further que la jambe carry doit
  pricer ;
- `_rebalance` appelle `_carry_forecast(history)` puis `blend_forecasts`
  (helper pur) : `(1−w)·trend + w·carry` avec `w = 0.4`, et
  **renormalisation de jambe** — tant qu'aucun span de lissage (5/20/60/120)
  n'a son `min_periods`, la jambe carry est `None` et le poids se reporte
  sur la trend (pas d'affaiblissement silencieux à 0.6×) ;
- trois fonctions joined au module pur (`daily_price_risk`,
  `risk_adjusted_carry`, `blend_forecasts`) + 10 tests CPU (total 25) ;
- instrumentation REPAIR-9 : chaque passe de chaîne compte son issue
  (`no_chain`/`no_pair`/`no_bars`/`formula_none`/`updates`) et le log de fin
  porte `histories_filled` — le nombre de tickers dont la jambe carry
  contribue réellement (18 attendus). C'est le diagnostic qui tranche le
  risque résiduel du design (des chaînes daily qui ne se peuplent pas)
  sans second backtest.

Restent la tranche 4 : backtests QC Cloud dev/OOS ≥ 2016-2026 (annoncés sur
le dashboard, projet dédié 36488678) et verdict BEATS/NO BEATS/INCONCLUSIVE
sur les deux fenêtres — plus les arbitrages reportés (FDM-Table-52 vs
breadth, harmonisation des scalaires trend) à trancher sur mesure.

**Addendum 2026-09-22 (semis #17320, tranche 4) — verdict : NO BEATS sur les
trois fenêtres.** Dates paramétrables (`$start`/`$end` YYYYMMDD, défauts
2016-2026 inchangés) ; trois runs depuis le même compile (projet 36488678) :

| Fenêtre | Run | Sharpe | CAR | PnL | MaxDD | Ordres |
|---|---|---|---|---|---|---|
| Full 2016-2026 | `b35d302d` | **−0.19** | −31.9 % | −$98 382 | **99.8 %** | 3 104 |
| Dev 2016-2021 | `27d2de09` | **−0.311** | −59.7 % | −$98 381 | **99.8 %** | 3 098 |
| OOS 2021-2026 | `2f590dcd` | **−0.128** | −54.3 % | −$98 874 | **99.4 %** | 1 269 |

MaxDD lus à `read_backtest` sur les trois runs (99.800 % / 99.800 % / 99.400 %).
Les MaxDD 98.0 / 98.2 % cités ailleurs dans ce README sont ceux **d'autres
runs** — le post-fix `dc766352` (98.0 %) et les sondes `0f906bb8` / `24b322ef`
(98.2 %, projet 36719632) — pas de ces trois fenêtres.

Verdict conforme à la règle C (multi-fenêtres, jamais « promising ») :
**NO BEATS**, cohérent avec le verdict de la famille #13 (trend-only,
Sharpe −0.168/−0.231) et avec le retour communauté de l'article #16001
(Sharpe ~0,1 depuis 2015). L'ajout de la jambe carry **n'inverse pas** la
pente — il l'aggrave sur la fenêtre full.

**Finding diagnostique ouvert** (le + important pour la suite) : la perte
~98 % du capital et le MaxDD mesuré (99.8 / 99.8 / 99.4 %) sur CHAQUE fenêtre
sont un régime de ruine, pas une mauvaise année — un portfolio trend+carry à
18 futurs ne perd pas 99 % partout par hasard. Hypothèse principale, non confirmée faute de logs (qc-mcp-lite n'expose
pas le log du run) : **saturation de la jambe carry** — des ratios
gap-annualisé/risque-annualisé grands font toucher le cap ±20 en permanence,
40 % du blend devient un pari directionnel maximal par instrument, amplifié
par le multiplicateur de vol (jusqu'à ×2) et le breadth (jusqu'à ×2) sur
marge IBKR d'un compte de $100k. Le scalaire carry 30 (p.216) suppose une
échelle de carry risk-ajusté typique ~0,3 ; l'instrumentation livrée en
tranche 3 (`histories_filled`, compteurs par issue de chaîne) est l'organe
qui confirmera — sa lecture exige les logs complets du run (UI web ou MCP
full), repoussée au suivi #17320. Les arbitrages reportés (scalaires sqrt vs
Table 29, FDM-Table-52 vs breadth) restent ouverts et sont désormais
motivés par ce finding.

**Addendum 2026-10-31 (#23824) — la ruine vient d'abord du dimensionnement
sur marge.** Des compteurs passifs (`set_runtime_statistic`, relus par
`read_backtest` sans le log du run) mesurent maintenant ce que le finding
ci-dessus supposait. Sur un contrat à terme, `set_holdings` dimensionne la
position sur la **marge initiale**, pas sur le notionnel : un poids de 0,05
achète des contrats dont la marge vaut 5 % du portefeuille, soit un notionnel
10 à 20 fois plus grand. Le plafond du breadth multiplier (« soft cap on gross
leverage ») bornait donc une somme de marges, pas l'exposition.

Le correctif (`fix=on`, défaut) dimensionne en contrats entiers sur le
notionnel, `round(poids × valeur du portefeuille / (prix × multiplicateur))`,
et envoie l'écart par `market_order`. `fix=off` rejoue l'ancien chemin : ses
5 046 ordres sont identiques, un à un, à ceux du code de `main`. Le paramètre
`cash` lance le même compile à un autre capital de backtest.

La formule vit dans `notional_sizing.py`, module pur (patron
`breadth_multiplier.py`) que la branche `fix=on` importe :
`tests/test_notional_sizing.py` la vérifie hors du runtime QC, avec des
multiplicateurs de 1, 50 et 1 000, l'arrondi à 0 contrat, les garde-fous
(poids nul, prix ou multiplicateur non positif) et la position détenue, lue
arrondie plutôt que tronquée.

Runs du 2026-10-31, projet 38722439, dans l'espace QC sponsorisé, qui tronque
la fin du backtest : la dernière donnée lue est du 2026-08-02. L'exposition est
la somme des valeurs absolues des positions rapportée à la valeur du
portefeuille, échantillonnée à chaque rebalancement après le warmup.

| Bras | Run | Exposition brute (méd. / p90 / max) | Cibles arrondies à 0 contrat | Ordres | dont appels de marge | dont liquidations à l'échéance | Sharpe QC | CAR | MaxDD |
|---|---|---|---|---|---|---|---|---|---|
| code de `main`, 100 k | `3d7d03b1` | non instrumenté | — | 5 046 | 1 556 | 74 | 0.237 | −33.5 % | 100 % |
| `fix=off`, 100 k | `e7ca126b` | 0.00 / 56.2 / 192.1 | — | 5 046 | 1 556 | 74 | 0.237 | −33.5 % | 100 % |
| `fix=on`, 100 k | `bcf50b4b` | 0.35 / 1.15 / 8.13 | 16 359 / 17 834 | 201 | 39 | 30 | −0.452 | ruine le 2020-05-19 | 117.8 % |
| `fix=off`, 2 M | `08a0884a` | 0.00 / 41.4 / 182.6 | — | 8 314 | 2 138 | 121 | −0.101 | −49.6 % | 100 % |
| `fix=on`, 2 M | `87723ec5` | 2.77 / 3.31 / 10.64 | 2 565 / 17 782 | 3 847 | 172 | 449 | −0.442 | ruine le 2020-05-19 | 118.8 % |
| `fix=on`, 2 M, dev 2016-2021 | `ae07629d` | identique au run complet | 2 565 / 17 782 | 3 847 | 172 | 449 | −0.442 | ruine le 2020-05-19 | 118.8 % |
| `fix=on`, 2 M, OOS 2021-2026 | `8d5bc88f` | 2.57 / 3.08 / 4.26 | 6 096 / 24 063 | 3 940 | 0 | 523 | −0.539 | −12.7 % | 58.1 % |

Lecture :

- **Le chemin sur marge est ruiné à tout capital.** À 100 k comme à 2 M,
  l'exposition atteint 40 à 56 fois la valeur du portefeuille au 90ᵉ centile,
  et un quart à un tiers des ordres sont des appels de marge. La médiane à 0.00 dit
  que, la majeure partie du temps, le portefeuille ruiné ne porte plus de position.
  Le Sharpe positif du témoin est celui que QC calcule sur un portefeuille ruiné : il
  ne se lit pas comme une performance.
- **À 100 k, les contrats entiers n'expriment pas les poids.** 92 % des cibles
  non nulles s'arrondissent à 0 contrat ; seuls six instruments (ZC, ZS, CL,
  ZW, RB, NG) traitent, et un seul contrat pèse encore jusqu'à 8 fois la
  valeur du portefeuille. C'est pourquoi le verdict se mesure à 2 M, où 14 %
  des cibles (25 % sur l'OOS) s'arrondissent encore à 0 contrat.
- **Un second défaut, distinct du dimensionnement, ruine le bras corrigé à
  100 k comme à 2 M : les positions ne roulent pas.** `_rebalance` lit la
  position et envoie l'ordre sur le seul contrat mappé (#16051). Au changement
  de contrat, la position sur l'ancien reste ouverte jusqu'à son échéance
  (« Liquidate from delisting », 30 à 523 ordres selon le bras). Instance
  mesurée dans les deux runs complets : une position courte sur `CL19M20`,
  gardée après le passage à `CL22N20` le 27 avril 2020, est fermée le 19 mai
  par un appel de marge rempli à 70,0, quand `CL22N20` se remplit à 31,88 à la
  même minute. Suivi : **#23841**.
- **Le témoin ne reproduit pas `b35d302d`** (3 104 ordres, Sharpe −0.19),
  alors que `main_carver13.py` n'a pas changé depuis #19408. Les deux runs
  diffèrent par l'espace QC, la fin tronquée et un mois de données ; la cause
  de l'écart n'est pas établie. Seules les comparaisons entre runs du même jour
  sont tenues ici.

**Verdict (#23824).** Le correctif borne l'exposition. À 2 M, l'exposition
brute médiane passe de 0.00 (portefeuille ruiné) à 2.77, son maximum de 182.6 à
10.64, et les appels de marge de 2 138 à 172. Sur l'OOS 2021-2026, qui ne
contient pas mai 2020, il ne reste aucun appel de marge et l'exposition ne
dépasse pas 4.26. Le code corrigé reste **NO BEATS** : sur l'OOS, Sharpe QC
−0.539, CAR −12.7 %, MaxDD 58.1 %, sous le cash. Ce n'est pas encore le verdict
de la stratégie de Carver, car le bras corrigé garde le défaut de roulement
(#23841) : 523 positions tenues jusqu'à l'échéance sur l'OOS, et une ruine sur
les fenêtres qui couvrent mai 2020. Le verdict de la stratégie reste
**INCONCLUSIVE** jusqu'à la correction de #23841, qui rejouera ces bras. Un
backtest QC est déterministe à code et données fixés : la dispersion entre
graines de la règle multi-seed ne s'applique pas, la robustesse se lit entre
fenêtres.

**Addendum 2026-11-01 (#23841) — le roulement retire la ruine, pas la
perte.** `_rebalance` lisait et passait ses ordres sur le seul contrat mappé
(#16051) : au changement de contrat, la position sur l'ancien restait ouverte
jusqu'à son échéance. Le paramètre `roll` (défaut `on`, actif avec `fix=on`)
compare maintenant la cible à la somme des positions sur **tous** les contrats
de l'instrument, ferme toute position sur un contrat qui n'est plus mappé et
porte la cible sur le contrat mappé. La règle d'ordres vit dans
`contract_roll.py`, module pur que `tests/test_contract_roll.py` vérifie hors
du runtime QC (instance `CL19M20` → `CL22N20`, report avec redimensionnement,
report vers une cible nulle, doublon déjà construit, arrondi). Trois compteurs
passifs (`set_runtime_statistic("roll", …)`) comptent les roulements, les
remplissages étiquetés « Liquidate from delisting » et ceux étiquetés « Margin
Call ». `roll=off` rejoue le chemin de #23824 : sur l'OOS, ses 3 941 ordres
sont identiques, un à un, à ceux du run `9b9b539a` (code de #23824 après
extraction de `notional_sizing.py`), compteurs d'exposition compris. Les bras
`fix=off` ne passent pas par cette branche et restent ceux du tableau
précédent.

Runs du 2026-11-01, même projet et même espace QC, mêmes fenêtres.

| Bras | Run | Exposition brute (méd. / p90 / max) | Cibles arrondies à 0 contrat | Ordres | Roulements | dont appels de marge | dont liquidations à l'échéance | Sharpe QC | CAR | MaxDD |
|---|---|---|---|---|---|---|---|---|---|---|
| `roll=on`, 100 k | `b6916bee` | 0.18 / 0.68 / 1.67 | 41 952 / 44 322 | 239 | 50 | 0 | 0 | −0.515 | −3.2 % | 39.0 % |
| `roll=on`, 2 M | `9d2f0670` | 1.88 / 2.04 / 4.04 | 12 973 / 44 324 | 6 140 | 999 | 0 | 1 | −0.778 | −10.3 % | 71.0 % |
| `roll=on`, 2 M, dev 2016-2021 | `b230c517` | 1.96 / 2.06 / 3.92 | 3 720 / 20 484 | 3 811 | 545 | 0 | 1 | −0.766 | −12.3 % | 54.5 % |
| `roll=on`, 2 M, OOS 2021-2026 | `8f983964` | 1.87 / 2.02 / 4.08 | 7 565 / 24 064 | 3 175 | 514 | 0 | 0 | −1.282 | −17.6 % | 67.5 % |
| `roll=off`, 2 M, OOS 2021-2026 (témoin) | `89cbe34d` | 2.57 / 3.08 / 4.26 | 6 105 / 24 081 | 3 941 | 0 | 0 | 523 | −0.540 | −12.7 % | 58.2 % |

Lecture :

- **Les liquidations à l'échéance disparaissent, et la ruine de mai 2020 avec
  elles.** Sur l'OOS, elles passent de 523 à 0. Sur la fenêtre dev comme sur
  la fenêtre complète, elles passent de 449 à 1 et les appels de marge de 172
  à 0. La position `CL19M20` est fermée le
  27 avril 2020 dans le même rééquilibrage que l'ouverture sur `CL22N20`. À
  100 k comme à 2 M, les fenêtres qui couvrent mai 2020 ne finissent plus en
  valeur de portefeuille négative.
- **Le cas résiduel est un contrat qui ne se traite plus.** Sur les fenêtres
  dev et complète, qui partent du même état, c'est `SI27F16` (argent, échéance
  janvier 2016, en mois de livraison) : ses
  ordres du 15 et du 18 janvier ne sont remplis que le 20 au soir, après le
  changement de mapping, puis les ordres de clôture envoyés à partir du 21
  restent soumis sans remplissage et sont annulés le 28, jour où le moteur
  liquide la position à l'échéance. Le roulement envoie la clôture ; c'est
  l'absence d'échange sur l'ancien contrat qui la laisse en attente. Ces
  ordres en attente ne sont pas lus par `_rebalance`, qui renvoie donc chaque
  jour un nouvel ordre de clôture : ici aucun n'est rempli, mais un
  remplissage tardif les aurait cumulés. Le même angle mort existe sur le
  chemin `roll=off` (ordres d'un jour férié remplis le lendemain).
- **Sans roulement, l'OOS portait une exposition en plus.** Entre le
  changement de mapping et l'échéance, l'ancien chemin gardait la position sur
  l'ancien contrat **et** en ouvrait une sur le nouveau : avec le roulement,
  l'exposition brute médiane passe de 2.57 à 1.87, et la volatilité annuelle
  de 0.197 à 0.119.
- **La perte augmente pourtant sur l'OOS** : Sharpe QC −1.282 contre −0.540,
  CAR −17.6 % contre −12.7 %. Les frais ne l'expliquent pas (11,7 k contre
  11,6 k sur 2 M). Les deux bras ne diffèrent que par les positions gardées
  sur les anciens contrats jusqu'à leur échéance, et, par elles, par la valeur
  de portefeuille qui dimensionne les cibles. La contribution de ces positions
  n'est pas mesurée séparément : la cause de l'écart n'est pas établie.

**Verdict (#23841).** Le roulement retire le défaut qui ruinait le bras
corrigé : à 2 M, aucune fenêtre ne finit ruinée, et sur la fenêtre complète
il ne reste aucun appel de marge et une seule liquidation à l'échéance, le cas
`SI27F16` ci-dessus. Avec le dimensionnement au notionnel et le roulement, la
stratégie de Carver telle qu'implémentée ici est **NO BEATS** sur les trois
fenêtres à 2 M : Sharpe QC −0.778 sur la fenêtre complète (CAR −10.3 %, MaxDD
71.0 %), −0.766 sur la fenêtre dev, −1.282 sur l'OOS. À 100 k, où 95 % des
cibles s'arrondissent à 0 contrat, il vaut −0.515. Les quatre bras perdent, et
font donc moins bien que le cash. Ce verdict remplace l'**INCONCLUSIVE** de
#23824, qui attendait cette correction. Il ne dit pas pourquoi la stratégie
perd. Il est mesuré dans l'espace QC sponsorisé, dont la fin est tronquée au
2026-08-02. L'angle mort des ordres en attente reste à corriger avant toute
nouvelle mesure de ce code.

**Addendum 2026-11-03 (#23962) — les ordres en attente entrent dans le
rééquilibrage.** `_rebalance` comparait la cible aux seules positions
remplies : un ordre soumis mais pas encore rempli (contrat qui ne se traite
plus, jour férié) était renvoyé au rééquilibrage suivant, et les deux
pouvaient être remplis ensemble. Le paramètre `orders` (défaut `net`) lit
maintenant les ordres ouverts de l'instrument et leur reste non rempli avant
d'envoyer quoi que ce soit. En `net`, ce reste est retranché de l'écart à la
cible : un ordre déjà en route n'est pas renvoyé, seul l'écart résiduel part.
En `cancel`, les ordres en attente du contrat sont annulés et l'écart complet
est renvoyé. `off` rejoue le chemin de #23841. La règle vit dans
`open_order_netting.py` (#23994), module pur que
`tests/test_open_order_netting.py` vérifie hors du runtime QC ;
`main_carver13.py` lit les tickets ouverts et applique la décision, sur tous
les contrats de l'instrument avec `roll=on`, sur le seul contrat mappé avec
`roll=off` (ce chemin garde les anciens contrats jusqu'à leur échéance, leurs
ordres comme leurs positions). Trois compteurs passifs
(`set_runtime_statistic("orders", …)`) comptent les ordres que l'ancien chemin
renvoie alors qu'un ordre du même contrat est encore ouvert (`would_resend`),
ceux que `net` évite (`avoided`) et les annulations de `cancel` (`cancelled`).

Runs du 2026-11-03, même projet et même espace QC, mêmes fenêtres. La fin des
données de cet espace avance avec la date du run : elle a gagné deux jours
depuis les runs du 2026-11-01, sur l'OOS et la fenêtre complète. La fenêtre
dev, qui finit en 2021, n'est pas concernée. Aucun bras n'a d'appel de marge.

| Bras | Run | Exposition brute (méd. / p90 / max) | Ordres | Roulements | dont liquidations à l'échéance | Renvois de l'ancien chemin / évités / annulés | Sharpe QC | CAR | MaxDD |
|---|---|---|---|---|---|---|---|---|---|
| `off`, 2 M, OOS 2021-2026 (témoin) | `6da1fe69` | 1.87 / 2.02 / 4.08 | 3 177 | 514 | 0 | 66 / 0 / 0 | −1.272 | −17.4 % | 67.5 % |
| `net`, 2 M, OOS 2021-2026 | `a33f7812` | 1.88 / 2.04 / 2.31 | 3 147 | 488 | 0 | 55 / 55 / 0 | −1.225 | −16.8 % | 65.8 % |
| `cancel`, 2 M, OOS 2021-2026 | `3a5f00ed` | 1.88 / 2.04 / 2.29 | 3 216 | 503 | 0 | 55 / 0 / 61 | −1.224 | −16.8 % | 65.9 % |
| `net`, 2 M, dev 2016-2021 | `ccfb0a73` | 1.96 / 2.05 / 2.31 | 3 695 | 508 | 0 | 82 / 75 / 0 | −0.734 | −11.7 % | 53.1 % |
| `cancel`, 2 M, dev 2016-2021 | `8aec4893` | 1.96 / 2.05 / 2.27 | 3 909 | 526 | 0 | 91 / 0 / 102 | −0.695 | −11.1 % | 52.5 % |
| `net`, 2 M | `13ec07f6` | 1.89 / 2.03 / 2.31 | 6 022 | 945 | 0 | 128 / 121 / 0 | −0.784 | −10.3 % | 71.4 % |
| `cancel`, 2 M | `d55dd63a` | 1.89 / 2.03 / 2.37 | 6 331 | 976 | 0 | 133 / 0 / 152 | −0.783 | −10.3 % | 71.8 % |
| `net`, 100 k | `4a6d92c0` | 0.18 / 0.68 / 1.67 | 232 | 50 | 0 | 2 / 2 / 0 | −0.512 | −3.1 % | 38.4 % |
| `cancel`, 100 k | `d8fdccf2` | 0.18 / 0.68 / 1.67 | 230 | 50 | 0 | 2 / 0 / 2 | −0.502 | −3.0 % | 37.7 % |
| `net`, `roll=off`, 2 M, OOS 2021-2026 | `7a78e5c5` | 2.57 / 3.08 / 4.18 | 3 863 | 0 | 523 | 58 / 57 / 0 | −0.533 | −12.5 % | 58.4 % |

Lecture :

- **Le témoin rejoue #23961 ordre par ordre.** Avec `orders=off`, les 3 175
  premiers ordres de l'OOS sont identiques, un à un, à ceux de `8f983964`,
  compteurs d'exposition et de roulement compris. Les deux ordres en plus sont
  datés du 4 et du 5 août 2026, les deux jours de données gagnés.
- **Les renvois étaient bien remplis ensemble.** On appelle cumul un contrat
  dont au moins deux ordres, envoyés des jours différents, sont remplis le
  même jour. Dans les ordres du témoin, on compte 54 cumuls, tous dans le
  même sens ; 81 sur la fenêtre dev de #23841 (`b230c517`), dont 80 dans le
  même sens. Avec `cancel`, il n'en reste aucun sur la fenêtre dev. Avec
  `net`, il en reste 15 sur la fenêtre dev, dont 5 dans le même sens, et les
  ordres suivants n'y portent plus que l'écart résiduel, pas un renvoi de
  l'ordre en attente. Ces comptes se refont avec `count_cumulated_fills.py`
  sur les journaux d'ordres, conservés hors dépôt avec les plans, empreintes
  et statistiques des runs, sous `QC-traces/23962-carver13-open-orders/`.
  L'exposition brute maximale passe de 4.08 à
  2.31 sur l'OOS à 2 M, et de 4.04 à 2.31 sur la fenêtre complète ; la
  médiane et le p90 bougent à peine.
- **Le cas `SI27F16` de #23841 était lui-même un cumul.** Dans `b230c517`, les
  ordres du 14, du 15 et du 18 janvier 2016 (−3, −2, −2) sont remplis
  ensemble le 20 : la position sur l'ancien contrat atteint −7, et c'est
  cette position que les ordres de clôture ne parviennent plus à fermer. Avec
  `net`, les ordres du 15 et du 19 ne portent que l'écart au reste en attente,
  et les remplissages du 20 ramènent la position à 0. Avec `cancel`, les
  ordres du 14, du 15 et du 18 sont annulés l'un après l'autre avant tout
  remplissage. Dans les deux modes, la dernière liquidation à l'échéance des
  fenêtres dev et complète disparaît.
- **`net` est retenu par défaut.** Les deux modes donnent le même résultat à
  2 M sur l'OOS et sur la fenêtre complète (Sharpe QC à 0.001 près). Sur la
  fenêtre dev, `cancel` fait −0.695 contre −0.734. `cancel` passe plus
  d'ordres (3 216 contre 3 147 sur l'OOS, 6 331 contre 6 022 sur la fenêtre
  complète), puisqu'il annule puis renvoie. `net` laisse en place l'ordre
  déjà parti et ne dépend pas de l'acquittement d'une annulation. En
  backtest, l'annulation est immédiate. Chez un courtier, elle peut arriver
  après le remplissage, et l'ordre renvoyé s'ajouterait alors à celui qui
  vient d'être rempli. Ce risque n'est pas mesuré ici. En retour, `net`
  suppose que le reste en attente finisse par se remplir, y compris quand
  l'ordre envoyé compense un reste plus grand que l'écart à la cible. Tant
  que ce reste est ouvert, la position tenue diffère de la cible de ce
  reste ; s'il est annulé ou expire, il sort des ordres vivants et le
  rééquilibrage suivant repart des seules positions.
- **Sans roulement, la règle ne joue que sur le contrat mappé.** Avec
  `roll=off`, `net` évite 57 renvois et passe 3 863 ordres contre 3 941 pour
  `89cbe34d`. Les 523 liquidations à l'échéance restent, puisque ce chemin
  garde les anciens contrats jusqu'à leur échéance.

**Verdict (#23962).** Les deux modes retirent les ordres renvoyés en double.
Avec le roulement, il ne reste plus aucune liquidation à l'échéance sur
aucune fenêtre, et l'exposition brute maximale reste sous 2.4 à 2 M. Le
verdict de #23841 ne change pas : **NO BEATS** sur les trois fenêtres à 2 M
(Sharpe QC −0.784 sur la fenêtre complète, −0.734 sur la fenêtre dev, −1.225
sur l'OOS, en `net`) et à 100 k (−0.512). Ce correctif porte sur la
cohérence des ordres. La cause de la perte en reste hors, et n'est pas
établie.

### Note — FDM requalifié en breadth multiplier (c.1109 REPAIR-3 + c.1111 REPAIR-5)

Le préflight adjoint po-2025 (`msg-20260911T043805-i7tl0g` pour c.1109,
puis `msg-20260911T053342-rwwap4`) a détecté deux défauts sémantiques
successifs sur la formule livrée c.1107 (`sum(|f|)/sqrt(sum(f^2))`
clip `[1, 2]`) :

**c.1109 REPAIR-3 — formule n'est PAS une pénalité de concentration.**
La formule instantanée ne peut pas pénaliser la concentration sans
estimateur de corrélation exogène : le ratio monte (≥1) quand les
signaux s'alignent, et monte aussi quand ils sont indépendants — c'est
l'inverse de l'intention Carver. `_fdm` est renommé `_breadth_multiplier`.

**c.1111 REPAIR-5 — formule est sign-invariant.** L'adjoint a observé
que `abs(float(f))` efface les signes, donc `[10,10]` et `[10,-10]`
rendent **le même** `breadth = sqrt(2)`. La métrique mesure donc
strictement la **largeur effective des magnitudes absolues** (effective
breadth of absolute magnitudes), pas l'alignement directionnel, ni le
book unidirectionnel, ni une pénalité Carver-true. La prose antérieure
qui disait « bonus quand le book est unidirectionnel / aligned »
(REPAIR-3 c.1109) ou « sign-invariant magnitude concentration »
(REPAIR-5 c.1111) avait tort sur ce point : `|f|` retire le signe à
l'entrée, le multiplier est par construction sign-invariant. Le signe
des forecasts est préservé séparément, en aval, par le ratio
`forecast / abs_sum` dans `_rebalance`.

**c.1113 REPAIR-7 — formule mesure une largeur effective, pas une
concentration** (correction sémantique par adjoint po-2025 habilité
n°3 (#15069)). Le ratio `sum(|f|)/sqrt(sum(f^2))` range de
**1.0** (une magnitude domine, le reste à 0 — concentration MAXIMUM)
à **sqrt(N)** (toutes les magnitudes égales — concentration ZÉRO) :
c'est l'**inverse** d'une mesure de concentration. Appeler cela «
magnitude concentration » dans les itérations précédentes inversait
la sémantique. La formule mesure une **largeur effective des magnitudes
absolues** (effective breadth of absolute magnitudes, INVERSE
concentration).

**REPAIR-5 c.1111** (honnêteté référentielle, par
adjoint po-2025 habilité n°3 urne `delivered` (#15069)) :
- Docstring `_breadth_multiplier` reformulée « sign-invariant effective
  breadth of absolute magnitudes » ; retrait des claims « one-directional
  / aligned » et « magnitude concentration » ; précision que seul le
  multiplier est sign-invariant, le poids final préserve le signe.
- Clip `[1, 2]` décrit comme « soft cap on gross leverage » (lorsqu'une
  magnitude domine, leverage capé à 1x ; lorsque les magnitudes sont
  étalées, leverage amplifié jusqu'à 2x).
- `config.json` corrigé : « Carver FDM with corrected clip [1,2] » →
  « breadth multiplier clip [1, 2] — sign-invariant effective breadth of
  absolute magnitudes / INVERSE concentration, NOT Carver FDM,
  REPAIR-3 c.1109 + REPAIR-5 c.1111 + REPAIR-7 c.1113 ».
- Module docstring mis à jour (NOT a Carver FDM, NOT a directional-
  alignment proxy, NOT a concentration measure).

**REPAIR-6 c.1111 (worker)** : cohérence README ↔ source REPAIR-5 —
le présent paragraphe remplace la note « REPAIR-3 c.1109 seule » qui
disait encore « bonus quand le book est unidirectionnel », et la section
« Statut courant » est étendue avec REPAIR-5 c.1111.

**REPAIR-7 c.1113 (worker)** : cohérence sémantique « effective breadth /
inverse concentration » + test CPU exécutable
`tests/test_breadth_multiplier.py` protégeant le caractère sign-invariant
(4 cas : `[10,10] == [10,-10]`, `[10,0]` clipé à 1, 4 magnitudes égales
clipées à 2, exécution locale sans QC Cloud). Le caractère
sign-invariant n'est plus seulement documenté, il est **protégé par
un test**. Préflight adjoint habilité n°3
`msg-20260911T063424-qnc0q9`.

**Règle d'or** : `_breadth_multiplier` répond à « quelle est la largeur
effective des magnitudes absolues ? » (= inverse concentration), **pas**
à « les magnitudes sont-elles concentrées ? », ni à « les forecasts
sont-ils alignés ? » ni à « le book est-il unidirectionnel ? ». Pour
ces dernières questions, il faut un estimateur signé exogène (moyenne
signée, dispersion signée, corrélation rolling) qui n'est pas dans
cette formule. Le Carver FDM au sens propre (estimateur
signed-correlation rolling) reste une dette de fond (#15549 acceptance
follow-up).

### Note — Retarget delta direct, pas d'aller-retour fabriqué (c.1109 REPAIR-3)

Le préflight adjoint a aussi détecté que `_rebalance` liquidait toutes
les positions investies avant `set_holdings`, ce qui **fabrique** un
aller-retour (1 liquidate + 1 set_holdings = double commission) même
quand la cible est proche de la position actuelle.

**REPAIR-3 c.1109** :
- Liquidation uniquement sur **changement de signe** (long → short ou
  inverse) ou **cible ~ 0**.
- `set_holdings(sym, target_weight)` est idempotent côté broker
  (ajustement à la cible absolue, pas de commission synthétique sur la
  jambe existante quand le signe est conservé).
- Les coûts backtestés deviennent comparables à un rebalancement réel.

Depuis #23824, ce chemin n'est plus que celui de `fix=off`. Sous `fix=on`
(défaut), la cible est un nombre entier de contrats calculé sur le notionnel,
et un seul `market_order` envoie l'écart à la position détenue : un changement
de signe ou une cible nulle relèvent de la même soustraction, sans liquidation
séparée.

### Statut courant (c.1111, lane `myia-po-2027:CoursIA-2` ; mis à jour 2026-09-13, lane `myia-po-2026:CoursIA` ; verdict borné 2026-09-15, lane `myia-po-2023:CoursIA`)
- Le code **compile et tourne sur QC Cloud** (projet dédié `36488678`
  `FuturesTrend-Carver13`) : le verdict SOTA est `SOTA-OK` — les backtests
  réels ont remplacé la compilation statique (historique : `RECOVERABLE-MACHINE`
  c.1111, credentials QC alors absents sur po-2027, résolu par la lane
  `myia-po-2026:CoursIA` **sans transmission de secret**, jambe
  `b7b7217ee540757f3d78167ab9eeea2e` du 2026-09-13). Le chemin d'ordre a été
  réparé par `#16003` / `#16051` (#15992 : 0 ordre → 1447 ordres / 2763
  séances) ; chronologie pré-fix / post-fix : sections « Mesure historique
  pré-fix » et « Post-fix » ci-dessus.
- **Runs mesurés (2026-09-15, same-day, dataset identique, projet 36488678)** :
  code de référence pré-cache `da92396c` — Sharpe **−0.168**, 1447 ordres ;
  candidat fenêtres glissantes #16298 `d461d6af` — Sharpe **−0.231**,
  CAGR −27.1 %, MaxDD 98.2 %, 1433 ordres (l'écart −14 ordres est la
  divergence calendrier feed/bulk documentée dans #16298, sans effet sur le
  verdict : les DEUX runs perdent en absolu).
- **Verdict borné (acceptance #15549) : `NO BEATS` sur le seul périmètre des
  runs Carver en absolu ; `INCONCLUSIVE` pour la comparaison contre la
  baseline ETF v3.1.** Les deux runs ci-dessus ont un Sharpe négatif — sur
  ce périmètre, rien ne bat quoi que ce soit. Mais la comparaison *appariée*
  n'existe pas : capital, sizing, fenêtre et levier restent **non appariés**
  (#15991, main) — un run Carver négatif n'établit pas à lui seul
  l'infériorité *relative*. Le Sharpe 0.944 vs 0.749 de l'article #15989
  (2020-2023, fenêtre favorable courte) n'est **pas confirmé** sur la décade
  2016-2026 — exactement la précaution que la section précédente posait. La
  sous-fenêtre 2020-2023 seule n'a pas été re-mesurée séparément : non
  mesuré, non affirmé. Remarque d'univers : un instrument (SB) ne résout
  jamais de contrat mappé (18/19 effectifs, #16064/#16072) — il ne trade
  pas, le verdict porte bien sur les 18 instruments actifs.
- **REPAIR c.1107** : deux défauts détectés par le préflight adjoint po-2025

  (`msg-20260911T040615-4c08xy`) avant lancement des runs QC Cloud — (a) carry
  proxy identique à EWMAC(8,32), (b) FDM clip à l'inverse de la docstring.
- **c.1063 increment** : scalaire per-horizon `sqrt(slow/32)`, warmup 2x cohérent,

  history bulk 1 call. Détails dans le commit `e41a4eb8d632`.
- **REPAIR-3 c.1109** : FDM requalifié en breadth multiplier (honnêteté référentielle) + retarget delta direct (pas d'aller-retour fabriqué).
  Préflight adjoint po-2025 `msg-20260911T043805-i7tl0g` ; jambe QC po-2026
  suspendue jusqu'au nouveau head exact.
- **REPAIR-5 c.1111** : docstring `_breadth_multiplier` sign-invariant magnitude

  concentration (honnêteté référentielle — l'`abs()` efface les
  signes, `[10,10] == [10,-10]`) + `config.json` Carver FDM stale → breadth
  multiplier sign-invariant. Préflight adjoint po-2025
  `msg-20260911T053342-rwwap4` ; adjoint habilité n°3 urne `delivered`
  (#15069) a pushé le commit `5c316080f10f`. QC demeurait suspendu
  jusqu'à cette dissipation par le worker (REPAIR-6 c.1111 = cohérence prose
  README ↔ source).
- **REPAIR-6 c.1111 (worker)** : cohérence README ↔ source REPAIR-5 — section

  « Note — FDM requalifié » étendue avec le défaut sign-invariant
  (la prose c.1109 disait « bonus quand le book est unidirectionnel », faux) +
  statut courant étendu avec REPAIR-5. Amend borné scope unique
  `FuturesTrend/README.md`. Push `--force-with-lease=refs/heads/feature/15549-carver13-futures:5c316080f10ffcf0dd011a4da1a7ce77dad20277`.
- **REPAIR-7 c.1113 (worker)** : correction sémantique « effective breadth /

  inverse concentration » (honnêteté référentielle, par
  préflight adjoint po-2025 habilité n°3 urne `delivered` (#15069),
  `msg-20260911T063424-qnc0q9`) — la formule `sum(|f|)/sqrt(sum(f^2))` mesure
  une largeur effective (1 = concentré, sqrt(N) = étalé), pas une concentration.
  Source `main_carver13.py` docstring `_breadth_multiplier` refondue + module
  docstring ligne 27-29 ; `config.json` libellé cohérent ; README.md sections
  « Note » et « Statut courant » étendues. Ajout d'un test
  CPU exécutable `tests/test_breadth_multiplier.py` (4 cas : sign-invariant,
  `[10,0]` clipé à 1, 4 magnitudes égales clipées à 2, exécution locale sans
  QC Cloud) — le caractère sign-invariant n'est plus seulement documenté, il est
  **protégé par un test**. Préflight adjoint habilité n°3 : QC demeure suspendu
  jusqu'au nouveau head.

## Sonde 16652 : divergence cache vs bulk frais (invalideur manquant du cache 16076)

Issue #16652 (fille de #16076). Le gain de performance du cache 16076
(fenêtres glissantes seedées par un bulk `history()`, étendues par `on_data`,
invalidées sur changement de contrat mappé) est livré, mais l'écart de
neutralité documenté avec re-baseline n'a pas d'invalideur identifié. La
sonde `probe_cache_vs_bulk_16652.py` compare, chaque jour de rebalance et
pour chaque ticker servi depuis le cache (c.-à-d. NON re-fetché par
l'invalideur production), la fenêtre cachée à un bulk frais.

**Méthode** : sous-classe `CarverThirteenCacheProbe(CarverThirteen)` — le
bras production n'est pas modifié, la sonde n'observe (hook
`_stale_tickers` : après décision production, comparaison du cache contre
bulk frais, exclusivement sur les tickers servis du cache). La forme de la
divergence discrimine les hypothèses : `full-window` (re-scale BACKWARDS_RATIO
sans changement `Mapped` détecté), `head` (décalage de bord de fenêtre),
`tail` (barres on_data ≠ barres bulk récentes — normalisation live ou
désalignement de calendrier), `middle` (révision de données), `length-only`
(dérive de cadence par symbole).

**Exécution** : projet QC dédié `FuturesTrend-Carver13-Probe16652` (36719632),
créé pour ne pas toucher au projet de mesure 36488678 — règle du projet :
seul `main.py` d'un projet est exécuté, un bras séparé exige un projet
séparé. Le `main.py` du projet sonde porte la classe probe ;
`main_carver13.py` y est le portage **au contenu du bras cloud mesuré**
(univers 18 instruments post-#16064, instrumentation `_t_hist`/`_t_fc`,
`raise RuntimeError` final) — à noter que `main_carver13.py` du repo est
stale par rapport à ce bras (univers 19/SB, horloges `_hist_s`) : la sonde
a volontairement sondé le bras qui a couru.

### Faits mesurés (runs 2026-09-19, projet 36719632)

- Run 1 `0f906bb8` (sonde v1, self.log) : 1433 orders, Sharpe −0.231,
  −96.638 %, MaxDD 98.2 %, wall 869.8 s ; compteurs production
  `history_calls=888 cache_served=1876` (888+1876 = 2764 rebalances
  completes). Parité vs bras mesure `dc766352` (2026-09-13 : 1447 orders,
  −96.16 %, MaxDD 98.0 %) : −14 orders sur 6 jours d'ecart de data, coherent
  du piege day-advance (cf [[qc-backtest-dataset-day-advance-confound]]) ;
  le chemin sonde n'ecrit ni dans `_roll_cache` ni dans les orders.
- **Decouverte instrumentale (run 1)** : le stockage logs QC (free tier)
  plafonne a **100 kb/backtest**, consomme des le 2016-02-18 par un flot massif de lignes
  engine-level « Order Error : Insufficient buying power » (non
  supprimables depuis l'algo). Toutes les lignes `PROBE16652` (2016-2026)
  ont ete dropees serveur-side — l'onglet Logs du rapport ne retient que la
  premiere journee. La voie honnete = le canal payload du bras production
  lui-meme : le `raise RuntimeError(payload)` final est retourne **verbatim
  par l'API** (le mecanisme REPAIR-9). Sonde v2 : compteurs + histogramme
  de patterns + 8 premiers exemples DIV prependes au payload.
- Run 2 `24b322ef` (sonde v2, payload carrier) : metriques **bit-identiques**
  au run 1 (1433 orders, Sharpe −0.231, −96.638 %, MaxDD 98.2 %) — preuve
  de determinisme read-only de la sonde entre v1/v2. Payload :
  `compared_days=2763 divergent_days=448 (16.2 %) divergent_ticks=913
  patterns={head: 581, length-only: 320, tail: 12}` — **zero** `full-window`,
  **zero** `middle`. Premieres divergences : 2016-01-11, tickers 6E/6B/6J
  (pattern `tail`, n_bad 1→3 bars sur 584-586, max_rel jusqu'a 4.65e-02,
  mapping stable `map=X/X`, days_since_fetch 1-6).

### Verdict

**L'hypothese de l'invalideur manquant est REFUTEE sur les donnees du jour.**
Aucune divergence `full-window` (re-scale BACKWARDS_RATIO sans flip `Mapped`)
ni `middle` (revision de donnees) n'est observee : il n'y a **pas d'evenement
d'invalidation manque a attraper**. 98.7 % des 913 divergences ticker-jour
sont `head` (581, decalage du bord ancien de fenetre) et `length-only` (320,
derive de longueur par symbole) — l'ecart de **conventions de calendrier**
entre le chemin `on_data` (deque alimentee au fil des barres, barre en
formation incluse selon le flux) et le chemin `history()` (calendrier bulk) ;
les 12 `tail` restantes sont des ecarts de valeur de derniere barre
(6E/6B/6J debut 2016, mapping stable) — la classe B de la sonde #16076.
Le compte de 448 jours divergents reproduit **exactement** la sonde #16076
(run `b1c14d1c`, 2026-09-15) sur un autre jour de data : corroboration
croisee. Conclusion identique au hardening #16076 refute : le residuel n'est
pas rattrapable par un meilleur invalideur ; le corriger exigerait de
**repliquer les conventions de calendrier du bulk** dans la construction du
cache (inclusion de barre en formation), mecanisme distinct — a inscrire en
follow-up seulement si la neutralite exacte cache-vs-bulk devient un critere
(impact mesure ~1 % d'orders, cf l'ecart 1447/1461 documente en 16076).

## Références

- Curtis Faith (2007), *Way of the Turtle* — règles de trend-following Donchian.
- Moskowitz, Ooi & Pedersen (2012), *Time Series Momentum* — trend-following multi-actifs.
- Carver, Robert (2023), *Advanced Futures Trading Strategies: 30 Fully Tested
  Strategies for Multiple Trading Styles and Time Frames*, Harriman House,
  ISBN 9780857199683 — source primaire de la stratégie n° 13 (EWMAC + carry +
  vol-régime + FDM).
- QuantConnect research article #15989 (Derek Melchin, 2026-01-02) — recréation
  pédagogique de la stratégie n° 13 sur QC Cloud.
- Analyse détaillée : `research.ipynb`.
