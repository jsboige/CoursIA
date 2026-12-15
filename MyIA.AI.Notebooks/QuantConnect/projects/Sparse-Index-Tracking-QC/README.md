# Sparse-Index-Tracking-QC

**Classe d'actifs :** Actions US (40 large/mega caps) · **Benchmark :** SPY

**ID projet Cloud :** 35957711 · **Issue :** #14062

## Description

Sparse index tracking sous contrainte de cardinalité, sur **données réelles** : suivre SPY avec
un sous-ensemble réduit d'actions (K ∈ {6, 8, 10}) plutôt que d'optimiser sans contrainte de cardinalité sur l'univers candidat complet.
Versant « épreuve du réel » du compagnon de méthode
[App-24 — Sparse index tracking walk-forward](../../../Search/Part3-Cas-pratiques/App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb)
(série Search), qui pose le même problème en CP-SAT sur données synthétiques à vérité
connue. App-24 porte le modèle et le validateur ; ce projet porte le test sur prix réels avec un
backtest QC Cloud et des coûts explicites. Les deux artefacts forment **une recherche, deux
lectures** : le notebook pédagogique reprend les résultats autoritatifs de ce projet sans relancer
une seconde recherche de marché.

### Distinction de moteur (documentée honnêtement)

| Dimension | App-24 (méthode) | Ce projet (réel) |
|---|---|---|
| Solveur | OR-Tools CP-SAT, lots entiers | `scipy.optimize.nnls` + **énumération exacte sur short-list** |
| Optimalité | globale, statut/borne/gap | exacte **dans** la short-list de 12 (classement par corrélation = filtre heuristique) |
| Contraintes | cardinalité exacte, secteurs, turnover dur | cardinalité exacte à la sélection, no-trade band (pas de secteur/turnover dur) |
| Données | synthétiques à vérité connue | réelles (yfinance en recherche, QC Cloud en backtest) |

Cette implémentation QC choisit délibérément SciPy NNLS et une énumération bornée afin de garder
l'algorithme cloud directement reproductible. Ce n'est pas un faux CP-SAT : le sélecteur est un
compromis distinct et documenté (cf. `main.py` et notebook section 2), sans revendiquer les bornes
ni les contraintes supplémentaires d'App-24.

### Protocole walk-forward (miroir d'App-24 section 5)

- Rebalancement trimestriel (63 jours ouvrés).
- À chaque date $t$ : **calibration** = 252 rendements se terminant 63 jours avant $t$ (sélection
  de la short-list et de tous les sous-ensembles K) ; **validation** = les 63 rendements
  précédant $t$ (choix de K) ; le trimestre tradé $(t, t+63]$ est le bloc **test**, jamais consulté.
- À chaque rebalancement, la décision n'utilise que les 315 rendements antérieurs : la période de
  calibration/validation est distincte du trimestre OOS qui suit. QC charge cette histoire avant
  la première décision via `set_warm_up(316, Resolution.DAILY)` ; la simulation yfinance, elle,
  matérialise explicitement 316 jours non tradés avant son premier bloc test.
- **Validateur indépendant** (App-24 section 4) : budget, cardinalité ≤ K, poids minimum
  re-vérifiés depuis le seul vecteur de poids après chaque construction.
- Coûts : **5 bps par transaction** sur le notionnel via `PercentFeeModel` (pattern canonique du
  dépôt, cf `Portfolio-IBKR-Coinbase-Hybrid/main.py`), identiques dans les deux modes, sans
  slippage (effet des frais isolé).

## Comment exécuter

### QC Cloud

Projet 35957711. Téléverser `main.py`, compiler, puis lancer les deux backtests (même compile,
seul le paramètre change) :

- `sparse-K6-8-10-2015-2026-5bps-v3` — paramètres `{"mode": "sparse", "fee_bps": "5"}`
- `full-baseline-40assets-2015-2026-5bps-v3` — paramètres `{"mode": "full", "fee_bps": "5"}`

Période codée en dur : **2015-01-01 → 2026-08-31** (fenêtre figée, reproductible).

### Recherche locale

`research.ipynb` (kernel `python3`, yfinance) : reproduction pédagogique du sélecteur et du
walk-forward, trois exercices, comparaison des métriques actives (RMSE, biais, TE annualisée).

## Métriques de backtest (QC Cloud, 2026-09-01)

Ces mesures précèdent le correctif du compteur de séances ; la section suivante donne les
mesures après correctif, sur la même fenêtre.

Compile post-fix `f0bae9eb9f6c939282d0a5bee3550c17-a949cff13b22a93502bd62ec59ac0e0a`
(`BuildSuccess`, 0 erreur), mêmes dates 2015-01-01 → 2026-08-31, mêmes frais 5 bps —
seule change la contrainte de cardinalité :

| Indicateur | Sparse (K ∈ {6, 8, 10}) | Full (40 actifs) |
|---|---|---|
| Backtest | `sparse-K6-8-10-2015-2026-5bps-v3` | `full-baseline-40assets-2015-2026-5bps-v3` |
| backtestId | `a9bb668b764d55155f6a074f84627757` | `8e647c58edff52af9836b25b80ff433d` |
| Ordres | **703** | 1414 |
| Ratio de Sharpe | 0.611 | **0.698** |
| CAGR | 17.003 % | **17.258 %** |
| Drawdown max | 34.700 % | **30.700 %** |
| Profit net total | 525.241 % | **541.372 %** |
| PSR | 3.749 % | 7.429 % |

« Full (40 actifs) » désigne l'optimisation NNLS sur les 40 candidats, sans plafond de cardinalité ;
le filtre de poussière conserve ensuite 32,1 poids non nuls en moyenne dans la simulation.

Simulation walk-forward pédagogique (yfinance, même protocole, OOS 2016-04 → 2026-08) :
sparse RMSE active 0.455 %/j, TE annualisée 7.22 %, 139.5 bps de frais cumulés (42 rebalances,
cardinalité moyenne 9.2) ; full RMSE 0.202 %/j, TE 3.20 %, 58.0 bps (39 rebalances, 32.1 actifs
en moyenne). Le classement (full > sparse sur Sharpe et drawdown) est le même dans la simulation
et dans le cloud.

**Verdict honnête : la sélection sparse ne domine pas la réplication complète ici.** Le sparse
échange moitié moins d'ordres (703 vs 1414) mais concentre le portefeuille sur un petit nombre de lignes :
drawdown plus profond (34.7 % vs 30.7 %) et Sharpe plus faible (0.611 vs 0.698). **L'hypothèse de
compression des coûts par la cardinalité est réfutée sur ces données** : la simulation révèle que
la concentration fait migrer **plus de poids** par rebalance (139.5 vs 58.0 bps cumulés), donc la
contrainte économise des *ordres*, pas du *turnover*. Les PSR QC (3.749 % et 7.429 %) évaluent
chaque Sharpe contre le benchmark probabiliste de la plateforme ; ils ne constituent pas un test
pairé de la différence sparse–full. La hiérarchie observée reste donc descriptive, pas une preuve
de séparation statistique entre les deux modes. Leçon pédagogique : la sparse tracking ne paie que si les coûts par ligne sont élevés,
si l'univers de départ est large et bruité, pas déjà réduit et corrélaté au marché, ou si
la contrainte est exogène (budget, mandat).

## Compteur de séances et historique de demi-séance

Le rééquilibrage se déclenche dans `on_data` quand un compteur vaut 1 modulo 63. Deux défauts
faussaient ce trimestre.

- **Tranches de minuit** (#20264). En résolution journalière, `on_data` reçoit aussi des tranches
  de minuit, porteuses d'avis de dividende mais d'aucune barre. Le compteur avançait sur elles :
  le « trimestre » durait en moyenne 44,9 séances (de 42 à 49), et 21 des 65 déclenchements
  tombaient à minuit.
- **Historique de demi-séance** (#20286). Sur la clôture d'une demi-séance (13:00 New York), une
  requête `history(316, DAILY)` rend environ 21 barres de moins. Le 2018-12-24, l'historique n'a
  rendu que 261 barres : le rééquilibrage a été reporté, mais le compteur avait déjà avancé, et
  ce trimestre a été perdu sans laisser de trace dans les compteurs.

`main.py` ne compte plus que les tranches qui portent la barre de SPY. `_get_returns` demande
deux fois la fenêtre et garde les 316 dernières lignes avant d'écarter les titres incomplets. Un
compteur `postponed` et une ligne de journal `history` par déclenchement rendent les reports
visibles. Mesure avant/après, selon un protocole posé avant les runs (#20286), sur les nœuds de
backtest sponsorisés : fin effective 2026-07-15, la fenêtre codée y étant tronquée.

| Mode | Backtest avant -> après | Déclenchements | Reportés | Sharpe | Rendement annuel composé | Pire baisse | Ordres |
|---|---|---|---|---|---|---|---|
| Sparse | `f47ad143…` -> `b41e290d…` | 65 -> 47 | 1 -> 0 | 0,635 -> 0,616 | 17,32 % -> 16,74 % | 34,7 % -> 35,3 % | 687 -> 536 |
| Full | `5045a659…` -> `71ae29a8…` | 65 -> 47 | 1 -> 0 | 0,712 -> 0,709 | 17,26 % -> 17,15 % | 30,7 % -> 31,3 % | 1386 -> 1222 |

Sur la fenêtre codée entière (2015-01-01 -> 2026-08-31), le correctif a aussi tourné sur un nœud
de backtest qui ne la tronque pas. L'avant y est le run publié plus haut (2026-09-01), lancé sur un
`main.py` identique à celui d'avant le correctif. Six semaines séparent les deux runs : le moteur
ou les données ont pu changer entre-temps, et cette paire est moins contrôlée que la précédente.

| Mode | Backtest avant -> après | Sharpe | Rendement annuel composé | Pire baisse | Ordres |
|---|---|---|---|---|---|
| Sparse | `a9bb668b…` -> `8d587433…` | 0,611 -> 0,601 | 17,00 % -> 16,35 % | 34,7 % -> 35,3 % | 703 -> 536 |
| Full | `8e647c58…` -> `4f5c12db…` | 0,698 -> 0,710 | 17,26 % -> 17,16 % | 30,7 % -> 31,3 % | 1414 -> 1222 |

Dans les quatre runs après correctif, l'écart entre deux déclenchements vaut exactement 63
séances, chaque historique rend 316 barres, et aucun rééquilibrage n'est reporté. L'écart de
métriques n'a pas de signe à retenir : il dépend du marché aux dates déplacées. Le classement entre les deux modes ne change pas : `full` garde le meilleur
Sharpe et la pire baisse la plus faible. Le correctif apporte un rééquilibrage tous les 63 jours
de séance, comme le décrit le protocole, sans trimestre perdu.

## Limites

- **Univers biaisé de survivant** : 40 valeurs choisies en 2026, toutes gagnantes de la période —
  le niveau absolu (CAGR ~17 %) surestime la capacité réelle à suivre un indice ; seule la
  comparaison sparse vs full est informative.
- Pas de contrainte sectorielle ni de turnover dur : cette implémentation choisit délibérément
  NNLS et l'énumération bornée pour l'expérience Cloud ; App-24 étudie séparément ces contraintes
  avec CP-SAT. Cette différence relève du protocole comparé, pas d'une incapacité générale de QC Cloud.
- Short-list de 12 par corrélation = filtre heuristique : l'énumération est exacte dans la
  short-list, pas sur l'univers.
- Pas de slippage (frais isolés à 5 bps exprès) ; fills daily à l'ouverture suivante.
- K ∈ {6, 8, 10} et taille de short-list fixés à l'avance, non balayés hors période.

## Fichiers

| Fichier | Rôle |
|---|---|
| `main.py` | Algorithme QC Cloud (sparse/full via paramètre `mode`), sélecteur NNLS + énumération, validateur, frais 5 bps |
| `research.ipynb` | Recherche pédagogique exécutée (yfinance) : sélecteur, walk-forward, 3 exercices, verdict |

## Renvois

- **Méthode** : [App-24 — Sparse index tracking walk-forward](../../../Search/Part3-Cas-pratiques/App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb) — modèle CP-SAT, validateur, fuite reproduite et lecture pédagogique des présents résultats QC.
- **Issue** : #14062 (développement d'App-24 côté QuantConnect).
- **Tracking error sans cardinalité** : [QC-Py-14 — Portfolio Construction & Execution](../../Python/QC-Py-14-Portfolio-Construction-Execution-Python.ipynb) — l'arête manquante que ce projet ajoute.

