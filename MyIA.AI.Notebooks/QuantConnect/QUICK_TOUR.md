# QuantConnect AI Trading - Quick Tour

**116 stratégies backtestées (projects/) | notebooks Python (Python/) | 20 patterns confirmés | Composite robuste (TrendWeather Sharpe aligné 0.948)**

Cette section contient un parcours complet de trading algorithmique sur **QuantConnect LEAN**, du débutant au déploiement live. Tout est exécutable gratuitement sur le cloud QC.

> **Lecture vérifiée sous frais réels (#1630, 2018-2025).** Les Sharpes « catalogue » ci-dessous sont **pré-frais, fenêtres variables** ; elles ne résistent pas toutes à un backtest honnête sous frais IBKR réels sur une fenêtre alignée 2018-2025. Cas emblématique : **EMA-Cross-Alpha** passe de Sharpe catalogue **0.996 à -0.010 aligné** = overfitting sévère d'un backtest court, **pas** un top performer. Les vrais leaders vérifiés alignés : **LongShortHarvest 1.64** (PSR 98.7% : la probabilité que le vrai Sharpe dépasse 1, [lire le PSR](../../docs/qc/qc-comparative-backtests.md#lire-le-psr)), **TrendWeather 0.948** (composite qui tient, PSR 56.6%), **EMATrend 0.611** / **composite-c2 0.574** (backbone no-ML). Catalogue complet + diagnostics par stratégie : [docs/qc/qc-comparative-backtests.md](../../docs/qc/qc-comparative-backtests.md) (See #1630).

## 5 arrêts pour comprendre notre travail

1. **[Meilleure stratégie](projects/Framework_Composite_TrendWeather/)** — Composite TrendStocks + AllWeather (Sharpe 1.156, CAGR 27.4%). Architecture Algorithm Framework modulaire : AlphaModel + PortfolioConstruction + Execution.

2. **[Catalogue stratégies](docs/qc_strategies_catalog.md)** — 116 projets organisés par catégorie (Alpha, Trend Following, ML/RL, Composites) — voir [`projects/README.md`](projects/README.md) pour la classification canonique par robustesse (Robuste / Historique / Exploratoire). Top performers vérifiés alignés (#1630) : Long-Short Harvest (Sharpe **1.64**, PSR 98.7%), TrendWeather Composite (**0.948**, PSR 56.6%), EMATrend (**0.611**).

3. **[Patterns confirmés](../../docs/qc/quantconnect.md)** — 20 patterns valides sur 30+ iterations (risk-adjusted momentum, skip-month, stop-loss -8/-12%, monthly rebalancing, anti-overfitting) et 10 anti-patterns critiques (SPY Parking, backtests courts, yfinance != QC cloud).

4. **[Notebooks pédagogiques](Python/)** — notebooks en 8 phases progressives (cf. classification 4-types par modalité d'exécution dans [`Python/README.md`](Python/README.md) — quantbook QC Cloud / research companion / standalone local / placeholder pédagogique) : fondations LEAN, universe/asset classes, risk management, Algorithm Framework, données alternatives, ML (RF/XGBoost), deep learning (LSTM/Transformers), RL et LLMs pour trading.

5. **[Inventaire du livre de Jared Broad](BOOK_MAPPING.md)** — exemples du livre *Hands-On AI Trading* (2025) rattachés à nos notebooks et projets, avec leur statut.

## Démarrer en 5 minutes

1. Créer un compte gratuit sur [quantconnect.com](https://www.quantconnect.com/signup)
2. Copier un `main.py` depuis [projects/](projects/) dans un nouveau projet QC Lab
3. Cliquer **Backtest** — c'est tout

> Documentation complète : [README.md](README.md) | [Guide démarrage](GETTING-STARTED.md) | [Patterns QC](../../docs/qc/quantconnect.md)
