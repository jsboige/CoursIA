# Examens — Trading Algorithmique (5BD ALT1)

Sujets de rattrapage 2024 et 2025 du cours « Introduction au Trading Algorithmique », avec leurs corrigés. Publication autorisée par le mainteneur (28/09/2026) : ces sujets ne seront plus réutilisés en examen. Importés du gisement Drive (`G:\Mon Drive\MyIA\IA\Rattrapages\Trading\`) sous forme de sources LaTeX — les PDF compilés, les `.docx` et les fichiers de build (`aux/log/fls/fdb_latexmk`) restent sur le Drive.

| Sujet | Énoncé | Corrigé |
|---|---|---|
| Rattrapage 2024 | [rattrapage-2024.tex](rattrapage-2024.tex) | [rattrapage-2024-corrige.tex](rattrapage-2024-corrige.tex) — bonnes réponses préfixées `(CORRECT)` |
| Rattrapage 2025 | [rattrapage-2025.tex](rattrapage-2025.tex) | [rattrapage-2025-corrige.tex](rattrapage-2025-corrige.tex) — bonnes réponses surlignées `\hl{...}` |

## Comment lire ce README — travailler sans le corrigé

Ouvrez d’abord la source LaTeX de l’énoncé. Pour chaque question, écrivez la décision que vous prendriez et l’information disponible à cette date. Consultez ensuite le carnet correspondant, puis le corrigé de la même année. Dans le sujet 2025, la mention d’un surlignage vert provient de la convention du corrigé. Les réponses ne sont pas surlignées dans l’énoncé.

La table permet aussi une révision par thème. Un ordre à cours limité peut ne jamais être exécuté. Recherchez les conséquences de cette possibilité sur le poids réel du titre, puis sur la performance du portefeuille.

## Rattachement aux notebooks de la série

| Notion traitée dans les sujets | Notebook d'accueil |
|---|---|
| Ordres au marché / à cours limité, exécution, slippage | [`Python/QC-Py-09-Order-Types-Python.ipynb`](../Python/QC-Py-09-Order-Types-Python.ipynb) |
| Sélection d'univers, filtrage d'actifs | [`Python/QC-Py-05-Universe-Selection-Python.ipynb`](../Python/QC-Py-05-Universe-Selection-Python.ipynb) |
| Risque, diversification, pondération, rebalancement | [`Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb`](../Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) |
| Backtest : métriques de performance (Sharpe, alpha, drawdown) | [`Python/QC-Py-12-Backtesting-Analysis-Python.ipynb`](../Python/QC-Py-12-Backtesting-Analysis-Python.ipynb) |
| Biais de survie, validité du backtest, surapprentissage du test | [`Python/QC-Py-12b-Backtest-Validity-Python.ipynb`](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) |
| Stratégies multi-actifs, paires, arbitrage | [`Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb`](../Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb) |
| Indicateurs techniques, scalping, HFT | [`Python/QC-Py-11-Technical-Indicators-Python.ipynb`](../Python/QC-Py-11-Technical-Indicators-Python.ipynb) |
| API Lean (`SetStartDate`, `OnData`, warm-up) — section pratique | [`Python/QC-Py-02-Platform-Fundamentals-Python.ipynb`](../Python/QC-Py-02-Platform-Fundamentals-Python.ipynb) et [`GETTING-STARTED.md`](../GETTING-STARTED.md) |
| Analyse technique (prix/volume) en théorie générale | couverte par les indicateurs ci-dessus ; pas de notebook dédié « analyse technique » — signalé, sans place inventée |

## Approfondissements — justifier une mauvaise réponse

Choisissez une proposition écartée sur le risque ou le backtest. Construisez le cas le plus simple qui la rend fausse. Pour un ratio de Sharpe favorable, essayez par exemple de sélectionner le meilleur résultat parmi de nombreux réglages sur la même période. Indiquez quelle observation hors échantillon vous demanderiez avant de retenir la stratégie.

## Notes d'import (28/09/2026)

- Le sujet 2025 source portait le titre erroné « Corrigé du QCM de Rattrapage 2025 » (copie dé-surlignée du corrigé) : titre corrigé en « QCM de Rattrapage 2025 » à l'import, et BOM UTF-8 supprimé. Le corps est inchangé.
- Le sujet 2025 conserve la ligne d'instructions « La bonne réponse est surlignée en vert » héritée du corrigé — sans effet sur l'énoncé (aucune réponse n'y figure) ; signalé plutôt que réécrit.
- La banque de QCM transverse (chapitres IA, issue #18223) vit dans `cross-series/qcm/` — ces sujets Trading sont distincts (questions ouvertes + QCM Lean) et restent dans leur série d'accueil.
