# Environnement des séries Search et SymbolicAI — installation et contrôle

> REFERENCE — vivante — dernière révision 2026-12-31

> Issue : [#31231](https://github.com/jsboige/CoursIA/issues/31231).
> Périmètre : les deux séries que les sujets de projet EPITA-IS renvoient —
> `MyIA.AI.Notebooks/Search` et `MyIA.AI.Notebooks/SymbolicAI`.
> Public : le poste étudiant (dépôt cloné, démonstration « qui repart d'un
> environnement propre ») et le poste de démonstration.

Cette page est le **renvoi** que les dépôts de projets doivent citer (la
rubrique « Installation » du modèle de groupe n'existe pas encore chez eux :
le renvoi est fait dans ces dépôts par la lane EPF, qui en porte la charte).
Elle décrit une procédure et elle pointe un **organe exécutable** : le
contrôle d'environnement, qui dit poste par poste ce qui manque.

---

## 1. L'organe : `scripts/environment/check_series_environment.py`

```bash
# lister les séries du dépôt
python scripts/environment/check_series_environment.py --liste

# ce qui manque pour toute la série
python scripts/environment/check_series_environment.py --serie Search
python scripts/environment/check_series_environment.py --serie SymbolicAI

# une partie de série seulement (le grain réel d'un sujet)
python scripts/environment/check_series_environment.py --serie SymbolicAI --part Lean
python scripts/environment/check_series_environment.py --serie SymbolicAI --part Planners

# sortie machine
python scripts/environment/check_series_environment.py --serie Search --json
```

Le script est **en lecture seule** : il n'écrit rien, il n'installe rien, il
n'efface rien. Codes de sortie : `0` rien ne manque, `1` des éléments
manquent, `2` usage ou série inconnue.

Il mesure cinq choses, et rien d'autre :

| Mesure | Source | Ce qu'elle dit |
|---|---|---|
| Version de Python | interpréteur courant | `>= 3.10` (le plancher des carnets) |
| Noyaux installés | `jupyter kernelspec list --json` | le kernelspec demandé par chaque carnet existe-t-il sur la machine |
| Outils de famille | `dotnet`, `dotnet tool list --global`, `dlltool`, `wsl` | l'outillage qui accompagne la famille du noyau (.NET Interactive, Rust, Lean/WSL) |
| Distributions déclarées | les `requirements*.txt` de la partie | la distribution est-elle installée dans l'interpréteur courant |
| Imports réels | les cellules **Python** des carnets | le module est-il importable ; est-il un helper du dépôt ou un paquet tiers |

Chaque ligne porte son remède. Exemple de sortie réelle (poste `ai-01`,
2026-12-08, série `Search`) :

```text
[ MANQUE  ] Requirements MyIA.AI.Notebooks\Search\requirements.txt — 12/22 absentes :
             automata-lib, cvxpy, deap, graphviz, ipywidgets, mealpy, optuna, pulp,
             pymoo, python-constraint, python-sat, rustuna
             -> pip install -r MyIA.AI.Notebooks\Search\requirements.txt
[ MANQUE  ] Imports tiers declares et introuvables — 11 dependances : deap (deap),
             constraint (python-constraint), mealpy (mealpy), optuna (optuna),
             pulp (pulp), cvxpy (cvxpy), pysat (python-sat), rustuna (rustuna),
             graphviz (graphviz), ipywidgets (ipywidgets), pymoo (pymoo)
             -> pip install deap python-constraint mealpy optuna pulp cvxpy
                python-sat rustuna graphviz ipywidgets pymoo
```

### Les trois états du rapport

- **`MANQUE`** — l'élément est absent et mesuré comme tel. Actionnable.
- **`A VERIFIER`** — l'élément n'a pas pu être mesuré de façon fiable, ou il
  n'est pas déclaré par la série (dépendance optionnelle, dépendance de
  service). Le rapport dit *pourquoi* il ne tranche pas.
- **`INFO`** — un fait de contexte (nombre de carnets, nombre de noyaux).

---

## 2. La procédure d'installation

Elle part de ce qui existe déjà : [`kernels-runtime.md`](kernels-runtime.md)
(noyaux, envs conda dédiés, pièges par famille),
[`scripts/environment/setup_environment.ps1`](../../scripts/environment/setup_environment.ps1)
et son jumeau `.sh` (installation de la base), et les `requirements*.txt` de
chaque partie de série.

### Étape 1 — la base

```bash
# conda (recommandé : plusieurs versions de Python coexistent)
conda create -n coursia python=3.11 -y
conda activate coursia
pip install jupyterlab ipykernel
```

Ou, sans conda : Python 3.10+ puis `pip install jupyterlab ipykernel`.

Vérification : `jupyter kernelspec list` doit montrer au moins `python3`.

### Étape 2 — les paquets de la partie visée

Une partie = un dossier de série avec ses `requirements.txt` :

```bash
pip install -r MyIA.AI.Notebooks/Search/requirements.txt
pip install -r MyIA.AI.Notebooks/SymbolicAI/Planners/requirements.txt
```

Liste des parties et de leurs requirements (mesuré le 2026-12-08) :

| Série | Partie | Requirements |
|---|---|---|
| Search | racine | `Search/requirements.txt` |
| Search | Part1-Foundations | `Search/Part1-Foundations/requirements-automata.txt` |
| Search | Part4-Metaheuristics | `Search/Part4-Metaheuristics/requirements-mgs-tsp.txt` |
| SymbolicAI | ArgumentAnalysis | `SymbolicAI/ArgumentAnalysis/requirements.txt` (+ `Argumentum/Validation/requirements.txt`) |
| SymbolicAI | Lean | `SymbolicAI/Lean/requirements.txt` (+ `Lean/agent_tests/requirements.txt`) |
| SymbolicAI | Planners | `SymbolicAI/Planners/requirements.txt` |
| SymbolicAI | SemanticWeb | `SymbolicAI/SemanticWeb/requirements.txt` |
| SymbolicAI | SMT | `SymbolicAI/SolveursSMT/Z3/requirements.txt` (+ `gateway/requirements.txt`) |
| SymbolicAI | SmartContracts | `SymbolicAI/SmartContracts/requirements.txt` (+ `requirements-optional.txt`) |
| SymbolicAI | Tweety | `SymbolicAI/Tweety/requirements.txt` |
| ML | ApprentissageSymbolique | `ML/ApprentissageSymbolique/requirements.txt` (+ `vendor/difflogic/experiments/requirements.txt`) |

### Étape 3 — les noyaux

Les carnets des deux séries ne sont pas tous en Python (mesuré le 2026-12-08) :

| Noyau | Search | SymbolicAI | Installation |
|---|---|---|---|
| `python3` | 89 | 273 | `python -m ipykernel install --user --name python3` |
| `.net-csharp` | 116 | 144 | SDK .NET 9 puis `dotnet tool install --global Microsoft.dotnet-interactive` |
| `rust` | 27 | 28 | noyau Rust (evcxr) — [kernels-runtime.md § Rust](kernels-runtime.md) |
| `lean4-wsl` | 1 | 45 | Lean sous WSL (elan + WSL) — [kernels-runtime.md](kernels-runtime.md) |
| `coursia-argumentanalysis` | — | 38 | env conda **déjà dédié** `coursia-argumentanalysis` |
| `python3-lean`, `python3-wsl`, `leandojo-v2`, `smartcontracts`, `difflogic-sl12`, `global-3.13`, `python3-sc16-concrete-wsl` | — | 21 | env conda dédié du même nom |

La règle du dépôt est explicite : **le nom du kernelspec ne dénote pas
l'environnement** ([#24883](https://github.com/jsboige/CoursIA/issues/24883)) —
un carnet `python3` peut viser un env Python particulier. Le contrôle ne
devine donc pas : il signale le noyau manquant et l'env conda attendu, et
l'installateur tranche.

### Étape 4 — les outils qui ne sont pas des paquets

| Outil | Pourquoi | Où |
|---|---|---|
| SDK .NET 9 | noyau `.net-csharp` (260 carnets sur les deux séries) | <https://dotnet.microsoft.com/download> |
| `Microsoft.dotnet-interactive` | idem | `dotnet tool install --global Microsoft.dotnet-interactive` |
| `dlltool` (LLVM-MinGW) | le noyau Rust ne compile pas sans — piège Windows connu | [kernels-runtime.md § Rust](kernels-runtime.md) |
| WSL + `elan`/`lean` | 43 carnets Lean | `wsl --install -d Ubuntu`, puis elan |
| Graphviz (exécutable) | le paquet Python `graphviz` ne suffit pas | `choco install graphviz` / `brew install graphviz` / `apt-get install graphviz` |
| MiniZinc (optionnel) | `Search/App-08-MiniZinc-Python` | installateur MiniZinc — hors `requirements.txt`, le carnet le signale |
| OpenSpiel (optionnel) | `Search/Part1-Foundations/Search-07-MCTS-And-Beyond-Python` — pas de roue Windows | à installer sous WSL/Linux |

---

## 3. La boucle : installation puis contrôle

```bash
# 1. on installe
pip install -r MyIA.AI.Notebooks/Search/requirements.txt

# 2. on contrôle (le contrôle ne se trompe pas sur l'état de la machine)
python scripts/environment/check_series_environment.py --serie Search

# 3. on recommence tant que le code de sortie est 1
```

Le contrôle se lance **dans l'environnement qu'on veut valider** : il mesure
l'interpréteur courant et l'annonce en tête de rapport
(`Interpreteur : ... (Python 3.11.x)`). Contrôler depuis le mauvais env
produit un rapport juste mais faux.

Deux niveaux cohabitent, et le rapport ne les confond pas :

- **les noyaux** sont à l'échelle de la **machine** (`jupyter kernelspec
  list` les voit pour tous les env) ;
- **les paquets** sont à l'échelle de l'**environnement** (l'interpréteur
  courant).

Un rapport peut donc dire « le noyau `python3` est là » et « `numpy` manque » :
c'est exact, et c'est le cas d'un poste où Jupyter est installé globalement
mais où l'env de la série ne l'est pas.

Pour une démonstration, la séquence est : activer l'env → contrôler la partie
visée → corriger ce qui est `MANQUE` → recontrôler → passer à la partie
suivante.

---

## 4. Ce que le contrôle ne couvre pas (et le dit)

- **Les dépendances NuGet** des carnets `.net-csharp` : elles sont résolues à
  l'exécution par le noyau .NET (`#r "nuget:..."`), pas à l'installation.
- **Les dépendances Lean** (lake, Mathlib) : elles se construisent dans le
  projet Lean, pas dans l'environnement Python.
- **Les services** des parties (FastAPI/uvicorn, Z3 gateway, MGS TSP) :
  leurs dépendances sont dans les `requirements*.txt` de leur service, que le
  contrôle couvre au même titre que le reste.
- **Le contenu d'un classeur, d'un jeu de données ou d'un modèle** : hors
  périmètre d'un environnement.

---

## 5. Mesures au 2026-12-08

| Mesure | Valeur |
|---|---|
| Carnets `Search` | 233 |
| Carnets `SymbolicAI` | 549 |
| Fichiers `requirements*.txt` couverts | 3 (Search) + 14 (SymbolicAI) |
| Noyaux distincts demandés | 4 (Search), 15 (SymbolicAI) |
| Modules distincts importés par les carnets Python | 71 (Search), 158 (SymbolicAI) |
| Dont paquets tiers (hors helpers du dépôt) | 27 (Search), 69 (SymbolicAI) |
| Contrôle sur `ai-01` (Python 3.14.3, base conda) | `Search` : 4 manquants · `SymbolicAI` : 16 manquants |

Le nombre « manquants » dépend de la machine : c'est l'état de l'env
courant, pas un défaut des séries.

### Sur un poste propre (environnement vierge)

C'est le cas de clôture de l'issue : le contrôle doit rendre la liste
exacte de ce qui manque quand rien n'est installé. Rejoué le 2026-12-08
dans un `venv` vierge, série `Search` :

```text
[ MANQUE  ] Requirements MyIA.AI.Notebooks\Search\requirements.txt — 22/22 absentes :
             automata-lib, cvxpy, deap, graphviz, ipywidgets, matplotlib, mealpy,
             networkx, numpy, optuna, ortools, pandas, papermill, pulp, pygad,
             pymoo, python-constraint, python-sat, rustuna, scikit-learn, scipy,
             z3-solver
             -> pip install -r MyIA.AI.Notebooks\Search\requirements.txt
[ MANQUE  ] Imports tiers declares et introuvables — 20 dependances : ...
```

Le rapport est **complet et exact** : les 22 distributions déclarées et les
20 dépendances tierces réellement importées par les carnets Python, rien de plus.

---

## 6. Renvoi depuis le modèle de groupe des dépôts de projets

La rubrique « Installation » du modèle de groupe des dépôts de projets doit
pointer ici. Le texte à citer, court et stable :

> **Installation de l'environnement CoursIA** — les carnets des séries
> `Search` et `SymbolicAI` s'exécutent avec Python 3.10+ et JupyterLab.
> La procédure d'installation et le contrôle « qu'est-ce qui manque »
> sont dans [`docs/reference/series-environment.md`](https://github.com/jsboige/CoursIA/blob/main/docs/reference/series-environment.md)
> du dépôt `jsboige/CoursIA` ; le contrôle se lance par
> `python scripts/environment/check_series_environment.py --serie <SERIE>`.

Ce renvoi est écrit **dans les dépôts de projets**, par la lane EPF
(`myia-po-2025`), qui en porte la charte.

---

## Voir aussi

- [`kernels-runtime.md`](kernels-runtime.md) — le détail des noyaux, des envs
  conda dédiés et des pièges par famille (source de vérité de cette page) ;
- [`env-python-reparation.md`](env-python-reparation.md) — réparer un env
  Python cassé ;
- [`scripts/environment/README.md`](../../scripts/environment/README.md) — les
  scripts d'environnement (setup, audit, Z3, FFmpeg) ;
- [`common-commands.md`](common-commands.md) — les commandes d'usage courant.
