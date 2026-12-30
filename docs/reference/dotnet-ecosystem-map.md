# Carte de l'écosystème .NET — bibliothèques Python → paquets NuGet, et la forme de l'accrétion « from scratch »

> REFERENCE — vivante — dernière révision 2026-12-30
>
> **Provenance** : [Epic #26070](https://github.com/jsboige/CoursIA/issues/26070) (Marathon de parité II — jumeaux Python/C#), issue conductrice [#34786](https://github.com/jsboige/CoursIA/issues/34786) (carte de l'écosystème .NET : qualifier les bibliothèques avant les jumeaux, et le prévoir dans les specs). Pendant .NET de la qualification Rust ([#32250](https://github.com/jsboige/CoursIA/issues/32250), [rust-ecosystem-map.md](rust-ecosystem-map.md)).
>
> **Livrables portés par cette page** : **A** (cette carte), **B** (une qualification est une preuve exécutée), **E** (la forme de l'accrétion « from scratch », écrite une seule fois). Les livrables **C** (organe `dotnet_package_qualification.py`), **D** (gabarit de spec côté `nb_coder`) et **F** (inventaire des jumeaux BCL à consolider) sont portés hors de cette page. La forme de la spec C# est amendée dans [rust-porting-spec.md](rust-porting-spec.md).

## Ce que ce document établit

Comme la carte Rust, on part du dépôt, pas de l'écosystème. Ce document met en regard :

- **ce que les carnets C# de `main` chargent déjà** (mesuré : 322 carnets, 85 paquets NuGet distincts) — la carte **constate** avant de prescrire ;
- **pour chaque bibliothèque Python tierce** qu'un carnet C# porte ou doit porter, la **cible .NET candidate** (paquet NuGet, pont, ou accrétion « from scratch »), son **verdict** et son **précédent** sur `main` ;
- **la procédure de qualification** : ce qu'une ligne « qualifiée » exige (amorce restaurée, chargée et exécutée sous `.net-csharp` sur un siège nommé, licence lue à la source) ;
- **la forme de l'accrétion « from scratch »** — la réécriture en BCL seule quand la bibliothèque standard est le seul choix — écrite une seule fois ici.

**Statut honnête au 2026-12-30 : quatorze lignes de cette carte sont « qualifiées »** — `pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0 (licences lues à la source, amorces exécutées sous `.net-csharp` sur `myia-ai-01`, le 2026-12-25) ; `ortools` → `Google.OrTools` 9.15.6755 et `z3` → `Microsoft.Z3` 4.12.2 (licences lues à la source, amorces exécutées sous `.net-csharp` sur `myia-po-2027`, le 2026-12-30) ; huit autres, déposées en commentaires de [#34786](https://github.com/jsboige/CoursIA/issues/34786) le 25-26/12 et intégrées ici le 2026-12-30 : `pymc` → `Microsoft.ML.Probabilistic` 0.4.2504.701, `networkx` → `QuikGraph` 2.5.0, `sklearn` → `Microsoft.ML` 5.0.0, `optuna` → `Microsoft.ML.AutoML` 0.23.0, `rdflib` → `dotNetRDF` 3.5.2, `torch` → `TorchSharp-cpu` 0.107.0, le pont `pythonnet` 3.1.0, et `sympy` → `MathNet.Symbolics` 0.25.0 **avec les limites mesurées de la 0.25.0** (dérivation inutilisable au-delà de l'identifiant nu — voir la ligne) ; `scipy` → `MathNet.Numerics` 5.0.0 **qualifiée (partielle)** le 2026-12-30 sur `myia-po-2027` — distributions, intégration, optimisation, matrices creuses et EDO exécutées, tests statistiques absents de l'assemblée 5.0.0 (voir la ligne). Trois **paquets sans ligne de correspondance propre** sont aussi qualifiés par exécution le 2026-12-30 sur `myia-po-2027` : `ScottPlot` 5.1.59 (MIT lue à la source, dépôt `ScottPlot/ScottPlot`, fichier `LICENSE` lu via l'API GitHub) et `GeneticSharp` 3.1.4 (MIT lue à la source, dépôt `giacomelli/GeneticSharp`, fichier `LICENSE` lu via l'API GitHub ; le registre ne renseigne pas sa licence), puis `SkiaSharp` 4.159.0 (MIT lue à la source, dépôt `mono/SkiaSharp`, fichier `LICENSE.md` lu via l'API GitHub ; qualification sur Windows, écart de version 3.119.4 → 4.159.0 déclaré, voir Sources) ; leurs qualifications ont été déposées en commentaires de [#34786](https://github.com/jsboige/CoursIA/issues/34786) avant intégration. La qualification de `ScottPlot` ne renverse pas les lignes `matplotlib`/`seaborn` : la carte ne tranche pas le paquet de tracé. Le pont `IKVM`/`IKVM.Image` 8.16.4 est qualifié en plus, déposé et intégré le 2026-12-30 sur `myia-po-2027` (recette IkvmCopyMerge, `java.util.ArrayList` exécutée ; licence lue à la source, dépôt `ikvmnet/ikvm`, fichier `LICENSE.md` ; écart de version 8.15.0 → 8.16.4 déclaré, voir la ligne du pont). Les **autres** sont un inventaire de **candidats** : paquets nommés, versions lues au registre NuGet et écrites par les carnets, licence **déclarée au nuspec** (pas lue au fichier `LICENSE` de la source), aucune amorce exécutée ; chacune porte **« candidat, non qualifié »** tant que sa preuve exécutée n'existe pas.

## Méthode — partir du dépôt, pas de l'écosystème

Le recensement vient de l'organe existant de l'Epic Rust, [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) : il extrait déjà les `#r "nuget:"` et les ponts C# (pythonnet, IKVM, services HTTP) en plus des imports Python. Commande :

```bash
python scripts/notebook_tools/rust_ecosystem_census.py            # tout le corpus (texte)
python scripts/notebook_tools/rust_ecosystem_census.py --json     # sortie machine
python scripts/notebook_tools/rust_ecosystem_census.py --series <Série>
```

Mesure du **2026-12-25** sur `origin/main` = `84ffb55c20`. Corpus : 2 955 carnets suivis par git sous `MyIA.AI.Notebooks/`, hors tiges `*_output.ipynb` et `*_en.ipynb`.

- **322 carnets** portent au moins un `#r "nuget:"` (colonne « C# (nuget) » de l'organe), dans **12 séries** ;
- **85 paquets NuGet distincts** (graphie exacte ; **84** identifiants une fois la casse repliée — `pythonnet` 70 carnets et `PythonNet` 9 carnets sont le même identifiant NuGet, 79 carnets) ;
- 737 carnets ont un kernelspec `.net-csharp` (ou `language: C#`) ; **416** ne chargent aucun `#r "nuget:"` ; sur les 322, **107** passent par pythonnet ou IKVM et **72** ne chargent **que** des ponts.

Deux relevés complémentaires, au même corpus, produits par les commandes ci-dessous (jetables du cycle, non committés).

Les **versions écrites** par les carnets (un carnet = une unité, même s'il écrit plusieurs fois la même version) :

Extrait du script jetable exécuté par `python <script>.py` :

```python
import collections, json, re, subprocess
PAT = re.compile(r'#r\s+["\']\s*nuget:\s*([\w.\-]+)\s*(?:,\s*([0-9][^\s"\']*))?', re.I)
files = subprocess.run(["git", "ls-files", "-z", "*.ipynb"], capture_output=True).stdout.decode().split("\0")
vers = collections.defaultdict(collections.Counter)
for f in files:
    if not f.startswith("MyIA.AI.Notebooks/") or f.endswith(("_output.ipynb", "_en.ipynb")):
        continue
    try:
        doc = json.load(open(f, encoding="utf-8"))
    except Exception:
        continue
    pairs = set()
    for c in doc.get("cells", []):
        if c.get("cell_type") == "code":
            for m in PAT.finditer("".join(c.get("source", []))):
                pairs.add((m.group(1), m.group(2) or "(sans version)"))
    for p, v in pairs:
        vers[p][v] += 1
for p in sorted(vers):
    print(p, ", ".join(f"{v} x{n}" for v, n in vers[p].most_common()))
```

Les **kernelspecs et les ponts** :

Extrait du script jetable exécuté par `python <script>.py` :

```python
import json, re, subprocess
PAT = re.compile(r'#r\s+["\']\s*nuget:\s*([\w.\-]+)', re.I)
BRIDGES = {"pythonnet", "ikvm", "ikvm.image"}
files = subprocess.run(["git", "ls-files", "-z", "*.ipynb"], capture_output=True).stdout.decode().split("\0")
tot = cs = no_nuget = bridge_any = bridge_only = 0
for f in files:
    if not f.startswith("MyIA.AI.Notebooks/") or f.endswith(("_output.ipynb", "_en.ipynb")):
        continue
    try:
        doc = json.load(open(f, encoding="utf-8"))
    except Exception:
        continue
    tot += 1
    ks = (doc.get("metadata") or {}).get("kernelspec") or {}
    if not (str(ks.get("name", "")).startswith(".net-csharp") or ks.get("language") == "C#"):
        continue
    cs += 1
    pkgs = {m.group(1).lower() for c in doc.get("cells", []) if c.get("cell_type") == "code" for m in PAT.finditer("".join(c.get("source", [])))}
    no_nuget += not pkgs
    bridge_any += bool(pkgs & BRIDGES)
    bridge_only += bool(pkgs) and pkgs <= BRIDGES
print("corpus", tot, "cs", cs, "no_nuget", no_nuget, "bridge_any", bridge_any, "bridge_only", bridge_only)
# corpus 2955 cs 737 no_nuget 416 bridge_any 107 bridge_only 72
```

Les **versions et licences au registre NuGet** (dernière version stable et licence déclarée au nuspec) sont lues le 2026-12-25 sur `https://api.nuget.org/v3-flatcontainer/<id>/index.json` et `https://api.nuget.org/v3-flatcontainer/<id>/<version>/<id>.nuspec`. La **date de publication** et les **cadres cibles** n'ont pas été lues : elles font partie de la qualification, pas de ce relevé.

**Une licence déclarée par fichier se lit dans le paquet.** Un nuspec peut déclarer sa licence par un fichier (`<license type="file">LICENSE</license>`) au lieu d'une expression SPDX : un relevé qui n'attend qu'une expression montre un champ vide, sans que la licence manque. Cas mesuré le **2026-12-26** — `pythonnet` 3.1.0, le paquet le plus chargé de `main` (79 carnets) : le nuspec déclare `<license type="file">LICENSE</license>` et le dépôt `pythonnet/pythonnet` au commit `3d76836e80284aae8abcac92e1676d7d83178ec1` ; le `.nupkg` (227 409 octets, 9 entrées) porte une entrée `LICENSE`, lue en entier (1 104 octets) : **MIT (fichier `LICENSE` du paquet 3.1.0, lu le 2026-12-26)** — « MIT License / Copyright (c) 2006-2021 the contributors of the Python.NET project », texte MIT standard, **aucune clause additionnelle**. Le fichier n'a pas été relu dans le dépôt au commit déclaré. L'organe de qualification ([dotnet_package_qualification.py](../../scripts/notebook_tools/dotnet_package_qualification.py)) laisse volontairement vide une licence qui est un nom de fichier — ce n'est pas une expression SPDX — et imprime « inconnue » (code lu le 2026-12-26) ; le coordinateur a demandé le même jour qu'il affiche « fichier LICENSE, à lire » dans ce cas. **La licence lue ne qualifie pas le paquet** : l'amorce de `pythonnet` 3.1.0 n'a pas été exécutée par la lane sur un siège nommé (§ [Comment qualifier un paquet](#comment-qualifier-un-paquet)).

Les **issues C# ouvertes** qui renvoient à #34786 sont relevées par :

```bash
gh api -X GET search/issues -f q='34786 repo:jsboige/CoursIA is:issue is:open' -f per_page=100 --jq '.total_count'
# 28 — dont #34786 elle-même : 27 issues de parité C# ouvertes, toutes portant le bandeau csharp-qualif-34786
```

## Le recensement mesuré

### Par série (corpus du 2026-12-25, `origin/main` = `84ffb55c20`)

« Paquets distincts » = nombre de paquets NuGet distincts chargés par la série (graphie exacte) ; « Présences NuGet » = somme, sur les paquets de la série, du nombre de carnets qui chargent le paquet (un carnet qui charge trois paquets compte trois fois). « Top 3 » = les trois paquets chargés par le plus de carnets de la série (`pythonnet` et `PythonNet` confondus).

| Série | Carnets | Carnets à NuGet | Paquets distincts | Présences NuGet | Top 3 paquets (carnets) |
|---|---:|---:|---:|---:|---|
| Search | 258 | 76 | 19 | 109 | `Google.OrTools`(35), `pythonnet`(16), `SkiaSharp.NativeAssets.Linux.NoDependencies`(11) |
| SymbolicAI | 521 | 73 | 13 | 99 | `Microsoft.Z3`(23), `IKVM`(22), `IKVM.Image`(20) |
| ML | 298 | 44 | 17 | 78 | `pythonnet`(30), `MathNet.Numerics`(13), `Microsoft.ML`(13) |
| Probas | 130 | 36 | 4 | 71 | `Microsoft.ML.Probabilistic`(31), `Microsoft.ML.Probabilistic.Compiler`(31), `MathNet.Numerics`(6) |
| GenAI | 370 | 28 | 41 | 61 | `TorchSharp-cpu`(8), `Microsoft.SemanticKernel`(4), `Microsoft.ML.Tokenizers`(3) |
| GameTheory | 316 | 26 | 7 | 31 | `pythonnet`(9), `Google.OrTools`(5), `MathNet.Numerics`(5) |
| Sudoku | 66 | 13 | 12 | 17 | `GeneticSharp`(3), `pythonnet`(3), `Google.OrTools`(2) |
| IIT | 175 | 9 | 2 | 9 | `ScottPlot`(7), `pythonnet`(2) |
| NLP | 23 | 8 | 2 | 9 | `pythonnet`(5), `MathNet.Numerics`(4) |
| SciencesCalcul | 500 | 7 | 8 | 13 | `MathNet.Numerics`(3), `pythonnet`(2), `LZMA-SDK`(2) |
| cross-series | 15 | 1 | 2 | 2 | `Flee`(1), `Newtonsoft.Json`(1) |
| GradeBook.ipynb | 1 | 1 | 4 | 4 | `XPlot.Plotly`(1), `ClosedXML`(1), `Lucene.Net.Analysis.Common`(1) |

Deux séries du corpus n'ont **aucun** carnet à NuGet : `CaseStudies` (10 carnets) et `QuantConnect` (272 carnets, 100 % Python).

### Les paquets NuGet chargés par au moins cinq carnets

| Paquet | Carnets C# | Nature | Versions écrites sur `main` | Précédent (exemple) |
|---|---:|---|---|---|
| `pythonnet` (+ `PythonNet`) | 79 | **pont** Python.NET | 3.1.0 (79) | [CSP-01-Fundamentals-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-CSharp.ipynb) |
| `Google.OrTools` | 46 | solveur (CP-SAT, linéaire) | 9.15.6755 (35), sans version (11) | [CSP-04-Scheduling-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-CSharp.ipynb) |
| `Microsoft.Z3` | 35 | solveur SMT | 4.12.2 (16), sans version (19) | [Sudoku-12-Z3-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-CSharp.ipynb) |
| `MathNet.Numerics` | 33 | algèbre linéaire, statistique | 5.0.0 (32), sans version (1) | [Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) |
| `Microsoft.ML.Probabilistic` | 33 | PPL (Infer.NET) | 0.4.2504.701 (5), sans version (28) | [Infer-16-Kalman-Filter](../../MyIA.AI.Notebooks/Probas/Infer/Infer-16-Kalman-Filter-CSharp.ipynb) |
| `Microsoft.ML.Probabilistic.Compiler` | 33 | compilateur Infer.NET (même suite) | 0.4.2504.701 (5), sans version (28) | [Infer-16-Kalman-Filter](../../MyIA.AI.Notebooks/Probas/Infer/Infer-16-Kalman-Filter-CSharp.ipynb) |
| `IKVM` | 28 | **pont** JVM | 8.15.0 (28) | [CSP-01-Fundamentals-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-CSharp.ipynb) |
| `IKVM.Image` | 26 | **pont** JVM (image du JDK) | 8.15.0 (26) | [CSP-01-Fundamentals-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-CSharp.ipynb) |
| `ScottPlot` | 18 | tracé | 5.0.55 (18) | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15-IntegratedComplexity-CSharp.ipynb) |
| `dotNetRDF` | 17 | graphes RDF, SPARQL | 3.5.2 (17) | [SW-01-Setup-CSharp](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-01-Setup-CSharp.ipynb) |
| `TorchSharp-cpu` | 15 | tenseurs, apprentissage profond (CPU) | 0.107.0 (15) | [FT-00a-LoRA-from-scratch-CSharp](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-CSharp.ipynb) |
| `Microsoft.ML` | 14 | ML.NET | 5.0.0 (14) | [ML-01-Introduction-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-CSharp.ipynb) |
| `SkiaSharp.NativeAssets.Linux.NoDependencies` | 11 | dépendance graphique (Linux) | 3.119.4 (11) | voir `bibliotheques-par-serie.md` (détail par carnet) |
| `SkiaSharp` | 11 | graphique 2D | 3.119.4 (11) | voir `bibliotheques-par-serie.md` (détail par carnet) |
| `QuikGraph` | 9 | graphes | 2.5.0 (9) | [Search-02c-QuikGraph-CSharp](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02c-QuikGraph-CSharp.ipynb) |
| `GeneticSharp` | 7 | métaheuristiques génétiques | 3.1.4 (4), sans version (3) | [Sudoku-03-Genetic-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-03-Genetic-CSharp.ipynb) |
| `Microsoft.Data.Analysis` | 3 | DataFrame (**pilote**, sous le seuil de 5) | 0.23.0 (3) | [ML-03-Entrainement-AutoML-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb), [ML-04-Evaluation-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-04-Evaluation-CSharp.ipynb), [App-18-HyperparameterTuning-CSharp](../../MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-18-HyperparameterTuning-CSharp.ipynb) |

**Ce que ces 85 paquets sont, et ne sont pas.** Sur les 84 identifiants, **16** sont chargés par au moins 5 carnets ; **68** par 1 à 4 carnets, dont **54** par un seul. Trois identifiants seulement sont des ponts (`pythonnet`, `IKVM`, `IKVM.Image`), mais ce sont les plus chargés : 79, 28 et 26 carnets, et **72 carnets ne chargent que des ponts**. Le reste est majoritairement de la plomberie d'outillage (`.NET Interactive`, `Microsoft.Extensions.*`, `OpenTelemetry.*`, `Serilog.*`, `Microsoft.CodeAnalysis.*`, …), pas des bibliothèques métier. Le détail par série et par carnet est dans l'inventaire généré [bibliotheques-par-serie.md](bibliotheques-par-serie.md) — dont la génération committée date du 2026-12-15 (corpus antérieur : les chiffres de cette carte sont ceux du recensement du 2026-12-25, refait par la commande citée en tête).

## Table de correspondance — bibliothèques Python → cible .NET

**Quatorze lignes sont « qualifiées » (`pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0, statut du 2026-12-25 ; `ortools` → `Google.OrTools` 9.15.6755 et `z3` → `Microsoft.Z3` 4.12.2, statut du 2026-12-30 ; huit autres déposées en commentaires de #34786 le 25-26/12 et intégrées le 2026-12-30 : `pymc`, `networkx`, `sklearn`, `optuna`, `rdflib`, `torch`, `pythonnet`, `sympy` — les deux dernières avec limites mesurées, voir les lignes ; et le pont `IKVM`/`IKVM.Image` 8.16.4, déposé et intégré le 2026-12-30 par `myia-po-2027` ; et `scipy` → `MathNet.Numerics` 5.0.0 **qualifiée (partielle)**, déposée et intégrée le 2026-12-30 par `myia-po-2027`, limites mesurées — voir la ligne) ; les autres sont « candidat, non qualifié ».** Pour les lignes non qualifiées, la cible .NET est nommée ; la version candidate est celle du registre NuGet (dernière stable lue le 2026-12-25) et/ou celle qu'écrivent déjà les carnets de `main` ; la licence est celle **déclarée au nuspec** — pas lue à la source —, et aucune amorce n'a été restaurée ni exécutée. Une ligne ne passe à « qualifiée » que par § [Comment qualifier un paquet](#comment-qualifier-un-paquet).

« Recensement » = carnets du corpus qui importent la bibliothèque (organe du 2026-12-25). « Issues » = issues de parité C# ouvertes (les 27) dont la source Python importe la bibliothèque.

| Bibliothèque Python | Recensement (carnets ; séries) | Issues ouvertes | Cible .NET candidate | Qualification (version candidate ; licence déclarée) | Précédent sur `main` |
|---|---:|---:|---|---|---|
| `numpy` | 1 105 ; QuantConnect 227, ML 171, GenAI 166, IIT 114 | 20 | `MathNet.Numerics` | **qualifiée** — 5.0.0 épinglée (dernière stable au registre ; le registre publie aussi des `6.0.0-beta`, qui ne sont pas stables) ; licence MIT lue à la source (`LICENSE.md` du dépôt `mathnet/mathnet-numerics` au commit `84e9432b`, fichier lu en entier) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-ai-01` (noyau 1.0.712001) : tableau → vecteur `[1, 2, 3, 4]`, `det(m) = -6`, `inv(m)`, tirage de graine `20260822` et statistiques (`moyenne = 2,5`, `L2Norm = 5,4772`). **Écarts à écrire dans la spec** : le générateur n'est pas le PCG64 de `numpy.random.default_rng` (valeurs différentes à graine égale) et `Variance()` est la variance d'échantillon, pas celle de `numpy.var` ; le paquet est écrit par 33 carnets | [Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) |
| `pandas` | 418 ; QuantConnect 204, GenAI 47, ML 41 | 7 (30829, 30833, 30834, 30835, 30920, 30923, 30925) | `Microsoft.Data.Analysis` | **qualifiée** — 0.24.0 épinglée ; licence MIT lue à la source (`LICENSE` du dépôt `dotnet/machinelearning` au commit `6eff5cce`) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-ai-01` (noyau 1.0.712001) : `lignes=3 colonnes=2`, `somme_y=7,5`, `moyenne_y=2,5`, `filtre_x>1=2` (0.23.0 écrite par 3 carnets) | [ML-03-Entrainement-AutoML-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb), [ML-04-Evaluation-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-04-Evaluation-CSharp.ipynb), [App-18-HyperparameterTuning-CSharp](../../MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-18-HyperparameterTuning-CSharp.ipynb) |
| `scipy` (dont `scipy.stats`) | 186 ; QuantConnect 36, Probas 30, ML 24 | 1 (30925) | `MathNet.Numerics` | **qualifiée (partielle)** — 5.0.0 épinglée, licence MIT lue à la source (ligne `numpy`) ; une **seconde amorce exécutée** sous `.net-csharp` le 2026-12-30 sur `myia-po-2027` (dotnet 10.0.400, dépôt #34786 commentaire 8209924615) étend la couverture mesurée : `Solve` → x = (1,8000 ; 1,4000), résidu 8,88E-16 ; `Gamma(5)` = 24,0000, `Beta(2,3)` = 0,083333 ; `Generate.Normal` (moyenne -0,0017, écart-type 0,9855 sur 1000 tirages) ; régression par équations normales → intercept 1,0000, pente 3,0000 — **écarts à écrire dans la spec** : les constructeurs `CubicSpline`/`LinearSpline` exigent les tableaux de coefficients (pas d'appel à deux arguments), `Statistics.LinearRegression` et l'extension `double[].Correlation` sont absents en 5.0.0. Une **troisième amorce exécutée** le 2026-12-30 sur `myia-po-2027` (dépôt #34786 commentaire 8213238318, 7 cellules, 0 erreur) mesure les cinq zones restant : distributions `MathNet.Numerics.Distributions` (`Normal(0,1).Density(0)` = 0,398942, `CumulativeDistribution(1,96)` = 0,975002 ; `Poisson(3).Probability(3)` = 0,224042) ; intégration `SimpsonRule.IntegrateComposite` et `GaussLegendreRule.Integrate` (1,718282 et 0,3333333333) ; optimisation `NelderMeadSimplex` → (3,000000 ; -1,000000), valeur 0,000000 ; creuses `SparseMatrix` (identité 4×4, `[0,1] = 5` → `[11, 2, 3, 4]`) ; EDO `RungeKutta.FourthOrder` sur `y' = -y` → `y(1)` = 0,367879. **Limites mesurées à écrire dans la spec** : aucun type de test statistique dans l'assemblée 5.0.0 (`Statistics` ne porte que descriptives, histogrammes et MCMC) ; `RungeKutta` est à pas fixe (ordres 2 et 4, `AdamsBashforth` seul autre type de `OdeSolvers`), pas d'adaptativité au sens de `solve_ivp` ; l'objectif d'optimisation passe par l'usine statique `ObjectiveFunction.Value(...)` et la valeur se lit via `EvaluateAt` puis `.Value` ; le tableau EDO renvoyé a N entrées (indices 0 à N-1), pas N+1 | [Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) |
| `matplotlib` | 934 ; QuantConnect 177, GenAI 138, ML 136 | 14 | tracé : pattern SVG inline `PlotSvg` (zéro NuGet, règle actuelle — [dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)) ; paquet candidat `ScottPlot` | candidat, non qualifié — **le paquet `ScottPlot` est qualifié** : 5.1.59 épinglée (dernière stable au registre, lue le 2026-12-30 ; 5.0.55 écrite par 18 carnets) ; licence MIT lue à la source (fichier `LICENSE` du dépôt `ScottPlot/ScottPlot`, lu via l'API GitHub) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-30 sur `myia-po-2027` (dotnet 10.0.400) : `Add.Scatter` sur 21 points, `SavePng` 600×400 → PNG valide de 17 787 octets, signature vérifiée. **Écart à écrire dans la spec** : `GetImageBytes(600, 400)` renvoie un BMP, pas un PNG — passer par `SavePng`. La ligne reste « candidat, non qualifié » : **la carte ne tranche pas le paquet de tracé** (décision de #34786) | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15-IntegratedComplexity-CSharp.ipynb) |
| `seaborn` | 23 ; QuantConnect 14, CaseStudies 4, ML 3 | 1 (30923) | tracé : même cible que `matplotlib` (`PlotSvg` / `ScottPlot`) | candidat, non qualifié — voir `matplotlib` | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15-IntegratedComplexity-CSharp.ipynb) |
| `sympy` | 41 ; SciencesCalcul 22, SymbolicAI 11 | 2 (30830, 30831) | `MathNet.Symbolics` | **qualifiée, avec limites mesurées** — 0.25.0 épinglée (dernière stable au registre ; **absent des 85 paquets déjà chargés**) ; licence MIT lue à la source (`LICENSE.md` de `mathnet/mathnet-symbolics` au commit `89578799` que déclare le nuspec) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2024` (dotnet 10.0.116, 11 cellules, 0 échec) : `Algebraic.Expand((x+1)·(x+1))` = `x² + 2x + 1`, `Trigonometric.Simplify(sin²x + cos²x) = 1`, `Rational.Simplify((x²−1)/(x−1)) = x − 1`, `Evaluate` à `x = 3` = `16` — **limites à écrire dans la spec** : `Calculus.Differentiate` ne traite que l'identifiant nu (`d(x) = 1`, `d(x²) = 0`, `d(sin x) = 0` mesurés) ; aucune `Simplify` générale ; pas de bases de Gröbner, pas de résolution d'équations, pas de factorisation générale ; dépendances en prérelease (`FParsec` 2.0.0-beta2, `MathNet.Numerics` 6.0.0-beta1). Conséquence mesurée par `myia-po-2024` : un jumeau package ne peut pas porter le calcul symbolique de la source — la forme tenable est l'accrétion `…-From-Scratch-CSharp` (confirmation du coordinateur attendue) | aucun |
| `torch` | 269 ; GenAI 120, ML 87, QuantConnect 27 | 1 (30807) | `TorchSharp-cpu` | **qualifiée** — 0.107.0 épinglée (dernière publiée au registre, 15 carnets la citent, 8 l'écrivent) ; licence MIT lue à la source (`LICENSE.txt` de `dotnet/TorchSharp` au commit `c20b6a1c` — le nuspec ne porte ni commit ni chemin de dépôt, et le tag `v0.107.0` n'existe pas sur GitHub : ancrage par la version, `BranchInfo.props`) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-ai-01` (1.0.712001, SDK 10.0.116, 3 cellules, 0 échec) : `manual_seed(0)` + `randn(2,3)` + `matmul` → tirages et produits **concordants élément par élément** avec PyTorch 2.11.0+cu126 (`TorchSharp 0.107.0.0`, `libtorch 2.10.0.0`) — **écarts à écrire dans la spec** : pas de `default_rng` (passer par `manual_seed` + `torch.Generator`) ; `torch.special.erf`/`erfc`, `torch.nn`, `torch.optim` existent ; l'API est un sous-ensemble de `torch`, à vérifier membre par membre | [FT-00a-LoRA-from-scratch-CSharp](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-CSharp.ipynb) |
| `sklearn` | 165 ; ML 74, QuantConnect 58, GenAI 14 | 0 | `Microsoft.ML` (avec `Microsoft.ML.AutoML`) | **qualifiée** — Microsoft.ML **5.0.0** épinglée, la version que 13 carnets de `main` exécutent (**écart déclaré** : le registre publie aussi 6.0.0, non qualifiée ici) ; licence MIT lue à la source (`LICENSE` de `dotnet/machinelearning` au commit `efefa92f` que déclare le nuspec de 5.0.0) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2023` (1.0.712001, SDK 10.0.116) : `MLContext` (graine 42), pipeline `Concatenate` + `NormalizeMinMax` + `SdcaLogisticRegression` → `prediction_X2.5=True probabilite=0.99811554 score=6.2722325` ; l'assemblage rapporté (`1.0.0.0`) est la version d'assemblage historique, distincte de la version de paquet | [ML-01-Introduction-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-CSharp.ipynb) |
| `pymc`, `pytensor`, `arviz` | pymc 40, arviz 40, pytensor 18 ; Probas 37 / 37 / 17 | 0 (paire PyMC-16/17 déjà appariée à Infer-16/17) | `Microsoft.ML.Probabilistic` (Infer.NET) | **qualifiée** — 0.4.2504.701 épinglée, avec `Microsoft.ML.Probabilistic.Compiler` à la même version (5 carnets de `main` l'écrivent ainsi, 28 sans version) ; licence MIT lue à la source (`LICENSE.txt` de `dotnet/infer` au commit `24bb5271` que déclare le nuspec) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2023` (1.0.712001, SDK 10.0.116) : `Variable.Poisson(3.0)`, `InferenceEngine.Infer<Poisson>` → `taux_posterieur=3` — **écart à écrire dans la spec** : le chargement échoue sans `using Microsoft.ML.Probabilistic.Compiler` | [Infer-16-Kalman-Filter](../../MyIA.AI.Notebooks/Probas/Infer/Infer-16-Kalman-Filter-CSharp.ipynb), [Infer-17-Change-Point](../../MyIA.AI.Notebooks/Probas/Infer/Infer-17-Change-Point-CSharp.ipynb) |
| `z3` | 50 ; SymbolicAI 28, GenAI 9, GameTheory 6 | 0 | `Microsoft.Z3` | **qualifiée** — 4.12.2 épinglée (dernière stable au registre, lue le 2026-12-30 ; 16 carnets l'écrivent, 19 sans version) ; licence MIT lue à la source (`LICENSE.txt` du dépôt `Z3Prover/z3` au commit `e417f7d7` que déclare le nuspec, fichier lu en entier) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-30 sur `myia-po-2027` (runtime .NET 10.0.11) : `statut = SATISFIABLE`, `x = 2` pour `x² = 4, x > 0` ; écarts à écrire dans la spec : `MkConst` rend un `Expr`, à caster en `ArithExpr`, et le sort arithmétique est `MkRealSort()` (mesuré : `CS1503` et `CS1061`) | [Sudoku-12-Z3-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-CSharp.ipynb) |
| `ortools` | 44 ; Search 34, CaseStudies 3, SymbolicAI 3 | 0 | `Google.OrTools` | **qualifiée** — 9.15.6755 épinglée (dernière stable au registre, lue le 2026-12-30 ; la suivante, `10.0.0-rc.1`, est une préversion ; 35 carnets l'écrivent, 11 sans version) ; licence Apache-2.0 lue à la source (`LICENSE` du dépôt `google/or-tools` au commit `551ad10d` que déclare le nuspec, texte standard d'Apache 2.0 lu en entier, titulaire Google LLC au nuspec) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-30 sur `myia-po-2027` (runtime .NET 10.0.11) : `statut = Optimal`, `horizon = 9` pour trois travaux de durées 3, 2, 4 sur une machine ; écart à écrire dans la spec : l'intervalle à taille fixe est `NewIntervalVar`, pas `NewFixedSizeIntervalVar` (mesuré : `CS1501`) | [CSP-04-Scheduling-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-CSharp.ipynb) |
| `pysat` | 9 ; GameTheory 4, SymbolicAI 3, Search 2 | 1 (31079) | `Microsoft.Z3` ou `Google.OrTools` (SAT/SMT) | candidat, non qualifié — écart à écrire dans la spec (`pysat.solvers` et `pysat.card` sont un solveur SAT dédié ; Z3 est SMT, CP-SAT est un autre moteur) | [Sudoku-12-Z3-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-CSharp.ipynb), [CSP-04-Scheduling-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-CSharp.ipynb) |
| `networkx` | 45 ; SymbolicAI 13, Search 12, Probas 10 | 0 | `QuikGraph` | **qualifiée** — 2.5.0 épinglée (tous les 9 carnets de `main` l'écrivent ainsi, dernière stable au registre) ; licence Microsoft Public License (Ms-PL) **lue à la source** (`LICENSE` de `KeRNeLith/QuikGraph` au commit `9cd6b492` que déclare le nuspec, texte recopié tel quel dans le commentaire de qualification de #34786) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2023` (1.0.712001, SDK 10.0.116) : `UndirectedGraph<string, Edge<string>>` (3 sommets, 2 arêtes) → `sommets=3 aretes=2 degre_B=2` | [Search-02c-QuikGraph-CSharp](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02c-QuikGraph-CSharp.ipynb) |
| `rdflib` | 30 ; SymbolicAI 26 | 1 (30966) | `dotNetRDF` | **qualifiée** — 3.5.2 épinglée (17 carnets de `main` l'écrivent, dernière stable au registre) ; licence MIT lue à la source (`License.txt` de `dotnetrdf/dotnetrdf`, lu en entier) ; verdict : natif (RDF/SPARQL, espaces de noms `VDS.RDF`, pas un pont) ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2028` (runtime .NET 10.0.14, 4 cellules, 0 échec) : chargement Turtle (6 triplets), requête SPARQL `foaf:Person` → `Lignes SPARQL : 2`, aller-retour `CompressingTurtleWriter` — **écarts à écrire dans la spec** : `LeviathanQueryProcessor` prend un `IInMemoryQueryableStore` (pas un `Graph` nu) ; `using var` échoue dans les cellules interactives de ce noyau, déclaration explicite + `Dispose()` | [SW-01-Setup-CSharp](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-01-Setup-CSharp.ipynb) |
| `optuna` (`optuna.samplers`) | 4 ; Search 3, ML 1 | 1 (30813) | `Microsoft.ML.AutoML` | **qualifiée (chargement)** — 0.23.0 épinglée, la version que 3 carnets de `main` exécutent (**écart déclaré** : le registre publie 0.24.0, non qualifiée ici) ; licence MIT lue à la source (`LICENSE` du paquet, dépôt `dotnet/machinelearning`, commit `efefa92f`) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-po-2023` (1.0.712001, SDK 10.0.116) : chargement du paquet, types `Microsoft.ML.AutoML` et `ExperimentSettings` résolus — **limite à écrire dans la spec** : l'amorce vérifie le chargement, pas une recherche complète ; l'API de 0.23.0 n'expose ni `AutoMLContext` ni `ExperimentationSettings` ; écart TPE/samplers d'optuna vs AutoML à documenter à l'usage | [ML-03-Entrainement-AutoML-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb) |
| `loguru` | 4 ; SymbolicAI 2, GenAI 1, SciencesCalcul 1 | 1 (30968) | `Microsoft.Extensions.Logging` (ou `Serilog`) | candidat, non qualifié — `Microsoft.Extensions.Logging` chargé par 1 carnet, dernière stable au registre 11.0.1, MIT déclarée (`Serilog` 4.4.2, Apache-2.0 déclarée) | aucun |
| `antropy` | 8 ; IIT 8 | 1 (31077) | aucun paquet candidat identifié | **à qualifier ou accrétion from scratch** — non qualifié | aucun |
| `lean_dojo` | 1 ; SymbolicAI 1 | 1 (30968) | aucun paquet NuGet : la cible est la toolchain Lean 4 (processus externe) | **hors paquet NuGet** — forme à écrire dans la spec | aucun |
| `pythonnet` (pont) | — | — | `pythonnet` (pont Python.NET) | **qualifiée** — 3.1.0 épinglée, la version que les 3 carnets l'écrivant `#r "nuget:pythonnet,3.1.0"` exécutent (**écart déclaré** : le registre publie aussi 3.2.1, non qualifiée ici) ; licence MIT lue à la source (entrée `LICENSE` du paquet 3.1.0, commit `3d76836e` que déclare le nuspec — licence déclarée par fichier, section Méthode) ; verdict : **pont** (CPython embarqué, pas une bibliothèque métier) ; amorce exécutée sous `.net-csharp` le 2026-12-26 sur `myia-po-2024` (runtime .NET 10.0.16, 17 cellules, 0 erreur) : `CPython 3.13.16 \| numpy 2.5.3 \| pythonnet 3.1.0.0` ; le chargeur partagé `Config/PythonNetLoader.cs` est référencé par 81 carnets. Le pont ne qualifie pas les bibliothèques Python qu'il charge : celles-ci gardent leur propre ligne | [ICT-27-SymbolInvention-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-27-SymbolInvention-CSharp.ipynb) |
| `IKVM` / `IKVM.Image` (pont) | — | — | `IKVM` + `IKVM.Image` (pont JVM, image du JDK) | **qualifiée** — 8.16.4 épinglée, dernière stable au registre, lue le 2026-12-30 (**écart déclaré** : les 28 carnets de `IKVM` et les 26 de `IKVM.Image` écrivent la 8.15.0) ; licence lue à la source (`LICENSE.md` du dépôt `ikvmnet/ikvm`, sha `cffb3c54` : code IKVM sous termes permissifs de type zlib, certains fichiers — `IKVM.Java.dll`, certains `*.java` — sous GPL-2.0 avec Classpath exception ; SPDX NOASSERTION) ; verdict : **pont** (machine virtuelle Java embarquée, pas une bibliothèque métier) ; amorce exécutée sous `.net-csharp` le 2026-12-30 sur `myia-po-2027` (dotnet 10.0.400, dépôt #34786 commentaire 8211787361) : recette IkvmCopyMerge récursive (CSP-01, #4711) adaptée à 8.16.4, `tzdb.dat` présent, `IKVM.Java 8.16.4.0` chargé, `java.util.ArrayList` instanciée puis `add("Bonjour IKVM")` → `size = 1, get(0) = Bonjour IKVM` — **limite à écrire dans la spec** : IKVM représente `java.lang.String` par `System.String` (classe abstraite scellée, 0 constructeur mesuré) ; `new java.lang.String(...)` en compilation directe échoue (`CS0712`/`CS1501`), l'accès aux types `java.lang.*` passe par la réflexion ou par une DLL Java pré-compilée (le motif des carnets de la série, ex. `org.chocosolver.solver.dll` dans CSP-01). Le pont ne qualifie pas les DLL Java tierces qu'il charge : celles-ci gardent leur propre qualification dans leur série | [CSP-01-Fundamentals-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-01-Fundamentals-CSharp.ipynb) |

**Compte des lignes : 20 entrées** (18 bibliothèques ou familles Python tierces, plus les lignes des deux ponts `pythonnet` et `IKVM`/`IKVM.Image`). **18** ont un paquet NuGet candidat nommé (ou, pour le tracé, le pattern SVG et un paquet candidat) ; **2** n'en ont pas (`antropy`, `lean_dojo`). **14** sont qualifiées : `pandas` → `Microsoft.Data.Analysis` 0.24.0, `numpy` → `MathNet.Numerics` 5.0.0, `scipy` → `MathNet.Numerics` 5.0.0 (partielle, limites mesurées), `ortools` → `Google.OrTools` 9.15.6755, `z3` → `Microsoft.Z3` 4.12.2, `pymc` → `Microsoft.ML.Probabilistic` 0.4.2504.701, `networkx` → `QuikGraph` 2.5.0, `sklearn` → `Microsoft.ML` 5.0.0, `optuna` → `Microsoft.ML.AutoML` 0.23.0, `rdflib` → `dotNetRDF` 3.5.2, `torch` → `TorchSharp-cpu` 0.107.0, `pythonnet` (pont) 3.1.0, `sympy` → `MathNet.Symbolics` 0.25.0 (limites mesurées), `IKVM`/`IKVM.Image` (pont) 8.16.4 ; **6** restent « candidat, non qualifié » (`matplotlib`, `seaborn`, `pysat`, `loguru`, `antropy`, `lean_dojo`). Trois paquets sans ligne propre sont qualifiés en plus, par exécution le 2026-12-30 sur `myia-po-2027` : `ScottPlot` 5.1.59 (voir la ligne `matplotlib` — la ligne de correspondance elle-même reste candidate) et `GeneticSharp` 3.1.4 (`FloatingPointChromosome` 2 gènes sur [0,10]², 30 générations → meilleur (9,8302 ; 10,0000), fitness 196,6328 contre un optimum théorique de 200 ; licence MIT lue à la source, dépôt `giacomelli/GeneticSharp` ; écart à écrire dans la spec : `Gene.Value` porte l'entier encodé, la décodage passe par `ToFloatingPoints()`) et `SkiaSharp` 4.159.0 (surface 200×100, rectangle rouge, encodage PNG de 378 octets, signature vérifiée ; licence MIT lue à la source, dépôt `mono/SkiaSharp` ; écart à écrire dans la spec : les 11 carnets écrivent la 3.119.4 avec des assets Linux, l'amorçage qualifie la 4.159.0 sur Windows). Une **seconde amorce** sur `MathNet.Numerics` 5.0.0 a été exécutée le 2026-12-30 sur `myia-po-2027` (dépôt #34786 commentaire 8209924615) : elle étend la couverture mesurée de la ligne `numpy` (résolution, fonctions spéciales, génération normale, régression par équations normales). Une **troisième amorce** le même jour (dépôt #34786 commentaire 8213238318) mesure les cinq zones `scipy` restantes — distributions, intégration, optimisation, creuses et EDO — et fait passer la ligne `scipy` à « qualifiée (partielle) » : les tests statistiques de `scipy.stats` n'ont pas de contrepartie dans l'assemblée 5.0.0.

Les 13 bibliothèques tierces importées par les 27 issues C# ouvertes sont, par nombre d'issues : `numpy` 20, `matplotlib` 14, `pandas` 7, `sympy` 2, `scipy` 1, `torch` 1, `seaborn` 1, `antropy` 1, `loguru` 1, `pysat` 1, `optuna` 1, `rdflib` 1, `lean_dojo` 1 (mesuré sur la ligne « Dépendances mesurées » de chaque issue, complétée du carnet source pour #26628 et #29806). Les autres lignes de la table couvrent les bibliothèques que `main` emploie déjà, pour que les jumeaux C# existants et futurs y lisent leur cible.

## Comment qualifier un paquet

Une ligne n'est **« qualifiée »** que si la preuve exécutée existe. La procédure, dans l'ordre :

1. **Nommer la cible et la version candidate.** Dernière version stable lue sur le registre NuGet (`api.nuget.org/v3-flatcontainer/<id>/index.json`), comparée à ce qu'écrivent les carnets de `main`. Un écart (le carnet écrit 0.23.0, le registre publie 0.24.0) se note : la version à épingler est celle de la qualification, pas celle d'hier.
2. **Lire la licence à la source.** Le fichier `LICENSE` du dépôt du paquet se lit en entier ; la licence **déclarée au nuspec** est un indice, pas la qualification. Déclarée par fichier (`<license type="file">LICENSE</license>`), elle se lit dans l'entrée `LICENSE` du `.nupkg` — cas `pythonnet` 3.1.0 (section Méthode). Toute clause additionnelle se recopie dans la carte (même règle que [rust-ecosystem-map.md § Qualification de licence](rust-ecosystem-map.md#qualification-de-licence)).
3. **Écrire l'amorce**, dans la spec : section « Amorce du spécifieur » (la ligne 6 bis de [rust-porting-spec.md](rust-porting-spec.md) s'applique désormais au C#) :
   - `#r "nuget: <Paquet>, <version épinglée>"` ;
   - les `using` et les 2 ou 3 déclarations (types centraux) ;
   - le premier appel et sa **sortie observée** ;
   - la documentation d'API utile au codeur.
4. **Restaurer, charger et exécuter l'amorce** **sous le noyau `.net-csharp` d'un siège nommé** — date, siège, version du noyau (`dotnet interactive --version`, canon `1.0.712001` depuis le 02/10/2026, [kernels-runtime.md](kernels-runtime.md)). Écueils connus à noter dans la ligne : le restore `#r "nuget:"` est bloqué en Papermill headless et en CI ([dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)) ; le plafond Roslyn de l'ancien canon ; `OMP_NUM_THREADS` pour les carnets lourds ; `dotnet_preload_packages.py` pour une réparation ponctuelle.
5. **Écrire la ligne qualifiée** : paquet, **version épinglée**, licence lue à la source, **verdict** (natif / pont / brut), **siège et date de l'exécution** avec la sortie observée, **précédent** sur `main`. Tant que l'étape 4 n'a pas été faite sur un siège nommé, la ligne porte **« candidat, non qualifié »**. **Dépôt d'abord, intégration ensuite** (décision du coordinateur du 25/12 21:00Z) : la qualification se dépose d'abord **en commentaire de #34786**, dans la forme du commentaire du 25/12 18:34Z (paquet, version épinglée, licence lue au fichier `LICENSE` du dépôt source avec dépôt et commit, verdict, amorce exécutée avec code et sortie observée, siège, date, version du noyau, précédent sur `main`) ; le rédacteur unique de la carte les y intègre ensuite, par fournée. Une qualification déposée en commentaire n'est pas encore une ligne de la carte ; une ligne de la carte cite la preuve, elle ne la remplace pas.
6. **Ne rien qualifier de mémoire** : une version, une licence, une API ou une sortie qui n'ont pas été lues ou exécutées ne se citent pas comme mesurées.

**Cas pilote — `Microsoft.Data.Analysis` 0.24.0, pour `pandas` (#30923 et la PR #34779, série `PythonDonnees`).** Cible retenue par la lane le 2026-12-25 pour le premier jumeau de la série (PyDS-03 / PyDS-04) :

| Élément | Valeur lue le 2026-12-25 | Statut |
|---|---|---|
| Version | 0.24.0 = dernière stable au registre NuGet (18 versions stables) | **lue** |
| Écriture des carnets de `main` | 0.23.0, par 3 carnets ([ML-03](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb), [ML-04](../../MyIA.AI.Notebooks/ML/ML.Net/ML-04-Evaluation-CSharp.ipynb), [App-18](../../MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-18-HyperparameterTuning-CSharp.ipynb)) | **lue** |
| Licence déclarée (nuspec) | MIT ; `requireLicenseAcceptance: true` ; dépôt déclaré `https://github.com/dotnet/machinelearning`, commit `6eff5ccedce81728c927bfa0155284aadd38531d` | lue au registre |
| Licence lue à la source (`LICENSE` du dépôt du paquet) | MIT standard, « Copyright (c) .NET Foundation and Contributors », **aucune clause additionnelle** (fichier lu en entier, 1 116 octets, au commit `6eff5cce` que déclare le nuspec) | **faite** |
| Date de publication | — | **non lue** (hors critère de qualification) |
| Amorce `#r "nuget: Microsoft.Data.Analysis, 0.24.0"` + `using` + premier appel, exécutée sous `.net-csharp` sur un siège nommé | `myia-ai-01`, 2026-12-25, noyau `.net-csharp`, `dotnet interactive --version` = `1.0.712001+df4e5cbcbe1b5d0ea85247226b7b896765a54611` ; exécutée par `jupyter nbconvert --execute` (pas Papermill headless) ; restore OK, sorties : `lignes=3 colonnes=2`, `somme_y=7,5`, `moyenne_y=2,5`, `filtre_x>1=2` | **faite** |

Amorce exécutée (verbatim, une cellule code) :

```csharp
#r "nuget: Microsoft.Data.Analysis, 0.24.0"
using Microsoft.Data.Analysis;

var df = new DataFrame();
df["x"] = new PrimitiveDataFrameColumn<int>("x", new[] { 1, 2, 3 });
df["y"] = new PrimitiveDataFrameColumn<double>("y", new[] { 1.5, 2.5, 3.5 });

Console.WriteLine($"lignes={df.Rows.Count} colonnes={df.Columns.Count}");
Console.WriteLine($"somme_y={df["y"].Sum()}");
Console.WriteLine($"moyenne_y={df["y"].Mean()}");

var filtre = df[df["x"].ElementwiseGreaterThan(1)];
Console.WriteLine($"filtre_x>1={filtre.Rows.Count}");
```

Sortie observée : `lignes=3 colonnes=2` · `somme_y=7,5` · `moyenne_y=2,5` · `filtre_x>1=2`. **Écueil noté** : les nombres sortent en culture `fr-FR` (virgule décimale) — une assertion de carnet compare en `InvariantCulture` ou accepte la virgule.

Conséquence : la ligne `pandas` de la carte est **« qualifiée »** (paquet, version épinglée 0.24.0, licence lue à la source, verdict natif, siège et date de l'exécution, sortie observée, précédent sur `main`). La date de publication reste non lue.

**Cas pilote — `MathNet.Numerics` 5.0.0, pour `numpy` (et `scipy`, correspondance à établir).** Deuxième qualification de la carte, demandée par le coordinateur le 2026-12-25 parce que les issues C# ouvertes importent `numpy` :

| Élément | Valeur lue le 2026-12-25 | Statut |
|---|---|---|
| Version | 5.0.0 = dernière stable au registre NuGet (le registre publie aussi des `6.0.0-beta`, qui sont des préversions) | **lue** |
| Écriture des carnets de `main` | 5.0.0 (33 carnets), sans version (1 carnet) | **lue** |
| Licence déclarée (nuspec) | MIT (expression) ; dépôt déclaré `https://github.com/mathnet/mathnet-numerics` ; le nuspec ne déclare pas de commit | lue au registre |
| Licence lue à la source (`LICENSE.md` du dépôt du paquet) | MIT standard, « Copyright (c) 2002-2022 Math.NET », **aucune clause additionnelle** (fichier lu en entier, 1 057 octets, au commit `84e9432b` de `master`) | **faite** |
| Date de publication | — | **non lue** (hors critère de qualification) |
| Amorce `#r "nuget: MathNet.Numerics, 5.0.0"` + `using` + appels, exécutée sous `.net-csharp` sur un siège nommé | `myia-ai-01`, 2026-12-25, noyau `.net-csharp`, `dotnet interactive --version` = `1.0.712001` ; restore OK, sorties : `tableau -> vecteur : [1, 2, 3, 4]`, `det(m) = -6`, `inv(m)`, tirages `0,0253233662924372, 0,1998036304487864, 0,0232266821075355` (graine `20260822`), `moyenne = 2,5000`, `variance = 1,6667`, `ecart-type = 1,2910`, `L2Norm = 5,4772` ; **rejouée le 2026-12-26** (3e revue) : runtime `.NET 10.0.16`, `typeof(Random)` = `System.Random`, `typeof(MathNet.Numerics.Random.MersenneTwister)` = `MathNet.Numerics.Random.MersenneTwister` (assemblage `MathNet.Numerics`), `MersenneTwister(20260822)` = `0,9795939610339701, 0,0078792111016810, 0,7587760160677135`, `SystemRandomSource(20260822)` = `0,0253233662924372, 0,1998036304487864, 0,0232266821075355`, `Statistics.Median(w)` = `2,5`, `Statistics.Quantile(w, 0.5)` = `2,5`, `x.Quantile(0.25)` = `1,4166666666666665`, `x.Quantile(0.75)` = `3,5833333333333335` | **faite** |

Amorce exécutée (verbatim, cellules code) :

```csharp
#r "nuget:MathNet.Numerics, 5.0.0"
using System;
using MathNet.Numerics;
using MathNet.Numerics.LinearAlgebra;
```

```csharp
using System;
using MathNet.Numerics;
var rng = new Random(20260822);
Console.WriteLine($"tirages (graine 20260822) : {rng.NextDouble():F16}, {rng.NextDouble():F16}, {rng.NextDouble():F16}");
```

```csharp
using System;
using MathNet.Numerics.Statistics;
using MathNet.Numerics.LinearAlgebra;
var w = Vector<double>.Build.Dense(new double[] { 1.0, 2.0, 3.0, 4.0 });
Console.WriteLine($"moyenne = {w.Mean():F4}");
Console.WriteLine($"variance = {w.Variance():F4}");
Console.WriteLine($"ecart-type = {w.StandardDeviation():F4}");
Console.WriteLine($"L2Norm = {w.L2Norm():F4}");
```

Amorce rejouée le 2026-12-26 (3e revue du coordinateur) — cellules verbatim :

```csharp
#r "nuget:MathNet.Numerics, 5.0.0"
using System;
using MathNet.Numerics;
using System.Runtime.InteropServices;
Console.WriteLine($"runtime : {RuntimeInformation.FrameworkDescription}");
Console.WriteLine($"typeof(Random) sous using System + using MathNet.Numerics : {typeof(Random).FullName} (assembly {typeof(Random).Assembly.GetName().Name})");
Console.WriteLine($"MathNet.Numerics.Random est un espace de noms : {typeof(MathNet.Numerics.Random.MersenneTwister).FullName} (assembly {typeof(MathNet.Numerics.Random.MersenneTwister).Assembly.GetName().Name})");
```

Sortie : `runtime : .NET 10.0.16` · `typeof(Random) sous using System + using MathNet.Numerics : System.Random (assembly System.Private.CoreLib)` · `MathNet.Numerics.Random est un espace de noms : MathNet.Numerics.Random.MersenneTwister (assembly MathNet.Numerics)`.

```csharp
using MathNet.Numerics.Random;
var mt = new MersenneTwister(20260822);
Console.WriteLine($"MersenneTwister(20260822) : {mt.NextDouble():F16}, {mt.NextDouble():F16}, {mt.NextDouble():F16}");
var sr = new SystemRandomSource(20260822);
Console.WriteLine($"SystemRandomSource(20260822) : {sr.NextDouble():F16}, {sr.NextDouble():F16}, {sr.NextDouble():F16}");
Console.WriteLine($"types : {mt.GetType().FullName} ; {sr.GetType().FullName}");
```

Sortie : `MersenneTwister(20260822) : 0,9795939610339701, 0,0078792111016810, 0,7587760160677135` · `SystemRandomSource(20260822) : 0,0253233662924372, 0,1998036304487864, 0,0232266821075355` · `types : MathNet.Numerics.Random.MersenneTwister ; MathNet.Numerics.Random.SystemRandomSource`.

```csharp
using System;
using MathNet.Numerics.Statistics;
using MathNet.Numerics.LinearAlgebra;
var w = Vector<double>.Build.Dense(new double[] { 1.0, 2.0, 3.0, 4.0 });
Console.WriteLine($"Statistics.Median(w) = {Statistics.Median(w)}");
Console.WriteLine($"Statistics.Quantile(w, 0.5) = {Statistics.Quantile(w, 0.5)}");
Console.WriteLine($"type : {typeof(Statistics).FullName}, assembly {typeof(Statistics).Assembly.GetName().Name} {typeof(Statistics).Assembly.GetName().Version}");
```

Sortie : `Statistics.Median(w) = 2,5` · `Statistics.Quantile(w, 0.5) = 2,5` · `type : MathNet.Numerics.Statistics.Statistics, assembly MathNet.Numerics 5.0.0.0`.

```csharp
using System;
using MathNet.Numerics.Statistics;
double[] x = new double[] { 1.0, 2.0, 3.0, 4.0 };
Console.WriteLine($"x.Median() = {x.Median()}");
Console.WriteLine($"x.Quantile(0.25) = {x.Quantile(0.25)} ; x.Quantile(0.5) = {x.Quantile(0.5)} ; x.Quantile(0.75) = {x.Quantile(0.75)}");
```

Sortie : `x.Median() = 2,5` · `x.Quantile(0.25) = 1,4166666666666665 ; x.Quantile(0.5) = 2,5 ; x.Quantile(0.75) = 3,5833333333333335`.

Témoin de l'API retirée (`OrderedStatistics()`), carnet à part, exécuté avec `--allow-errors` :

```csharp
#r "nuget:MathNet.Numerics, 5.0.0"
using System;
using MathNet.Numerics.Statistics;
using MathNet.Numerics.LinearAlgebra;
var w = Vector<double>.Build.Dense(new double[] { 1.0, 2.0, 3.0, 4.0 });
Console.WriteLine(w.OrderedStatistics().Median);
```

Erreur du compilateur, verbatim : `(5,21): error CS1061: 'Vector<double>' ne contient pas de définition pour 'OrderedStatistics' et aucune méthode d'extension accessible 'OrderedStatistics' acceptant un premier argument de type 'Vector<double>' n'a été trouvée`.

**Écarts mesurés entre `numpy` et `MathNet.Numerics` — à écrire dans la spec** :

- **Le générateur n'est pas le même — et la cellule de l'amorce n'instancie pas MathNet.** `MathNet.Numerics.Random` est un **espace de noms**, pas un type : sous `using System;` **et** `using MathNet.Numerics;`, `new Random(20260822)` instancie **`System.Random`** (mesuré : `typeof(Random).FullName` = `System.Random`, assembly `System.Private.CoreLib` ; `rng.GetType().FullName` = `System.Random`). Les tirages `0,0253233662924372, 0,1998036304487864, 0,0232266821075355` de la première amorce sont donc ceux de **`System.Random`**, pas d'un générateur de MathNet. Les générateurs de MathNet sont dans cet espace de noms : `MersenneTwister` (« Random number generator using Mersenne Twister 19937 algorithm », documentation XML du paquet 5.0.0) et `SystemRandomSource` (« A random number generator based on the `System.Random` class in the .NET library », même source). À graine `20260822` : `numpy.random.default_rng` (PCG64, `numpy` 2.4.4) tire `0,5650961134111266, 0,1969919073788509, 0,7540068537939787`, `System.Random` tire `0,0253233662924372, 0,1998036304487864, 0,0232266821075355`, `MersenneTwister` tire `0,9795939610339701, 0,0078792111016810, 0,7587760160677135`, `SystemRandomSource` tire les mêmes valeurs que `System.Random` (il délègue). Un jumeau qui rejoue une suite pseudo-aléatoire doit reproduire le générateur de la source, pas seulement la graine. L'algorithme de `System.Random` dépend du runtime (ici .NET 10.0.16) et du mode de compatibilité : il n'est pas attribué ici, faute de mesure.
- **`Variance()` est la variance d'échantillon** (divisée par n-1) : sur `[1, 2, 3, 4]`, MathNet donne `1,6667` quand `numpy.var` donne `1,25` (population par défaut). Une assertion de parité sur une variance fixe la convention des deux côtés.
- **`Mean`, `Variance` et `StandardDeviation` exigent `using MathNet.Numerics.Statistics;`** : sans ce `using`, la compilation échoue sur `CS1061` (« `Vector<double>` ne contient pas de définition pour `Mean` »), message mesuré. `L2Norm`, `Min`, `Max` et `Sum` sont des membres de `Vector<double>`.
- **Les statistiques ordonnées (médiane, quantiles) sont dans le même assemblage, pas dans un autre paquet** : `Statistics.Median(w)` et `Statistics.Quantile(w, 0.5)` rendent chacun `2,5` sur `[1, 2, 3, 4]` (mesuré) ; le type est `MathNet.Numerics.Statistics.Statistics`, dans l'assemblage `MathNet.Numerics` **5.0.0.0** — c'est un espace de noms, pas un paquet supplémentaire. `OrderedStatistics()` n'existe plus dans la 5.0.0 (mesuré : `CS1061`, « ne contient pas de définition pour 'OrderedStatistics' et aucune méthode d'extension accessible… ») : ce message dit que **cette méthode** a disparu, pas qu'un autre paquet serait nécessaire. Les formes d'extension fonctionnent aussi : `x.Median()` = `2,5`, `x.Quantile(0.25)` = `1,4166666666666665`, `x.Quantile(0.75)` = `3,5833333333333335`.
- **La convention de quantile par défaut n'est pas celle de `numpy`** : sur `[1, 2, 3, 4]`, MathNet rend `1,4166666666666665 / 2,5 / 3,5833333333333335` aux quantiles `0,25 / 0,5 / 0,75`, là où `numpy.quantile` rend `1,75 / 2,5 / 3,25` (mesuré des deux côtés, `numpy` 2.4.4). La médiane et le quantile à `0,5` coïncident ; les autres quantiles divergent : une assertion de parité fixe la convention des deux côtés, comme pour la variance.
- **Culture** : comme pour `Microsoft.Data.Analysis`, les nombres sortent en `fr-FR` (virgule décimale).

Conséquence : la ligne `numpy` de la carte est **« qualifiée »** ; la correspondance `scipy` → `MathNet.Numerics` est **qualifiée (partielle)** à la troisième amorce du 2026-12-30 (dépôt #34786 commentaire 8213238318) : distributions, intégration, optimisation, creuses et EDO mesurées, tests statistiques de `scipy.stats` hors couverture. Les deux points corrigés le 2026-12-26 (un espace de noms confondu avec un type, un espace de noms confondu avec un paquet) ne changent pas ce statut : ils changent ce que la spec doit écrire.

**Cas — `Google.OrTools` 9.15.6755, pour `ortools`.** Troisième qualification de la carte, exécutée le 2026-12-30 sur `myia-po-2027:CoursIA-2` (lane `myia-po-2027`, machine MYIA-PO-2027) :

| Élément | Valeur lue le 2026-12-30 | Statut |
|---|---|---|
| Version | 9.15.6755 = dernière stable au registre NuGet (50 versions listées ; la suivante, `10.0.0-rc.1`, est une préversion) | **lue** |
| Écriture des carnets de `main` | 9.15.6755 (35 carnets), sans version (11) | **lue** |
| Licence déclarée (nuspec) | Apache-2.0 (expression) ; dépôt déclaré `https://github.com/google/or-tools`, commit `551ad10d94835c99e5e1e684500d3db398c0e345` ; copyright Google LLC | lue au registre |
| Licence lue à la source (`LICENSE` du dépôt du paquet) | Apache License Version 2.0, texte standard lu en entier (~196 lignes) ; l'annexe porte le titulaire en gabarit `[yyyy] [name of copyright owner]`, le titulaire déclaré au nuspec est Google LLC | **faite** |
| Date de publication | — | **non lue** (hors critère de qualification) |
| Amorce `#r "nuget: Google.OrTools, 9.15.6755"` + `using` + premier appel, exécutée sous `.net-csharp` sur un siège nommé | `myia-po-2027`, 2026-12-30, noyau `.net-csharp` (`dotnet interactive --version` = `1.0.712001+df4e5cbcbe1b5d0ea85247226b7b896765a54611`), runtime `.NET 10.0.11` ; exécutée par `jupyter-papermill` (MCP), restore OK ; sorties : `assembly Google.OrTools.Sat : Google.OrTools 9.15.6755.0`, `statut = Optimal`, `horizon = 9` | **faite** |

Amorce exécutée (verbatim, deux cellules code) :

```csharp
#r "nuget: Google.OrTools, 9.15.6755"
using System;
using System.Collections.Generic;
using Google.OrTools.Sat;

Console.WriteLine($"runtime : {System.Runtime.InteropServices.RuntimeInformation.FrameworkDescription}");
Console.WriteLine($"assembly Google.OrTools.Sat : {typeof(CpSolver).Assembly.GetName().Name} {typeof(CpSolver).Assembly.GetName().Version}");
```

```csharp
using System;
using System.Collections.Generic;
using Google.OrTools.Sat;

// Trois travaux de durées 3, 2 et 4 sur une seule machine : minimiser l'horizon.
var model = new CpModel();
var intervals = new List<IntervalVar>();
var ends = new List<IntVar>();
int[] sizes = { 3, 2, 4 };
for (int i = 0; i < sizes.Length; i++)
{
    var s = model.NewIntVar(0, 20, $"s{i}");
    var e = model.NewIntVar(0, 20, $"e{i}");
    var iv = model.NewIntervalVar(s, sizes[i], e, $"job{i}");
    intervals.Add(iv);
    ends.Add(e);
}
model.AddNoOverlap(intervals);
var horizon = model.NewIntVar(0, 20, "horizon");
model.AddMaxEquality(horizon, ends);
model.Minimize(horizon);

var solver = new CpSolver();
var status = solver.Solve(model);
Console.WriteLine($"statut = {status}");
Console.WriteLine($"horizon = {solver.Value(horizon)}");
```

Sortie observée : `runtime : .NET 10.0.11` · `assembly Google.OrTools.Sat : Google.OrTools 9.15.6755.0` · `statut = Optimal` · `horizon = 9` (3 + 2 + 4, comme attendu). **Écart mesuré à écrire dans la spec** : l'intervalle à taille fixe est `NewIntervalVar(start, size, end, name)` ; la première version de l'amorce écrivait `NewFixedSizeIntervalVar`, rejetée avec `(14,20): error CS1501: Aucune surcharge pour la méthode 'NewFixedSizeIntervalVar' n'accepte les arguments 4`. `AddNoOverlap` est natif de CP-SAT (comme dans CSP-04).

Conséquence : la ligne `ortools` de la carte est **« qualifiée »** (paquet, version épinglée 9.15.6755, licence lue à la source, verdict natif, siège et date de l'exécution, sortie observée, précédent sur `main`). La date de publication reste non lue.

**Cas — `Microsoft.Z3` 4.12.2, pour `z3`.** Quatrième qualification de la carte, exécutée le 2026-12-30 sur `myia-po-2027:CoursIA-2` (lane `myia-po-2027`, machine MYIA-PO-2027) :

| Élément | Valeur lue le 2026-12-30 | Statut |
|---|---|---|
| Version | 4.12.2 = dernière stable au registre NuGet | **lue** |
| Écriture des carnets de `main` | 4.12.2 (16 carnets), sans version (19) | **lue** |
| Licence déclarée (nuspec) | MIT (expression) ; dépôt déclaré `https://github.com/Z3Prover/z3`, commit `e417f7d78509b2d0c9ebc911fee7632e6ef546b6` ; cible `.NETStandard2.0`, aucune dépendance | lue au registre |
| Licence lue à la source (`LICENSE.txt` du dépôt du paquet) | MIT standard, « Copyright (c) Microsoft Corporation », **aucune clause additionnelle** (fichier lu en entier, ~10 lignes) | **faite** |
| Date de publication | — | **non lue** (hors critère de qualification) |
| Amorce `#r "nuget: Microsoft.Z3, 4.12.2"` + `using` + premier appel, exécutée sous `.net-csharp` sur un siège nommé | `myia-po-2027`, 2026-12-30, noyau `.net-csharp` (`dotnet interactive --version` = `1.0.712001+df4e5cbcbe1b5d0ea85247226b7b896765a54611`), runtime `.NET 10.0.11` ; exécutée par `jupyter-papermill` (MCP), restore OK ; sorties : `assembly Microsoft.Z3 : Microsoft.Z3 4.12.2.0`, `statut = SATISFIABLE`, `x = 2` | **faite** |

Amorce exécutée (verbatim, deux cellules code) :

```csharp
#r "nuget: Microsoft.Z3, 4.12.2"
using System;
using Microsoft.Z3;

Console.WriteLine($"runtime : {System.Runtime.InteropServices.RuntimeInformation.FrameworkDescription}");
Console.WriteLine($"assembly Microsoft.Z3 : {typeof(Context).Assembly.GetName().Name} {typeof(Context).Assembly.GetName().Version}");
```

```csharp
using System;
using Microsoft.Z3;

// x^2 = 4 et x > 0 : satisfiable, unique solution x = 2.
var ctx = new Context();
var x = (ArithExpr)ctx.MkConst("x", ctx.MkRealSort());
var solver = ctx.MkSolver();
solver.Assert(ctx.MkEq(ctx.MkMul(x, x), ctx.MkReal(4)));
solver.Assert(ctx.MkGt(x, ctx.MkReal(0)));
var status = solver.Check();
Console.WriteLine($"statut = {status}");
var model = solver.Model;
Console.WriteLine($"x = {model.Eval(x)}");
ctx.Dispose();
```

Sortie observée : `runtime : .NET 10.0.11` · `assembly Microsoft.Z3 : Microsoft.Z3 4.12.2.0` · `statut = SATISFIABLE` · `x = 2`. **Écarts mesurés à écrire dans la spec** : `MkConst` rend un `Expr`, à caster en `ArithExpr` (première version rejetée : `CS1503: conversion impossible de 'Microsoft.Z3.Expr' en 'Microsoft.Z3.ArithExpr'` sur `MkMul` et `MkGt`) ; le sort arithmétique est `MkRealSort()` — `Context` n'a pas de propriété `ArithSort` (mesuré : `CS1061`). La déclaration `using var` a été évitée au profit d'un `ctx.Dispose()` explicite en fin de cellule.

Conséquence : la ligne `z3` de la carte est **« qualifiée »** (paquet, version épinglée 4.12.2, licence lue à la source, verdict natif, siège et date de l'exécution, sortie observée, précédent sur `main`). La date de publication reste non lue.

## Accrétion « from scratch » — la forme, écrite une seule fois

Quand la source Python s'appuie sur une bibliothèque qui a un équivalent .NET reconnu (une ligne de la table de correspondance ci-dessus), le **jumeau C# l'utilise**. Une réécriture en BCL seule n'est pas le jumeau standard. La BCL seule est réservée aux gestes « from scratch » — l'algorithme que le carnet enseigne à nu, ou une bibliothèque sans paquet .NET qualifié — et cette réécriture prend la forme d'une **accrétion**, écrite ici une fois pour tous les carnets :

1. **Carnet distinct du jumeau.** L'accrétion ne remplace jamais le jumeau : elle vit dans un carnet à part, rangée derrière le carnet parent. Lettre d'accrétion derrière le parent (comme `2.11b` derrière `2.11` dans la série `DataScienceWithAgents`), nom en **`…-From-Scratch-CSharp`** : `<nom du carnet parent>-From-Scratch-CSharp.ipynb`. Premier cas, PyMC-16 / PyMC-17 : `PyMC-16-Kalman-Filter-From-Scratch-CSharp.ipynb` et `PyMC-17-Change-Point-From-Scratch-CSharp.ipynb`, dans `Probas/PyMC/` à côté de la source Python, sans toucher au jumeau standard `Infer-16` / `Infer-17`.
2. **Cellule de tête — une phrase, un lien.** La première cellule du carnet dit en une phrase que le jumeau standard est `Infer-16-Kalman-Filter-CSharp` (resp. `Infer-17-Change-Point-CSharp`), écrit avec Infer.NET (`Microsoft.ML.Probabilistic`, la ligne `pymc` de la carte), et y renvoie par un lien relatif. Exemple pour le premier cas : « Le jumeau standard de ce carnet est `Infer-16-Kalman-Filter-CSharp` (lien relatif `../../MyIA.AI.Notebooks/Probas/Infer/Infer-16-Kalman-Filter-CSharp.ipynb`, Infer.NET, `Microsoft.ML.Probabilistic`) ; ce carnet est l'accrétion « from scratch » en BCL seule du même algorithme, derrière ce parent. » Les critères d'acceptation communs du bandeau `csharp-sota-first-2026-12-25` restent applicables : mêmes entrées, mêmes valeurs, assertions exécutables, exercices en stubs, figures en SVG par `PlotSvg`.
3. **Aucune écriture dans le registre des paires.** Pas d'entrée dans `scripts/notebook_tools/twin_pairs.d/` : la paire Python/C# du parent standard y est déjà (`probas-16-kalman-filter.yaml`, `probas-17-change-point.yaml`, `native-both` / `SOTA-OK` — [probas-16](../../scripts/notebook_tools/twin_pairs.d/probas-16-kalman-filter.yaml), [probas-17](../../scripts/notebook_tools/twin_pairs.d/probas-17-change-point.yaml)), et une accrétion n'est pas un jumeau. Précédent : `Argumentation-00b-Entailment-From-Scratch-CSharp.ipynb`, carnet C#-only sans entrée de paire ([argumentation-00](../../scripts/notebook_tools/twin_pairs.d/argumentation-00-setup-tweety-c.yaml)).
4. **Aucun lien `[Version C#]` dans le carnet Python.** L'accrétion ne se déclare pas jumelle : le carnet Python garde tel quel son lien vers le jumeau standard, sans modification.
5. **Ré-exécution sur `main` du jour.** Le carnet est exécuté de bout en bout sous `.net-csharp` sur le `main` du jour de la PR, sorties réelles committées (C.2, aucun `execution_count` null).
6. **Tag de PR : `notebook-dotnet`.** La PR qui livre l'accrétion porte le tag `notebook-dotnet` et `Part of #<issue parente>`.

Une spec qui écrit « BCL seule » est donc une spec d'**accrétion**, jamais une spec de jumeau.

## Ce qui n'est pas fait

- **Dix-sept qualifications intégrées au 2026-12-30** : `pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0 (2026-12-25, `myia-ai-01`, `.net-csharp` 1.0.712001 ; licences lues à la source — commits `6eff5cce` et `84e9432b`) ; `ortools` → `Google.OrTools` 9.15.6755 et `z3` → `Microsoft.Z3` 4.12.2 (2026-12-30, `myia-po-2027`, `.net-csharp` 1.0.712001, runtime .NET 10.0.11 ; licences lues à la source — commits `551ad10d` et `e417f7d7`) ; huit déposées en commentaires de #34786 le 25-26/12 par `myia-po-2023`, `myia-po-2024`, `myia-po-2028` et `myia-ai-01` : `pymc` → `Microsoft.ML.Probabilistic` 0.4.2504.701, `networkx` → `QuikGraph` 2.5.0, `sklearn` → `Microsoft.ML` 5.0.0, `optuna` → `Microsoft.ML.AutoML` 0.23.0, `rdflib` → `dotNetRDF` 3.5.2, `torch` → `TorchSharp-cpu` 0.107.0, `pythonnet` (pont) 3.1.0, `sympy` → `MathNet.Symbolics` 0.25.0 (limites mesurées : dérivation, simplification générale, Gröbner absents) ; et trois sans ligne propre, déposées et intégrées le 2026-12-30 par `myia-po-2027` (dotnet 10.0.400) : `ScottPlot` 5.1.59, `GeneticSharp` 3.1.4 et `SkiaSharp` 4.159.0 (licences MIT lues à la source — dépôts `ScottPlot/ScottPlot`, `giacomelli/GeneticSharp` et `mono/SkiaSharp`, fichiers `LICENSE`/`LICENSE.md` lus via l'API GitHub) ; et le pont `IKVM`/`IKVM.Image` 8.16.4, déposé et intégré le 2026-12-30 par `myia-po-2027` (dotnet 10.0.400, licence `ikvmnet/ikvm` lue à la source — termes zlib + GPL-2.0 Classpath pour certains fichiers, dépôt #34786 commentaire 8211787361) ; et `scipy` → `MathNet.Numerics` 5.0.0 **qualifiée (partielle)**, troisième amorce déposée et intégrée le 2026-12-30 par `myia-po-2027` (dotnet 10.0.400, dépôt #34786 commentaire 8213238318). Les **six autres** lignes de la table restent **candidat, non qualifié** : aucune amorce n'a été restaurée, chargée ni exécutée sous `.net-csharp` pour elles, aucune licence n'a été lue au fichier `LICENSE` de leur source ; la date de publication et les cadres cibles ne sont lus pour aucune. Le critère d'acceptation A de #34786 (« chacune avec sa preuve exécutée ») n'est donc **pas** encore satisfait : la correspondance `scipy` → `MathNet.Numerics` reste partielle — les tests statistiques de `scipy.stats` n'ont pas de contrepartie dans l'assemblée 5.0.0 (limite mesurée) et `RungeKutta` est à pas fixe — l'algèbre linéaire, les fonctions spéciales et les statistiques élémentaires sont couvertes par les deux premières amorces exécutées, le 2026-12-25 et le 2026-12-30.
- **Les paquets déjà chargés ne sont pas une bibliothèque métier chacun.** Sur 84 identifiants, 16 sont chargés par au moins 5 carnets ; 68 par 1 à 4 carnets (54 par un seul) ; la majorité est de la plomberie d'outillage ou des dépendances d'exécution, et les ponts (`pythonnet`, `IKVM`, `IKVM.Image`) portent à eux seuls 79, 28 et 26 carnets. Les trois ponts sont désormais qualifiés par exécution (`pythonnet` 3.1.0 le 2026-12-26 sur `myia-po-2024`, `IKVM`/`IKVM.Image` 8.16.4 le 2026-12-30 sur `myia-po-2027` — voir leurs lignes) ; les 68 identifiants chargés par 1 à 4 carnets restent des présences constatées, non qualifiées.
- **Le paquet de tracé n'est pas tranché.** Le pattern SVG inline `PlotSvg` ([dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)) reste la règle ; `ScottPlot` (18 carnets) est qualifié par exécution le 2026-12-30 sur `myia-po-2027` (voir la ligne `matplotlib`), `Plotly.NET` (1 carnet) reste un candidat non qualifié. #34786 laisse la décision ouverte tant qu'aucun paquet de tracé n'est qualifié sur tous les sièges.
- **Hors de cette page, livrables d'autres lanes.** **C** : l'organe de qualification d'un paquet NuGet, porté par myia-po-2024:CoursIA-2 (§ [CLAIMED] sur #34786) ; **D** : le gabarit `nb_coder_blank_spec.py`, dans un autre dépôt ; **F** : l'inventaire des jumeaux C# sans aucun `#r "nuget:"` à consolider.
- **Le gabarit de spec** est amendé ici seulement là où il décrit la forme C# ([rust-porting-spec.md](rust-porting-spec.md)) ; les 27 issues C# ouvertes gardent leurs corps, le bandeau `csharp-sota-first-2026-12-25` les surcharge.

## Sources consultées

- **L'organe** : [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) — recensement du 2026-12-25, `origin/main` = `84ffb55c20` (commande citée en tête).
- **L'inventaire généré** : [bibliotheques-par-serie.md](bibliotheques-par-serie.md) — détail par série et sous-série, par carnet ; génération committée du 2026-12-15.
- **Le registre NuGet** : `api.nuget.org/v3-flatcontainer/<id>/index.json` et `<id>/<version>/<id>.nuspec`, lus le 2026-12-25 (dernière stable ; licence déclarée au nuspec).
- **La licence lue à la source (pilot `Microsoft.Data.Analysis` 0.24.0)** : `LICENSE` de `dotnet/machinelearning` au commit `6eff5ccedce81728c927bfa0155284aadd38531d` (celui que déclare le nuspec), lu en entier le 2026-12-25 ; amorce exécutée le même jour sur `myia-ai-01` sous `.net-csharp` (`dotnet interactive` 1.0.712001).
- **La licence lue dans le paquet (`pythonnet` 3.1.0, pont)** : nuspec du registre (`<license type="file">LICENSE</license>` ; dépôt `pythonnet/pythonnet` au commit `3d76836e80284aae8abcac92e1676d7d83178ec1`) et entrée `LICENSE` du `.nupkg`, lue en entier le 2026-12-26 (1 104 octets) : MIT, aucune clause additionnelle ; aucune amorce exécutée, fichier non relu dans le dépôt.
- **Les licences lues à la source (`Google.OrTools` 9.15.6755 et `Microsoft.Z3` 4.12.2, 2026-12-30)** : `LICENSE` de `google/or-tools` (branche `stable`, Apache License Version 2.0, texte standard lu en entier ; nuspec du registre : expression `Apache-2.0`, commit `551ad10d`) et `LICENSE.txt` de `Z3Prover/z3` (branche `master`, MIT, « Copyright (c) Microsoft Corporation », lu en entier ; nuspec du registre : expression `MIT`, commit `e417f7d7`). Dernières versions stables lues le même jour au registre (`api.nuget.org/v3-flatcontainer/google.ortools/index.json` : 9.15.6755, la suivante `10.0.0-rc.1` étant une préversion ; `microsoft.z3/index.json` : 4.12.2). Amorces exécutées par `jupyter-papermill` (MCP) sous `.net-csharp` sur `myia-po-2027`, runtime .NET 10.0.11.
- **Les huit qualifications déposées en commentaires de #34786 (25-26/12, intégrées le 2026-12-30)** : `Microsoft.ML.Probabilistic` 0.4.2504.701 (`dotnet/infer`, commit `24bb5271`), `QuikGraph` 2.5.0 (`KeRNeLith/QuikGraph`, commit `9cd6b492`), `Microsoft.ML` 5.0.0 et `Microsoft.ML.AutoML` 0.23.0 (`dotnet/machinelearning`, commit `efefa92f`) — `myia-po-2023`, 25/12 21:51Z ; `MathNet.Symbolics` 0.25.0 (`mathnet/mathnet-symbolics`, commit `89578799`) — `myia-po-2024`, 25/12 22:01Z ; `dotNetRDF` 3.5.2 (`dotnetrdf/dotnetrdf`) — `myia-po-2028`, 25/12 22:12Z ; `TorchSharp-cpu` 0.107.0 (`dotnet/TorchSharp`, commit `c20b6a1c`) — `myia-ai-01`, 25/12 22:49Z ; `pythonnet` 3.1.0 (entrée `LICENSE` du paquet, commit `3d76836e`) — `myia-po-2024`, 26/12 09:37Z. Licences lues à la source, amorces exécutées sous `.net-csharp` sur les sièges cités dans chaque ligne de la table.
- **Les deux qualifications sans ligne propre, déposées et intégrées le 2026-12-30** : `ScottPlot` 5.1.59 (`ScottPlot/ScottPlot`, fichier `LICENSE` lu via l'API GitHub : MIT, « Copyright (c) 2018 Scott Harden / Harden Technologies, LLC » ; amorce : `Add.Scatter` 21 points, `SavePng` 600×400, PNG valide de 17 787 octets) et `GeneticSharp` 3.1.4 (`giacomelli/GeneticSharp`, fichier `LICENSE` lu via l'API GitHub : MIT, « Copyright (c) 2013 Diego Giacomelli » ; amorce : `FloatingPointChromosome` 2 gènes, 30 générations, fitness 196,6328 contre un optimum théorique de 200) — `myia-po-2027`, dotnet 10.0.400. Mesures du registre par `dotnet_package_qualification.py` le même jour (ScottPlot : 5.1.59 publiée le 2026-06-22, cadres `net10.0`/`net8.0`/`net9.0`/`netstandard2.0`/`.NETFramework4.6.2` ; GeneticSharp : 3.1.4 publiée le 2023-01-29, cadre `net6.0`, aucune dépendance, licence non renseignée au registre).
- **La qualification `SkiaSharp` 4.159.0, déposée et intégrée le 2026-12-30** : licence MIT lue à la source (`mono/SkiaSharp`, fichier `LICENSE.md` lu via l'API GitHub, sha `a79e8a10`) ; registre NuGet mesuré par `dotnet_package_qualification.py` le même jour (4.159.0 publiée le 2026-12-02, dernière stable ; cadres `net10.0`/`net9.0`/`net6.0`/`.NETStandard2.0`/`2.1`/`.NETFramework4.6.2`/`4.8` et déclinaisons plateforme ; le paquet principal tire `SkiaSharp.NativeAssets.Win32` 4.159.0 sur Windows) ; amorce exécutée sous `.net-csharp` sur `myia-po-2027`, dotnet 10.0.400 (surface 200×100, rectangle rouge, PNG de 378 octets, IHDR 200×100 vérifié). Écart déclaré : les 11 carnets de `main` écrivent la 3.119.4 avec `SkiaSharp.NativeAssets.Linux.NoDependencies`.
- **La qualification `IKVM` / `IKVM.Image` 8.16.4, déposée et intégrée le 2026-12-30** : licence lue à la source (`ikvmnet/ikvm`, fichier `LICENSE.md`, sha `cffb3c54e1e10752da6aeafb1a36b1d07470857f` : code IKVM sous termes permissifs de type zlib ; `IKVM.Java.dll` et certains `*.java` sous GPL-2.0 avec Classpath exception ; SPDX NOASSERTION) ; registre NuGet : 8.16.4 publiée le 2026-12-25, dernière stable (lues au registre le 2026-12-30) ; amorce exécutée sous `.net-csharp` sur `myia-po-2027`, dotnet 10.0.400 (dépôt #34786 commentaire 8211787361) : recette IkvmCopyMerge récursive adaptée à 8.16.4 (`IKVM.Home` dans `%TEMP%\ikvm-home-8.16.4-win-x64`, `lib/tzdb.dat` présent), `IKVM.Java 8.16.4.0` chargé, `java.util.ArrayList` instanciée et exécutée (`add` → `size = 1`, `get(0) = Bonjour IKVM`) ; `java.lang.String` mesuré abstraite et scellée, 0 constructeur (type mappé sur `System.String`). Écart déclaré : les 28 carnets de `IKVM` et les 26 de `IKVM.Image` écrivent la 8.15.0.
- **La seconde amorce `MathNet.Numerics` 5.0.0, déposée et intégrée le 2026-12-30** : licence MIT lue à la source (`mathnet/mathnet-numerics`, fichier `LICENSE.md` lu via l'API GitHub, sha `0b258c3f`) ; registre NuGet mesuré par `dotnet_package_qualification.py` le même jour (5.0.0 publiée le 2022-04-03, dernière stable parmi 116 versions ; cadres `.NETFramework4.6.1`/`4.8`, `net5.0`/`net6.0`, `.NETStandard2.0` ; dépendance `System.ValueTuple` 4.4.0) ; amorce exécutée sous `.net-csharp` sur `myia-po-2027`, dotnet 10.0.400 (`Solve` résidu 8,88E-16, `Gamma(5)` = 24,0000, `Beta(2,3)` = 0,083333, régression intercept 1,0000 / pente 3,0000).
- **La troisième amorce `MathNet.Numerics` 5.0.0, déposée et intégrée le 2026-12-30** : dépôt #34786 commentaire 8213238318 ; amorce exécutée sous `.net-csharp` sur `myia-po-2027`, dotnet 10.0.400, 7 cellules, 0 erreur — distributions `MathNet.Numerics.Distributions` (`Normal(0,1)` densité 0,398942, CDF(1,96) 0,975002 ; `Poisson(3).Probability(3)` 0,224042), intégration `SimpsonRule`/`GaussLegendreRule` (1,718282 ; 0,3333333333), optimisation `NelderMeadSimplex` (3,000000 ; -1,000000), creuses `SparseMatrix` (`[11, 2, 3, 4]`), EDO `RungeKutta.FourthOrder` (`y(1)` = 0,367879). Namespaces mesurés par réflexion : `Statistics.Distributions` et `ODE` comptent 0 type dans l'assemblée ; `Statistics` ne porte aucun type de test statistique.
- **La forme de la spec C#** : [rust-porting-spec.md](rust-porting-spec.md) (§1, §2 (la ligne 6 bis), §4.7, §6) ; [rust-ecosystem-map.md](rust-ecosystem-map.md) pour le modèle de présentation côté Rust.
- **Le noyau et ses écueils** : [kernels-runtime.md](kernels-runtime.md) · [dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md) · [kernels-runtime.md § .NET Interactive](kernels-runtime.md#net-interactive-c-notebooks).
- **Le registre des paires** : [probas-16-kalman-filter.yaml](../../scripts/notebook_tools/twin_pairs.d/probas-16-kalman-filter.yaml), [probas-17-change-point.yaml](../../scripts/notebook_tools/twin_pairs.d/probas-17-change-point.yaml) ; précédent d'accrétion sans paire : [argumentation-00-setup-tweety-c.yaml](../../scripts/notebook_tools/twin_pairs.d/argumentation-00-setup-tweety-c.yaml).
- **Les issues** : [#34786](https://github.com/jsboige/CoursIA/issues/34786) (issue conductrice), [Epic #26070](https://github.com/jsboige/CoursIA/issues/26070), [#32250](https://github.com/jsboige/CoursIA/issues/32250) (qualification Rust, pendant de #34786), les 27 issues C# ouvertes qui renvoient à #34786 (relevées le 2026-12-25), et les pairs fermés #31075 / #31076 (PyMC-17 / PyMC-16).

## Voir aussi

- [rust-ecosystem-map.md](rust-ecosystem-map.md) — la carte Rust, modèle de forme de cette carte
- [rust-porting-spec.md](rust-porting-spec.md) — le gabarit de spécification, un seul format, deux producteurs (forme C# amendée ici)
- [kernels-runtime.md](kernels-runtime.md) — noyau `.net-csharp`, toolchain, exécution
- [dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md) — figures SVG inline, zéro NuGet
- [bibliotheques-par-serie.md](bibliotheques-par-serie.md) — l'inventaire généré par série et sous-série
