# Carte de l'écosystème .NET — bibliothèques Python → paquets NuGet, et la forme de l'accrétion « from scratch »

> REFERENCE — vivante — dernière révision 2026-12-26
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

**Statut honnête au 2026-12-25 : deux lignes de cette carte sont « qualifiées » — `pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0** (licences lues à la source, amorces exécutées sous `.net-csharp` sur `myia-ai-01`, § [Comment qualifier un paquet](#comment-qualifier-un-paquet)). Les **autres** sont un inventaire de **candidats** : paquets nommés, versions lues au registre NuGet et écrites par les carnets, licence **déclarée au nuspec** (pas lue au fichier `LICENSE` de la source — exception `pythonnet` 3.1.0, section Méthode), aucune amorce exécutée ; chacune porte **« candidat, non qualifié »** tant que sa preuve exécutée n'existe pas.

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
| `ScottPlot` | 18 | tracé | 5.0.55 (18) | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/ICT-15-IntegratedComplexity-CSharp.ipynb) |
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

**Deux lignes sont « qualifiées » (`pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0, statut du 2026-12-25) ; les autres sont « candidat, non qualifié ».** Pour les lignes non qualifiées, la cible .NET est nommée ; la version candidate est celle du registre NuGet (dernière stable lue le 2026-12-25) et/ou celle qu'écrivent déjà les carnets de `main` ; la licence est celle **déclarée au nuspec** — pas lue à la source —, et aucune amorce n'a été restaurée ni exécutée. Une ligne ne passe à « qualifiée » que par § [Comment qualifier un paquet](#comment-qualifier-un-paquet).

« Recensement » = carnets du corpus qui importent la bibliothèque (organe du 2026-12-25). « Issues » = issues de parité C# ouvertes (les 27) dont la source Python importe la bibliothèque.

| Bibliothèque Python | Recensement (carnets ; séries) | Issues ouvertes | Cible .NET candidate | Qualification (version candidate ; licence déclarée) | Précédent sur `main` |
|---|---:|---:|---|---|---|
| `numpy` | 1 105 ; QuantConnect 227, ML 171, GenAI 166, IIT 114 | 20 | `MathNet.Numerics` | **qualifiée** — 5.0.0 épinglée (dernière stable au registre ; le registre publie aussi des `6.0.0-beta`, qui ne sont pas stables) ; licence MIT lue à la source (`LICENSE.md` du dépôt `mathnet/mathnet-numerics` au commit `84e9432b`, fichier lu en entier) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-ai-01` (noyau 1.0.712001) : tableau → vecteur `[1, 2, 3, 4]`, `det(m) = -6`, `inv(m)`, tirage de graine `20260822` et statistiques (`moyenne = 2,5`, `L2Norm = 5,4772`). **Écarts à écrire dans la spec** : le générateur n'est pas le PCG64 de `numpy.random.default_rng` (valeurs différentes à graine égale) et `Variance()` est la variance d'échantillon, pas celle de `numpy.var` ; le paquet est écrit par 33 carnets | [Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) |
| `pandas` | 418 ; QuantConnect 204, GenAI 47, ML 41 | 7 (30829, 30833, 30834, 30835, 30920, 30923, 30925) | `Microsoft.Data.Analysis` | **qualifiée** — 0.24.0 épinglée ; licence MIT lue à la source (`LICENSE` du dépôt `dotnet/machinelearning` au commit `6eff5cce`) ; verdict : natif ; amorce exécutée sous `.net-csharp` le 2026-12-25 sur `myia-ai-01` (noyau 1.0.712001) : `lignes=3 colonnes=2`, `somme_y=7,5`, `moyenne_y=2,5`, `filtre_x>1=2` (0.23.0 écrite par 3 carnets) | [ML-03-Entrainement-AutoML-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb), [ML-04-Evaluation-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-04-Evaluation-CSharp.ipynb), [App-18-HyperparameterTuning-CSharp](../../MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-18-HyperparameterTuning-CSharp.ipynb) |
| `scipy` (dont `scipy.stats`) | 186 ; QuantConnect 36, Probas 30, ML 24 | 1 (30925) | `MathNet.Numerics` | candidat, non qualifié — le **paquet** `MathNet.Numerics` 5.0.0 est qualifié (ligne `numpy`), mais l'amorce qualifiante ne couvre aucune fonction de `scipy.stats` ; la correspondance reste à établir | [Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) |
| `matplotlib` | 934 ; QuantConnect 177, GenAI 138, ML 136 | 14 | tracé : pattern SVG inline `PlotSvg` (zéro NuGet, règle actuelle — [dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)) ; paquet candidat `ScottPlot` | candidat, non qualifié — ScottPlot 5.0.55 écrite par 18 carnets (dernière stable au registre 5.1.59) ; MIT déclarée. **La carte ne tranche pas le paquet de tracé** (décision de #34786) | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/ICT-15-IntegratedComplexity-CSharp.ipynb) |
| `seaborn` | 23 ; QuantConnect 14, CaseStudies 4, ML 3 | 1 (30923) | tracé : même cible que `matplotlib` (`PlotSvg` / `ScottPlot`) | candidat, non qualifié — voir `matplotlib` | [ICT-15-IntegratedComplexity-CSharp](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-15-IntegratedComplexity/ICT-15-IntegratedComplexity-CSharp.ipynb) |
| `sympy` | 41 ; SciencesCalcul 22, SymbolicAI 11 | 2 (30830, 30831) | `MathNet.Symbolics` | candidat, non qualifié — 0.25.0 (dernière stable au registre) ; MIT déclarée ; **absent des 85 paquets déjà chargés** | aucun |
| `torch` | 269 ; GenAI 120, ML 87, QuantConnect 27 | 1 (30807) | `TorchSharp-cpu` | candidat, non qualifié — 0.107.0 écrite par 15 carnets (dernière stable au registre 0.107.0) ; MIT déclarée | [FT-00a-LoRA-from-scratch-CSharp](../../MyIA.AI.Notebooks/GenAI/FineTuning/FT-00a-LoRA-from-scratch-CSharp.ipynb) |
| `sklearn` | 165 ; ML 74, QuantConnect 58, GenAI 14 | 0 | `Microsoft.ML` (avec `Microsoft.ML.AutoML`) | candidat, non qualifié — Microsoft.ML : 5.0.0 écrite par 14 carnets (dernière stable au registre 6.0.0) ; AutoML : 0.23.0 écrite par 3 carnets (dernière stable 0.24.0) ; MIT déclarée | [ML-01-Introduction-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-01-Introduction-CSharp.ipynb) |
| `pymc`, `pytensor`, `arviz` | pymc 40, arviz 40, pytensor 18 ; Probas 37 / 37 / 17 | 0 (paire PyMC-16/17 déjà appariée à Infer-16/17) | `Microsoft.ML.Probabilistic` (Infer.NET) | candidat, non qualifié — 0.4.2504.701 écrite par 5 carnets, 28 sans version ; MIT déclarée | [Infer-16-Kalman-Filter](../../MyIA.AI.Notebooks/Probas/Infer/Infer-16-Kalman-Filter-CSharp.ipynb), [Infer-17-Change-Point](../../MyIA.AI.Notebooks/Probas/Infer/Infer-17-Change-Point-CSharp.ipynb) |
| `z3` | 50 ; SymbolicAI 28, GenAI 9, GameTheory 6 | 0 | `Microsoft.Z3` | candidat, non qualifié — 4.12.2 écrite par 16 carnets, 19 sans version (dernière stable au registre 4.12.2) ; MIT déclarée | [Sudoku-12-Z3-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-CSharp.ipynb) |
| `ortools` | 44 ; Search 34, CaseStudies 3, SymbolicAI 3 | 0 | `Google.OrTools` | candidat, non qualifié — 9.15.6755 écrite par 35 carnets, 11 sans version (dernière stable au registre 9.15.6755) ; Apache-2.0 déclarée | [CSP-04-Scheduling-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-CSharp.ipynb) |
| `pysat` | 9 ; GameTheory 4, SymbolicAI 3, Search 2 | 1 (31079) | `Microsoft.Z3` ou `Google.OrTools` (SAT/SMT) | candidat, non qualifié — écart à écrire dans la spec (`pysat.solvers` et `pysat.card` sont un solveur SAT dédié ; Z3 est SMT, CP-SAT est un autre moteur) | [Sudoku-12-Z3-CSharp](../../MyIA.AI.Notebooks/Sudoku/Sudoku-12-Z3-CSharp.ipynb), [CSP-04-Scheduling-CSharp](../../MyIA.AI.Notebooks/Search/Part2-CSP/CSP-04-Scheduling-CSharp.ipynb) |
| `networkx` | 45 ; SymbolicAI 13, Search 12, Probas 10 | 0 | `QuikGraph` | candidat, non qualifié — 2.5.0 écrite par 9 carnets (dernière stable au registre 2.5.0) ; licence déclarée MS-PL | [Search-02c-QuikGraph-CSharp](../../MyIA.AI.Notebooks/Search/Part1-Foundations/Search-02c-QuikGraph-CSharp.ipynb) |
| `rdflib` | 30 ; SymbolicAI 26 | 1 (30966) | `dotNetRDF` | candidat, non qualifié — 3.5.2 écrite par 17 carnets (dernière stable au registre 3.5.2) ; MIT déclarée | [SW-01-Setup-CSharp](../../MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-01-Setup-CSharp.ipynb) |
| `optuna` (`optuna.samplers`) | 4 ; Search 3, ML 1 | 1 (30813) | `Microsoft.ML.AutoML` | candidat, non qualifié — 0.23.0 écrite par 3 carnets (dernière stable au registre 0.24.0) ; MIT déclarée ; écart (TPE et samplers d'optuna vs AutoML) à écrire dans la spec | [ML-03-Entrainement-AutoML-CSharp](../../MyIA.AI.Notebooks/ML/ML.Net/ML-03-Entrainement-AutoML-CSharp.ipynb) |
| `loguru` | 4 ; SymbolicAI 2, GenAI 1, SciencesCalcul 1 | 1 (30968) | `Microsoft.Extensions.Logging` (ou `Serilog`) | candidat, non qualifié — `Microsoft.Extensions.Logging` chargé par 1 carnet, dernière stable au registre 11.0.1, MIT déclarée (`Serilog` 4.4.2, Apache-2.0 déclarée) | aucun |
| `antropy` | 8 ; IIT 8 | 1 (31077) | aucun paquet candidat identifié | **à qualifier ou accrétion from scratch** — non qualifié | aucun |
| `lean_dojo` | 1 ; SymbolicAI 1 | 1 (30968) | aucun paquet NuGet : la cible est la toolchain Lean 4 (processus externe) | **hors paquet NuGet** — forme à écrire dans la spec | aucun |

**Compte des lignes : 18 bibliothèques (ou familles) Python tierces.** **16** ont un paquet NuGet candidat nommé (ou, pour le tracé, le pattern SVG et un paquet candidat) ; **2** n'en ont pas (`antropy`, `lean_dojo`). **2** sont qualifiées (`pandas` → `Microsoft.Data.Analysis` 0.24.0, `numpy` → `MathNet.Numerics` 5.0.0) ; **16** restent « candidat, non qualifié ».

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
5. **Écrire la ligne qualifiée** : paquet, **version épinglée**, licence lue à la source, **verdict** (natif / pont / brut), **siège et date de l'exécution** avec la sortie observée, **précédent** sur `main`. Tant que l'étape 4 n'a pas été faite sur un siège nommé, la ligne porte **« candidat, non qualifié »**.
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

Conséquence : la ligne `numpy` de la carte est **« qualifiée »** ; la correspondance `scipy` → `MathNet.Numerics` reste candidate, l'amorce qualifiante ne couvrant aucune fonction de `scipy.stats`. Les deux points corrigés le 2026-12-26 (un espace de noms confondu avec un type, un espace de noms confondu avec un paquet) ne changent pas ce statut : ils changent ce que la spec doit écrire.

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

- **Deux qualifications exécutées : `pandas` → `Microsoft.Data.Analysis` 0.24.0 et `numpy` → `MathNet.Numerics` 5.0.0** (2026-12-25, `myia-ai-01`, `.net-csharp` 1.0.712001 ; licence lue à la source pour les deux — commits `6eff5cce` et `84e9432b`). Les **autres** lignes de la table de correspondance restent **candidat, non qualifié** : aucune amorce n'a été restaurée, chargée ni exécutée sous `.net-csharp` pour elles, aucune licence n'a été lue au fichier `LICENSE` de leur source ; la date de publication et les cadres cibles ne sont lus pour aucune. Le critère d'acceptation A de #34786 (« chacune avec sa preuve exécutée ») n'est donc **pas** satisfait pour les autres lignes.
- **Les paquets déjà chargés ne sont pas une bibliothèque métier chacun.** Sur 84 identifiants, 16 sont chargés par au moins 5 carnets ; 68 par 1 à 4 carnets (54 par un seul) ; la majorité est de la plomberie d'outillage ou des dépendances d'exécution, et les ponts (`pythonnet`, `IKVM`, `IKVM.Image`) portent à eux seuls 79, 28 et 26 carnets. La carte constate ces présences ; elle ne les qualifie pas. La licence de `pythonnet` 3.1.0 a été lue dans le paquet le 2026-12-26 (MIT, section Méthode) ; cela ne le qualifie pas : aucune amorce n'a été exécutée pour lui.
- **Le paquet de tracé n'est pas tranché.** Le pattern SVG inline `PlotSvg` ([dotnet-plotly-zero-restore.md](dotnet-plotly-zero-restore.md)) reste la règle ; `ScottPlot` (18 carnets) et `Plotly.NET` (1 carnet) sont des candidats non qualifiés. #34786 laisse la décision ouverte tant qu'aucun paquet de tracé n'est qualifié sur tous les sièges.
- **Hors de cette page, livrables d'autres lanes.** **C** : l'organe de qualification d'un paquet NuGet, porté par myia-po-2024:CoursIA-2 (§ [CLAIMED] sur #34786) ; **D** : le gabarit `nb_coder_blank_spec.py`, dans un autre dépôt ; **F** : l'inventaire des jumeaux C# sans aucun `#r "nuget:"` à consolider.
- **Le gabarit de spec** est amendé ici seulement là où il décrit la forme C# ([rust-porting-spec.md](rust-porting-spec.md)) ; les 27 issues C# ouvertes gardent leurs corps, le bandeau `csharp-sota-first-2026-12-25` les surcharge.

## Sources consultées

- **L'organe** : [rust_ecosystem_census.py](../../scripts/notebook_tools/rust_ecosystem_census.py) — recensement du 2026-12-25, `origin/main` = `84ffb55c20` (commande citée en tête).
- **L'inventaire généré** : [bibliotheques-par-serie.md](bibliotheques-par-serie.md) — détail par série et sous-série, par carnet ; génération committée du 2026-12-15.
- **Le registre NuGet** : `api.nuget.org/v3-flatcontainer/<id>/index.json` et `<id>/<version>/<id>.nuspec`, lus le 2026-12-25 (dernière stable ; licence déclarée au nuspec).
- **La licence lue à la source (pilot `Microsoft.Data.Analysis` 0.24.0)** : `LICENSE` de `dotnet/machinelearning` au commit `6eff5ccedce81728c927bfa0155284aadd38531d` (celui que déclare le nuspec), lu en entier le 2026-12-25 ; amorce exécutée le même jour sur `myia-ai-01` sous `.net-csharp` (`dotnet interactive` 1.0.712001).
- **La licence lue dans le paquet (`pythonnet` 3.1.0, pont)** : nuspec du registre (`<license type="file">LICENSE</license>` ; dépôt `pythonnet/pythonnet` au commit `3d76836e80284aae8abcac92e1676d7d83178ec1`) et entrée `LICENSE` du `.nupkg`, lue en entier le 2026-12-26 (1 104 octets) : MIT, aucune clause additionnelle ; aucune amorce exécutée, fichier non relu dans le dépôt.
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
