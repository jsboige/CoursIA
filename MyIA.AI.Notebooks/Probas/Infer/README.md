# Programmation Probabiliste avec Infer.NET

[← Série Probas](../README.md) | [Série PyMC (Python) →](../PyMC/README.md) | [ML.NET (C#) →](../../ML/ML.Net/README.md)

Programmation probabiliste avec Microsoft Infer.NET : le **corpus bayésien** (ce README) va des fondamentaux (distributions, factor graphs) aux frontières (modèles relationnels, TrueSkill, LDA, HMM, **inférence causale** (do-calculus de Pearl), **processus gaussiens** (GP sparse, frontières non-linéaires), **modèles hiérarchiques** (pooling partiel, shrinkage), **filtre de Kalman**, **détection de rupture** (change-point bayésien), **analyse de survie** (modèles de risque, censure)). Le **corpus de théorie de la décision** ([`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md)) couvre utilité espérée, EVPI, MDPs, indice de Gittins et **bandits bayésiens** (Thompson Sampling), avec des preuves formelles Lean 4.

**À qui s'adresse cette série** : étudiants en IA, développeurs .NET souhaitant maîtriser l'inférence probabiliste par message passing, et data scientists intéressés par les graphes de facteurs. Les notebooks C# requièrent .NET 9.0 + dotnet-interactive. Aucun prérequis en probabilités avancées : les concepts sont introduits progressivement.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : prenez les carnets dans l'ordre de leur numéro. La table *Vue d'ensemble* donne, pour chacun, ce qu'on y apprend et sa durée ; chaque carnet s'exécute de bout en bout, et le posterior qu'il produit s'interprète dans la cellule qui suit l'inférence.
- **Vous creusez un palier** : trois paliers portent un approfondissement lettré — 01b (premiers modèles), 02b (débogage et bonnes pratiques), 07b (TrueSkill en formules fermées, en C# et en Python). Ils restent associés à leur notebook parent dans la section « Approfondissements », qui donne leurs prérequis, leurs acquis et leur durée.
- **Vous cherchez la recherche en cours** : les carnets 15 à 18 portent les frontières du corpus bayésien (processus gaussiens, filtre de Kalman, détection de rupture, analyse de survie), et le corpus de théorie de la décision — utilité espérée, EVPI, MDPs, indice de Gittins, bandits bayésiens, avec preuves Lean 4 — vit dans [`DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md). Le versant Python des mêmes modèles est dans [`PyMC/`](../PyMC/README.md).

## Pourquoi cette sous-série

Infer.NET est le seul framework d'inférence probabiliste natif dans l'écosystème .NET. Il compile un modèle probabiliste déclaratif en un **algorithme d'inférence spécialisé** via reflection et compilation Roslyn, offrant trois moteurs complémentaires : **Expectation Propagation (EP)** pour les modèles continus et mixtes (défaut, rapide mais approximatif), **Variational Message Passing (VMP)** pour les modèles à composantes comme LDA (stable, sous-estime l'incertitude), et **Gibbs Sampling** pour la validation sur petits modèles (exact asymptotiquement, lent). Cette approche compilée contraste avec l'échantillonnage MCMC générique de PyMC et permet des inférences en millisecondes plutôt qu'en minutes. Cette série couvre le corpus bayésien (réseaux bayésiens, TrueSkill, LDA, HMM) — voir la table *Vue d'ensemble* ci-dessous pour la liste exhaustive. Le corpus de théorie de la décision et la preuve formelle Lean 4 de l'indice de Gittins vivent dans la sous-série [`DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md).

| Algorithme | Force | Limite | Cas d'usage |
| ---------- | ----- | ------ | ---------- |
| **EP** | Rapide, bon pour gaussiennes | Approximatif, peut diverger | Modèles continus, facteurs mixtes |
| **VMP** | Stable, bon pour discret | Sous-estime l'incertitude | LDA, modèles à composantes |
| **Gibbs** | Exact asymptotiquement | Lent, convergence difficile | Validation, petits modèles |

```mermaid
flowchart LR
    MOD["Modèle déclaratif<br/>Variables + priors +<br/>vraisemblance"] -->|"compilation Roslyn<br/>(reflection)"| SPEC["Algorithme d'inférence<br/>spécialisé"]
    SPEC --> ENG{"Moteur"}
    ENG -->|"continu / mixte<br/>(défaut)"| EP["<b>EP</b><br/>Expectation Propagation<br/>rapide · approximatif"]
    ENG -->|"composantes<br/>(LDA)"| VMP["<b>VMP</b><br/>Variational MP<br/>stable · sous-estime<br/>l'incertitude"]
    ENG -->|"validation<br/>(petits modèles)"| GIBBS["<b>Gibbs</b><br/>échantillonnage<br/>exact asymptotiquement · lent"]
    EP --> POST["Posterior<br/>(millisecondes)"]
    VMP --> POST
    GIBBS --> POST
```

Le trait distinctif d'Infer.NET : le modèle déclaratif est **compilé** (via Roslyn/reflection) en un algorithme d'inférence **spécialisé**, et l'on choisit l'un des trois moteurs selon la structure du modèle. C'est l'inverse d'un échantillonneur MCMC générique (PyMC) qui traite tout modèle pareil — d'où des inférences en millisecondes plutôt qu'en minutes, au prix de l'approximation (EP) ou d'une incertitude sous-estimée (VMP).

**Double approche** : Cette série est le versant C#/.NET de la programmation probabiliste. Le versant Python (PyMC) couvre les mêmes modèles avec un moteur d'inférence différent. Voir [PyMC/](../PyMC/) pour la comparaison.

> **Paires jumelles (Infer.NET ↔ PyMC)** — déclaration de maintenance (EPIC #24197, section C) : ces deux séries enseignent le *même plan* sur *deux moteurs* (message passing compilé vs échantillonnage MCMC) ; elles ne sont pas des doublons. Un changement pédagogique commun (un modèle ajouté ou retiré du plan, une notion renvoyée de l'une à l'autre) se porte **dans les deux** : si tu modifies l'une, vérifie l'autre. Exceptions connues au plan commun (carnet sans jumeau de l'autre côté) : Infer `01b-Premiers-Modeles` et `07b-TrueSkill-Formules-Fermees` ; PyMC `Observabilite-OTel`. Statut de parité au 2026-11-29 (#29041) : `01b` reste une extension unilatérale C# (aucun `PyMC-01b` prévu) ; `08b` n'a pas de jumeau PyMC non plus, mais forme une paire enregistrée avec son jumeau Python de la même série — voir [Autour de 07](#autour-de-07). Le détail des tranches B, C et D est dans [PARITY-INVENTORY.md](../PARITY-INVENTORY.md).

**Applications réelles couvertes** : TrueSkill (Xbox Live, 100M+ joueurs), Item Response Theory (GMAT/GRE), LDA (Google News), systèmes de recommandation, diagnostic médical.

### Suivre un message dans un graphe de facteurs

Une victoire oppose deux joueurs. Si l’un est très bien connu et l’autre débute, la même observation devrait-elle déplacer autant leurs estimations de niveau ? Dans [TrueSkill](Infer-07-TrueSkill.ipynb), dessinez une variable de compétence par joueur, les performances du match et la comparaison qui produit le résultat. La victoire renseigne directement sur les performances et seulement indirectement sur les compétences. La largeur des distributions initiales compte dans ce second passage.

Reprenez ensuite [les formules fermées](Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb). Retrouvez dans la mise à jour le terme qui rapporte la surprise du résultat à l’incertitude avant le match. En comparant ce calcul au moteur C#, vous apprenez à lire un programme Infer.NET dans les deux sens. La déclaration des variables et des relations spécifie les mondes possibles. L’observation d’une victoire modifie la distribution des mondes qui restent plausibles.

Ce geste se retrouve dans les modèles de mélange, les réponses aux questions d’un test et les modèles hiérarchiques. À chaque fois, indiquez quelles observations partagent le même paramètre caché. Vous saurez alors expliquer pourquoi une réponse peut modifier ce que le modèle prévoit pour une autre question ou un autre individu.

## Objectifs d'apprentissage

À l'issue de cette série, vous serez capable de :

1. **Construire** un modèle probabiliste en Infer.NET (définition, inférence, validation)
2. **Interpréter** les distributions postérieures (moyenne, variance, intervalles de crédibilité)
3. **Lire** un graphe de facteurs et comprendre le flux de messages
4. **Appliquer** la théorie de la décision bayésienne (utilité espérée, EVPI, MDPs)
5. **Comparer** deux familles d'algorithmes sur les mêmes modèles : le message passing sur graphe de facteurs (Infer.NET, EP par défaut) et l'échantillonnage MCMC (PyMC, NUTS par défaut)

## Vue d'ensemble

| # | Notebook | Durée | Ce qu'on y apprend |
|---|----------|-------|----------|
| 1 | [Infer-01-Setup](Infer-01-Setup.ipynb) | 15 min | Installation, premier modèle ; [suite d’introduction : Infer-01b](#autour-de-01) |
| 2 | [Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb) · [Approfondissement](#autour-de-02) | 50 min | Postérieurs, mélanges, Dirichlet |
| 3 | [Infer-03-Factor-Graphs](Infer-03-Factor-Graphs.ipynb) | 45 min | Inférence discrète, Monty Hall |
| 4 | [Infer-04-Bayesian-Networks](Infer-04-Bayesian-Networks.ipynb) | 55 min | CPT, D-séparation, causalité |
| 5 | [Infer-05-Causal-Inference](Infer-05-Causal-Inference.ipynb) | 65 min | do-calculus, backdoor/front-door, paradoxe de Simpson |
| 6 | [Infer-06-Skills-IRT](Infer-06-Skills-IRT.ipynb) | 60 min | IRT, DINA, many-to-many — *MBML Ch.2* « Assessing People's Skills » |
| 7 | [Infer-07-TrueSkill](Infer-07-TrueSkill.ipynb) · [Approfondissement](#autour-de-07) | 55 min | Ranking, online learning, équipes — *MBML Ch.3* « Meeting Your Match » |
| 8 | [Infer-08-Classification](Infer-08-Classification.ipynb) | 50 min | BPM, régression logistique, A/B, calibration hors échantillon (Brier/AUC/fiabilité) |
| 9 | [Infer-09-Model-Selection](Infer-09-Model-Selection.ipynb) | 45 min | Evidence, Bayes factors, ARD |
| 10 | [Infer-10-Topic-Models](Infer-10-Topic-Models.ipynb) | 60 min | LDA, documents-topics-mots |
| 11 | [Infer-11-Modeles-Hierarchiques](Infer-11-Modeles-Hierarchiques.ipynb) | 50 min | Modèles hiérarchiques, pooling partiel, shrinkage, VariableArray indexé |
| 12 | [Infer-12-Crowdsourcing](Infer-12-Crowdsourcing.ipynb) | 55 min | Workers, communautés, agrégation |
| 13 | [Infer-13-Sequences](Infer-13-Sequences.ipynb) | 65 min | HMM, séries temporelles, motifs |
| 14 | [Infer-14-Recommenders](Infer-14-Recommenders.ipynb) | 60 min | Factorisation, Click Model |
| 15 | [Infer-15-Sparse-Gaussian-Process](Infer-15-Sparse-Gaussian-Process.ipynb) | 55 min | Processus gaussiens, noyau RBF, classification non-linéaire, sparse GP |
| 16 | [Infer-16-Kalman-Filter](Infer-16-Kalman-Filter.ipynb) | 55 min | Filtre de Kalman, système dynamique linéaire gaussien, conjugaison, EP exacte |
| 16b | [Infer-16b-Modeles-Bayesiens-Dynamiques](Infer-16b-Modeles-Bayesiens-Dynamiques-DotNet.ipynb) | 55 min | **Capstone comparaison de moteurs** : EP d'Infer.NET vs oracle indépendant (forme fermée Kalman, lisseur exact forward-backward du HMM) sur données communes + contrôles négatifs — le jumeau .NET de `PyMC-16b` |
| 17 | [Infer-17-Change-Point](Infer-17-Change-Point.ipynb) | 50 min | Détection de rupture, DiscreteUniform, ForEach + If/IfNot sur plage, EP, Poisson |
| 18 | [Infer-18-Survival-Analysis](Infer-18-Survival-Analysis.ipynb) | 50 min | Analyse de survie, Exponentielle conjuguée (Gamma), Weibull par transformée, S(t) forme fermée, censure à droite exécutée (statistiques suffisantes `Gamma(nObs, lambda)` vs Kaplan–Meier) |

## Approfondissements

Les notebooks lettrés complètent un palier précis du parcours principal. Leurs prérequis, objectifs, contenus détaillés et références restent associés à leur notebook parent.

### Autour de 01

#### [Infer-01b : Premiers modèles — introduction à Infer.NET](Infer-01b-Premiers-Modeles.ipynb)

Cette accrétion fait le lien entre la configuration de l’environnement et les mélanges gaussiens :
elle passe d’un premier modèle à variable `Variable<T>`, puis à l’apprentissage, la prédiction et
la comparaison de modèles. Le carnet utilise des observations de temps de trajet définies dans le
code pour illustrer ces mécanismes ; il ne constitue pas une validation sur des données réelles.

**Enchaînement** : [Infer-01-Setup](Infer-01-Setup.ipynb) →
[Infer-01b : Premiers modèles](Infer-01b-Premiers-Modeles.ipynb) →
[Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb).

**Durée estimée indiquée par le carnet** : 2 h 30. Cette accrétion s’ajoute au parcours numéroté.

**Prérequis** : Infer-01-Setup ; C# et .NET Interactive ; notions de probabilités, loi normale
et inférence bayésienne.

**Acquis ciblés** :

- Représenter une quantité incertaine par `Variable<T>`, déclarer les dépendances du modèle et
  interroger `InferenceEngine` pour obtenir des distributions postérieures conditionnées par les
  observations (`ObservedValue`).
- Distinguer précision et variance dans les paramètres gaussiens, puis interpréter la distribution
  prédictive et les probabilités qu’elle induit.
- Séparer définition, entraînement et prédiction dans des classes C# réutilisables (`CyclisteBase`,
  `EntrainementCycliste`, `PredictionCycliste`), puis reprendre cette structure pour un mélange.
- Mettre à jour les a priori d’une période avec les postérieurs de la précédente afin de poursuivre
  l’apprentissage en ligne.
- Représenter un mélange avec `Variable.Discrete` et `Variable.Switch`, puis comparer une
  gaussienne simple au mélange au moyen de la preuve logarithmique (`log evidence` / facteur de
  Bayes).

**Parité** : extension unilatérale de la série Infer — aucun jumeau PyMC, et aucun `PyMC-01b`
n'est prévu (décision du 2026-11-28, tranche D de [l'inventaire de parité](../PARITY-INVENTORY.md)).
Ce carnet reste la seule occurrence de ce palier ; rien n'est à porter de l'autre côté.

### Autour de 02

#### [Infer-02b : Debugging et Bonnes Pratiques](Infer-02b-Debugging-Bonnes-Pratiques.ipynb)

**Repère de parcours** : Troubleshooting, diagnostics et algorithmes.

**Durée estimée** : 45 min | **Prérequis** : Tous les notebooks précédents

**Objectifs** :

- Diagnostiquer les erreurs courantes
- Comparer EP vs VMP
- Maîtriser les outils de debug Infer.NET
- Appliquer les bonnes pratiques

**Sections** :

1. Erreurs courantes et solutions
2. Comparaison EP vs VMP
3. Outils de debug (ShowFactorGraph, BrowserMode)
4. Bonnes pratiques de modélisation
5. Checklist de debugging
6. Fonctions de diagnostic
7. Exercice : Debugger un modèle bugué

**Problèmes courants** :

| Problème | Symptôme | Solution |
|----------|----------|----------|
| Observed + Inferred | PointMass | Ne pas ObservedValue sur variable inférée |
| Label switching | Modes symétriques | Priors asymétriques |
| Variance nulle | IsPointMass = true | Vérifier prior, observations |
| Convergence lente | Iterations > 50 | Vérifier graphe, utiliser VMP |

**Comparaison EP vs VMP** :

| Critère | EP | VMP |
|---------|-----|-----|
| Exactitude | Exact (gaussiennes) | Approximation |
| Vitesse | Plus lent | Rapide |
| Convergence | Garantie | Peut diverger |

**Bonnes pratiques** :

1. Nommer toutes les variables : `.Named("theta")`
2. Vérifier le factor graph systématiquement
3. Tester avec données simulées
4. Choisir priors informatifs (Beta(2,2) > Beta(1,1))
5. Valider posteriors (variance > 0, IsProper = true)

**Parité** : ce carnet et [PyMC-02b-Debugging-Python](../PyMC/PyMC-02b-Debugging-Python.ipynb)
forment la paire `Probas-2b Debugging` du registre de parité — une **extension partiellement
distincte** : le plan est le même (catalogue de problèmes, comparaison d'algorithmes d'inférence,
outils de diagnostic, bonnes pratiques, checklist, exemple guidé), mais le contenu des sections de
diagnostic est celui de chaque moteur — convergence EP, label switching, graphe de facteurs et
outils de debug Infer.NET d'un côté ; divergences de type entonnoir, reparamétrisation non centrée,
NUTS contre ADVI et diagnostics ArviZ (`r_hat`, `ess`) de l'autre. Les deux sous-titres restent
distincts et **aucun renommage** n'est fait (décision du 2026-11-28, tranche B de [l'inventaire
de parité](../PARITY-INVENTORY.md)) ; le sort du suffixe `-Python` du carnet PyMC relève du canon
des suffixes (#5081), pas de cet inventaire.

### Autour de 07

#### [Infer-7b : TrueSkill — Formules Fermées](Infer-07b-TrueSkill-Formules-Fermees-CSharp.ipynb)

**Durée** : 30 min | **Prérequis** : [Infer-07-TrueSkill](Infer-07-TrueSkill.ipynb)

**Objectifs** :

- Dériver les fonctions de troncature V(t) et W(t) (cas à 2 joueurs)
- Implémenter la mise à jour closed-form — O(1) par match, sans inférence compilée
- Vérifier numériquement la cohérence exacte avec le moteur EP d'Infer.NET
- Comprendre le terme de dynamique τ² (équilibre contraction / regrowth)

**Concepts clés** :

| Composant | Formule | Description |
|-----------|---------|-------------|
| Troncature | V(t) = φ(t)/Φ(t) | Ratio densité/CDF de la Gaussienne réduite |
| Troncature | W(t) = V(t)(V(t)+t) | Contraction de la variance |
| Mise à jour | μ' = μ ± (σ²/c)·V(t) | Déplacement du skill, signé gagnant/perdant |
| Variance | σ'² = σ²(1 − (σ²/c²)·W(t)) | Contraction bornée par le ratio σ²/c² |
| Dynamique | σ² ← σ² + τ² | Régrowth entre matchs : l'incertitude d'un inactif remonte |

**Applications** : Vélocité de production Xbox Live — la lettre isole la contribution algorithmique du papier (Herbrich, Minka & Graepel, NeurIPS 2007) que le moteur EP d'Infer-7 calcule sous le capot.

**Contenus ajoutés (croissance [#17981](https://github.com/jsboige/CoursIA/issues/17981))** :

- Diagnostics de convergence EP sur matchs couplés — trajectoire, point fixe, et écart mesuré au postérieur exact (quadrature 1D) : le point fixe itéré rejoint le postérieur exact à ~0,06 % près (coût du moment matching minuscule) ; le traitement online O(1) est le moins fidèle des deux, à −0,04 sur la moyenne et +0,09 sur l'écart-type
- Ordonnancement des messages — séquentiel (Gauss-Seidel) vs parallèle (Jacobi) : même point fixe, 6 balayages contre 10 — la fraîcheur de l'information divise le travail par 1,7

#### [Infer-07b Python : du calcul au service web](Infer-07b-TrueSkill-Formules-Fermees-Python.ipynb)

**Durée** : 35 min | **Prérequis** : [Infer-07-TrueSkill](Infer-07-TrueSkill.ipynb)

Jumeau Python du carnet C# précédent : les mêmes formes fermées de Herbrich,
Minka et Graepel sont déroulées en Python pur, puis appliquées en ligne aux
matchs 1v1, aux équipes, au free-for-all et au match nul. Trois exercices
prolongent le cours sans empêcher son exécution de bout en bout.

La dernière section transforme ce même carnet en service `POST
/probas/trueskill` avec Jupyter Kernel Gateway : une requête JSON décrit une
séquence de parties et reçoit les postérieurs `(mu, sigma)` de chaque joueur.
Le [guide du gateway](gateway/README.md) donne le contrat, le lanceur avec
preflight et des appels `curl` réellement exécutés. Le service suit le patron
du carnet Z3 Sudoku (Epic [#19571](https://github.com/jsboige/CoursIA/issues/19571),
pli 0 v2) ; la bibliothèque `trueskill` sert d'oracle indépendant dans les
tests, tandis que le moteur reste la forme fermée enseignée dans le carnet.

**Parité** : les deux carnets ci-dessus forment la paire enregistrée
`Probas-7b TrueSkill Formules Fermees` du registre de parité — le **compagnon déclaré de la
paire `Probas-7 TrueSkill`** ([Infer-07-TrueSkill](Infer-07-TrueSkill.ipynb) ↔
[PyMC-07-TrueSkill](../PyMC/PyMC-07-TrueSkill.ipynb)), d'où son accrétion `07b` (décision du
2026-11-28, tranche C de [l'inventaire de parité](../PARITY-INVENTORY.md)). Noyau commun : la
dérivation de la mise à jour closed-form V(t)/W(t) et le cas de référence « A bat B » à priors
égaux. Au-delà, chaque carnet poursuit de son côté : diagnostics de convergence de l'EP et
ordonnancement des messages côté C# ; apprentissage en ligne, match nul, exercices et service web
côté Python. Aucun des deux n'a de jumeau PyMC.

---

> **Théorie de la décision** : les notebooks de décision (utilité, EVPI, MDPs, Thompson Sampling, plus les companions Lean) forment désormais un arc autonome dans [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md), adossé au lake [`decision_theory_lean`](../DecisionTheory/decision_theory_lean/).

**Durée totale** : ~14h50 (corpus bayésien 1-18)

**Ressource complémentaire** : [Glossaire](Infer-Glossary.md) - Définitions des termes techniques

## Prérequis

- .NET 9.0 ou supérieur
- .NET Interactive / Polyglot Notebooks
- VS Code avec extension Polyglot Notebooks (recommandé)
- Graphviz (optionnel, pour visualisation des factor graphs)

## Installation

### 1. .NET SDK 9.0+

```bash
# Installer depuis https://dotnet.microsoft.com/download
# Vérifier l'installation
dotnet --version
```

### 2. Kernel dotnet-interactive

```bash
dotnet tool install -g Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
```

### 3. Ou utiliser le script d'environnement (recommandé)

```bash
# Windows (PowerShell) — installe dotnet-interactive, papermill et enregistre les kernels :
cd MyIA.AI.Notebooks/Probas/Infer/scripts
.\setup_environment.ps1

# Linux / macOS (bash) — jumeau du dépôt (même périmètre : dotnet-interactive,
# papermill, kernels Jupyter) :
./scripts/environment/setup_environment.sh --auto-fix
```

> Le script de série `setup_environment.ps1` est Windows-only. Sur Linux/macOS, le
> jumeau [`setup_environment.sh`](../../../scripts/environment/setup_environment.sh)
> couvre le même setup. Guide d'installation complet 3 OS :
> [`docs/reference/setup-linux-macos.md`](../../../docs/reference/setup-linux-macos.md).

### 4. Extension VS Code

Installer l'extension "Polyglot Notebooks" depuis le marketplace VS Code.

### 5. Packages NuGet (automatique)

Chaque notebook inclut les références nécessaires :

```csharp
#r "nuget: Microsoft.ML.Probabilistic"
#r "nuget: Microsoft.ML.Probabilistic.Compiler"
```

### 6. Graphviz (optionnel)

Pour les visualisations de factor graphs dans les notebooks 10, 13-18 :

```bash
# Windows (chocolatey)
choco install graphviz

# macOS (via Homebrew)
brew install graphviz

# Linux (Debian/Ubuntu)
sudo apt install graphviz

# Ou téléchargement direct depuis https://graphviz.org/download/
```

### Vérification

```bash
jupyter kernelspec list  # doit afficher .net-csharp et python3
```

### Tester tous les notebooks

```bash
python MyIA.AI.Notebooks/Probas/Infer/scripts/test_notebooks.py --validate-only
```

## Progression Pédagogique

```mermaid
flowchart TD
    P1["<b>Fondamentaux</b> (1-3)<br/>inference · distributions · graphes de facteurs"]
    P2["<b>Modèles classiques</b> (4-12)<br/>réseaux bayésiens · causalité · IRT · TrueSkill · classification · sélection · LDA · hiérarchique · crowdsourcing"]
    P5["<b>Référence</b> · Debugging (accrétion 2b)<br/>comparaison algorithmes"]
    P8["<b>Frontières</b> (13-18)<br/>causalité · GP sparse · hiérarchique · Kalman · change-point · survie"]
    DT["<b>Théorie de la décision</b><br/>arc autonome : ../DecisionTheory/DecInfer/"]
    P1 --> P2
    P2 --> P8
    P5 -.->|"diagnostics<br/>à tout moment"| P2
    P5 -.-> P8
    P8 -.->|"décision séquentielle,<br/>Thompson, Gittins"| DT
    %% color: explicite -- sans lui, libelle clair sur fond clair en mode sombre GitHub (#15022) ; ne pas harmoniser le ton avec le stroke (libelle sinon illisible)
    classDef decision fill:#d1ecf1,stroke:#0c5460,stroke-width:2px,color:#0c5460;
    class DT decision;
```

Le corpus (1-18 — le debugging vit en accrétion `Infer-2b`) se suit en séquence ; l'accrétion **Debugging** y joue un rôle transversal — elle compare aussi les trois algorithmes (EP/VMP/Gibbs) et sert de référence dès qu'une inférence dysfonctionne. Les notebooks **13-18 (Frontières)** prolongent le corpus bayésien (causalité, processus gaussiens, modèles hiérarchiques, filtre de Kalman, détection de rupture, analyse de survie). La **théorie de la décision** — utilité espérée, EVPI, MDPs, Thompson Sampling, plus les companions Lean (indice de Gittins) — forme désormais un **arc autonome** dans [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md), adossé au lake [`decision_theory_lean`](../DecisionTheory/decision_theory_lean/). Le détail notebook-par-notebook figure dans les sections détaillées ci-dessous.

---

## Fondamentaux (Notebooks 1-3)

Les notebooks 1-3 introduisent les concepts fondamentaux de la programmation probabiliste avec Infer.NET.

### Infer-1 : Configuration et Premier Modèle

**Durée** : 45 min | **Prérequis** : Notions de probabilités

**Objectifs** :

- Installer et configurer Infer.NET dans .NET Interactive
- Comprendre le workflow en 3 étapes : Modèle → Moteur → Inférence
- Implémenter un premier modèle bayésien (Two Coins)
- Maîtriser les priors conjugués Beta-Bernoulli

**Sections** :

1. Configuration de l'environnement (.NET Interactive, CompilerChoice.Roslyn)
2. Introduction à la programmation probabiliste
3. Exemple : Problème des deux pièces (Two Coins)
4. Exemple avancé : Estimation de pièce biaisée avec prior Beta
5. Apprentissage en ligne : mise à jour séquentielle

**Concepts clés** :

| Concept | Description |
|---------|-------------|
| Variable\<T\> | Représentation des quantités incertaines |
| Prior conjugué | Beta-Bernoulli pour inférence analytique |
| ExpectationPropagation | Algorithme d'inférence par défaut |

**Applications** : Estimation de pièce biaisée, apprentissage en ligne

---

### Infer-2 : Distributions Continues et Mélanges

**Durée** : 50 min | **Prérequis** : Notebook 1

**Objectifs** :

- Modéliser des données continues avec distributions gaussiennes
- Maîtriser les priors conjugués Gaussian-Gaussian et Gamma-Gamma
- Implémenter l'apprentissage en ligne
- Découvrir les modèles de mélange avec `Variable.Switch`

**Sections** :

1. Modélisation de temps de trajet de cycliste
2. Priors conjugués et apprentissage en ligne
3. Mélanges gaussiens pour données multimodales
4. Visualisation des factor graphs

**Concepts clés** :

| Distribution | Usage | Paramètres |
|--------------|-------|------------|
| Gaussian | Quantités continues | mean, precision |
| Gamma | Prior sur precision | shape, scale |
| Variable.Switch | Sélection de composante | index, values |

**Applications** : Temps de trajet cycliste, détection de modes multiples, clustering

---

### Infer-3 : Graphes de Facteurs et Inférence Discrète

**Durée** : 55 min | **Prérequis** : Notebooks 1-2

**Objectifs** :

- Comprendre la représentation en graphes de facteurs
- Maîtriser `Variable.If/IfNot` et `Variable.Case` pour branchements
- Observer le phénomène d'explaining away
- Implémenter le paradoxe de Monty Hall

**Sections** :

1. Introduction aux graphes de facteurs
2. Exemple Murder Mystery (MBML Ch.1)
3. Paradoxe de Monty Hall avec `Variable.Case`
4. Phénomène Explaining Away
5. Visualisation Graphviz

**Concepts clés** :

| Structure | Usage | Exemple |
|-----------|-------|---------|
| Variable.If | Conditionnement binaire | P(Y\ | X=true) |
| Variable.Case | Conditionnement multi-value | Switch sur enum |
| Explaining away | Causes alternatives | P(A\ | B,C) < P(A\ |

**Applications** : Murder Mystery, Monty Hall (2/3 vs 1/3), systèmes experts

---

## Modèles Classiques (Notebooks 4, 6-7)

Les notebooks 4, 6 et 7 couvrent les modèles bayésiens classiques : réseaux, compétences et classement.

### Infer-4 : Réseaux Bayésiens

**Durée** : 60 min | **Prérequis** : Notebook 3

**Objectifs** :

- Construire des réseaux bayésiens avec tables de probabilité conditionnelle (CPT)
- Comprendre D-séparation et indépendance conditionnelle
- Distinguer inférence causale (do) vs observationnelle
- Implémenter des modèles hiérarchiques

**Sections** :

1. Réseau Wet Grass/Sprinkler/Rain
2. Construction de CPTs avec `Variable.Case`
3. D-séparation et indépendance
4. Inférence causale vs observationnelle
5. Modèle hiérarchique Rats (BUGS)

**Concepts clés** :

| Concept | Formule | Description |
|---------|---------|-------------|
| CPT | P(X \ | Parents(X)) | Table de probabilité conditionnelle |
| D-séparation | - | Critère graphique d'indépendance |
| do-calculus | P(Y \ | do(X)) ≠ P(Y \ | X) |
| Hiérarchique | θᵢ ~ F(λ) | Pooling partiel entre groupes |

**Applications** : Wet Grass, diagnostic médical, modèle Rats (8 laboratoires)

---

### Infer-6 : Théorie de la Réponse à l'Item (IRT)

**Durée** : 65 min | **Prérequis** : Notebook 4

**Objectifs** :

- Implémenter IRT (Item Response Theory) Difficulty-Ability
- Découvrir DINA pour compétences discrètes
- Modéliser les paramètres slip et guess
- Gérer les relations many-to-many avec Q-matrix
- Évaluer avec courbes ROC

**Sections** :

1. Modèle IRT Difficulty-Ability (continu)
2. Modèle DINA avec compétences binaires
3. Paramètres slip et guess
4. Q-matrix pour compétences multiples
5. Évaluation ROC

**Concepts clés** :

| Modèle | Formule | Usage |
|--------|---------|-------|
| IRT | P(correct) = σ(ability - difficulty) | Compétence continue |
| DINA | ηᵢⱼ = Πₖ αⱼₖ^qᵢₖ | Compétences binaires |
| Slip | P(erreur \ | maîtrise) | Erreur d'inattention |
| Guess | P(succès \ | non-maîtrise) | Réponse au hasard |

**Applications** : Tests éducatifs, diagnostic de compétences, adaptive testing

---

### Infer-7 : TrueSkill

**Durée** : 50 min | **Prérequis** : Notebook 6

**Objectifs** :

- Comprendre le système TrueSkill (Xbox Live)
- Modéliser le skill comme Gaussian(μ, σ²)
- Gérer les matchs avec `ConstrainBetween`
- Implémenter l'apprentissage en ligne
- Étendre au 2v2 et free-for-all

**Sections** :

1. Modèle TrueSkill de base (1v1)
2. Représentation du skill : N(μ, σ²)
3. Modeling matches avec performance = skill + bruit
4. Gestion des ex-aequo
5. Extensions : Teams (2v2), Multi-player

**Concepts clés** :

| Composant | Formule | Description |
|-----------|---------|-------------|
| Skill | N(μ, σ²) | Niveau + incertitude |
| Performance | pᵢ = skillᵢ + N(0, β²) | Skill + bruit de match |
| Team skill | Σ skills individuels | Somme des membres |
| Update | μ_new ∝ surprise | Plus grande si upset |

**Applications** : Classement Xbox Live, tournois esports, matchmaking équilibré

---

## Classification et Sélection (Notebooks 8-9)

Les notebooks 8-9 couvrent la classification bayésienne et la sélection de modèles.

### Infer-8 : Classification Bayésienne

**Durée** : 55 min | **Prérequis** : Notebook 7

**Objectifs** :

- Implémenter la régression logistique bayésienne (probit model)
- Découvrir le Bayes Point Machine (BPM)
- Modéliser les tests A/B cliniques avec Beta-Binomial
- Propager l'incertitude dans les prédictions

**Sections** :

1. Régression logistique bayésienne (probit)
2. Bayes Point Machine (BPM) multi-features
3. Test A/B clinique avec Beta-Binomial
4. Propagation d'incertitude
5. Exercice : Classification de spam

**Concepts clés** :

| Modèle | Formule | Description |
|--------|---------|-------------|
| Probit | P(y=1\ | x) = Φ(w·x) | CDF gaussienne |
| BPM | Moyenne du posterior sur w | Classification robuste |
| Beta-Binomial | Hiérarchique pour proportions | Test A/B |

**Applications** : Classification spam/ham, test A/B clinique, détection d'anomalies

---

### Infer-09 : Sélection de Modèles

**Durée** : 50 min | **Prérequis** : Notebook 8

**Objectifs** :

- Calculer l'evidence (marginal likelihood)
- Comparer modèles avec Bayes Factor
- Comprendre Occam's Razor automatique
- Implémenter ARD (Automatic Relevance Determination)

**Sections** :

1. Evidence et marginal likelihood
2. Bayes Factor pour comparaison de modèles
3. Occam's Razor : pénalisation automatique
4. ARD pour sélection de features
5. LOO-CV bayésien vs fréquentiste

**Concepts clés** :

| Concept | Formule | Interprétation |
|---------|---------|----------------|
| Evidence | P(D\ | M) = ∫ P(D\ | θ)P(θ\ | M)dθ | Vraisemblance marginale |
| Bayes Factor | BF₁₂ = P(D\ | M₁) / P(D\ | M₂) |
| ARD | wᵢ ~ N(0, λᵢ⁻¹) | λᵢ → ∞ si non pertinent |

**Applications** : Comparaison polynômes, feature selection, model averaging

---

## Modèles Avancés (Notebooks 10, 12-14)

Les notebooks 10, 12, 13 et 14 couvrent les modèles avancés : topics, crowdsourcing, séquences et recommandation.

### Infer-10 : Topic Models (LDA)

**Durée** : 60 min | **Prérequis** : Notebook 7

**Objectifs** :

- Implémenter LDA (Latent Dirichlet Allocation)
- Maîtriser les priors Dirichlet
- Résoudre la convergence VMP vers solutions dégénérées
- Utiliser des priors asymétriques

**Sections** :

1. Introduction à LDA et bag-of-words
2. Priors Dirichlet conjugués
3. Problème : VMP + priors symétriques → modes dégénérés
4. Solution : Priors asymétriques
5. Prédiction sur nouveaux documents

**Concepts clés** :

| Composant | Distribution | Rôle |
|-----------|--------------|------|
| θ_d | Dirichlet(α) | Proportions topics/document |
| z_dn | Categorical(θ_d) | Topic du mot n |
| φ_k | Dirichlet(β) | Distribution mots/topic |

**Note** : Utilise VMP au lieu d'EP pour les modèles LDA.

**Applications** : Analyse de corpus, détection de thèmes, recommandation de contenu

---

### Infer-12 : Crowdsourcing

**Durée** : 55 min | **Prérequis** : Notebook 10

**Objectifs** :

- Agréger des annotations de multiples annotateurs
- Modéliser Honest Worker (capacité unique)
- Implémenter Biased Worker (matrice de confusion)
- Découvrir le modèle Community
- Appliquer l'apprentissage actif

**Sections** :

1. Modèle Honest Worker
2. Modèle Biased Worker (matrice de confusion)
3. Modèle Community (groupes hiérarchiques)
4. Active learning : sélection d'items
5. Gold standard pour calibration

**Concepts clés** :

| Modèle | Formule | Description |
|--------|---------|-------------|
| Honest | P(label\ | true, worker) = α_worker | Capacité unique |
| Biased | C_worker[true, observed] | Matrice de confusion |
| Uncertainty | H(c \ | y₁:ₙ) | Entropie pour active learning |

**Applications** : Amazon Mechanical Turk, contrôle qualité, optimisation budget annotation

---

### Infer-13 : Séquences (HMM)

**Durée** : 65 min | **Prérequis** : Notebook 9

**Objectifs** :

- Comprendre les Hidden Markov Models (HMM)
- Implémenter les émissions gaussiennes
- Décoder les séquences d'états cachés
- Appliquer au motif finding (bioinformatique)

**Sections** :

1. Introduction aux HMM
2. HMM avec émissions gaussiennes
3. Approche simplifiée : classification indépendante
4. HMM complet avec Forward-Backward
5. Détection de régimes météo
6. Motif finding ADN
7. Exercice : Détection de promotions

**Concepts clés** :

| Algorithme | Formule | Usage |
|------------|---------|-------|
| Forward | αₜ(k) = P(x₁:ₜ, zₜ=k) | Probabilité jointe |
| Backward | βₜ(k) = P(xₜ₊₁:T \ | zₜ=k) | Complément |
| Posterior | γₜ(k) ∝ αₜ(k)·βₜ(k) | État à chaque t |

**Note** : Infer.NET ne supporte pas nativement les HMM complets. Implémentation manuelle Forward-Backward recommandée.

**Applications** : Détection d'anomalies capteur, prévision météo, motif finding ADN

---

### Infer-14 : Systèmes de Recommandation

**Durée** : 70 min | **Prérequis** : Notebook 13

**Objectifs** :

- Implémenter la factorisation matricielle probabiliste
- Gérer le cold-start avec features
- Découvrir le Click Model pour sources multiples
- Classer des documents par pertinence

**Sections** :

1. Introduction aux systèmes de recommandation
2. Factorisation matricielle (User × Item traits)
3. Problème de sous-détermination avec peu de données
4. Cold-start : régression avec features
5. Click Model : agrégation de sources
6. Classement de documents
7. Exercice : Recommandation de films

**Concepts clés** :

| Modèle | Formule | Description |
|--------|---------|-------------|
| Factorisation | R_ui ≈ U_u · I_i | Traits latents |
| Cold-start | R ~ w·features | Features utilisateur/item |
| Click Model | P(click) = P(examine) × P(relevant) | Sources multiples |

**Applications** : Netflix/Amazon, moteurs de recherche, e-commerce

---

## Théorie de la Décision (arc autonome)

Les notebooks de théorie de la décision --- fondements de l'utilité (axiomes vNM, aversion au risque), utilité multi-attributs, réseaux de décision, valeur de l'information (EVPI/EVSI), systèmes experts (Minimax/regret), décisions séquentielles (MDPs), Thompson Sampling bayésien, plus les companions Lean (preuve formelle du théorème vNM, cohérence de de Finetti et indice de Gittins) --- constituent désormais un **arc autonome** dans [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md), adossé au lake [`decision_theory_lean`](../DecisionTheory/decision_theory_lean/).

Cette extraction clarifie les deux fils du corpus Probas : la **modélisation bayésienne** (ce README, notebooks 1-18) et la **théorie de la décision** (DecisionTheory/). Voir le README de DecisionTheory pour la vue d'ensemble, la progression pédagogique et le détail notebook-par-notebook.

---


## Inférence Causale (Notebook 5)

### Infer-5 : Inférence Causale et do-calculus

**Durée** : 65 min | **Prérequis** : Notebook 4 (réseaux bayésiens, CPT, D-séparation)

**Objectifs** :

- Distinguer **observation** `P(Y|X)` et **intervention** `P(Y|do(X))` (Pearl, 2000)
- Implémenter le **do-opérateur** par **mutilation de graphe** (`Variable.Bernoulli(1.0)` coupe l'arc parent)
- Calculer l'effet causal via **backdoor** et **front-door adjustment**
- Reconnaître et **résoudre causalement** le **paradoxe de Simpson**
- Aborder le **contrefactuel** (Niveau 3 de l'échelle de Pearl)

**Concepts clés** :

| Concept | Formule | Description |
|---------|---------|-------------|
| do-opérateur | `P(Y\ | do(X))` | Intervention : coupe les arcs entrants de X |
| Backdoor | `Σ_u P(Y\ | X,u)P(u)` | Ajustement quand le confondeur U est observé |
| Front-door | `Σ_m P(M\ | X)Σ_{x'} P(Y\ | M,x')P(x')` |
| Simpson | agrégé ≠ conditionnel | Renversement : la conclusion s'inverse |

**Positionnement** : le notebook [Infer-4](Infer-04-Bayesian-Networks.ipynb) n'abordait la causalité qu'en deux cellules isolées. Infer-5 en fait un traitement dédié et **distributionnel** : les effets causaux sont **calculés** par le moteur d'inférence Infer.NET via mutilation de graphe, là où le jumeau symbolique [Tweety-11-Causal-Python](../../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb) raisonne en Java propositionnel, et où [PyMC-4](../PyMC/PyMC-04-Bayesian-Networks.ipynb) démontre `P(Cloudy|do(Rain))` en MCMC.

**Ponts causaux** : Infer-5 est le maillon **distributionnel par message passing** (Infer.NET, EP/VMP) d'un pont à quatre paradigmes autour du `do(·)` de Pearl — le jumeau symbolique [Tweety-11-Causal-Python](../../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb) (Java propositionnel), le jumeau MCMC [PyMC-5](../PyMC/PyMC-05-Causal-Inference.ipynb), et la lecture par l'émergence causale [ICT-04](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb), où la distribution d'intervention `p(C)` uniforme **est** `do(X_t = x)`. Vue d'ensemble : le [README IIT](../../IIT/README.md), section « Ponts causaux : le do-calculus de Pearl à travers les paradigmes ».

**Applications** : baromètre (confondeur), diagnostic médical (paradoxe de Simpson), tabac-cancer (front-door), requêtes contrefactuelles.

---

## Modèles Non-Linéaires (Notebook 15)

### Infer-15 : Processus Gaussiens et frontières non-linéaires

Prolongement naturel de la classification bayésienne : là où [Infer-8](Infer-08-Classification.ipynb) (Bayes Point Machine) trace un **hyperplan**, le processus gaussien place un **prior sur des fonctions** (noyau RBF) et infère une frontière **courbe** et **incertaine**.

**Durée** : 55 min | **Prérequis** : [Infer-08-Classification](Infer-08-Classification.ipynb) (BPM, modèle probit), [Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb), [Infer-11-Modeles-Hierarchiques](Infer-11-Modeles-Hierarchiques.ipynb) (prior partagé = plus robuste qu'un prior isolé)

**Objectifs** :

- Comprendre le **processus gaussien** comme une distribution sur des fonctions (moyenne + noyau de covariance)
- Construire un prior via le **noyau squared-exponential** (RBF) et sa longueur de corrélation
- Implémenter la **classification GP** (modèle probit `y = [f(x) > 0]`) sur des données **non-linéairement séparables**
- Mesurer le rôle du **basis set** (points inducteurs) dans l'approximation **sparse** vs full
- Contraster avec le **Bayes Point Machine** : frontière linéaire vs courbe, coût $O(nm^2)$ vs linéaire

**Concepts clés** :

| Concept | Formule / API | Description |
| --------- | --------------- | ------------- |
| Prior sur fonctions | `Variable<IFunction>.Random(prior)` | Distribution sur $f$, pas sur un vecteur de poids |
| Noyau RBF | $k(x,x') = \exp(-\lVert x-x'\rVert^2 / 2\ell^2)$ | Covariance décroissant avec la distance |
| Modèle probit | $y_j = [f(x_j) + \varepsilon_j > 0]$ | Score = fonction (non-linéaire), bruit gaussien |
| Sparse GP | `SparseGPFixed(gp, basis)` | Approximation sur $m$ points inducteurs, coût $O(nm^2)$ |
| Full GP | basis = inputs ($m = n$) | Équivalent au GP non-sparse, coût $O(n^3)$ |

**Positionnement** : [Infer-8](Infer-08-Classification.ipynb) introduisait le **Bayes Point Machine** (hyperplan séparateur, marginalisation sur les poids). Infer-15 en est le complément **non-linéaire** : le GP infère une fonction $f$ tirée d'un processus gaussien, capable de frontières courbes. La démonstration sur un dataset « donut » (disque intérieur + anneau extérieur, **non-séparable linéairement**) prouve que le GP résout ce que le BPM ne peut pas — 16/16 sur le training, avec une incertitude calibrée (P ≈ 0.5 à mi-rayon, la zone d'indécision). La comparaison sparse (4 inducteurs) vs full (16) illustre le continuum coût-exactitude.

**Applications** : classification non-linéaire, régression avec incertitude calibrée, géostatistique (krigeage), optimisation bayésienne (l'acquisition exploite le posterior GP).

---

## Modèles Hiérarchiques (Notebook 11)

### Infer-11 : Modèles Hiérarchiques Bayésiens

Cas d'école du **pooling partiel** : quand les données sont **structurées en groupes** (élèves dans des classes, patients dans des hôpitaux, mesures répétées), ni le *complete pooling* (un seul paramètre global qui gomme la variabilité entre groupes) ni le *no pooling* (un paramètre indépendant par groupe qui surajuste les groupes clairsemés) ne sont satisfaisants. La solution bayésienne donne à chaque groupe son propre paramètre `theta[c]`, mais tous tirés d'une **loi de population commune** `(mu, tau)` — les groupes mal informés **rétractent** (*shrinkage*) vers la moyenne globale.

**Durée** : 50 min | **Prérequis** : [Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb) (prior gaussien, précision), [Infer-04-Bayesian-Networks](Infer-04-Bayesian-Networks.ipynb) (modèle Rats hiérarchique en deux cellules)

**Objectifs** :

- Comprendre le dilemme **complete-pool / no-pool / partial-pool** sur des groupes inégalement informés
- Construire un modèle hiérarchique natif Infer.NET : `theta[c] ~ Gaussian(mu, tau)` via `VariableArray` indexé par `theta[classOfI[i]]`
- **Observer le shrinkage** sur données synthétiques à vrais effets connus : les groupes clairsemés (effectif 1-2) rétractent vers `mu`
- Mesurer le **gain de récupération** (MSE hiérarchique vs no-pooling) et le rôle auto-calibré de la précision de population `tau`
- Prédire pour un **nouveau groupe** non observé (posterior prédictif = loi de population)

**Concepts clés** :

| Concept | Formule / API | Description |
| --------- | --------------- | ------------- |
| Prior de population | `mu ~ Gaussian(0, grand)`, `tau ~ Gamma` | Loi commune dont chaque groupe est tiré |
| Effet de groupe | `theta[c] = GaussianFromMeanAndPrecision(mu, tau).ForEach(c)` | Un paramètre par groupe, partagé |
| Indexation | `y[i] ~ Gaussian(theta[classOfI[i]], obsPrec)` | Rattachement observation → groupe |
| Shrinkage | `theta[c]` ↔ compromis données/moyenne | Plus fort pour les groupes clairsemés |

**Positionnement** : le notebook [Infer-4](Infer-04-Bayesian-Networks.ipynb) effleurait le modèle Rats (8 laboratoires) en deux cellules ; Infer-11 en fait un traitement dédié et **démonstratif** — données synthétiques avec **vrais effets connus**, comparaison **no-pool vs partial-pool** mesurée en MSE de récupération. Le gain net (hierarchique bat le no-pooling) et la rétraction visible sur les groupes clairsemés prouvent que le prior de population partagé **emprunte de la force statistique aux voisins** — exactement le paradigme pour lequel Infer.NET (EP analytique sur gaussiennes, `VariableArray` + indexation) est un moteur natif, sans recours au MCMC.

**Applications** : estimations par établissement/classe, essais multi-centres, mesures répétées par sujet, modèles de recommandation (cf [Infer-14](Infer-14-Recommenders.ipynb)), régressions à coefficients variables par groupe.

---

### Le filtre de Kalman comme contrôle indépendant du moteur

Dans une [séquence discrète](Infer-13-Sequences.ipynb), chaque nouvelle observation redistribue la probabilité entre les états. Pour une [position continue](Infer-16-Kalman-Filter.ipynb), la dynamique linéaire et les erreurs gaussiennes permettent de résumer la mise à jour par une moyenne et une covariance. Cette propriété donne au cours un cas rare où deux calculs de nature différente doivent coïncider.

Le [bilan sur les modèles dynamiques](Infer-16b-Modeles-Bayesiens-Dynamiques-DotNet.ipynb) reprend la trajectoire observée et confronte la propagation des espérances (*Expectation Propagation*) à un filtre de Kalman écrit directement en C#. Les résultats s’accordent à la précision numérique dans ce cas conjugué. Le contrôle qui triple la dérive oblige à vérifier que l’on compare bien deux modèles identiques. Pour [détecter une rupture](Infer-17-Change-Point.ipynb), on change encore la question. À quelle date faut-il cesser d’expliquer toutes les observations par le même régime ?

## Filtrage et séquences continues (Notebooks 16-18)

### Infer-16 : Filtre de Kalman (système dynamique linéaire gaussien)

Le **filtre de Kalman** (Kalman, 1960) est l'analogue à état **continu** du HMM d'[Infer-13](Infer-13-Sequences.ipynb) : l'état caché $x_t$ (position, température, prix) évolue linéairement avec un bruit gaussien (la *dynamique*, variance $Q$), et on l'observe à travers un autre bruit gaussien (le *capteur*, variance $R$). Parce que tout est **linéaire et gaussien**, l'inférence est **exactement conjugée** : le postérieur reste gaussien à chaque pas, calculable en temps fermé — c'est le cas d'école où Infer.NET (EP) résout l'inférence de manière **exacte**, sans MCMC ni approximation variationnelle.

**Durée** : 55 min | **Prérequis** : [Infer-13-Sequences](Infer-13-Sequences.ipynb) (HMM, structure markovienne), [Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb) (conjugaison gaussienne)

**Objectifs** :

- Comprendre le filtre de Kalman comme le pendant **continu** du HMM discret
- Formuler un **système dynamique linéaire gaussien** (équations de transition et d'observation)
- Implémenter la **récursion de filtrage bayésien** (prédiction + mise à jour) via Infer.NET, en compilant le mini-modèle une fois et en le réutilisant via `ObservedValue`
- **Mesurer** l'apport du filtre : MSE filtrée vs MSE brute, variance postérieure bornée (équation de Riccati)

**Concepts clés** :

| Concept | Formule / API | Description |
| --------- | --------------- | ------------- |
| Transition | `x[t] ~ N(x[t-1] + drift, Q)` | Dynamique : l'état évolue avec du bruit |
| Observation | `y[t] ~ N(x[t], R)` | Capteur bruité de l'état caché |
| Prédiction | propager le postérieur (variance `+= Q`) | L'incertitude croît entre deux observations |
| Mise à jour | `engine.Infer<Gaussian>(x)` (EP) | Conjugaison : postérieur gaussien exact |
| Borne de variance | équation de Riccati discrète | L'incertitude résiduelle plafonne (filtre fiable) |

**Positionnement** : [Infer-13](Infer-13-Sequences.ipynb) couvrait le HMM à état **discret** (météo, mots) ; Infer-16 franchit le pas vers l'état **continu** — le filtre le plus utilisé au monde (navigation GPS, fusion de capteurs, contrôle, finance). La récursion pas-à-pas compile le mini-modèle linéaire-gaussien une fois (`Variable.New<double>` + `ObservedValue`), et EP retourne le postérieur exact qui sert d'a priori au pas suivant. Sur une trajectoire dérivante fortement bruitée ($R = 4 \gg Q = 0{,}5$), le filtre réduit l'erreur de **~74 %** (MSE brute 4,88 → filtrée 1,28) et borne la variance postérieure vers **1,2** (vs $R = 4$) — la signature d'un filtre qui *aide*.

**Applications** : suivi de mobiles, navigation inertielle et GPS, fusion multi-capteurs, filtrage de signaux, tracking financier, estimation d'état en robotique et contrôle.

### Infer-16b : Modèles bayésiens dynamiques — capstone de comparaison de moteurs

**Durée** : 55 min | **Prérequis** : [Infer-16-Kalman-Filter](Infer-16-Kalman-Filter.ipynb) (moteur EP, récursion), [Infer-13-Sequences](Infer-13-Sequences.ipynb) (HMM)

Le **capstone** de la série .NET : une seule trajectoire/séquence commune alimente **deux moteurs indépendants** — l'inférence EP d'Infer.NET et un **oracle écrit à la main** — et la mesure met en évidence ce que le moteur approximate :

- **Cas conjugué (Kalman)** : EP d'Infer.NET vs oracle en **forme fermée** (Riccati, sans Infer.NET) → écart au bruit machine près (EP exact quand la conjugaison porte) ;
- **Cas non conjugué (HMM 3 régimes)** : EP (approximatif) vs **lisseur exact forward-backward du HMM** (C# pur) → distance L1 mesurée + accord sur l'état modal ;
- **Contrôles négatifs** : une dynamique/transition faussée fait **sauter** la métrique (le faux modèle est visible) — le témoin qui prouve que la comparaison discrimine.

C'est le jumeau .NET du capstone [`PyMC-16b`](../PyMC/) : même discipline (données communes, oracle indépendant, contrôles), deux moteurs, deux écosystèmes.

### Infer-17 : Détection de rupture (change-point bayésien)

Le **point de rupture** (*change-point*) modélise une série qui suit un régime stable, puis **bascule** une seule fois vers un autre régime à un instant `cp` inconnu. Contrairement au HMM d'[Infer-13](Infer-13-Sequences.ipynb) (état discret récurrent) et au filtre de Kalman d'[Infer-16](Infer-16-Kalman-Filter.ipynb) (état continu récurrent), l'inconnue n'est pas une trajectoire d'états mais **un unique entier** — l'indice de la rupture. L'idiome Infer.NET : un *a priori* `Variable.DiscreteUniform(N)` sur `cp`, une sélection de vraisemblance `Variable.If(block.Index <= cp)` / `IfNot` à l'intérieur d'un `Variable.ForEach` sur la plage temporelle, et le moteur **EP** qui retourne un postérieur **`Discrete`** sur la localisation de la rupture.

**Durée** : 50 min | **Prérequis** : [Infer-13-Sequences](Infer-13-Sequences.ipynb) (`Variable.ForEach`), [Infer-02-Gaussian-Mixtures](Infer-02-Gaussian-Mixtures.ipynb) (conjugaison), [Infer-09-Model-Selection](Infer-09-Model-Selection.ipynb) (Bayes factors)

**Objectifs** :

- Comprendre le change-point comme le quatrième membre de la famille « séquences dans le temps » (HMM, Kalman, GP, rupture)
- Maîtriser l'idiome `DiscreteUniform` + `ForEach` + `If(block.Index <= cp)` couplé à une plage
- Construire le modèle **gaussien** (saut de moyenne) et le modèle **de Poisson** (saut de taux — cas canonique des catastrophes minières)
- Mesurer la concentration du postérieur (entropie) et comprendre le **piège du surajustement** — pourquoi un Bayes factor est nécessaire pour distinguer une vraie rupture d'un caprice du bruit

**Concepts clés** :

| Concept | API | Description |
| --------- | --------------- | ------------- |
| Localisation de rupture | `Variable.DiscreteUniform(N)` | *A priori* uniforme sur l'indice entier `cp` |
| Sélection de régime | `Variable.If(block.Index <= cp)` / `IfNot` | Branche la vraisemblance avant/après la rupture |
| Postérieur discret | `ie.Infer<Discrete>(cp)` | Vecteur de probabilités sur les $N$ positions |
| Initialisation EP | `taux.InitialiseTo(...)` | EP déterministe : amorcer les taux évite les optima locaux |
| Concentration | entropie $H(\text{cp})$ | $H \to 0$ = rupture certaine ; le Bayes factor teste sa réalite (cf. Infer-09) |

**Positionnement** : [Infer-13](Infer-13-Sequences.ipynb) et [Infer-16](Infer-16-Kalman-Filter.ipynb) infèrent un état **récurrent** (un par pas) ; Infer-17 infère un **indice structurel unique** couplé à toute la plage — un usage du `If` sur une plage qu'aucun autre notebook n'exploite. Sur le cas gaussien, EP récupère le vrai point caché **exactement** (mode = 50, masse 0,998) ; sur les catastrophes minières (1851–1962), le mode du postérieur tombe en **1891** (intervalle crédible à 90 % : **1886–1892** ; taux 3,1 → 0,9, rapport 3,3×), soit le résultat canonique de la littérature. Le notebook pointe aussi vers [Infer-5 (Causal)](Infer-05-Causal-Inference.ipynb) : un point de rupture est un changement de mécanisme générateur.

**Applications** : contrôle qualité (dérive de production), finance (changement de régime de marché), épidémiologie, surveillance de capteurs, datation d'événements structurels en sciences sociales et climatiques.

### Infer-18 : Analyse de survie (time-to-event bayésien)

L'**analyse de survie** modélise le **délai** qui sépare un instant initial d'un événement — panne, décès, désabonnement. Ce délai `T` est positif et asymétrique : une gaussienne est inadaptée, et la grandeur centrale n'est plus une moyenne mais la **fonction de survie** `S(t) = P(T > t)`. Le notebook construit la famille exponentielle/Weibull en restant **conjuguée** : l'exponentielle par conjugaison Gamma directe, la Weibull par **transformée de puissance** (`U = T^k ~ Exp(r)`), la forme `k` étant sélectionnée par balayage de log-vraisemblance prédictive. La **censure à droite** y est traitée sur un exemple **exécuté** : modèle naïf (biaissé), modèle corrigé par la **forme exacte en statistiques suffisantes** (`Gamma(nObs, lambda)` observée au temps total à risque — la contrainte latente `T_i > c*` n'étant pas compilable dans Infer.NET), confrontés à l'estimateur non paramétrique de Kaplan–Meier.

**Durée** : 50 min

**Objectifs** :

- Modéliser un délai positif asymétrique et comprendre pourquoi la gaussienne échoue (temps négatifs, asymétrie, queue)
- Maîtriser le modèle exponentiel conjugué (postérieur Gamma fermé) et la survie prédictive en forme fermée
- Étendre à la Weibull par transformée de puissance et sélectionner la forme `k` par balayage de log-vraisemblance prédictive
- Traiter la **censure à droite** : le biais du modèle naïf, la correction par statistiques suffisantes, la confrontation à Kaplan–Meier

**Concepts clés** :

| Concept | API | Description |
| --------- | --------------- | ------------- |
| Conjugaison exponentielle | `Variable.GammaFromShapeAndRate` | Postérieur Gamma fermé sur le taux `lambda` |
| Transformée Weibull | `U = T^k ~ Exp(r)` | Ramène la Weibull au cas conjugué |
| Censure à droite | `Gamma(nObs, lambda)` observée au temps total à risque | Vraisemblance exacte en statistiques suffisantes (la contrainte `T_i > c*` n'est pas compilable) |
| Estimation non paramétrique | Kaplan–Meier (1958) | Escalier empirique adapté à la censure ; plat au-delà de `c*` |

**Positionnement** : [Infer-16](Infer-16-Kalman-Filter.ipynb) et [Infer-17](Infer-17-Change-Point.ipynb) infèrent des paramètres d'un processus **observé partout** ; Infer-18 infère un **délai unique** par individu, **partiellement observé** (censure) — l'information manquante entre dans la vraisemblance au lieu d'être ignorée. PyMC-18 mène la même comparaison côté NUTS (censure par `pm.Potential`) : même protocole, même forme fermée, deux encodages du moteur.

**Applications** : fiabilité industrielle (temps avant panne), essais cliniques (survie), analyse de churn client, garanties produits, maintenance prédictive.

---

## Concepts Clés Infer.NET

### Types de Variables

| Type | Description | Exemple |
|------|-------------|---------|
| `Variable<bool>` | Variable booléenne | `Variable.Bernoulli(0.5)` |
| `Variable<double>` | Variable continue | `Variable.GaussianFromMeanAndVariance(0, 1)` |
| `Variable<int>` | Variable discrète | `Variable.DiscreteUniform(5)` |
| `VariableArray<T>` | Tableau 1D | `Variable.Array<double>(range)` |
| `VariableArray2D<T>` | Tableau 2D | `Variable.Array<double>(range1, range2)` |

### Distributions

| Distribution | Usage | Paramètres |
|--------------|-------|------------|
| Bernoulli | Bool | prob |
| Gaussian | Continue | mean, variance/precision |
| Gamma | Precision | shape, scale |
| Beta | Probabilité | alpha, beta |
| Dirichlet | Proportions | concentrations |
| Discrete | Catégorique | probs |

### Structures de Contrôle

```csharp
// Conditionnement
using (Variable.If(condition)) { ... }
using (Variable.IfNot(condition)) { ... }

// Sélection (switch)
using (Variable.Switch(variable)) { ... }
using (Variable.Case(variable, value)) { ... }

// Boucles
using (Variable.ForEach(range)) { ... }
```

### Inférence

```csharp
InferenceEngine moteur = new InferenceEngine();
moteur.Compiler.CompilerChoice = CompilerChoice.Roslyn;  // Important pour notebooks
moteur.Algorithm = new ExpectationPropagation();         // ou VariationalMessagePassing

var posterior = moteur.Infer<DistributionType>(variable);
```

## Structure des Fichiers

```
Infer/
+-- Infer-01-Setup.ipynb ... Infer-18-Survival-Analysis.ipynb   # socle numéroté (Infer-10 = Topic-Models)
+-- Infer-Glossary.md
+-- FactorGraphHelper.cs          # Helper pour visualisation Graphviz
+-- README.md
+-- data/                         # Datasets (murder_mystery.json, matches.csv, skills_quiz.csv, ...)
+-- scripts/                      # Scripts de maintenance
```

> Le companion Lean 4 (preuves formelles de l'indice de Gittins) vit dans l'arc théorie de la décision : [`../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb`](../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb) (post-renumérotation #5200).

## Domaines d'Application

| Domaine | Modèles | Notebooks |
|---------|---------|-----------|
| Jeux vidéo | TrueSkill, ranking | 7 |
| Éducation | IRT, DINA, compétences | 6 |
| NLP | LDA, topics | 10 |
| Médecine | Diagnostic bayésien, test A/B, analyse de survie | 4, 8, 18 |
| Crowdsourcing | Agrégation d'annotations | 12 |
| Finance | Détection de régimes (rupture) | 17 |
| E-commerce | Recommandation, factorisation | 14 |
| Bioinformatique | Motif finding (HMM, ADN) | 13 |
| Suivi, fusion de capteurs | Filtre de Kalman | 16 |
| Contrôle qualité | Détection de rupture (dérive de production) | 17 |

> Les applications de **théorie de la décision** — MDPs, valeur de l'information (EVPI/EVSI), aversion au risque, Thompson Sampling, indice de Gittins — vivent dans l'arc autonome [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md).

## Sources et Références

### Documentation Officielle

- [Infer.NET Documentation](https://dotnet.github.io/infer/)
- [Infer.NET GitHub](https://github.com/dotnet/infer)

### Livre de Référence

- [Model-Based Machine Learning (MBML)](https://mbmlbook.com/) - Bishop et al.

### Références Théorie de la Décision

- von Neumann & Morgenstern (1944) : Theory of Games and Economic Behavior
- Arrow (1965) : Aspects of the Theory of Risk Bearing
- Keeney & Raiffa (1976) : Decisions with Multiple Objectives
- Howard (1966) : Information Value Theory
- Bellman (1957) : Dynamic Programming

### Exemples Utilisés

- WetGrassSprinklerRain (Bayesian Networks)
- Murder Mystery (Factor Graphs, MBML Ch1)
- TrueSkill (Ranking, MBML Ch3)
- StudentSkills (IRT/DINA, MBML Ch2)
- ClinicalTrial (A/B Testing)
- LDA (Topic Models)
- Crowdsourcing (MBML Ch7)
- RecommenderSystem (Factorisation)
- ClickModel (Multi-vues)
- St-Petersburg Paradox (Decision Theory)
- Investment Portfolio (Decision Networks)
- Medical Diagnosis (Expert Systems)
- Inventory Management (MDPs)

## Algorithmes d'Inférence

| Algorithme | Avantage | Utilisation |
|------------|----------|-------------|
| EP (Expectation Propagation) | Rapide, approximatif | Par défaut |
| VMP (Variational Message Passing) | Converge toujours | Modèles complexes |
| Gibbs Sampling | Exact (asymptotique) | Petits modèles |

## FAQ / Troubleshooting

Pour un guide complet, voir [Infer-02b-Debugging-Bonnes-Pratiques](Infer-02b-Debugging-Bonnes-Pratiques.ipynb).

| Problème | Solution |
| --- | --- |
| `The type 'Variable' does not contain a definition for...` | Vérifier que le namespace `MicrosoftResearch.Infer` est importé. Le notebook 1 (Setup) couvre la configuration |
| `Inference exception: Improper distribution` | Le modèle contient une boucle causale ou une observation contradictoire. Le notebook [Infer-02b (Debugging)](Infer-02b-Debugging-Bonnes-Pratiques.ipynb) détaille les stratégies de diagnostic |
| `Algorithm compilation failed` | Infer.NET compile un algorithme d'inférence par reflection. Vérifier que le modèle est dans une famille supportée (conjugué). Modèles non-conjugués nécessitent EP ou VMP |
| Performance lente sur les grands modèles | Utiliser `InferenceEngine.Compiler.ShowGeneratedSource = true` pour inspecter le code généré. Le notebook [Infer-02b](Infer-02b-Debugging-Bonnes-Pratiques.ipynb) compare les algorithmes EP/VMP/Gibbs |
| `.NET kernel non disponible` | Installer .NET Interactive : `dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001` |

### Erreur de compilation

```csharp
moteur.Compiler.CompilerChoice = CompilerChoice.Roslyn;
```

Cette ligne est **obligatoire** pour les notebooks .NET Interactive.

### Convergence lente

- Réduire le nombre d'itérations : `moteur.NumberOfIterations = 50`
- Simplifier le modèle
- Utiliser VMP au lieu d'EP

### Mémoire insuffisante

- Réduire la taille des tableaux
- Utiliser des boucles `ForEach` au lieu de développements explicites

### Factor Graph non affiché

- Vérifier que Graphviz est installé et dans le PATH
- Vérifier que `FactorGraphHelper.cs` est présent dans le répertoire
- Essayer `engine.ShowFactorGraph = true` avant l'inférence

### Erreurs Infer.NET connues

> Documentées lors du développement des notebooks de décision (désormais dans [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md)), ces pièges s'appliquent à tout le corpus.

- `Beta.GetQuantile` n'existe pas : utiliser l'approximation normale pour les intervalles de crédibilité
- `ShowFactorGraph` peut causer un crash du kernel : utiliser avec précaution

### Glossaire

Consultez le [Glossaire](Infer-Glossary.md) pour les définitions des termes techniques (EP, VMP, Factor Graph, EVPI, MDP, etc.)

## Ponts inter-series

| Série | Lien | Relation |
| --- | --- | --- |
| [PyMC](../PyMC/) | Même 18 modèles en Python/NUTS | Message passing (EP) vs MCMC (NUTS) |
| [Probas (parent)](../README.md) | Vue d'ensemble Probas | Contexte et parcours |
| [ML.NET](../../ML/ML.Net/) | TP prévision de ventes | Combine ML.NET + Infer.NET |
| [Search/CSP](../../Search/Part2-CSP/) | CSP-5 (Optimization) | Programmation par contraintes et probabilités |
| [SymbolicAI/Lean](../../SymbolicAI/Lean/) | [DecInfer-07b-Gittins-Lean](../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb) (Gittins, [DecisionTheory](../DecisionTheory/DecInfer/)) | Preuves formelles Lean 4 |

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Cette série vous a fait parcourir l'arc complet de la programmation probabiliste en .NET : des **fondamentaux** (variables `Variable<T>`, `InferenceEngine`, compilation Roslyn — [Infer-01-Setup](Infer-01-Setup.ipynb) à [Infer-03-Factor-Graphs](Infer-03-Factor-Graphs.ipynb)) aux **modèles relationnels avancés** (réseaux bayésiens, IRT, TrueSkill, LDA, HMM, recommandation — notebooks 4, 6, 7, 10, 13 et 14), jusqu'aux **frontières** (causalité, processus gaussiens, modèles hiérarchiques, filtre de Kalman — notebooks 5, 11, 15 et 16). La **théorie de la décision** (utilité espérée, EVPI/EVSI, MDPs, bandits) forme un **arc autonome** dans [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md), dont le **capstone formel** Lean 4 ([DecInfer-07b-Gittins-Lean](../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb)) démontre l'indice de Gittins. Trois acquis clés :

- **Penser en factor graphs et message passing** — Infer.NET propose trois moteurs sur le graphe de facteurs : EP (message passing déterministe, rapide, par défaut, approximatif), VMP (déterministe, converge sur les modèles complexes) et Gibbs (échantillonnage, exact asymptotiquement). Les factor graphs (rendus via `FactorGraphHelper` et Graphviz) exposent la *structure* du modèle, pas seulement ses posteriors.
- **Lire et choisir son algorithme d'inférence** — contrairement à un échantillonneur générique, Infer.NET **compile un algorithme dédié par modèle** (reflection + Roslyn). Vous savez désormais quand le message passing déterministe (EP/VMP) sur modèles conjugués et structurés est avantageux, et quand il faut céder la place à MCMC.
- **Relier inference et décision, jusqu'à la preuve** — l'arc [`../DecisionTheory/DecInfer/`](../DecisionTheory/DecInfer/README.md) ferme la boucle (un posterior est l'**input** d'une politique optimale sous incertitude), et le companion Lean [DecInfer-07b-Gittins-Lean](../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb) pousse la rigueur jusqu'à la **preuve formelle Lean 4** de l'indice de Gittins.

### Prochaines étapes

- **Le double regard MCMC** — le port [PyMC](../PyMC/) reprend les **18 mêmes modèles** en NUTS : alterner chaque jumeau pour comparer le message passing sur graphe de facteurs (Infer.NET, EP par défaut) et l'échantillonnage MCMC (PyMC, NUTS) sur des modèles identiques.
- **Le capstone ML.NET** — [ML.NET](../../ML/ML.Net/) combine ML.NET et Infer.NET (TP de prévision de ventes) : une mise en pratique où l'incertitude bayésienne complète une pipeline ML classique.
- **Les ponts latéraux** — [Search/Part2-CSP](../../Search/Part2-CSP/) (CSP-5, optimisation sous contraintes) et le [glossaire](Infer-Glossary.md) prolongent la modélisation déclarative.

### Le fil rouge

Le fil rouge de cette série est la **compilation d'un algorithme d'inférence dédié** : à partir du modèle déclaratif, Infer.NET génère (via Roslyn) un solveur spécialisé qui **propage des messages** sur le graphe de facteurs. Ses moteurs par défaut — EP et VMP — exploitent la **conjugaison** des distributions pour des mises à jour déterministes en forme close, rapides et sans diagnostics de convergence ; un moteur de **Gibbs** (échantillonnage) prend le relais quand la conjugaison fait défaut. Là où PyMC fait tourner un échantillonneur MCMC générique sur une densité compilée, Infer.NET compile l'algorithme lui-même. Le capstone Lean 4 ([DecInfer-07b-Gittins-Lean](../DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb), dans l'arc [`DecisionTheory`](../DecisionTheory/DecInfer/README.md)) élève ce fil rouge jusqu'à la **preuve formelle** : l'indice de Gittins n'est plus seulement calculé, il est *démontré*. Maîtriser Infer.NET, c'est savoir quand la structure d'un modèle se prête au message passing sur graphe de facteurs plutôt qu'à l'échantillonnage MCMC de PyMC.

Bonne exploration de la programmation probabiliste et de la théorie de la décision !
