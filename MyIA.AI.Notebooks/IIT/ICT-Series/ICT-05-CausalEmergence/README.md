# ICT-05 — Émergence causale : la mesure, le pont, le témoin négatif

Sous-série de la [série ICT](../README.md).

## Ouverture — ce que cette sous-série enseigne

La description la plus fine d'un système est-elle toujours la plus causale ? L'émergence causale répond non : regrouper des éléments en macro-états peut donner une description qui porte plus d'information cause-effet que la description micro. Ce n'est pas général, et c'est précisément ce que la sous-série apprend à établir.

Trois carnets, trois gestes :

- **Mesurer et discerner.** ICT-05 calcule $\Phi$ et l'information effective à l'échelle micro, cherche l'échelle macro qui les maximise, et décompose le gain entre déterminisme et dégénérescence. Il montre surtout que l'instrument discrimine : le système canonique émerge, un système déjà intégré au niveau micro ne l'emporte pas.
- **Passer à l'échelle.** ICT-06 part des trajectoires de tri de la sous-série [ICT-02](../ICT-02-SelfSortingMorphogenesis/README.md), en estime une chaîne de Markov, puis cherche l'échelle émergente par apportionnement, là où le calcul de $\Phi$ ne passe pas.
- **Refuser une fausse signature.** ICT-07 demande si ces dynamiques sont *scale-free*. Le tracé log-log le suggère ; la chaîne d'estimation et de tests dit non : une queue lourde n'est pas une loi de puissance.

Le fil de méthode commun est la **porte de dégénérescence** : chaque carnet vérifie que son instrument peut échouer, sur un cas où la réponse est connue d'avance.

**À qui elle s'adresse.** Un lecteur qui programme en Python, à l'aise avec les probabilités discrètes et les notions d'entropie et d'information. La sous-série [ICT-02](../ICT-02-SelfSortingMorphogenesis/README.md) donne le système dynamique dont ICT-06 part. Les prérequis exacts sont en [Installation](#installation).

## Comment lire ce README

- **Vous découvrez l'émergence causale** : lisez le [parcours principal](#parcours-principal) (ICT-05), puis ICT-06.
- **Vous voulez lire un système réel avec l'outil** : ICT-06 est le carnet du pont, de la trajectoire à la matrice de transition.
- **Vous cherchez comment tester une loi de puissance** : ICT-07 se lit seul ; sa chaîne de tests vaut pour tout échantillon.
- **Vous cherchez le contexte scientifique** : [Pour aller plus loin](#pour-aller-plus-loin).

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 05 | [ICT-05-CausalEmergence-Python](ICT-05-CausalEmergence-Python.ipynb) | **L'émergence causale sur un système jouet.** $\Phi$ et l'information effective sont mesurés au niveau micro, puis à chaque macro-état candidat cherché par `pyphi.macro`. On y apprend à décomposer un gain d'émergence en déterminisme et dégénérescence, et à écrire des témoins entre systèmes et des portes internes à un système. | Recherche | 06 |

## Approfondissements

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 06 | [ICT-06-SortingToTPM-CausalEmergence-Python](ICT-06-SortingToTPM-CausalEmergence-Python.ipynb) | **Le pont du tri à la matrice de transition.** Les trajectoires d'ICT-02 deviennent une chaîne de Markov état à état, puis une analyse d'émergence causale qui ne calcule pas $\Phi$. On y apprend pourquoi un macro « intuitif » peut baisser l'effectiveness, comment un apportionnement glouton trouve l'échelle émergente, et pourquoi la mesure retenue est l'effectiveness et non l'EI en bits. | Recherche |
| 07 | [ICT-07-ScaleFreeSignatures-Python](ICT-07-ScaleFreeSignatures-Python.ipynb) | **Le témoin négatif.** Détecter une loi de puissance sans se laisser tromper par le tracé log-log : choix de $x_{\min}$, exposant par maximum de vraisemblance, qualité d'ajustement, comparaison de modèles. Le branchement critique à l'exposant $3/2$ sert d'étalon ; les déplacements du tri, qui paraissent sans échelle, ont une taille caractéristique. | Recherche |

## Sous-séries

Cette sous-série n'en contient pas. Elle est elle-même une sous-série de la [série ICT](../README.md), dont le README porte la vue d'ensemble de l'arc et la marche des strates.

## Installation

- **Python** et le cœur numérique (`numpy`, `matplotlib`). Aucun GPU n'est requis.
- **Le package `ict/`** porte les calculs : `ict.tpm_estimation` et `ict.causal_emergence` (ICT-06), `ict.scale_free` et `ict.self_sorting` (ICT-07). Il s'installe en mode editable depuis la racine du clone : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series`.
- **PyPhi** n'est demandé que par ICT-05. Il exige une version de Python et de NumPy plus anciennes que le reste de la série ; les bornes sont écrites dans le [`pyproject.toml`](../pyproject.toml) du package.

## Pour aller plus loin

- **La série ICT** — l'arc complet et la marche des strates : [README de la série](../README.md).
- **Le système dynamique dont part ICT-06** — le tri auto-organisé et ses compétences : [sous-série ICT-02](../ICT-02-SelfSortingMorphogenesis/README.md).
- **$\Phi$ suivi sur une trajectoire** — [ICT-01 — Trajectoires de $\Phi$](../ICT-01-PhiTrajectories-Python.ipynb).
- **Les structures causales à un instant** — matrices de transition, $\Phi$, structures cause-effet : [IIT-01 — Intro to PyPhi](../../IIT-01-IntroToPyPhi-Python.ipynb) et [IIT-02 — Advanced Topics](../../IIT-02-AdvancedTopics-Python.ipynb).
- **Le retour vers la série** — [ICT-0 — Cadrage](../ICT-0-Framing.md).

## Ressources

- [Série ICT — README](../README.md) : l'arc complet, les strates, les sous-séries.
- [Sous-série ICT-02 — Tri auto-organisé](../ICT-02-SelfSortingMorphogenesis/README.md) : le substrat des trajectoires analysées en ICT-06.
- [ICT-0 — Cadrage de la série](../ICT-0-Framing.md) : le point d'entrée de la série.
- [Epic #4588 — ICT](https://github.com/jsboige/CoursIA/issues/4588) : la provenance de la sous-série.
- Modules consommés : [`ict/tpm_estimation.py`](../ict/tpm_estimation.py), [`ict/causal_emergence.py`](../ict/causal_emergence.py), [`ict/scale_free.py`](../ict/scale_free.py), [`ict/self_sorting.py`](../ict/self_sorting.py) — la lecture du code est possible pour chaque mesure.
