# ICT-02 — Tri auto-organisé : la morphogenèse et ses compétences

Sous-série de la [série ICT](../README.md).

## Ouverture — ce que cette sous-série enseigne

Un tableau de nombres se trie-t-il sans trieur ? Ici, chaque élément du tableau est une cellule qui n'applique qu'une règle locale, celle de son *algotype* : `bubble` regarde à droite, `insertion` regarde à gauche. Aucun contrôleur global ne décide de l'ordre. Le modèle reprend les *self-sorting arrays* de Zhang, Goldstein et Levin.

Le tri lui-même n'est pas le sujet. Ce qu'on mesure, ce sont les compétences qui apparaissent sans avoir été programmées : le système accepte de dégrader sa structure locale pour faire progresser l'ordre global, il continue de trier avec des cellules défectueuses, il se répare après une lésion. Et il montre aussi où cette organisation s'arrête : deux algotypes posés côte à côte forment une impasse qu'aucune cellule ne voit.

La sous-série se lit comme une démonstration suivie de ses mesures, puis de sa limite :

- **Voir.** ICT-02 construit le modèle et montre chacune de ces compétences sur un petit système.
- **Mesurer.** ICT-03 transforme chaque démonstration ponctuelle en courbe et en distribution : la robustesse devient une dégradation lente ou rapide selon le régime, la réparation un temps de récupération, le délai de gratification un compteur.
- **Pousser la limite.** ICT-04 enrichit à peine les règles et regarde ce qui devient possible : guérir l'impasse, puis voir apparaître un regroupement par algotype là où le tri laisse des degrés de liberté.

**À qui elle s'adresse.** Un lecteur qui programme en Python, à l'aise avec les tableaux NumPy. Aucune connaissance en information intégrée n'est nécessaire : le lien avec $\Phi$ et les matrices de transition est fait par une autre sous-série, [ICT-05](../ICT-05-CausalEmergence/README.md). Les prérequis exacts sont en [Installation](#installation).

## Comment lire ce README

- **Vous découvrez la sous-série** : suivez le [parcours principal](#parcours-principal) (ICT-02), puis les [Approfondissements](#approfondissements) dans l'ordre, 03 puis 04. Chaque carnet suppose le précédent.
- **Vous venez pour la robustesse ou l'auto-réparation** : les mesures sont dans ICT-03 ; le modèle qui les produit est dans ICT-02.
- **Vous venez pour l'émergence d'une organisation seconde** : lisez la dernière partie d'ICT-02 (l'impasse) puis ICT-04.
- **Vous voulez relier ces trajectoires à la causalité multi-échelle** : partez d'ICT-06, dans la sous-série [ICT-05](../ICT-05-CausalEmergence/README.md), qui reprend les trajectoires d'ICT-02.

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 02 | [ICT-02-SelfSortingMorphogenesis-Python](ICT-02-SelfSortingMorphogenesis-Python.ipynb) | **Le tri comme morphogenèse.** On construit un tableau dont chaque cellule suit une règle de tri locale, puis on suit sa trajectoire dans le morphospace. On y apprend à mesurer l'ordre d'un tableau, à lire une trajectoire monotone, à léser le système (cellules figées, cellules obstacles) et à comparer la règle locale à un tirage au hasard à budget d'échanges égal. | Cours | 03, 04 |

## Approfondissements

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 03 | [ICT-03-RobustnessDelayedGratification-Python](ICT-03-RobustnessDelayedGratification-Python.ipynb) | **Les compétences, mesurées.** La robustesse devient une courbe de sortedness finale contre le taux de lésion, l'auto-réparation une distribution de temps de récupération, le délai de gratification un nombre d'épisodes. On y apprend à faire d'un instrument un témoin : vérifier qu'il détecte le phénomène, qu'il sait dire zéro et qu'il sait signaler son propre échec. | Cours |
| 04 | [ICT-04-ChimericArraysKinAggregation-Python](ICT-04-ChimericArraysKinAggregation-Python.ipynb) | **L'impasse, puis l'agrégation.** Une règle de réparation bidirectionnelle guérit l'impasse d'ICT-02 sans rien agréger ; une affinité « kin », indifférente à l'ordre, fait apparaître un regroupement par algotype dans les degrés de liberté laissés par le tri. On y apprend à séparer ce que la règle encode de ce qu'elle laisse libre, et à mesurer l'écart entre affinité active et inactive. | Cours |

## Sous-séries

Cette sous-série n'en contient pas. Elle est elle-même une sous-série de la [série ICT](../README.md), dont le README porte la vue d'ensemble de l'arc et la marche des strates.

## Installation

- **Python** et le cœur numérique (`numpy`, `matplotlib`). Aucun GPU n'est requis.
- **Le package `ict/`** porte les calculs : `ict.self_sorting` (les trois carnets) et `ict.kin_sorting` (ICT-04). Il s'installe en mode editable depuis la racine du clone : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series`.
- **PyPhi n'est pas nécessaire** dans cette sous-série. Il n'est demandé que par les carnets qui calculent $\Phi$, à commencer par ICT-05.

## Pour aller plus loin

- **La série ICT** — l'arc complet et la marche des strates : [README de la série](../README.md).
- **Du tri à la matrice de transition** — les trajectoires de cette sous-série deviennent une chaîne de Markov, puis un objet d'analyse causale : [ICT-06 — Du tri à la chaîne de Markov](../ICT-05-CausalEmergence/ICT-06-SortingToTPM-CausalEmergence-Python.ipynb).
- **$\Phi$ suivi sur une trajectoire** — la même idée de trajectoire, sur des réseaux jouets calculables avec PyPhi : [ICT-01 — Trajectoires de $\Phi$](../ICT-01-PhiTrajectories-Python.ipynb).
- **Les structures causales à un instant** — matrices de transition, $\Phi$, structures cause-effet : [IIT-01 — Intro to PyPhi](../../IIT-01-IntroToPyPhi-Python.ipynb) et [IIT-02 — Advanced Topics](../../IIT-02-AdvancedTopics-Python.ipynb).
- **Le retour vers la série** — [ICT-0 — Cadrage](../ICT-0-Framing.md).

## Ressources

- [Série ICT — README](../README.md) : l'arc complet, les strates, les sous-séries.
- [Sous-série ICT-05 — Émergence causale](../ICT-05-CausalEmergence/README.md) : la suite naturelle de ces trajectoires.
- [ICT-0 — Cadrage de la série](../ICT-0-Framing.md) : le point d'entrée de la série.
- [Epic #4588 — ICT](https://github.com/jsboige/CoursIA/issues/4588) : la provenance de la sous-série.
- Modules consommés : [`ict/self_sorting.py`](../ict/self_sorting.py), [`ict/kin_sorting.py`](../ict/kin_sorting.py) — la lecture du code est possible pour chaque mesure.
