# Vignettes de carte Sudoku — ce que la tranche #31407 livre, et un témoin de rendu

Tranche de suivi de la campagne [vignettes réelles](https://github.com/jsboige/CoursIA/issues/27750),
servie par la PR [#31407](https://github.com/jsboige/CoursIA/pull/31407) (mergee le 2026-12-11).
Ce dossier répond aux réserves R1 (libellé) et R3 (date du registre) de la revue
NanoClaw sur cette tranche.

## Ce que les vignettes SONT — et ne sont pas

La vignette d'une carte du site Quarto est, par construction, **la première
figure `image/png` déjà présente dans les sorties committées** du carnet
(organisme `scripts/notebook_tools/prose/add_vignettes.py`). C'est la **première
figure committée du carnet** — **pas nécessairement une grille Sudoku**.

Mesure firsthand sur les 7 carnets servis par #31407 (la vignette est
byte-identique à la première figure du carnet, 7/7) :

| Carnet | Première figure (cellule qui la produit) | Nature de la figure |
| --- | --- | --- |
| `Sudoku-01-Backtracking-Python` | `plot_sudoku` — puzzle initial + solution | **grille 9×9** |
| `Sudoku-03-Genetic-Python` | `plot_convergence` — fitness « cellules » vs « permutations » | courbes de convergence |
| `Sudoku-11-Choco-Python` | `plot_sudoku_solution` — solution Choco | **grille 9×9** |
| `Sudoku-16-NeuralNetwork-Python` | `plot_history` — entraînement du réseau dense (MLP) | courbe d'entraînement |
| `Sudoku-18-Comparison-Python` | `plot_benchmark_bars` — médiane par solveur | barres de benchmark |
| `Sudoku-18b-Statistical-Comparison-Python` | part résolue par propagation / effort de recherche | barres statistiques |
| `Sudoku-20-CorpusAudit-Python` | part propagation / pire effort (corpus) | barres |

**Seules 2 des 7 vignettes sont des grilles** (01, 11). Les 5 autres sont des
courbes (convergence, entraînement) et des barres (benchmark, statistiques).
Dire « vignettes de grille » dans le titre d'une tranche Sudoku est donc
inexact pour 5/7 : la formulation exacte est « **première figure committée** du
carnet ».

## Témoin de carte Quarto rendue

Rendu local de la page listing `MyIA.AI.Notebooks/Sudoku/index.qmd`
(Quarto 1.11.9, `quarto render … --output-dir <scratch>`, sans exécution de
kernel). Capture de la grille « Track Python » : les cartes portent leur
vignette — et l'on y voit coexister une **grille** (Sudoku-01, Sudoku-11),
une **courbe de convergence** (Sudoku-03), une **courbe d'entraînement**
(Sudoku-16) et des **barres de benchmark** (Sudoku-18). C'est la preuve
visuelle que la vignette est la première figure du carnet, grille ou non.

![Carte Quarto rendue — grille « Track Python » du listing Sudoku, vignettes = première figure committée de chaque carnet](carte-quarto-rendue.png)

## Déplacement d'index de la citation arXiv (réserve R3)

L'insertion de la cellule `raw` de vignette en **index 0** a décalé d'un rang
les cellules suivantes des 7 carnets. La citation Cappart du carnet
`Sudoku-16` (registre `docs/reference/arxiv_attributions_registry.yaml`) passe
donc de `cell_index` **52 → 53**. Le champ `date` du registre porte la **date
d'attribution d'origine** (2026-08-24, passe #12838) ; le déplacement d'index
est documenté dans le champ `correction` de la même entrée, non dans `date`.

> L'ancrage stable des indices (ancrage par identifiant de cellule plutôt que
> par index absolu) est un suivi **indépendant** — il n'est pas conditionné à
> ce correctif et n'y est pas inclus.
