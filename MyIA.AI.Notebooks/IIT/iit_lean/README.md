# iit_lean — intégration par coupes, proxy relationnel (Phase 1)

Premier lake Lean de la série IIT : il formalise la moitié formelle de
l'objection Aaronson.

## Comment lire ce README — peut-on séparer les sorties ?

Coupez les variables d’un système booléen en deux groupes non vides. Observez toutes les sorties possibles, puis oubliez momentanément quels morceaux de gauche et de droite allaient ensemble. Si vous pouvez les recombiner librement sans inventer de sortie, l’image se factorise selon cette coupe. Une seule coupe de ce genre suffit pour déclarer le système décomposable au sens étudié ici.

Dans [l’introduction aux coupes](../IIT-07-Integration-Par-Coupes-Lean.ipynb), commencez par deux parties qui évoluent chacune de leur côté. Pour [la diffusion de parité](../IIT-08b-Parite-et-Broadcast-Lean.ipynb), toutes les composantes de la sortie reçoivent le même bit. Recombiner la moitié d’une sortie toute à zéro avec la moitié d’une sortie toute à un donne alors une sortie impossible. L’obstruction persiste quelle que soit la coupe.

## Ce que le lake formalise

Un **proxy relationnel de décomposition par coupe** — pas une version de Φ :

- un système déterministe à `n` éléments est une fonction d'états
  (`System n := State n → State n`, `State n := Fin n → Bool`) ;
- une **coupe** non triviale (`Cut n`) partage les éléments en deux côtés non vides ;
- une coupe est **indépendante** si tout couple de motifs réalisables séparément
  est réalisable ensemble (`cutIndep`) ;
- un système est **décomposable** s'il existe une coupe indépendante, **intégré** sinon.

La critique d'Aaronson (« construire un objet à intégration énorme et à
comportement trivial ») devient un **couple de théorèmes** :

| Théorème | Énoncé |
|---|---|
| `cutIndep_of_sides_independent` (+ alias `product_decomposable`) | un système dont les deux moitiés évoluent indépendamment est décomposable — témoin constructif (mélange des entrées) |
| `broadcast_integrated` | le système *broadcast-parité* est intégré pour **toute** coupe |
| `broadcast_two_cycle` (+ alias `broadcast_trivial_dynamics`) | toute orbite du broadcast atteint un point fixe en deux pas — comportement trivial |

**Grade honnête** : le proxy mesure la décomposition déterministe de l'image.
Il ne capture ni l'information effective sous perturbation, ni la partition
minimale au sens MIP, ni une valeur numérique de Φ (Phase 2 renvoyée). La
source de la critique est un billet de blog (2014), pas une publication : ce
lake **crée** l'objet formel, il n'en est pas une transcription.

## Approfondissements — deux propriétés du même système

Dans [le bilan formel](../IIT-09-Capstone-Integre-et-Trivial-Lean.ipynb), faites succéder au raisonnement sur toutes les sorties un calcul sur une seule trajectoire. Après la première diffusion, tous les bits sont égaux. La parité du mot obtenu dépend de sa longueur et de la valeur répétée. En deux pas au plus, la dynamique atteint un point fixe.

On a donc simultanément une impossibilité de factoriser l’image et une évolution très simple. L’exemple sépare une propriété de dépendance entre sorties d’une propriété temporelle. Pour discuter du Φ numérique de PyPhi, il faudrait encore spécifier la perturbation, les répertoires et la recherche de partition que ce modèle relationnel laisse de côté.

## Build

**Sans dépendance Mathlib** (patron `tegmark_muh_lean`) : core `Fin`, `Bool`,
`xor` et des témoins constructifs suffisent — le lake se construit en
secondes, sans `lake exe cache get`.

```bash
lake build   # WSL : leanprover/lean4:v4.33.0 (lean-toolchain)
```

## Convention i18n (#4980)

`IIT/Integration.lean` (docstrings FR) et `IIT/Integration_en.lean`
(namespace `IIT_en`, docstrings EN) forment une paire *sibling* pattern A :
byte-identiques hors docstrings, vérifiées par
`scripts/lean/check_i18n_siblings.py`.

## CI

Lake enregistré dans `scripts/lean/ci_lakes.json` (`sorry-baseline: "0"`,
`sorry-filter-mode: "real"`), déclenché par les filtres de chemins de
`.github/workflows/lean-ci-matrix.yml` — voir
[`LEAN_INVENTORY.md`](../LEAN_INVENTORY.md) pour l'inventaire des lakes de la série IIT.
