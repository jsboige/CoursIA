# GALOIS — le problème inverse de Galois, M₂₃ refermé

Sous-série de la série [Lean](../README.md) — **îlot à une entrée** de la gradation #17545 (décision du 24/09, note de conception c.6408913452) : le problème inverse de Galois descend ici avec son lac [`galois_lean`](galois_lean/README.md). Pas de capstone dédié (décision du 11/10 : le capstone reste MIMO-only) — l'îlot se réduit à un carnet d'accès (GALOIS-00) et à son capstone GALOIS-01 — un jumeau Python et son compagnon natif Lean — et à son lac, le lac y est exposé en entier (sections 3-4 et annexes A-B du carnet Python).

L'ancien identifiant de série (`Lean-22` → `GALOIS-01`) est consigné dans `docs/reference/rename-ledger.tsv`.

**Escalier depuis la série principale** : l'entrée se fait depuis [MIMO-04 — Capstone](../MIMO/MIMO-04-Capstone-Digestion-Python.ipynb), sortie de la sous-série MIMO ; l'îlot se referme sur GALOIS-01 et le parcours principal reprend à [Lean-23 (ERC-20)](../VERIF/VERIF-02-ERC20-Invariant-Companion.ipynb).

| Carnet | Contenu | Durée |
|---|---|---|
| [GALOIS-00-Groupe-M23-Design-Witt-Python](GALOIS-00-Groupe-M23-Design-Witt-Python.ipynb) | **L'escalier d'accès** au capstone — le socle que GALOIS-01 suppose, **calculé** et non affirmé : M₂₃ comme groupe de permutations (ordre 10 200 960 par la chaîne de stabilisateurs 23·22·21·20·16·3 et Schreier-Sims, stabilisateur de point M₂₂, simplicité), le design de Witt S(4,7,23) (253 heptades, structure de t-design, deux couches 77/176), les 6 certificats de fidélité au lac `galois_lean` ; 3 exercices | 30 min |
| [GALOIS-01-Probleme-Inverse-M23-Python](GALOIS-01-Probleme-Inverse-M23-Python.ipynb) | Le problème inverse de Galois refermé (arXiv:2608.08538, 9 août 2026) : M₂₃ prouvé simple d'ordre 10 200 960 **à l'écran** (`card_M23`/`simple_M23` exécutés, `#print axioms` = liste blanche), design de Witt S(4,7,23) vérifié des deux côtés (253 heptades), polynôme f₁ de degré 23 manipulé pour de vrai (empreinte, irréductibilité, discriminant 383 chiffres, Frobenius mod p) — les deux énoncés distingués : prouvé vs cité | 45 min |
| [GALOIS-01-Probleme-Inverse-M23-Lean](GALOIS-01-Probleme-Inverse-M23-Lean.ipynb) | Compagnon **natif** du carnet Python : le lake `galois_lean` y est importé dans un kernel Lean 4 (`lean4-wsl`) et chaque énoncé est interrogé par `#check`, `#print axioms` et `#eval` — ordre et simplicité de M₂₃ audités, 253 heptades du design de Witt, complétion adique et exemples résolus joués nativement, tour de ramification inférieure, trois exercices à dé-commenter | même parcours que le jumeau Python |

**Prérequis d'entrée** : Python 3 (NumPy, sympy). Le lac `galois_lean` est résolu par `find_lean_project` — le lac est frère du carnet dans l'îlot, aucune configuration manuelle. Le compagnon natif s'exécute sous le noyau `lean4-wsl` (Lean 4 dans WSL) et demande que ce lac soit construit au préalable.

**Statut du lac** : `galois_lean` est **sorry-free** (mode `real` : 0 `sorry` tactique, 0 `native_decide`, 0 `axiom` déclaré) — preuve M₂₃ *vendored* Apache-2.0 depuis [`KitaKen1/finite-simple-groups-lean`](https://github.com/KitaKen1/finite-simple-groups-lean), axiomes `{propext, Classical.choice, Quot.sound}` (whitelist §B), gardé par le job `galois_lean` de la matrice `lean-ci-matrix.yml` (wrapper `lean-galois.yml` supprimé, #23011). Détail : [`galois_lean/README.md`](galois_lean/README.md).
