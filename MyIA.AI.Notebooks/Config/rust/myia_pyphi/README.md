# `myia_pyphi` — PyPhi 1.2.0 en Rust, pour les carnets

Les carnets de la série IIT mesurent l'information intégrée Φ avec la bibliothèque Python [PyPhi](https://github.com/wmayner/pyphi) (théorie de l'information intégrée, version 3.0). Cette crate refait le même calcul en Rust, sans dépendance. Un jumeau Rust l'appelle au lieu de réécrire le moteur dans ses cellules.

## Utilisation dans un carnet

```rust
:dep myia_pyphi = { path = "../../Config/rust/myia_pyphi" }
use myia_pyphi::{emergence, examples, phi, Network, Subsystem};

let net = examples::macro_network();
println!("{:.4}", phi(&Subsystem::whole(&net, &[0, 0, 0, 0]))); // 0.1139
```

Le `:dep` se pose en tête du premier bloc de code. Le chemin est relatif au dossier du carnet :

| Dossier du carnet | Chemin |
|---|---|
| `MyIA.AI.Notebooks/IIT/` | `../Config/rust/myia_pyphi` |
| `MyIA.AI.Notebooks/IIT/ICT-Series/` | `../../Config/rust/myia_pyphi` |
| `MyIA.AI.Notebooks/IIT/ICT-Series/<sous-dossier>/` | `../../../Config/rust/myia_pyphi` |

La TPM se donne « état par nœud » ; le nœud `i` est le bit `i` du numéro de ligne, comme dans PyPhi.

| PyPhi | Ici |
|---|---|
| `pyphi.Network(tpm, cm)` | `Network::new(tpm, cm)` ; `Network::fully_connected(tpm)` sans matrice ; `Network::from_state_by_state(sbs, cm)` |
| `pyphi.Subsystem(net, state, nodes)` | `Subsystem::new(&net, &state, &nodes)` ; `Subsystem::whole(&net, &state)` pour le réseau entier |
| `pyphi.compute.phi(sub)` | `phi(&sub)` |
| `pyphi.compute.ces(sub)` | `ces(&sub)` : mécanisme, φ, cause et effet de chaque concept |
| `pyphi.compute.complexes`, `major_complex` | `complexes(&net, &state)`, `major_complex(&net, &state)` |
| `sub.cause_repertoire(m, p)`, `sub.effect_repertoire(m, p)` | mêmes noms, état du premier nœud en poids faible |
| `pyphi.macro.emergence(net, state)` | `emergence(&net, &state)` : `phi`, `micro_phi`, `emergence()`, `coarse_grain` |
| `pyphi.macro.phi_by_grain(net, state)` | `phi_by_grain(&net, &state)` |
| `pyphi.macro.effective_info(net)` | `effective_info(&net)` |
| `coarse_grain.partition` affiché | `coarse_grain.py_partition()`, par exemple `((0, 1), (2, 3))` |
| `pyphi.examples.xor_network()`, `basic_network()`, `macro_network()` | `examples::…` |

Un état hors d'atteinte ne lève pas d'erreur, comme avec `pyphi.config.VALIDATE_SUBSYSTEM_STATES = False`, réglage des carnets ; `sub.reachable()` répond à la question.

**Non porté** : `pyphi.actual`, les boîtes noires et les échelles de temps de `pyphi.macro`, les partitions `TRI` et `ALL`, l'agrégation au-delà de cinq nœuds.

## Exactitude

Comparaison du 29/12/2026 avec PyPhi 1.2.0, sur 552 réseaux tirés au hasard (un à quatre nœuds, probabilités 0/1 ou réelles) :

| Grandeur | Comparées | Écarts |
|---|---|---|
| Φ d'un sous-système | 552 | 0 |
| Concepts (mécanisme, φ, cause, effet) | 2 138 | 0 |
| Complexes et complexe majeur, par réseau | 552 | 0 |
| Émergence : Φ macro, Φ micro, partition | 115 | 0 |
| Φ par agrégation (`phi_by_grain`) | 2 602 | 1, d'un millionième (0,011622 au lieu de 0,011623) |

Au-delà de quatre nœuds, rien n'est mesuré. Pour refaire la comparaison (environnement Python avec `pyphi==1.2.0`) :

```bash
python tools/pyphi_reference.py 11 120 25 reference.txt   # graine, réseaux, dont émergence, sortie
cargo run --release --offline --example compare_pyphi -- reference.txt
```

Trois règles de PyPhi décident du dernier chiffre, et un moteur réécrit de mémoire les manque :

- NumPy additionne dans l'ordre de la mémoire, par blocs ; le dernier bit d'un répertoire en dépend, et PyPhi compare les répertoires à l'égalité stricte pour savoir si un concept a changé ;
- un sous-système coupé hérite des causes et des effets que la coupe ne touche pas ;
- la distance d'une cause s'arrondit comme un nombre Python, celle d'un effet comme un nombre NumPy.

`cargo test --offline`, lancé en CI, rejoue sans Python les 40 premiers réseaux de cette comparaison ([tests/reference.txt](tests/reference.txt), graine 11), les sorties des carnets ICT-02 et ICT-04, les concepts de `basic_network` et deux réseaux où le dernier bit change le résultat. Les autres réseaux ont été comparés une fois, à la main. L'écart du tableau est compté à part : tout autre écart fait échouer l'essai et l'exemple.

## Licence

PyPhi est distribué sous GPL version 3 ou ultérieure (© 2014-2019 William GP Mayner). Cette crate en est un portage : elle est sous **GPL-3.0-or-later** ([LICENSE](LICENSE)), à la différence du reste du dépôt, qui est sous MIT. C'est pourquoi elle n'est pas un module de [`myia_nb`](../myia_nb/README.md).

À citer : Mayner W.G.P., Marshall W., Albantakis L., Findlay G., Marchman R., Tononi G. (2018), *PyPhi: A toolbox for integrated information theory*, PLOS Computational Biology 14(7) : e1006343.
