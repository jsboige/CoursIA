# `myia_nb` — l'aide partagée des carnets Rust

Crate locale, sans dépendance, qui porte ce que chaque carnet Rust du dépôt recopiait : l'affichage « à la Python » des valeurs, la mesure d'un temps d'exécution, les tableaux en HTML (module `table`), et le moteur MCTS (module `mcts`) que les carnets Rust de la série Search réécrivaient chacun de leur côté.

## Pourquoi une crate

Les carnets Rust comparent leurs sorties à celles de leur jumeau Python : `True`/`False`, `[1, 2, 3]`, `['a', 'b']`, `(1, 2)`. Ces fonctions d'affichage étaient recopiées dans chaque carnet, et les copies ont dérivé — la même fonction de booléen s'écrit avec deux types de retour différents selon le carnet, ce qui fait diverger la sortie visible d'un carnet à l'autre. Une version unique, versionnée et testée, remplace les copies.

La crate ne réduit pas le nombre de lignes de chaque carnet, et le `:dep` **coûte** un chargement par exécution (mesuré sur le carnet pilote : quelques secondes, body de la PR de livraison). Ce qu'elle supprime, c'est la dérive des copies — pas le temps de démarrage.

## Utilisation dans un carnet

Le `:dep` se pose **en tête du premier bloc de code**, une seule fois :

```rust
:dep myia_nb = { path = "../Config/rust/myia_nb" }
use myia_nb::py_bool;
```

**Le chemin est relatif au dossier du carnet**, pas à la racine du dépôt : le noyau résout un `path` de dépendance contre son répertoire de travail, qui est celui du carnet. Un carnet un niveau sous `MyIA.AI.Notebooks/` (comme `Sudoku/`) porte `../Config/rust/myia_nb`, deux niveaux `../../Config/rust/myia_nb`. Le chemin se calcule, il ne se recopie pas :

```bash
python scripts/notebook_tools/wire_myia_nb.py --apply <carnet>
```

Un `:dep` ajouté en cours de carnet recompile la session et efface les variables déjà saisies : il ne bouge pas de la tête (le validateur `check_rust_notebook_contract.py` le refuse).

## API

| Fonction | Sortie |
|---|---|
| `py_bool(b)` | `True` / `False`, en `&'static str` |
| `py_bool_string(b)` | même texte, en `String` |
| `py_bool_list(v)` | `[True, False]` |
| `py_list(v)` | `[1, 2, 3]` |
| `py_str_list(v)` | `['a', 'b']` (representation `repr`) |
| `py_tup(v)` | `(1, 2)`, `(1,)` pour un singleton, `()` pour le vide |
| `time_it(f)` | le résultat du calcul et sa `Duration` ; le calcul est exécuté **une fois** |
| `ms(d)` | `12.345 ms`, trois décimales |
| `table::html_table(entetes, lignes)` | une table HTML : en-têtes (`<th>`), lignes (`<td>`), colonnes numériques alignées à droite |
| `table::affiche_table(entetes, lignes)` | la même table, affichée par le protocole `text/html` d'evcxr (`EVCXR_BEGIN_CONTENT text/html`) |

**Les tableaux s'affichent en HTML.** Un carnet Rust qui imitait le `print(df.to_string())` de pandas recopiait un formateur de colonnes de largeur fixe, et sa mise en page ne ressemblait à celle d'aucun autre côté du triplet. `table::affiche_table` rend un vrai tableau dans Jupyter ; la conformité compare les nombres, pas la mise en page (`transform: text_spaces` côté registre).

## Modules de modélisation

Plusieurs carnets de la série ML-Cours tirent de cette crate leurs moteurs, portés depuis les implémentations de référence et couverts par les tests de la crate ; les jumeaux Rust qui recourent aussi à une crate externe (`linfa`, `smartcore`) le disent dans leur en-tête et prennent ici ce qu'elle fournit en plus (générateurs de données, standardisation, tirages).

| Module | Contenu |
|---|---|
| `skforest` | générateur MT19937, arbre CART et forêt aléatoire en `f32` (bootstrap et tirages de scikit-learn 1.8.0), `bootstrap_counts`, `stratified_shuffle_split`, `stratified_kfold` |
| `sklogit` | `expit`, standardisation (`Scaler`), régression logistique (`Logit`) optimisée par L-BFGS-B (recherche linéaire More–Thuente), `loss_gradient` |
| `isotonic` | régression isotonique : `pava`, `Isotonic::fit`, `Isotonic::predict` |
| `sha256` | `sha256_hex`, SHA-256 en Rust standard pour les empreintes d'exercice |
| `skdata` | `breast_cancer_05b`, jeu `data/breast_cancer_05b.csv` embarqué à la compilation ; `make_regression(n_samples, n_features, noise, bias, seed)`, qui régénère le jeu de `sklearn.datasets.make_regression` à une cible : caractéristiques identiques au bit, cibles identiques au bit à une variable et à `3e-14` près sur le jeu à deux variables du carnet 2.2 |
| `pyrandom` | le module `random` de CPython (MT19937 amorcé par `init_by_array`), pour rejouer les tirages seedés des carnets Python : `PyRandom` (`new`, `seed`, `random`, `uniform`, `getrandbits`, `randbelow`, `randint`, `choice`, `sample`, `choices`, `choices_weighted`, `shuffle`, `gauss`) ; pour la lignée NumPy (`np.random`), utiliser `skforest::Mt19937` ou `nprandom` : la même graine ne donne pas la même suite |
| `nprandom` | `numpy.random.default_rng` (PCG64 amorcé par `SeedSequence`), pour rejouer les tirages de NumPy moderne : `default_rng(graine)` rend un `NpRng` (`random`, `uniform`, `integers`, `standard_normal`, `normal`, `lognormal`, `standard_exponential`, `exponential`, `standard_gamma`, `gamma`, `dirichlet`, `choice`, `choice_p`, `choice_no_replace`, `choice_p_no_replace`, `shuffle`, `permutation`) ; `NpRng::from_entropy(&[a, b])` pour une graine en liste. Suites d'entiers et `random` identiques au bit. Non portés : `binomial`, `poisson`, `beta`, `multivariate_normal`, `dtype=np.float32` |
| `zlib` | `compress(donnees, niveau)`, le `zlib.compress` de Python **octet pour octet** aux niveaux 1 à 9 (`-1` vaut 6), pour les mesures de complexité par longueur compressée : un flux DEFLATE valide mais différent donnerait une autre longueur ; `decompress(flux)` et `adler32(donnees)`. Référence : zlib 1.3.1. Un Python lié à zlib-ng (`zlib.ZLIB_RUNTIME_VERSION` finit par `zlib-ng`, comme Python 3.14 sous Windows) rend d'autres longueurs, non reproduites. Non portés : le niveau 0, `compressobj`, les dictionnaires |
| `mcts` | Monte Carlo Tree Search partagé : trait de jeu à somme nulle (`JeuSommeNulle`, les six méthodes du jumeau Python, plus `afficher` fourni par défaut et redéfinissable par jeu), camp (`Joueur`, affiché `MAX` ou `MIN`), nœud UCB1 (`NoeudMcts`), moteur à quatre phases (`Mcts::nouveau`, `recherche`, `recherche_avec_visites`, `Stats`) et politique de rollout (`PolitiqueRollout`, `RolloutUniforme`) ; le module reste générique — aucun jeu de cours n'y est écrit en dur |

**Origine tierce.** `sklogit` porte la recherche linéaire L-BFGS-B de Zhu, Byrd, Nocedal et Morales (licence BSD ; dcsrch/dcstep de MINPACK-2, More et Thuente, Argonne National Laboratory) ; `skforest` et `sklogit` reproduisent les chemins numériques de scikit-learn 1.8.0 (licence BSD-3-Clause). `make_regression` reproduit la fonction du même nom de scikit-learn 1.8.0 et les tirages de la lignée `RandomState` de NumPy (tous deux sous licence BSD-3-Clause), pour que le jumeau Rust travaille le jeu que le carnet Python tire. `nprandom` porte les algorithmes et les tables de `numpy.random.Generator` (NumPy 2.4.4, licence BSD-3-Clause), ainsi que le générateur PCG64 et le mélange de graine de Melissa O'Neill (licence MIT). `zlib` porte `deflate.c` et `trees.c` de zlib 1.3.1, de Jean-loup Gailly et Mark Adler (licence zlib). Les en-têtes de fichier portent l'attribution complète.

**Jeu de données.** `data/breast_cancer_05b.csv` reprend le jeu breast_cancer du UCI ML Repository (id 17), deux mesures (`mean perimeter`, `mean fractal dimension`) et l'étiquette, dans l'ordre de `sklearn.datasets.load_breast_cancer()` : William Wolberg, Olvi Mangasarian, Nick Street (don 1995-10-31) ; Wolberg, Mangasarian, Street & Street (1993), DOI 10.24432/C5DW2B ; licence Creative Commons Attribution 4.0 International (CC BY 4.0). L'en-tête du fichier et la documentation de `skdata` portent la même attribution.

## Migrer une définition locale

| Définition locale | Remplacement |
|---|---|
| `fn py_bool(x: bool) -> &'static str { if x { "True" } else { "False" } }` | `use myia_nb::py_bool;` |
| même corps, `.to_string()` sur les deux branches, retour `String` | `use myia_nb::py_bool_string as py_bool;` — le nom appelé est conservé, aucun site d'appel ne bouge |

**Rien d'autre ne se migre à l'aveugle.** Les variantes de `py_list` / `py_tup` mesurées sur `main` diffèrent par le type d'argument et parfois par la sémantique (une fonction homonyme affiche un masque de bits : ce n'est pas un formateur de tranche). Le fixer les **signale** sans les toucher ; une adoption est un geste par carnet, relu.

## Construire et tester

```bash
cargo test --manifest-path MyIA.AI.Notebooks/Config/rust/myia_nb/Cargo.toml
```

Les tests de la caisse tournent en CI sur `myia-nb-tests.yml`.

Aucune dépendance, aucun réseau : la crate se construit avec la toolchain épinglée du pli 0. Le dossier `target/` et le fichier `Cargo.lock` sont ignorés : une bibliothèque sans dépendance ne publie pas de verrou, dont le format dépend de la version de `cargo` qui l'a produit.

## Lire les carnets par paires

La crate sert surtout les comparaisons entre un carnet Rust et son jumeau
Python : on y lit d'abord le verdict, puis on discute les temps et les
comptes. Séparez le texte imprimé, la valeur calculée et le temps de
calcul — chacun demande un contrôle différent.

| Expérience | Deux lectures | Ce qu'on y apprend |
|---|---|---|
| Sudoku et diagrammes de décision | [Rust](../../../Sudoku/Sudoku-14-BDD-Rust.ipynb) · [Python](../../../Sudoku/Sudoku-14-BDD-Python.ipynb) | Comparer d'abord le verdict sur une grille valide puis sur une grille invalide. Les sorties commises donnent `Résolu en 0.3 ms : True` en Rust et `Résolu en 3.1 ms : True` en Python : la grille est résolue des deux côtés, seule la durée varie. Un seul chronométrage par langage ne permet pas de classer les solveurs. |
| Contraintes SHACL | [Rust](../../../SymbolicAI/SemanticWeb/SW-08-SHACL-Rust.ipynb) · [Python](../../../SymbolicAI/SemanticWeb/SW-08-SHACL-Python.ipynb) | Retrouver la contrainte violée, puis la correction qui fait passer le verdict à `True` (« Conforme apres corrections : True » des deux côtés). Une autre contrainte peut encore échouer plus loin. |
| Extension d'une ontologie | [Rust](../../../SymbolicAI/SemanticWeb/SW-14-Coup-Ontologique-Rust.ipynb) · [Python](../../../SymbolicAI/SemanticWeb/SW-14-Coup-Ontologique-Python.ipynb) | L'état inféré passe de 32 à 43 triplets côté Rust et de 174 à 196 côté Python. Chercher quel fait nouveau chaque moteur déduit et quelles règles il applique avant de comparer les totaux : les deux moteurs ne portent pas le même ensemble de règles. |

## Référence

- [rust-porting-spec.md](../../../../docs/reference/rust-porting-spec.md) § « L'aide partagée ne se recopie pas » — la règle de `:dep` et de migration
- [kernels-runtime.md](../../../../docs/reference/kernels-runtime.md) § Rust — toolchain, exécution, timings, `:dep` en tête
- Pli 3 de l'Epic [Parité Rust #26510](https://github.com/jsboige/CoursIA/issues/26510) — organe 3 : [#27098](https://github.com/jsboige/CoursIA/issues/27098)
