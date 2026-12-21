# `myia_nb` — comparer les sorties des carnets Rust et Python

[↑ Séries du cours](../../../README.md) · [Exécuter un carnet Rust](../../../../docs/reference/kernels-runtime.md) · [Guide de portage](../../../../docs/reference/rust-porting-spec.md)

Le solveur de Sudoku termine par `Résolu en 0.3 ms : True` en Rust et `Résolu en 3.1 ms : True` en Python. Dans les deux sorties enregistrées, la grille est résolue. La durée varie. Si l’un des programmes écrivait `true`, une comparaison ligne à ligne signalerait encore une différence. Laquelle mérite une enquête ?

La bibliothèque locale `myia_nb` donne aux carnets Rust des conventions communes pour écrire un résultat et chronométrer un appel. **Séparez le texte imprimé, la valeur calculée et le temps de calcul.** Chacun demande un contrôle différent.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour un premier essai, [affichez un booléen](#afficher-un-premier-verdict). Pour comparer des exécutions, [lisez les carnets par paires](#lire-les-carnets-par-paires). Pour reprendre un carnet existant, [vérifiez les imports](#réutiliser-la-bibliothèque-dans-un-autre-carnet) avant toute modification.

## Afficher un premier verdict

Dans un noyau Rust `evcxr` ouvert depuis le dossier [Sudoku](../../../Sudoku/README.md), placez la dépendance une seule fois en tête du premier bloc de code. Un ajout tardif peut provoquer une recompilation et la perte des variables de la session.

```rust
:dep myia_nb = { path = "../Config/rust/myia_nb" }
use myia_nb::py_bool;
let valide = 2 + 2 == 4;
println!("{} / {}", valide, py_bool(valide));
```

On lit `true / True`. Le test a eu lieu une seule fois. La première écriture utilise l’affichage de Rust, la seconde emprunte une chaîne statique à la bibliothèque. Le chemin part du répertoire de travail du noyau. Depuis `SymbolicAI/SemanticWeb`, il faut remonter de deux niveaux avec `../../Config/rust/myia_nb`.

## Lire les carnets par paires

| Expérience | Deux lectures | Ce qu'on y apprend |
|---|---|---|
| Sudoku et diagrammes de décision | [Rust](../../../Sudoku/Sudoku-14-BDD-Rust.ipynb) · [Python](../../../Sudoku/Sudoku-14-BDD-Python.ipynb) | Comparer d’abord le verdict sur une grille valide puis sur une grille invalide. Un seul chronométrage par langage ne permet pas de classer les solveurs. |
| Contraintes SHACL | [Rust](../../../SymbolicAI/SemanticWeb/SW-08-SHACL-Rust.ipynb) · [Python](../../../SymbolicAI/SemanticWeb/SW-08-SHACL-Python.ipynb) | Retrouver la contrainte violée, puis la correction qui fait passer le verdict à `True`. Une autre contrainte peut encore échouer plus loin. |
| Extension d’une ontologie | [Rust](../../../SymbolicAI/SemanticWeb/SW-14-Coup-Ontologique-Rust.ipynb) · [Python](../../../SymbolicAI/SemanticWeb/SW-14-Coup-Ontologique-Python.ipynb) | L’état inféré passe de 32 à 43 triplets côté Rust et de 174 à 196 côté Python. Chercher quel fait nouveau chaque moteur déduit et quelles règles il applique avant de comparer les totaux. |

## Approfondissements — Licence et Master

### Choisir une représentation

Les trois carnets emploient surtout `py_bool`. Les [fonctions et leurs tests](src/lib.rs) précisent ce qui se passe pour les autres types.

| Besoin | Fonction | Point de vigilance |
|---|---|---|
| Afficher un booléen ou en garder une copie | `py_bool`, `py_bool_string` | La première renvoie `&'static str`, la seconde une `String`. Pour une tranche, `py_bool_list` donne `[True, False]`. |
| Conserver les guillemets des chaînes | `py_str`, `py_str_list` | Les apostrophes, tabulations et retours à la ligne comptent quand on compare les sorties. |
| Afficher une liste ou un tuple | `py_list`, `py_tup` | Le tuple à un élément conserve sa virgule, comme `(1,)`. Les éléments suivent `Display` de Rust. Un flottant comme `2.0` peut s’écrire `2`. |
| Mesurer un appel | `time_it`, `ms` | `time_it` appelle une fois la fonction et rend le résultat avec sa durée. `ms` écrit cette durée en millisecondes avec trois décimales. |

Pour mesurer le solveur seul, préparez la grille avant l’appel à `time_it`. Pour mesurer un démarrage complet, incluez aussi le chargement du noyau et de ses dépendances. Ces deux expériences répondent à des questions différentes.

### Réutiliser la bibliothèque dans un autre carnet

Depuis la racine du dépôt, ces commandes testent la [bibliothèque sans dépendance](Cargo.toml), puis examinent le carnet pilote.

```bash
cargo test --offline --manifest-path MyIA.AI.Notebooks/Config/rust/myia_nb/Cargo.toml
python scripts/notebook_tools/wire_myia_nb.py --check MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-Rust.ipynb
python scripts/notebook_tools/check_rust_notebook_contract.py MyIA.AI.Notebooks/Sudoku/Sudoku-14-BDD-Rust.ipynb
```

Le [script de raccordement](../../../../scripts/notebook_tools/wire_myia_nb.py) calcule le chemin et reconnaît deux définitions locales de `py_bool`. Avec `--apply`, il modifie le carnet et peut importer `py_bool_string as py_bool` pour préserver le type du résultat. Relisez les autres fonctions signalées. Un `py_list` local peut très bien décoder un masque de bits.

Le [validateur](../../../../scripts/notebook_tools/check_rust_notebook_contract.py) examine la position des dépendances, certaines macros d’arrêt et les compteurs d’exécution. Pour vérifier le calcul, redémarrez ensuite le noyau, rejouez le carnet dans l’ordre et confrontez ses résultats à ceux du jumeau Python.
