# Gabarit de spécification de portage Rust — un seul format, deux producteurs

> REFERENCE — vivante — dernière révision 2026-12-25 (forme C# amendée par [#34786](https://github.com/jsboige/CoursIA/issues/34786) : voir [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md))
>
> **Provenance** : [Epic #26510](https://github.com/jsboige/CoursIA/issues/26510) (Parité Rust), **Pli 3** [#27098](https://github.com/jsboige/CoursIA/issues/27098), points 3 (« la crate pédagogique partagée ») et 4 (« le gabarit de spécification de portage »). Le pli 1 a livré la table de correspondance : [rust-ecosystem-map.md](rust-ecosystem-map.md). Le pli 0 a livré la chaîne d'outils : [kernels-runtime.md § Rust](kernels-runtime.md#rust-notebooks-rust-via-evcxr).

## 1. Ce que ce gabarit établit

Une **page de spécification par carnet** : un carnet Rust ne s'écrit pas avant que sa page soit remplie. La page décrit ce que le portage doit produire, à partir de quelles crates, avec quelles tolérances, et dans quel temps — de sorte qu'un agent simple puisse implémenter le carnet depuis la page seule, et qu'un vérificateur puisse décider si le carnet livré est conforme à la page.

**Un seul format, deux producteurs.** Le harnais `nb_coder` produit déjà des pages de spécification pour la parité Python/C# (la vague du 17/11 : [#27103](https://github.com/jsboige/CoursIA/issues/27103), [#27112](https://github.com/jsboige/CoursIA/issues/27112), …). Le portage Rust produit les siennes. **Les deux remplissent la même forme** — un gabarit ne se fork pas : une divergence de forme se justifie dans la page elle-même, elle ne se crée pas en silence.

### Les deux implémentations existantes — la lecture croisée par défaut

**À l'avenir, les ports bénéficient des 2 implémentations existantes.** Règle permanente, arbitrée par le user le 2026-11-27 (voie `myia-ai-01:vllm`). Quand un carnet existe en Python **et** en C#, la page se remplit en lisant **les deux** : le premier port a déjà fait le travail d'adaptation — choix de bibliothèque, écarts d'API, valeurs de référence — et un portage Rust qui l'ignore repaie ce travail pour le refaire autrement.

Lire une seule implémentation est une **exception**, jamais un défaut : elle se justifie par l'**absence mesurée** de l'autre, pas par une supposition, et la page porte la mesure.

| Situation | Ce que la page de spécification fait |
|---|---|
| Les deux jumeaux existent | les **deux** chemins sont cités dans `Objet`, et les **écarts** entre eux sont nommés — le registre de parité les porte déjà dans `known_differences` de `scripts/notebook_tools/twin_pairs.d/` (une entrée par paire, `python:` + `csharp:` ; un triplet ajoute `rust:`) |
| Le jumeau C# est absent | la ligne `jumeau C# : aucun` **cite la mesure qui l'établit** et son motif : le glob du dépôt qui ne rend aucun `-CSharp.ipynb` pour la série (ou l'absence d'entrée `csharp:` correspondante dans `twin_pairs.d/`), puis la raison — série hors marathon C# |
| Le jumeau Python est absent | de même : le Rust ne se déclare pas jumeau d'une implémentation qu'on n'a pas localisée |

Une ligne `jumeau C# : aucun` sans mesure est une **supposition déguisée** : elle ne vaut pas la référence qu'elle prétend remplacer. La forme attendue existe déjà dans les entrées de `scripts/notebook_tools/rust_conformance.d/` — par exemple « aucun fichier `GameTheory-21-*-CSharp.ipynb` ; consigne spec #27965 : jumeau C# aucun » (`gametheory-21-capstone-choix-social.yaml`) : le constat nomme le glob, puis le motif.

La forme de référence est donc **celle des specs C# en production**, lue sur `#27103`, amendée pour la ligne « Bibliothèques NuGet » par [#34786](https://github.com/jsboige/CoursIA/issues/34786) :

| Section de la spec C# | Ce qu'elle porte |
|---|---|
| En-tête + parents | `Grain:`, `Parent :`, `Voir` |
| **Objet** | source, cible, noyau canonique, périmètre |
| **Cellules à porter** | tableau `index source` / `première ligne verbatim` / `équivalent attendu` |
| **Attendus testables** | valeurs, verdicts, propriétés vérifiables |
| **Bibliothèques NuGet** | paquet NuGet, version **épinglée**, licence, verdict natif/pont/brut, précédent de série ; cible lue dans [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md) |
| **Notes spécifiques** | désalignements assumés, séries voisines |
| **Interdits** | ce qui est interdit dans le carnet produit |
| **Livraison** | forme de la PR, attestations, citations exigées |

**La forme C# n'a plus de défaut « BCL seule, aucun NuGet »** ([#34786](https://github.com/jsboige/CoursIA/issues/34786)) : une bibliothèque Python qui a un équivalent .NET reconnu se porte avec le **paquet NuGet qualifié** de [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md) (section « Bibliothèques NuGet » de la page, ligne de la table de correspondance, verdict « candidat, non qualifié » tant que la preuve exécutée manque). La BCL seule est réservée aux gestes **« from scratch »**, sous la forme d'une **accrétion** distincte du jumeau standard — la forme est écrite une seule fois dans [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md), section « Accrétion from scratch ». Une page C# qui écrit « sans équivalent BCL — réimplémentation fidèle » sur une bibliothèque de la table se corrige avant de partir au codeur.

## 2. Les dix sections, et ce que la version Rust y ajoute

| # | Section | Ce qu'elle porte | Ce que la version Rust ajoute | Source de vérité |
|---|---|---|---|---|
| 1 | En-tête | `Grain:`, `Parent :`, `Voir` | le lot d'origine (`#27129`…) et la page de spec | l'Epic #26510, ses plis et lots |
| 2 | Objet | source, cible, noyau, périmètre | les **deux** implémentations existantes citées (ou `jumeau C# : aucun` **mesuré**), noyau canonique `rust` (evcxr), suffixe `-Rust`, `rust-wsl` **jamais commité** | [kernels-runtime.md](kernels-runtime.md#rust-notebooks-rust-via-evcxr) · §1 du présent gabarit |
| 3 | Plan des cellules | tableau index / verbatim / équivalent | l'équivalent est **Rust** ; chaque cellule est **autonome** (les fonctions ne persistent pas d'une cellule à l suivante) | kernels-runtime.md, § « Deux pièges de persistance mesurés » |
| 4 | Exercices | ≥ 3 exercices, stubs C.1 | les stubs Rust ne lèvent pas d'erreur ; la valeur neutre est explicite | CLAUDE.md §C.1 |
| 5 | Attendus testables | valeurs et verdicts | **une tolérance par cellule numérique** (absolue ou relative) | registre `scripts/notebook_tools/rust_conformance.d/` (point 2 du pli) |
| 6 | Crates cibles | paquet NuGet, version **épinglée**, licence, verdict natif/pont/brut, précédent de série ; cible lue dans [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md) (jamais « BCL seule » par défaut) | crate, version **épinglée**, licence, feature, verdict natif/pont/brut ; `:dep` en **tête** de carnet | carte d'écosystème ([Rust](rust-ecosystem-map.md) · [.NET](dotnet-ecosystem-map.md)) + crates.io/docs.rs ou NuGet au jour de la spec |
| 6 bis | Amorce du spécifieur | les 2 ou 3 déclarations et lignes clés qui ouvrent l'usage du paquet ou du pont, en C# : `#r "nuget: <Paquet>, <version épinglée>"` en **tête**, types centraux, premier appel ; le spécifieur l'**exécute une fois sous le noyau `.net-csharp`** avant de confier la page, sortie observée citée | les 2 ou 3 déclarations et lignes clés qui ouvrent l'usage de la crate ou du pont : `:dep` épinglés, types centraux, premier appel. Le spécifieur les compile et les **exécute une fois sous evcxr** avant de confier la page ; la sortie observée et les pages de documentation d'API utiles sont citées | qualification des bibliothèques ([#32250](https://github.com/jsboige/CoursIA/issues/32250) en Rust, [#34786](https://github.com/jsboige/CoursIA/issues/34786) en C#) + l'exécution du spécifieur |
| 7 | Écueils de traduction | (absent de la spec C# : même écosystème) | emprunts et durées de vie, absence de surcharge d'opérateurs, aléatoire **graine par graine**, `ndarray` ≠ `numpy`, cellule autonome | retour d'expérience cité par l'Epic (#26510) |
| 8 | Temps attendus | (porté par `metadata.papermill.duration`) | le carnet Rust **n'a pas** de traducteur papermill : les durées viennent du bloc committé, jamais d'une mesure murale ; timeout : **15 ×** le temps attendu en cache cargo chaud, **300 s au plus** (cette marge couvre aussi le premier run, cache froid) | [kernels-runtime.md](kernels-runtime.md#timings--timeouts) |
| 9 | Interdits + Livraison | interdits, forme de PR | s'ajoutent : pas de `:dep` ailleurs qu'en tête, pas de pont Python (`pyo3`) sans verdict écrit, pas de sortie fabriquée, CI = **validation structurelle seule**, exécution réelle locale obligatoire | pli 0 (décisions écrites) |

## 3. Le gabarit — à copier dans le corps d'une issue de spec

```markdown
Grain: portage-rust/<série> -- lane <machine:workspace>

Parent : #<lot d'origine>      (ex. #27129)
Voir : #<page de spec du carnet jumeau> , #27098 , #26510

## Objet

- Source : `<chemin du carnet Python>` (<n> cellules, <n> code, exécution complète sur `<python3>`)
- Implémentations lues : `<chemin Python>` **et** `<chemin C#>` ; écarts entre les deux nommés
  (repris de `known_differences` du registre `twin_pairs.d/`, ou « aucun écart déclaré »)
  — **ou** : `jumeau C# : aucun` — mesuré par `<glob qui ne rend rien>` / `<aucune entrée csharp: pour la série>`,
  motif `<série hors marathon C#>`
- Cible : `<chemin du carnet Rust>` (à créer) — suffixe `-Rust`, kernelspec canonique `rust` (evcxr)
- Noyau : `rust` — `:dep` **en tête de carnet**, une seule fois ; aucun `:dep` plus bas
  (un `:dep` tardif recompile tout et efface les variables typées)
- Périmètre : le carnet entier est porté (markdown adapté, même fil pédagogique, interprétations conservées)
- Cellules autonomes : chaque cellule code se suffit à elle-même (les fonctions ne persistent pas
  d'une cellule à la suivante sous evcxr) ; un type opaque en top-level est enclosed dans un bloc `{ ... }`

## Plan des cellules

Le tableau couvre les cellules CODE (index = position dans le carnet source, toutes cellules confondues).

| Index (source) | Première ligne (verbatim) | Équivalent Rust attendu |
|---|---|---|
| 1 | `<ligne source>` | `<crate + API + rôle>` |
| n | `# Exercice 1 -- <sujet>` | Exercice 1 à compléter : stub C.1, valeur neutre explicite |

## Exercices

- <n> exercices, dont <n> corrigés ; mêmes sujets que la source, adaptés au langage
- Verdict attendu cité dans la sortie de la source (le corrigé s'appuie sur la source, il ne la réinvente pas)

## Attendus testables

- <verdict ou valeur> — <précision> — seule combinaison possible : <raison>
- Les instances (données) sont celles du carnet source, reprises telles quelles

## Tolérances (une par cellule numérique)

| Cellule (source) | Grandeur comparée | Tolérance | Comparé à |
|---|---|---|---|
| <index> | <grandeur> | <absolue ou relative> | sortie Python <nom de la cellule> |

Une cellule sans tolérance est une cellule **non comparable** : elle ne figure pas dans le registre
de conformité différentielle (`scripts/notebook_tools/rust_conformance.d/<slug>.yaml`).

## Crates cibles

- `<crate>` `<version épinglée>` — licence `<MIT/Apache-2.0/…>` — feature `<…>` — verdict `<natif/pont/brut>`
- Précédent de série : <autre carnet qui l'utilise, ou « aucun »>
- `:dep` de tête : `:dep <crate> = "<version>"` (+ `:dep <crate> = { version = "…", features = [...] }` si feature)
- **Si le crate lie un moteur natif** (`cp_sat` → OR-Tools) : le prérequis système se **mesure
  avant** d'écrire la page (en-têtes + bibliothèques du moteur, `protoc` si les bindings sont
  générés, `libprotobuf` au link), et la page nomme **l'hôte d'exécution** et les variables
  d'environnement. Recette mesurée le 2026-11-21 sur `cp_sat` 0.4.1 :
  - **hôte** : OR-Tools ne publie **aucun binaire C++ pour Windows** (v9.2 → v9.15 ; le wheel
    Python Windows ne livre que des DLL, sans en-têtes ni `.lib` d'import) → exécution sous
    **WSL**, archive Linux officielle (`or-tools_amd64_ubuntu-22.04_cpp_v9.15.6755.tar.gz`)
    dans `/opt/ortools` ;
  - **variables** : `ORTOOLS_PREFIX=/opt/ortools` — **au pluriel**, c'est le nom que lit le
    `build.rs` du crate (le commentaire de `lib.rs` écrit `ORTOOL_PREFIX` et est **erroné**) —
    puis `RUSTFLAGS='-Clink-arg=-lprotobuf'` ;
  - **noyau** : `evcxr_jupyter` n'est **pas sur PyPI** (404 sur six noms candidats) ; il
    s'installe depuis crates.io, à la version épinglée dans
    [kernels-runtime.md](kernels-runtime.md#rust-notebooks-rust-via-evcxr)
    (`cargo install --locked evcxr_jupyter`). `cargo install evcxr` n'installe que `testing_runtime` : il n'y a pas de
    binaire `evcxr` à invoquer. `evcxr_jupyter` **écrase le kernelspec `rust`** à chaque
    démarrage : l'environnement est à réappliquer après chaque démarrage ;
  - **sortie parasite** : evcxr évalue la valeur de la dernière expression — une cellule code
    enveloppée dans `{ … }` produit un `execute_result "()"` ; un `;` final après l'accolade
    le supprime.

## Amorce du spécifieur

Écrite et exécutée une fois sous evcxr par le spécifieur, **avant** que la page parte au codeur.

- `:dep` de tête, épinglés : <les lignes exactes>
- Types centraux : <2 ou 3 déclarations (struct, enum, alias de type) avec leur signature>
- Premier appel : <la ou les lignes qui ouvrent l'usage de la crate ou du pont> — sortie observée : <sortie>
- Documentation d'API : <pages docs.rs ou du dépôt amont utiles au codeur>
- Pont, si le verdict est « pont » : <pont, sens de l'appel, sortie du re-test dans evcxr>

Les champs `:dep` et pont s'écrivent « sans objet » quand le carnet n'en a pas besoin : bibliothèque standard seule (`std`), ou réécriture sans dépendance décidée à la qualification. L'amorce garde alors ses types centraux et son premier appel, exécutés de la même façon.

## Écueils de traduction

- <emprunts / durées de vie> — <ce que cela change dans le plan des cellules>
- <absence de surcharge d'opérateurs> — <contournement choisi, et son coût>
- <aléatoire> — <graine, et pourquoi la graine est portée de la source>
- <numpy → ndarray> — <ce qui change dans les sorties>

## Temps attendus

- Bloc source : <durée mesurée dans `metadata.papermill.duration` du bloc committé>
- Cible : <durée attendue> — timeout d'exécution : **15 ×** la durée attendue en cache cargo chaud, **300 s au plus** (cette marge couvre aussi le premier run, cache froid)
- Le carnet Rust n'a pas de traducteur papermill : aucune valeur de passage n'est injectée

## Interdits

- `panic!` / `unimplemented!()` / `todo!()` / `unreachable!()` à la place d'une valeur : INTERDIT partout, cellules de cours comme exercices
- Stub vide ou affichage de substitution à la place d'une implémentation des cellules de cours
- Sortie fabriquée ou hand-editée : chaque cellule code est exécutée sous le kernelspec `rust`, sorties réelles committées (C.2)
- Carnet committé sans exécution complète ; aucun `execution_count` null
- `:dep` hors de la tête de carnet ; pont `pyo3` sans verdict écrit dans la page
- Aucun appel réseau, aucune clé d'API. Aucune **dépendance du carnet à un GPU** : le carnet se valide
  sur CPU sur tout siège doté de la toolchain ; l'exécution GPU est **complémentaire** (voir « Livraison »)

## Livraison

- PR par lot, une série par PR, dans la limite de taille d'une PR du dépôt (attestations comprises)
- Enregistrer le triplet dans `scripts/notebook_tools/twin_pairs.d/` (côté `rust:`) avec audit réel,
  jamais une réattestation aveugle ; déclarer la tolérance dans `scripts/notebook_tools/rust_conformance.d/`
- Citer les durées des blocs committés dans le body de PR, jamais une durée murale locale
- CI = validation structurelle seule ; l'exécution réelle est **locale** (règle F), sur le siège
  qui a la toolchain Rust épinglée
- **Exécution GPU complémentaire.** Le rédacteur livre les sorties CPU. Une **lane autorisée par la
  carte device** du ledger ([gpu-reservation.md § Cartes device mesurées](../coordination/gpu-reservation.md#cartes-device-mesurées))
  ré-exécute le même carnet sur
  GPU, joint la parité CPU↔GPU à la PR et pose sa ligne `[OBS]` au ledger `gpu-reservation`
  (`held` **publié avant** le lancement, `released` après). Une lane sans GPU ne s'exempte pas de
  cette étape : elle la **confie** par le ledger.
  Champ d'application : tout carnet dont la source s'exécute sur GPU ou utilise `torch`. Hors champ :
  les carnets « Rust std » et les carnets sklearn sans noyau GPU.
- **Si le crate lie le solveur Z3** (`z3`) : la feature à déclarer dépend du toolchain de l'hôte —
  elle se choisit avant d'écrire la page (§ 3 ter)
```

## 3 bis. L'aide partagée ne se recopie pas — la crate `myia_nb`

Les carnets Rust affichent leurs résultats comme le ferait Python (`True`/`False`, `[1, 2, 3]`, `['a', 'b']`, `(1, 2)`) et mesurent leurs durées. Ces deux gestes étaient recopiés dans chaque carnet, et les copies ont dérivé : la même fonction d'affichage de booléen s'écrit avec deux types de retour différents selon le carnet, ce qui fait diverger la sortie visible d'un carnet à l'autre.

La crate [`MyIA.AI.Notebooks/Config/rust/myia_nb/`](../../MyIA.AI.Notebooks/Config/rust/myia_nb/README.md) porte cette aide une seule fois, versionnée et testée. Elle vit dans le dossier de support partagé des carnets, `Config/`, aux côtés des aides C# `Utils.cs` / `SkiaUtils.cs` / `PythonNetLoader.cs` : un dossier de support ne crée pas de premier niveau dans l'arbre des carnets et ne demande donc pas le GO écrit de #27092. Elle n'a aucune dépendance : elle se construit avec la toolchain épinglée du pli 0, sans réseau.

| Fonction | Sortie |
|---|---|
| `py_bool(b)` | `True` / `False`, en `&'static str` |
| `py_bool_string(b)` | même texte, en `String` |
| `py_bool_list(v)` | `[True, False]` |
| `py_list(v)` | `[1, 2, 3]` |
| `py_str_list(v)` | `['a', 'b']` |
| `py_tup(v)` | `(1, 2)`, `(1,)` pour un singleton, `()` pour le vide |
| `time_it(f)` | le résultat du calcul et sa `Duration` ; le calcul est exécuté une fois |
| `ms(d)` | trois décimales, format fixe d'un carnet à l'autre |

**Règle pour un carnet neuf** : il ne redéfinit aucune de ces fonctions. Il importe celle dont il a besoin, et une variante dont la sortie diffère est un **écart assumé**, écrit dans la page de spec (§ Tolérances), pas une copie locale de plus.

### Le `:dep`, et la profondeur du chemin

```rust
:dep myia_nb = { path = "../Config/rust/myia_nb" }
```

**Le chemin est relatif au dossier du carnet**, pas à la racine du dépôt : le noyau résout un `path` de dépendance contre son répertoire de travail, qui est celui du carnet. Un carnet un niveau sous `MyIA.AI.Notebooks/` (comme `Sudoku/`) porte donc `../Config/rust/myia_nb`, deux niveaux `../../Config/rust/myia_nb`. Le chemin ne se recopie pas d'un carnet à l'autre : `scripts/notebook_tools/wire_myia_nb.py` le calcule depuis la position du carnet.

La ligne se pose **en tête du premier bloc de code**, une seule fois — un `:dep` tardif recompile la session et efface les variables typées (§ Interdits, et le validateur `check_rust_notebook_contract.py`).

### Ce que la migration remplace, et ce qu'elle ne remplace pas

| Définition locale | Remplacée par |
|---|---|
| `fn py_bool(x: bool) -> &'static str` dont le corps est `if x { "True" } else { "False" }` | `use myia_nb::py_bool;` |
| même corps avec `.to_string()` sur les deux branches, type de retour `String` | `use myia_nb::py_bool_string as py_bool;` — le nom appelé est conservé, aucun site d'appel ne bouge |

**Rien d'autre ne se migre à l'aveugle.** Les variantes de `py_list` / `py_tup` mesurées sur `main` diffèrent par le type d'argument (`&[String]`, `&BTreeSet<String>`, `&[&str]`, `&[i64]`) et parfois par la sémantique (une fonction homonyme affiche un masque de bits : ce n'est pas un formateur de tranche). Les réécrire fabriquerait un écart d'affichage silencieux : le fixer les **signale**, il ne les touche pas. L'adoption se fait au fil des grains — un carnet existant reçoit la crate quand un autre grain le rouvre, et ce câblage est alors relu et ré-exécuté — et non par fournée de carnets.

### Ce que la crate achète, et ce qu'elle n'achète pas

Elle achète **une seule version** de chaque aide, testée, et des sorties qui restent comparables d'un carnet à l'autre. Elle n'achète pas de la latence : mesuré en A/B sur le carnet pilote le 2026-11-27 (deux paires, cache cargo chaud), le `:dep` **coûte** quelques secondes de chargement par exécution — il n'en fait pas gagner. Ce que la crate supprime est la dérive d'une définition de `py_bool` recopiée de carnet en carnet, avec deux types de retour selon la copie ; ce n'est pas un temps de démarrage. Les chiffres bruts de la mesure sont dans la PR de livraison de l'organe 3.

## 3 ter. La crate `z3` : la feature se choisit selon le toolchain

### Aucune feature par défaut

`z3` 0.24.0 et `z3-sys` 0.14.2 ne déclarent **aucune feature par défaut**. Elles en offrent quatre :

- `bundled` — alias de `vendored` ;
- `vendored` — compile Z3 depuis les sources ;
- `gh-release` — télécharge la release précompilée ;
- `vcpkg` — **non mesurée dans le fil #28542**.

Le choix dépend de l'hôte d'exécution. Il se fait **dans la page de spécification**, avant d'écrire le carnet — même règle que pour `cp_sat` (§ Crates cibles du gabarit).

### Mesure par siège

| Siège | Date | Aucune feature | `bundled` / `vendored` | `gh-release` |
|---|---|---|---|---|
| `myia-ai-01` (builds lancés) | 2026-11-25 | fonctionne, lie une `libz3` **système** | impossibles : `cmake: command not found` | échoue à l'édition de liens : l'asset Windows de la release est **MSVC-only** (`bin/libz3.lib`), le toolchain par défaut du poste est `stable-x86_64-pc-windows-gnu`, `z3-sys` y émet `cargo:rustc-link-lib=static=z3`, erreur `could not find native static library 'z3', perhaps an -L flag is missing?` |
| `myia-po-2024` (**lectures seules, aucun build lancé**) | 2026-11-25 | — | — | — |

Lectures de `myia-po-2024` le 2026-11-25 : aucune `libz3` trouvée sur le poste ; `cmake` 4.4.5 présent, mais aucun compilateur C++ ni `make`, `mingw32-make`, `ninja` sur le `PATH` ; un seul toolchain installé (`stable-x86_64-pc-windows-gnu`, `rustc` 1.100.0), aucun lieur MSVC (`link.exe`, `lld-link.exe`, `cl.exe`), pas de Visual Studio.

Compléments : le 2026-11-26, sur `myia-ai-01`, `rustup toolchain list` rend quatre toolchains, dont `stable-x86_64-pc-windows-msvc` **déjà installé**. Le 2026-12-01, sur `myia-po-2027`, la configuration Windows est la même que sur `myia-po-2024` ; WSL Ubuntu y a `cargo`, `rustc`, `evcxr_jupyter` et le kernel `rust` déjà enregistré.

### La mesure qui tranche, et la parade

Même projet de test, même poste (`myia-ai-01`), même code, 2026-11-25 : `rustup run stable-x86_64-pc-windows-msvc cargo build` → `Finished dev profile en 19,56 s`. C'est une **mesure datée sur un siège**, pas une durée générale d'un build. Ce n'est ni un défaut de la crate, ni du réseau, ni du poste : c'est l'alignement du toolchain qui manque.

Pour exécuter sous MSVC depuis un poste où ce toolchain est installé : `rustup run stable-x86_64-pc-windows-msvc <commande>`, sans installation, ni élévation, ni UAC. Le changement du toolchain **par défaut** reste une décision du propriétaire de la machine (les artefacts déjà compilés sont reconstruits, les autres lanes du poste sont concernées). Sur `myia-po-2024`, « aligner le toolchain » serait une **installation** (outils de build Visual Studio), avec fenêtre UAC — pas un `rustup default`.

Parade mesurée sans toucher à la machine (`myia-po-2027`, 2026-12-01) : `scripts/notebook_tools/wsl_papermill.py`, mode WSL, kernel `rust` — l'asset retenu est alors `glibc`.

| Carnet (`gh-release`) | Exécution | Erreurs | Durée | Sorties texte vs `main` |
|---|---|---|---|---|
| `Search/Part2-CSP/CSP-10-Optimisation-Z3-Rust.ipynb` | complète, toutes cellules exécutées | 0 | 85,7 s | identiques |
| `SymbolicAI/SolveursSMT/Z3/Z3-11-Graph-Coloring-Rust.ipynb` | complète, toutes cellules exécutées | 0 | 76,9 s | identiques |

Trois prérequis pour la voie WSL, ceux du docstring de `wsl_papermill.py` : un venv, `evcxr_jupyter`, le kernelspec `rust`. La voie WSL lève le bloqueur de ré-exécution ; le verdict `RECOVERABLE-MACHINE` reste vrai pour l'exécution **native** Windows. La CI Linux n'est pas concernée : elle utilise l'asset `glibc`.

### Ce que la page de spécification écrit

Le `:dep` de tête déclare **la feature que le carnet soutient** (option 3 de #28542, livrée le 2026-11-26). Mesure du 2026-11-26 sur `myia-ai-01`, toolchain par défaut GNU :

| Carnet | `:dep` déclaré | Liaison mesurée |
|---|---|---|
| `Search/Part2-CSP/CSP-10-Optimisation-Z3-Rust.ipynb` (main) | `z3 = { version = "0.24.0", features = ["gh-release"] }` | échoue à l'édition de liens (asset Windows MSVC-only) |
| `SymbolicAI/SolveursSMT/Z3/Z3-11-Graph-Coloring-Rust.ipynb` (main) | idem | idem |
| `SymbolicAI/SolveursSMT/Z3/Z3-18-Sudoku-Modes-Rust.ipynb` (PR #28604) | `z3 = "0.23.0"` (aucune feature) | lie la `libz3` système du poste (5.3.3.0) |
| `SymbolicAI/SolveursSMT/Z3/Z3-17-Array-Theory-Rust.ipynb` (PR #28732) | `z3 = "0.23.0"` (aucune feature) | idem ; exécution réelle mesurée sur ce siège (kernel `rust`, exécution complète, 0 erreur) |

- La page nomme **l'hôte d'exécution** et la feature retenue.
- L'écart de moteur (libz3 système liée par défaut, contre asset MSVC de la release) se déclare dans le registre `scripts/notebook_tools/rust_conformance.d/`, qui porte la mesure ; l'entrée Z3-17 y est déclarée **non comparable** d'un côté à l'autre.
- Une version runtime ne se cite pas comme une sortie de carnet : `z3::full_version()` (= `5.3.3.0 430d19e697e2ec9bad79ff210d41b4a7a5fcfa3e`, mesuré sur `myia-ai-01` le 2026-11-25) est **mesurée sur le poste du portage, non publiée par le carnet** — 0 occurrence dans les sources et dans les sorties du carnet `Sudoku-12-Z3` (correction du 2026-11-25).
- Aucune ré-exécution n'est due sur `main` à ce titre : au 2026-11-27, sur `f7e594bdf2f`, `CSP-10-Optimisation-Z3-Rust.ipynb` et `Z3-11-Graph-Coloring-Rust.ipynb` ont toutes leurs cellules de code exécutées, avec leurs sorties, 0 erreur.

Toolchain et exécution : [kernels-runtime.md § Rust](kernels-runtime.md#rust-notebooks-rust-via-evcxr) (pli 0).

## 4. Remplir avant d'implémenter

1. **La page précède le carnet.** Une page remplie après coup n'est pas une spécification : elle devient un compte-rendu, donc un récit de correction — ce que le dépôt refuse dans les carnets.
2. **Une tolérance par cellule numérique, dans la page.** C'est le seul endroit où la tolérance peut être décidée : le registre de conformité différentielle la consomme telle quelle, et une tolérance implicite (arrondi, « à peu près ») n'est pas une tolérance.
3. **Les temps viennent des blocs committés**, pas d'une mesure murale : le carnet Rust n'a pas de traducteur papermill, et la durée de compilation d'evcxr dépend du cache cargo.
4. **Les écueils sont les arguments de la page.** Ils n'expliquent pas une décision, ils la bornent : si la page n'explique pas pourquoi la cellule 7 est réécrite plutôt que traduite, la cellule 7 est une invention.
5. **Le lot, pas le carnet.** Une page est fille d'un carnet du lot ; c'est le lot qui donne son périmètre à la PR.
6. **L'absence d'un jumeau se mesure, elle ne se suppose pas.** `jumeau C# : aucun` est une référence au même titre qu'un chemin : elle cite l'instrument qui l'établit (glob du dépôt, registre `twin_pairs.d/`) et son motif. Une page qui écrit `aucun` sur une impression trompe l'agent qui la lira seule — c'est précisément le cas que le gabarit existe pour empêcher.
7. **La cible se fixe en amont, l'amorce précède le portage.** La crate, le pont ou la réécriture de chaque bibliothèque se décide à la qualification ([#32250](https://github.com/jsboige/CoursIA/issues/32250) en Rust, [#34786](https://github.com/jsboige/CoursIA/issues/34786) en C# pour les paquets NuGet), par le spécifieur et sous arbitrage du coordinateur, jamais par le codeur. En C#, la cible est le paquet NuGet qualifié de [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md) quand il existe ; la BCL seule n'est admise que dans la forme d'accrétion « from scratch » (même carte). Avant de confier la page, le spécifieur étudie le contexte du carnet et écrit l'amorce (section « Amorce du spécifieur »), exécutée sous evcxr (Rust) ou sous le noyau `.net-csharp` (C#). Le codeur, petit modèle compris, part de cette amorce, puis affine avec la documentation d'API et les messages du compilateur. Une page sans amorce exécutée ne part pas au codeur.

## 5. Ce qui est vérifié après coup — les validateurs

| Contrôle | Où il vit | Ce qu'il refuse |
|---|---|---|
| `:dep` en tête de carnet | validateur du pli 3 (point 5) | un `:dep` hors de la tête, ou plusieurs `:dep` de tête |
| Aide partagée importée, pas recopiée | `python scripts/notebook_tools/wire_myia_nb.py --check <carnet>` (§ 3 bis ; hors CI — organe d'adoption, joué sur chaque carnet câblé) | une définition locale de `py_bool` identique à la version de la crate |
| Pas d'erreur volontaire (C.1) | validateur du pli 3 (point 5) | `panic!`, `unimplemented!()`, `todo!()`, `unreachable!()` dans un stub |
| Exécution complète committée (C.2) | validateur du pli 3 (point 5) | un `execution_count` null, une sortie non exécutée |
| Conformité différentielle | registre `scripts/notebook_tools/rust_conformance.d/` (point 2 du pli) | une sortie Rust qui s'écarte du Python/C# au-delà de la tolérance déclarée |
| Parité à trois côtés | `scripts/notebook_tools/twin_pairs.d/` (point 1 du pli) | un triplet attesté dont l'empreinte ne correspond plus au blob au commit |

## 6. Anti-fork

- Une section de plus ou de moins dans une spec = une **amendement** de la forme : il se justifie dans la page, il ne se crée pas par usage.
- Les specs C# déjà en production ne sont pas réécrites : elles **adoptent** la forme. Une spec C# qui manque une section propre au Rust (tolérances, écueils) est complétée au fil de l'eau, pas convertie.
- Toute divergence de forme entre deux producteurs se tranche dans la page la plus récente, jamais par convention tacite.

## 7. Graines du lot 3 (#27131)

Le lot 3 ([#27131](https://github.com/jsboige/CoursIA/issues/27131) : `ndarray` et `nalgebra` pour le rôle de numpy, `plotters` pour celui de matplotlib) a pour graines les carnets numériques de Physique, GameTheory et ML. La liste ci-dessous applique un seul critère : un carnet `-Rust` de l'une de ces trois séries dont une cellule de code exécutée sans erreur **emploie** `ndarray` ou `nalgebra` (une directive `:dep`, un `use` ou un commentaire seuls ne comptent pas). Relevé du 2026-12-24 ; les numéros de cellule comptent à partir de 0.

| Carnet | Crate numérique (version écrite) | Cellule qui l'emploie | `plotters` |
|---|---|---|---|
| [Chaines-01](../../MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Rust.ipynb) (Physique) | `nalgebra` 0.33.3 | c. 4 | 0.3, c. 23 |
| [Dynamics-09](../../MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Rust.ipynb) | `ndarray` 0.17.2 | c. 11 | 0.3, c. 16 |
| [GameTheory-02](../../MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Rust.ipynb) | `ndarray` =0.16.1 | c. 6 | =0.3.7, c. 24 |
| [GameTheory-10](../../MyIA.AI.Notebooks/GameTheory/GameTheory-10-ForwardInduction-SPE-Rust.ipynb) | `ndarray` 0.17.2 | c. 10 | =0.3.7, c. 19 |
| [GameTheory-22](../../MyIA.AI.Notebooks/GameTheory/GameTheory-22-Jeux-Stochastiques-Shapley-Rust.ipynb) | `ndarray` 0.16 | c. 8 | 0.3, c. 8 |
| [ChoixSocial-05](../../MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-05-Gibbard-Satterthwaite-Rust.ipynb) | `ndarray` 0.17.2 | c. 6 | 0.3.7, c. 18 |
| [MLC-03](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03-Regression-lineaire-logistique-Rust.ipynb) (ML) | `ndarray` =0.16.1 | c. 1 | aucun |
| [MLC-04](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Rust.ipynb) (ML) | `ndarray` =0.16.1 | c. 7 | aucun |
| [CV-01](../../MyIA.AI.Notebooks/ML/Vision/CV-01-Conv-NumPy-Torch-Allclose-Rust.ipynb) (ML) | `ndarray` =0.17.2 | c. 5 | aucun |

Les versions diffèrent d'un carnet à l'autre : la table constate ce que les carnets écrivent, elle ne fixe pas la version à épingler (voir [Versions à épingler](rust-ecosystem-map.md#versions-à-épingler)). Un carnet qui n'emploie que `plotters` n'entre pas dans cette liste.

## Voir aussi

- [rust-ecosystem-map.md](rust-ecosystem-map.md) — correspondance bibliothèques → crates (pli 1)
- [dotnet-ecosystem-map.md](dotnet-ecosystem-map.md) — correspondance bibliothèques Python → paquets NuGet, qualification, et forme de l'accrétion « from scratch » ([#34786](https://github.com/jsboige/CoursIA/issues/34786))
- [MyIA.AI.Notebooks/Config/rust/myia_nb](../../MyIA.AI.Notebooks/Config/rust/myia_nb/README.md) — la crate d'aide partagée : API, `:dep`, migration (§ 3 bis)
- [MyIA.AI.Notebooks/Config/rust/myia_pyphi](../../MyIA.AI.Notebooks/Config/rust/myia_pyphi/README.md) — PyPhi 1.2.0 en Rust, pour les jumeaux de la série IIT ; crate à part, sous GPL
- [kernels-runtime.md § Rust](kernels-runtime.md#rust-notebooks-rust-via-evcxr) — toolchain, exécution, papermill, CI, suffixe et kernelspec (pli 0)
- [scripts-reference.md](scripts-reference.md) — les organes de conformité différentielle et de parité
- Epic [Parité Rust #26510](https://github.com/jsboige/CoursIA/issues/26510) · Pli 3 [#27098](https://github.com/jsboige/CoursIA/issues/27098)
- [#28542](https://github.com/jsboige/CoursIA/issues/28542) — Rust Z3 : le fil de mesure de la feature `gh-release` par siège (§ 3 ter)
