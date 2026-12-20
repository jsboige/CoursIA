# Le grand tapis des portages Rust — la table par page, claims compris

> REFERENCE — vivante — dernière révision 2026-12-20
>
> **Provenance** : [Origami Rust · Pli 2 bis #32251](https://github.com/jsboige/CoursIA/issues/32251) (Epic [Origami #26510](https://github.com/jsboige/CoursIA/issues/26510)). Organe : `scripts/coordination/rust_tapis.py` (PR #32270, lane `myia-ai-01:CoursIA-2`), tests `scripts/coordination/tests/test_rust_tapis.py`. Page de synthèse publiée : [#32251](https://github.com/jsboige/CoursIA/issues/32251). Page rédigée par la lane `myia-ai-01:vllm` depuis le code de l'organe sur `main` et la table qu'il a publiée le 15/12 ; les chiffres cités sont datés et ne se mettent pas à jour tout seuls.

## Ce que ce document décrit

Le **grand tapis des portages Rust** est la table de suivi du travail de portage **au grain de la page** : **une ligne par jumeau Rust à créer**, c'est-à-dire par carnet `-CSharp.ipynb` qui n'a pas encore de jumeau `-Rust.ipynb`. Il complète le tapis des issues — le tirage des grains, décrit dans [tapis-rapide.md](../tapis-rapide.md) : celui-ci tire des grains, celui-là montre, d'un coup d'œil, où en est chaque page et **qui la tient (claim)**.

La table n'est pas tenue à la main : un organe la **calcule** depuis `git ls-files`, les issues ouvertes du chemin Rust, les claims et les PRs ouvertes, puis la **publie** en commentaires à marqueur, rafraîchis en place. Aucun état persistant n'est écrit ; le seul cache est un cache de transport (`.tmp/rust-tapis-cache.json`, 15 min par défaut).

## La commande

```bash
python scripts/coordination/rust_tapis.py                  # la table complète, en markdown
python scripts/coordination/rust_tapis.py --station 3      # une seule station (1 à 7)
python scripts/coordination/rust_tapis.py --json           # la table en JSON (pages + signaux)
python scripts/coordination/rust_tapis.py --signaux        # les seuls signaux de claim, en JSON
python scripts/coordination/rust_tapis.py --publish        # publie les commentaires à marqueur
python scripts/coordination/rust_tapis.py --cache-ttl 0    # sans cache de transport
```

Options : `--repo <racine>` (défaut : racine du dépôt), `--station N`, `--json`, `--signaux`, `--publish`, `--cache-ttl <secondes>` (défaut 900). Sans `--publish`, la commande **imprime** seulement la table : elle travaille sans écriture dans le dépôt (hors cache `.tmp/`) et sans écriture GitHub. Lecture `gh` en REST paginé, sous l'identité épinglée `jsboige` ; la publication passe elle aussi par REST (jamais GraphQL : le quota GraphQL du siège est partagé et s'épuise).

## Le pool à couvrir

Le pool se mesure par `git ls-files` sur le ref courant : tout carnet `MyIA.AI.Notebooks/**-CSharp.ipynb` **sans** jumeau `-Rust.ipynb` à la même clé (le chemin sans son drapeau de langue : `X-CSharp.ipynb` et `X-Rust.ipynb` sont la même page). Le carnet Python est recherché à la même clé (`X-Python.ipynb`), ou noté `aucun`.

Mesure du 15/12 (table publiée sur #32251 à 10:10Z) : **482 pages** à porter — 482 jumeaux C# sans jumeau Rust — dont **360** dans les sept stations et **122** hors chemin. Les colonnes de contenu valent `a qualifier` : l'organe ne les calcule pas encore et annonce qu'il lira l'inventaire de #32250 (ouvert au 16/12) quand celui-ci sera livré — **aucune crate n'est devinée**.

## Les colonnes

| Colonne | Source | Ce qu'elle dit |
|---|---|---|
| **Station, Série, Page** | le trace du coordinateur (#26510, commentaire 7727130907, précisé le 15/12 10:00Z) | la station (1 à 7) et la série de la page ; `hors chemin` si la série n'est pas nommée au trace |
| **Carnet Python** | `git ls-files` | le jumeau Python source (`aucun` s'il n'existe pas) |
| **Jumeau C#** | `git ls-files` | le carnet C# qui porte la page |
| **Bibliothèques** | inventaire #32250 | `a qualifier` — l'organe ne lit pas encore l'inventaire |
| **Cible Rust** | correspondance #32250 | `a qualifier` — jamais une crate devinée ; la correspondance n'est pas encore lue |
| **Spec** | corps de l'issue de spec (`[SPEC-…]`) | statut de la spec, ou `a specifier` sans issue |
| **Amorce executee** | corps de l'issue de spec | `oui` si l'issue mentionne le noyau `evcxr`, `non` si l'amorce est écrite sans être exécutée, `a qualifier` sinon — **porte avant le codeur** |
| **Specifieur** | ligne `Grain: … -- lane <machine:workspace>` du corps de l'issue | la lane qui a écrit la spec ; jamais devinée |
| **Codeur** | branche de la PR `nbcoder/…` | `myia-ai-01:vllm (modele nb_coder)` pour une PR du modèle, sinon `lane a confirmer` ou la lane du claim |
| **Claim** | commentaires des issues du chemin | dernier claim actif couvrant la page (lane, périmètre, horodatage) |
| **PR, état** | PRs ouvertes dont le titre ou la branche porte `rust` | la PR qui crée `-Rust.ipynb`, et l'état : `a specifier`, `amorcee`, `en portage`, `claim perime` ou `portee sans claim` |

### Les sept stations du chemin

| Station | Titre | Série(s) | Issue de station | Crates pressenties (trace) |
|---|---|---|---|---|
| 1 | Sudoku | `Sudoku` | #32244 | ndarray, plotters, cp_sat, z3, dlx |
| 2 | Search fondations et CSP | `Search/Part1-Foundations`, `Search/Part2-CSP` | #32245 | petgraph, ndarray, plotters, rand, cp_sat |
| 3 | Théorie des jeux et sous-séries | `GameTheory` | #32246 | ndarray, plotters, petgraph, z3 ; nashpy réécrit |
| 4 | SymbolicAI | `SymbolicAI/*` (SMT, SemanticWeb, ArgumentAnalysis, Planners, SymbolicLearning, SmartContracts, SymPy, Tweety) | — | z3, oxigraph, réserves de licence des lots 7 et 8 |
| 5 | Search cas pratiques et frontières | `Search/Part3-Cas-pratiques`, `Search/Part4-Metaheuristics`, `Search/Part5-Frontieres` | — | cp_sat, highs, ndarray, plotters |
| 6 | ML, RL et Probas | `ML/DataScienceWithAgents`, `ML/ApprentissageParRenforcement`, `Probas` | — | linfa, smartcore, candle ou burn ; environnements RL écrits en Rust |
| 7 | SciencesCalcul | `SciencesCalcul/*` (Informatique, Physique, Mathematiques, Biologie, Droit) | — | std d'abord |

Une série **non nommée** au trace n'est pas classée d'office : ses pages sortent en `hors chemin` **avec leur série**, pour arbitrage du coordinateur — l'écart est affiché, jamais tranché en silence. Le 15/12 10:00Z, le trace a nommé les trois séries qui manquaient (`SciencesCalcul/Droit` → station 7, `Search/Part4-Metaheuristics` → 5, `SymbolicAI/SymPy` → 4) : le total ne bouge pas (482 pages), la répartition si — 357 pages en stations et 125 hors chemin à la livraison de l'organe, 360 et 122 sur la table publiée à 10:10Z.

## Les claims

L'organe réutilise le parseur officiel du protocole de claim (`scripts/check_lane_claim.py`, `_parse_claim_events`) : un événement par ligne de marqueur (`[CLAIMED]`, `[CLAIMED-AMEND]` ouvrent ; `[RELEASED]`, `[DELIVERED]`… ferment), avec la clause `paths:` de cette ligne, l'auteur et l'horodatage serveur. L'état actif est le **dernier claim actif par lane**.

Un claim couvre une page :

- avec clause `paths:` : si l'un des globs couvre le chemin Rust, C# ou Python de la page (un dossier `…/Dossier/**` couvre tout son contenu) ;
- sans clause `paths:` : le claim est **epic-wide** sur son issue — il ne couvre que les pages rattachées à cette issue (spec de la page, sa station, son lot).

**Trois signaux**, calculés et publiés dans la synthèse :

| Signal | Définition |
|---|---|
| **périmé** | page claimée, sans PR ouverte, claim de plus de **48 h** (seuil du protocole de claim) |
| **absent** | page portée (PR ouverte) **sans** claim actif |
| **double** | deux lanes actives distinctes couvrent la même page |

## La publication

Un commentaire **par station**, rafraîchi en place (modèle `GRAIN-ORPHANS-SWEEP` de #13086), sur l'issue de la station quand elle existe (#32244, #32245, #32246 pour les stations 1 à 3), sinon sur #32251 ; plus, sur #32251, la **synthèse par station** (pages, à spécifier, amorcées, amorce exécutée, en portage, livrées, lanes actives, signaux) et le commentaire des pages **hors chemin**. Chaque commentaire est borné par ses marqueurs :

```html
<!-- RUST-TAPIS:STATION-<n>:START -->   …   <!-- RUST-TAPIS:STATION-<n>:END -->
<!-- RUST-TAPIS:SYNTHESE:START -->      …   <!-- RUST-TAPIS:SYNTHESE:END -->
<!-- RUST-TAPIS:HORS-CHEMIN:START -->   …   <!-- RUST-TAPIS:HORS-CHEMIN:END -->
```

Un seul commentaire par marqueur et par issue : `--publish` met à jour celui qui existe (PATCH) au lieu d'en empiler un nouveau. Le coordinateur compose les files Rust des lanes depuis la tête de cette table, dans l'ordre du chemin.

## Limites et pièges

- **Une colonne `a qualifier` n'est pas une donnée manquante** : c'est une porte fail-closed sur le contenu — aucune crate n'est devinée ; l'organe attend l'inventaire de #32250 pour remplir la cible.
- **La colonne « Livrées » de la synthèse reste à 0 par construction** : l'organe n'attribue jamais l'état `livre`. Une page livrée (PR fusionnée) a son jumeau `-Rust.ipynb` sur le ref mesuré et quitte le pool, donc la table.
- **Les issues du chemin sont cherchées par titre** (`in:title Rust`) : une issue de spec qui ne porte pas `Rust` dans son titre n'est pas lue, et sa page reste `a specifier` (mesure de l'organe, 15/12 : 46 issues ouvertes portent `Rust` dans leur titre, contre 233 dans le corps).
- **Spec ↔ page : correspondance exacte** (mots du titre de la spec = mots du nom de la page) ; une correspondance multiple laisse la page `a specifier` plutôt que de la rattacher au hasard.
- **Lot ↔ pages : un lot nomme une famille** ; si les pages retenues s'étalent sur plus de 3 séries, la correspondance est jugée ambiguë et le claim epic-wide du lot n'est attribué à aucune page.
- **Une page que le trace ne nomme pas n'est pas retirée** : elle est listée hors chemin, avec sa série.
- **Le cache de transport n'est pas un état** : il ne porte que les lectures GitHub (`--cache-ttl 900` par défaut ; `0` le désactive ; sa forme est versionnée).
- **Le filtrage des PR se fait sur `rust` dans le titre ou la branche** : une PR qui ne porte pas cette mention n'est pas lue, même si elle crée un jumeau Rust.
- **L'état d'une page n'est pas un verdict de qualité** : `en portage` dit qu'une PR ouverte existe, pas qu'elle est verte.

## Voir aussi

- [rust-porting-spec.md](../rust-porting-spec.md) — le gabarit de spécification de portage Rust
- [rust-ecosystem-map.md](../rust-ecosystem-map.md) — la carte bibliothèques → crates
- [bibliotheques-par-serie.md](../bibliotheques-par-serie.md) — synthèse des bibliothèques par série, générée par `rust_ecosystem_census.py`
- [scripts-reference.md](../scripts-reference.md) — l'entrée de l'organe `scripts/coordination/rust_tapis.py`
- [tapis-rapide.md](../tapis-rapide.md) — le tapis des issues (tirage des grains)
