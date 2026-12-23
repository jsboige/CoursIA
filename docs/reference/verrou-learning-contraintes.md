# Verrou d'exigences de l'image d'apprentissage — la chaine `semantic-kernel -> openapi-core -> werkzeug`

> REFERENCE — vivante — dernière révision 2026-12-23

**Issue d'origine** : [#31519](https://github.com/jsboige/CoursIA/issues/31519) (montee `werkzeug` 3.1.1 -> 3.1.9 proposee par dependabot #27673).
**Second axe** : [#32215](https://github.com/jsboige/CoursIA/issues/32215) (derive du verrou par rapport a ses sources).
**Mesure** : 2026-12-11, bornes amont lues dans le `requires_dist` publie sur PyPI ; derive des sources re-mesuree le 2026-12-16.
**Garde-fou** : [`scripts/ci/check_learning_lock_constraints.py`](../../scripts/ci/check_learning_lock_constraints.py) — les **decisions** dans [`scripts/ci/learning_lock_constraints_decide.py`](../../scripts/ci/learning_lock_constraints_decide.py) (module pur, cible T7 de #26364).

Ce document etablit **ce qui bloque**, avec les sources, et **ce qui serait un contournement** plutot qu'une resolution. La decision de contenu appartenait au coordinateur et au mainteneur : elle est prise, `semantic-kernel` est retire de l'image depuis le 2026-12-21 (§6.3). Les §1 a §5 decrivent l'etat **d'avant** ce retrait et en gardent les motifs.

## 1. Le symptome

Le job `construire-temoins` du workflow [`learning-image-ghcr.yml`](../../.github/workflows/learning-image-ghcr.yml) (« Construire et executer les 7 temoins ») echoue a la **resolution** des dependances :

```text
Because openapi-core==0.19.5 depends on werkzeug<3.1.2 and you require openapi-core==0.19.5,
we can conclude that you require werkzeug<3.1.2.
And because you require werkzeug==3.1.9, we can conclude that your requirements are unsatisfiable.
```

Dans le verrou [`requirements-learning.lock.txt`](../../docker-configurations/notebook-runner/requirements-learning.lock.txt), `openapi-core==0.19.5` est tire par `semantic-kernel`. Le message ne nomme pas la chaine : il s'arrete au premier maillon.

## 2. La matrice mesuree

Toutes les bornes ci-dessous sont mesurees (PyPI `requires_dist`, le 2026-12-11), pas supposees.

| Paquet | Versions | Borne amont | Source |
|---|---|---|---|
| `openapi-core` | 0.19.0 - 0.19.4 | `werkzeug` (sans borne) | PyPI `requires_dist` |
| `openapi-core` | 0.19.5 | `werkzeug<3.1.2` | PyPI ; amont [`python-openapi/openapi-core#971`](https://github.com/python-openapi/openapi-core/issues/971) (2025-03-12, issue `#938`) |
| `openapi-core` | >= 0.20.0 | `werkzeug>=2.1.0` | PyPI ; amont [`python-openapi/openapi-core#1041`](https://github.com/python-openapi/openapi-core/issues/1041) (accommodation des types de `werkzeug` 3.1.4 + resolution de la CVE, publiee en 0.20.0) |
| `semantic-kernel` | les 141 versions publiees (1.48.0 la derniere) | `openapi_core<0.20,>=0.18` | PyPI `requires_dist`, **mesure exhaustive** des 141 versions |
| `werkzeug` | >= 3.1.4 | corrige `CVE-2025-66221` (`GHSA-hgf8-39gv-g3f2`) | `pallets/werkzeug` 3.1.4 ; OSV |

Deux consequences, et elles se combinent :

1. **`semantic-kernel` interdit `openapi-core>=0.20`.** Aucune des 141 versions publiees ne l'admet : la borne haute est `<0.20` sur les 123 versions qui dependent d'`openapi-core`, et les 18 autres sont des `dev` sans dependance. Ce n'est pas un etat transitoire d'une version : c'est une borne ecrite dans toutes les versions publiees.
2. **`openapi-core 0.19.5` interdit `werkzeug>=3.1.2`.** Cette borne n'est pas une precaution : elle a ete posee en amont le 2025-03-12 (`#971`, issue `#938`) parce que `openapi-core 0.19.x` ne supporte pas les changements de types de `werkzeug` 3.1.4. L'accommodation n'est arrivee qu'en `openapi-core 0.20.0` (`#1041`).

## 3. Verdict : la combinaison demandee est infaisable en amont

L'issue demande « la plus petite montee d'`openapi-core` (ou de `semantic-kernel`) qui accepte `werkzeug>=3.1.9` ». La reponse mesuree :

| Combinaison | Resolution | Execution |
|---|---|---|
| `openapi-core 0.19.5` + `werkzeug 3.1.9` | **echoue** (« unsatisfiable ») | — |
| `openapi-core 0.19.4` + `werkzeug 3.1.9` | aboutit (0.19.4 ne borne pas `werkzeug`) | **casse** : `openapi-core` ne supporte pas les types de `werkzeug` 3.1.4 (`#938`, `#1041`) |
| `openapi-core 0.20.0` + `werkzeug 3.1.9` | aboutit | correcte — mais **exige** une `semantic-kernel` qui admette `openapi-core>=0.20`, qui n'existe pas |
| `openapi-core 0.20.0` + `werkzeug 3.1.9`, **sans** `semantic-kernel` | aboutit | correcte |

Autrement dit : `werkzeug>=3.1.9` et `semantic-kernel` sont **mutuellement exclusifs** aujourd'hui, dans les versions publiees. La deuxieme ligne du tableau est le piege : elle « resout », et c'est exactement ce que la borne de 0.19.5 (`#971`) pretendait empecher. Baisser `openapi-core` a 0.19.4 pour « faire passer » la resolution serait un contournement, pas une resolution.

## 4. Les deux voies de sortie

Aucune des deux n'est un geste de resolution ; ce sont des decisions.

**(a) Retirer `semantic-kernel` du projet de l'image.** `semantic-kernel` entre dans l'image par le manifeste consolide [`docs/curriculum/manifeste-dependances.json`](../../docs/curriculum/manifeste-dependances.json) (il est declare par une vingtaine de familles). L'exclusion se declare dans [`learning_image_policy.json`](../../docker-configurations/notebook-runner/learning_image_policy.json), qui exige pour chaque exclusion **un motif et une source** ; l'exclusion separe ensuite le projet de l'image de ce que le manifeste demande, et `openapi-core` part avec `semantic-kernel` (il n'est tire que par lui). Cout : les carnets qui utilisent `semantic_kernel` (cas `GenAI/CaseStudies/Barbie-Schreck`, application `cross-series/matching-cv`) ne tournent plus dans l'image.

**(b) Attendre une `semantic-kernel` qui admette `openapi-core>=0.20`.** Aucun automatisme ne peut produire cette version : elle est publiee par le projet amont. Le suivi naturel est un signalement en amont et une re-mesure periodique de la matrice.

La voie (a) est **appliquee** depuis le 2026-12-21 (§6.3) : l'image passe a `werkzeug 3.1.9`, au-dela du correctif de la CVE.

## 5. Portee reelle de la CVE-2025-66221

`CVE-2025-66221` (`GHSA-hgf8-39gv-g3f2`) porte sur `werkzeug.safe_join()`, qui accepte les noms de peripheriques speciaux Windows (`CON`, `AUX`, ...) ; `send_from_directory` peut alors ouvrir un fichier dont la lecture bloque indefiniment. Le correctif est en `werkzeug 3.1.4`.

Portee, mesuree :

- le chemin vulnerable suppose une application **Windows** qui sert un chemin demande par l'utilisateur ;
- l'image d'apprentissage est une **Ubuntu 24.04** (`learning_image_policy.json`, `target`) : l'exposition y est theorique ;
- elle est reelle sur les **postes Windows des etudiants** qui installent ce verrou hors image.

C'est la raison pour laquelle le garde-fou classe cet etat en **avertissement** et non en erreur : un tel verrou est coherent, il porte une exposition connue et datee. Le verrou actuel n'est plus dans cet etat : `werkzeug` y est en 3.1.9 et l'avertissement a disparu (§6.3).

## 6. Le garde-fou

[`scripts/ci/check_learning_lock_constraints.py`](../../scripts/ci/check_learning_lock_constraints.py) lit le verrou et nomme la contrainte qui le tient. Il ne re-resout rien et ne modifie rien.

Les **decisions** vivent dans un module pur, [`scripts/ci/learning_lock_constraints_decide.py`](../../scripts/ci/learning_lock_constraints_decide.py) : il ne parle ni au disque, ni a l'horloge, ni au reseau, ni a la politique — les lectures lui sont injectees. L'organe garde les **effets** (lecture du verrou, de ses sources, de la politique, ligne de commande). La dependance va dans un seul sens : le module n'importe jamais l'organe. C'est l'architecture de la cible T7 de #26364, celle que la serie de PRs en cours porte sur les autres organes.

```bash
python scripts/ci/check_learning_lock_constraints.py          # verdict humain
python scripts/ci/check_learning_lock_constraints.py --json   # verdict machine
python scripts/ci/check_learning_lock_constraints.py --matrix  # la matrice mesuree
```

| Regle | Classe | Ce qu'elle attrape |
|---|---|---|
| R1 | erreur | `openapi-core 0.19.5` avec `werkzeug>=3.1.2` — le verrou ne se resout pas (le cas dependabot) |
| R2 | erreur | `openapi-core<0.20` avec `werkzeug>=3.1.4` — le verrou se resout mais casse a l'execution (`#938`, `#1041`) |
| R3 | erreur | `semantic-kernel` avec `openapi-core>=0.20` — aucune version publiee de `semantic-kernel` ne l'admet |
| R4 | avertissement | `werkzeug<3.1.4` — exposition `CVE-2025-66221`, avec sa portee reelle |

Le garde est cable dans le workflow de l'image (`Construire et executer les 7 temoins`), **avant** la construction : une hausse proposee qui viole R1/R2/R3 echoue immediatement, avec la cause nommee, au lieu d'echouer plus tard dans la resolution. Ses tests sont dans [`scripts/tests/test_check_learning_lock_constraints.py`](../../scripts/tests/test_check_learning_lock_constraints.py) — dont le **câblage de la ligne de commande** (un verrou qui derive sort 1 et nomme la regle ; un verrou sans empreinte sort 1 ; un verrou coherent sort 0 ; un avertissement de derive atteint la sortie) — et le contrat du module pur dans [`scripts/ci/tests/test_learning_lock_constraints_decide.py`](../../scripts/ci/tests/test_learning_lock_constraints_decide.py).

### 6.1 Le second axe : la derive du verrou par rapport a ses sources (#32215)

R1 a R4 portent sur un **triplet** de paquets. Elles ne disent rien de la **fidelite du verrou a ses sources**, alors que le verrou declare lui-meme ce contrat dans son en-tete :

```text
# manifeste-dependances.json sha256 : 83a68b8c...
# requirements-learning.txt   sha256 : 0fa2aafd...
```

Le garde lit ces empreintes, les recalcule sur les fichiers courants, et en compare trois choses :

| Regle | Classe | Ce qu'elle attrape |
|---|---|---|
| R5 | erreur | l'empreinte d'une source enregistree ne correspond plus au fichier courant : le verrou n'est plus la projection de ses sources. Une source **declaree introuvable** est aussi une erreur : la derive n'est pas mesurable |
| R6 | erreur | une exigence du fichier d'exigences n'a aucun epinglage dans le verrou : l'image ne l'installera pas. Une **ligne d'exigences non lue** est aussi une erreur : R6 n'est pas mesuree sur elle |
| R7 | erreur | le verrou epingle une version que le fichier d'exigences fixe autrement : les deux ne decrivent pas le meme etat. La comparaison porte sur **toutes** les formes de specificateur (`==`, mais aussi les bornes `>=1.24,<2.0`), pas sur les seules `==` |
| N3 | erreur | le verrou n'enregistre **aucune** empreinte de ses sources : son etat n'est pas verifie. Le generateur du depot (`emit_learning_requirements.py`, `check_lock`) tranche deja dans ce sens : « une empreinte absente = une verification absente, pas une verification reussie » |

**Ce que le garde ne lit plus en silence.** Trois formes etaient muettes, elles sont desormais rendues :

- les **extras** (`eth-tester[py-evm]>=0.13.0b1`) sont un decor du nom : le paquet reste `eth-tester`, l'exigence est lue ;
- une ligne d'exigences que le parseur ne comprend pas est **comptee et nommee** (regle R6), pas ignoree ;
- une **politique** de l'image illisible est nommee (regle R6) : les exemptions sont alors inconnues, et R6 n'a plus de base pour conclure.

**Mesure du 2026-12-16 sur les fichiers de `main` (`bf83e7170a1a`)** : les deux empreintes enregistrees sont perimees (`83a68b8c…` et `0fa2aafd…` contre `c2965d64…` et `b507df86…` pour les fichiers courants), et **huit** exigences du fichier d'exigences n'ont aucun epinglage dans le verrou :

```text
flipper, folium, geopandas, pyproj, rasterio, realalg, shapely, xgboost
```

`geopandas`, `pyproj` et `shapely` sont importes par les carnets SIG de #32215, qui s'arretent a la cellule 1 dans l'image construite le 2026-12-15. Le garde rendait `VERDICT : OK` sur ce verrou : il etait aveugle a la derive, parce qu'il ne la regardait pas.

**Le verdict sur le verrou commite reste le meme** : `KO`, avec R5 ×2 (les deux empreintes perimees) et R6 ×1 (les huit paquets) — etat **mesure le 2026-12-16**, clos depuis par la regenereation du 2026-12-21 (§6.2). Les corrections ci-dessus n'ajoutent **aucune** erreur nouvelle sur les fichiers du depot : mesure independante (PEP 440, 90 epinglages compares) — **0** epinglage hors des bornes de son exigence ; les lignes d'exigences non lues sont **comptees et nommees** par le garde (regle R6), leur nombre n'est pas reecrit ici.

**Ce que la correction ne fait pas.** Elle ne regenere pas le verrou : la regenereation (recipe du §7) est lourde (`uv pip compile`) et son resultat depend de decisions de contenu qui ne sont pas de la regie d'un garde-fou — notamment l'arbitrage `pyarrow>=26` / `numpy<2`, invisible a tout resolveur (`importlib.metadata.requires('pyarrow')` vaut `None` dans l'image). La regenereation et cet arbitrage appartiennent au coordinateur et a l'owner de l'image.

**Consequence de cablage.** Le garde ne s'execute que dans le workflow de l'image, dont les declencheurs sont limites aux chemins du Dockerfile, de la policy, du `.txt`, du `.lock`, des temoins et du manifeste. Une PR qui ne touche que les scripts (comme celle-ci) ne le declenche pas ; en revanche, la prochaine modification du `.txt` ou du `.lock` **fera** echouer le garde tant que le verrou n'est pas regenere — avec la cause nommee, ce qui est l'effet cherche.

### 6.2 L'arbitrage de la derive, tranche le 2026-12-21 (#32215)

Le garde-fou **constate** la derive ; il ne decide pas de la correction. La decision de contenu — lever ou non la borne `numpy<2` de l'image — a ete tranchee par le coordinateur (option (a) de la decision du 2026-12-21, commentaire `7919897720` sur #32215). Ce que la decision change dans le depot :

- **La borne est levee par la politique declaree**, pas a la main dans le fichier d'exigences : `learning_image_policy.json` porte une section `bounds` (`numpy>=1.24,<2.5`) avec **motif et source**, comme une exclusion. L'emetteur (`emit_learning_requirements.py`) l'applique et marque l'origine `politique:borne` ; une borne qui nomme un paquet absent du manifeste est une **erreur** (exit 2), pas une declaration ignoree. La serie IIT garde `numpy<2` pour son env dedie `ict-py39` (`pyemd`, `pyphi`) : c'est elle qui portait la borne, et elle n'est pas servie par l'image.
- **Le verrou est regenere par l'outil** (recipe du §7), et son en-tete porte les empreintes courantes : R5 et R6 sont levees, `VERDICT : OK`.
- **Les empreintes de l'en-tete sont mesurees sur la forme versionnee (LF)** des sources, et `.gitattributes` epingle le manifeste et les deux fichiers de l'image en `text eol=lf`. Sans cette regle, un checkout Windows (`core.autocrlf=true`) rend les fichiers CRLF : l'empreinte mesuree sur le disque differe de celle du blob, et le garde-fou (R5) verrait une **derive de forme** sur chaque poste Windows — une derive qui n'existe pas dans le depot. C'est la regle, pas une tolerance de l'organe.
- **Le temoin Python importe les paquets que le manifeste exige pour un carnet** (`pyarrow`, `geopandas`, `pyproj`, `shapely`) : l'image ne peut plus passer pour verte si l'un d'eux manque ou s'importe mal.

**La mesure qui rendait la decision inevitable** (`uv pip compile` du 2026-12-21, meme index, meme jour) : avec la borne `numpy<2`, la resolution **echoue** — `mapclassify==2.11.0 depends on numpy>=2.0`, donc `mapclassify>=2.11` et `numpy>=1.24,<2.0` sont insatisfaisables. `mapclassify` est exige par la serie SIG elle-meme (`MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt:16`) : l'image ne pouvait pas servir la serie qu'elle est censee servir sans lever la borne.

**Effet de la levee, mesure** (deux resolutions uv du meme jour, meme index ; A = `numpy>=1.24,<2.5`, B = `numpy>=1.24,<2.0` sans `mapclassify`, seule variante resolvable) : **sept** epinglages changent de version — `numpy` 1.26.4 → 2.4.6, `pandas` 3.0.6 → 3.1.2, `scipy` 1.17.1 → 1.18.1, `cvxpy` 1.7.5 → 1.10.0, `geopandas` 1.1.4 → 1.2.1, `rasterio` 1.4.4 → 1.5.2, `contourpy` 1.3.3 → 1.4.0. Deux paquets disparaissent de l'arbre (`click-plugins`, `cligj`), quatre n'apparaissent que sous numpy 2 (`mapclassify`, et `highspy`, `qdldl`, `sparsediffpy`, que tire `cvxpy` 1.10.0 d'apres les lignes `# via` du verrou). Les carnets concernes sont mesures : `geopandas` (3 carnets SIG), `rasterio` (2 carnets `GenAI/3D`), `pyproj` (2 carnets SIG), `mapclassify` (1 carnet SIG), `pyarrow` (4 carnets), `cvxpy` (7 carnets) ; `numpy`, `pandas` et `scipy` sont importes par 1195, 454 et 189 carnets respectivement (recensement initial sur 2979 carnets ; périmètre exact non conservé, contrairement au recensement des carnets versionnés du §6.3).

**Ce que la regeneration change par rapport au verrou du 2026-11-30** (comparaison des epinglages, 476 → 507) : **34 epinglages ajoutes**, **3 retires** (`sql-metadata`, `sqlglot`, `tinycss2`), **116 versions changees** sur les 473 paquets communs. Ces 116 ne sont pas toutes imputables a la levee : le verrou precedent datait du 2026-11-30 et l'amont a publie depuis ; **cinq** d'entre elles sont l'effet de la levee (`numpy`, `pandas`, `scipy`, `cvxpy`, `contourpy`) ; les deux autres paquets de la mesure isolee A/B, `geopandas` et `rasterio`, n'etaient pas dans le verrou precedent et comptent parmi les 34 ajouts. Les 34 ajouts sont les huit exigences que le fichier d'exigences portait sans epinglage (`geopandas`, `pyproj`, `shapely`, `rasterio`, `flipper`, `folium`, `realalg`, `xgboost`), les deux exigences entrees dans le fichier depuis le 2026-11-30 (`mapclassify`, `pysui`) et leurs dependances.

### 6.3 Le retrait de `semantic-kernel` de l'image (2026-12-21)

La voie (b) du §4 est **close**, et c'est une mesure, pas une opinion : la derniere version publiee de `semantic-kernel` (**1.48.0**, PyPI, mesuree le 2026-12-21) exige toujours `openapi_core<0.20,>=0.18`. « Passer tout sur la derniere version » ne retire donc **pas** `openapi-core` de l'image : c'est `semantic-kernel` qui le tire. La reponse du mainteneur (relayee par le coordinateur, message `ai01-c0394-ans-z13-po2023c2`) demandait justement de « passer tout sur la derniere pour l'enlever par le haut » ; la mesure montre que cette voie ne suffit pas, et c'est la voie (a) — le **retrait** — qui est appliquee.

L'exclusion est **declaree**, jamais manipulee a la main : `learning_image_policy.json` porte une exclusion `semantic-kernel` avec **motif et source** (meme mecanique que les deux exclusions deja declarees), l'emetteur retire le paquet de la projection du manifeste, et le verrou est regenere par l'outil (§7). Une borne sans spec, qui nomme un paquet absent du manifeste ou vise un paquet écarté est une **erreur** (exit 2).

**Effet mesure** (comparaison des epinglages, verrou de la branche a 507 epinglages → nouveau verrou a 472) :

| Mesure | Valeur |
|---|---|
| Epinglages | 507 → **472** |
| Paquets ajoutes | **0** |
| Paquets retires | **35** — la chaine `semantic-kernel` : `semantic-kernel`, `openapi-core`, `openapi-schema-validator`, `openapi-spec-validator`, `mcp`, `azure-ai-agents`, `azure-ai-projects`, `azure-core`, `azure-identity`, `azure-storage-blob`, `msal`, `msal-extensions`, `nanoarrow`, `av`, `aioice`, `aiortc`, `chardet`, `cloudevents`, `deprecation`, `dnspython`, `ifaddr`, `isodate`, `jsonschema-path`, `lazy-object-proxy`, `more-itertools`, `parse`, `pathable`, `prance`, `pybars4`, `pyee`, `pyjwt`, `pylibsrtp`, `pymeta3`, `pyopenssl`, `sse-starlette` |
| Versions changees | **5** : `kubernetes` 37.0.1 → 37.0.3, `pydantic` 2.13.5 → 2.14.4, `pydantic-core` 2.46.5 → 2.50.5, `referencing` 0.36.2 → 0.37.0, **`werkzeug` 3.1.1 → 3.1.9** |

Le gain vise est la **CVE** : `werkzeug 3.1.9` est au-dela du correctif `3.1.4` (§5), et l'avertissement R4 **disparait** du verdict. Le retrait modifie aussi `pydantic` et `pydantic-core` : `pydantic` est une exigence directe de l'image et de la série QuantConnect. En revanche, les épinglages suivants sont inchangés : `numpy` 2.4.6, `pandas` 3.1.2, `scipy` 1.18.1, `cvxpy` 1.10.0, `geopandas` 1.2.1, `rasterio` 1.5.2, `pyarrow`, `pyproj`, `shapely` (la comparaison des 5 versions listees ci-dessus les laisse hors du lot). La comparaison complete avec le verrou du 2026-11-30 (476 epinglages) donne **34 ajoutes, 38 retires et 110 versions changees** sur 438 paquets communs : c'est l'effet **cumulé** de la levee de la borne `numpy` (§6.2) et du retrait de `semantic-kernel`.

**Le cout, mesure** (recensement sur les **2731** carnets versionnes, 2026-12-21) : **39 carnets importent `semantic_kernel`** et ne tournent donc plus dans l'image — 14 `GenAI/SemanticKernel`, 9 `SymbolicAI/ArgumentAnalysis` (dont 4 dans son `_archive/`), 8 `GenAI/CaseStudies` (4 etudes de cas, version FR et EN), 2 `GenAI/Texte`, 2 `SciencesCalcul/Informatique/Compression`, 2 `cross-series/AgentSystems`, 1 `SymbolicAI/Lean`, 1 `QuantConnect/Python`. 17 autres carnets le **mentionnent** sans l'importer. Aucun de ces 39 carnets n'est couvert par les sept temoins de l'image (Python, .NET C#/F#/PowerShell, Rust, Lean, global 3.13) : le cout est donc porte par les carnets, pas par le jeu de témoins de l'image.

**Les garde-fous restent au vert** : `check_learning_lock_constraints.py` sort 0 avec `VERDICT : OK -- le verrou est coherent (derive mesuree, 0 avertissement(s))` et la note N1 (« ni `openapi-core` ni `semantic-kernel` dans le verrou » : la chaine `semantic-kernel -> openapi-core -> werkzeug` ne s'applique plus a ce verrou) ; l'emetteur sort 0 (`108 paquets, 3 ecarts`) ; les 64 tests des trois suites (organe, module pur, émetteur) passent.

### 6.4 Une borne de Python 3.9 n'entre pas dans une image en Python 3.12 (2026-12-22)

Le manifeste consolide declare depuis le 2026-12-22 `cryptography>=3.4,<44`. La borne haute a une seule origine : `MyIA.AI.Notebooks/IIT/requirements.txt`, qui la motive par son environnement dedie `ict-py39` (« dernier train Python 3.9 »). L'image est en Python 3.12 : elle n'a pas ce motif.

| Resolution du 2026-12-22 (memes options `uv`, meme point de depart) | `cryptography` |
|---|---|
| borne du manifeste, `>=3.4,<44` | **43.0.3**, qui porte trois failles de gravite haute (`GHSA-537c-gmf6-5ccf`, `CVE-2026-26007`, `CVE-2026-69249`) |
| borne de la politique, `>=3.4` | **51.0.1**, version deja epinglee |

`learning_image_policy.json` porte donc une deuxieme entree `bounds`, `cryptography>=3.4`, avec son motif et sa source, sur le modele de `numpy` (§6.2). C'est la meme situation dans les deux cas : une contrainte ecrite pour un environnement dedie, que la consolidation etend a l'image.

**La borne est aussi a revoir a sa source.** Le motif « dernier train Python 3.9 » ne correspond pas aux metadonnees publiees : les versions 44 a 51 de `cryptography` acceptent Python 3.9 (sauf 3.9.0 et 3.9.1), et 51.0.1 publie des roues `cp39-abi3` pour Linux et Windows (PyPI, mesure du 2026-12-22). L'environnement `ict-py39` reste donc sans necessite sur une version vulnerable. Corriger les deux declarations (`IIT/requirements.txt` et l'extra `[iit]` d'`ICT-Series/pyproject.toml`) demande de reconstruire cet environnement et de rejouer sa suite de tests : c'est un travail distinct de l'image.

**Effet sur le verrou** : 110 exigences lues au lieu de 108 (`cryptography` et `tokenizers` sont entrees au manifeste), **472 epinglages identiques**. Les deux paquets etaient deja dans l'arbre, tires par d'autres.

**spaCy est borne a la source, pas dans la politique.** L'option `--prerelease=allow` du verrou fait accepter toute pre-version : avec `spacy>=3.7.0`, la resolution prend `4.0.0.dev3`, pour laquelle aucun modele de langue n'est publie (`compatibility.json` d'`explosion/spacy-models` s'arrete a 3.8). Avec `spacy>=3.7.0,<4`, elle prend `3.8.21`, qui a ses quatre modeles francais. spaCy n'est pas encore au manifeste consolide, et une borne de politique qui nomme un paquet absent est une erreur : la borne est donc ecrite dans les deux fichiers d'exigences qui declarent spaCy (`NLP` et `QuantConnect`), et s'appliquera quand le manifeste les relira. Elle vaut aussi pour quiconque installe ces series hors de l'image.

## 7. Regenerer le verrou (quand la voie est ouverte)

La regenereation ne se fait **jamais** a la main (recipe du manifeste consolide, #28878 / #29501) :

Depuis la **racine du depot** (les chemins de l'emetteur sont absolus, seul `--uv-input` depend du repertoire courant) :

```bash
python scripts/notebook_tools/curriculum/emit_learning_requirements.py --write --uv-input .tmp/req-uv.txt
uv pip compile .tmp/req-uv.txt \
  --python-platform linux --python-version 3.12 --prerelease=allow \
  --extra-index-url https://download.pytorch.org/whl/cpu \
  --index-strategy unsafe-best-match --generate-hashes
```

Les quatre options `uv` (`linux`, `3.12`, `--prerelease=allow`, index CPU torch + `unsafe-best-match`) ne sont pas negociables : elles sont celles du verrou versionne.

L'en-tete du **verrou** versionne cite la meme commande vue de son propre dossier (`docker-configurations/notebook-runner/`) : le chemin à y écrire est `../../scripts/notebook_tools/curriculum/emit_learning_requirements.py` (et non `../../../`, qui resoudrait hors du depot). Ce chemin n'est pas verifie par l'organe (R5 compare les **empreintes**, pas la ligne de commande) : c'est une regle de lisibilite, a tenir a la main.

## 8. Comment re-mesurer la matrice

La matrice du §2 est un etat date. Pour la re-mesurer :

```bash
# bornes de `semantic-kernel` sur `openapi_core` (les 141 versions)
python - <<'PY'
import json, re, urllib.request
from packaging.version import Version
sk = json.load(urllib.request.urlopen("https://pypi.org/pypi/semantic-kernel/json"))
for v in sorted(sk["releases"], key=Version):
    d = json.load(urllib.request.urlopen(f"https://pypi.org/pypi/semantic-kernel/{v}/json"))
    for r in d["info"].get("requires_dist") or []:
        if re.search(r"openapi[-_]core", r, re.I):
            print(v, r)
PY

# bornes de `werkzeug` pour une version d'`openapi-core`
python -c "import json,urllib.request;d=json.load(urllib.request.urlopen('https://pypi.org/pypi/openapi-core/0.20.0/json'));print([r for r in d['info']['requires_dist'] if 'werkzeug' in r])"
```

Une re-mesure qui change la matrice doit mettre a jour les constantes du garde-fou **et** le §2 de ce document, dans la meme PR.
