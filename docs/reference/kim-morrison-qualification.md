# Qualification des travaux de Kim Morrison

> REFERENCE — pistes 1 à 5 de [#32388](https://github.com/jsboige/CoursIA/issues/32388) — dernière révision 2026-12-22
> Pistes 1 à 4 (compression, Hex, KnuthClaudeLean, données d'entraînement) : relevé de `myia-po-2024:CoursIA` du 2026-12-16, [commentaire de l'issue](https://github.com/jsboige/CoursIA/issues/32388#issuecomment-7767733398), découpé en [#32465](https://github.com/jsboige/CoursIA/issues/32465). Piste 5 (catégories et publications) : relevé de `myia-po-2023:CoursIA-2` du 2026-12-21.

## Statut des affirmations (pistes 1 à 4)

Les builds, exécutions, temps, contre-témoins et sorties `#print axioms` rapportés plus bas viennent du **relevé daté du 2026-12-16 et n'ont pas été rejoués**. Les scripts de démonstration de ce relevé (`prep.py`, `verify.py`, `check_axioms.lean`, cible `demo` ajoutée à une copie de `lean-zip`) ne sont pas versionnés : ces mesures ne sont donc pas reproductibles depuis ce dépôt seul.

Vérifié ou rejoué le **2026-12-22** :

- fichiers `LICENSE` et `lean-toolchain` des dix dépôts du tableau, lus aux révisions citées sur `raw.githubusercontent.com` ;
- énoncé de `zlib_decompressSingle_compress`, `lakefile.lean` et `lake-manifest.json` de `lean-zip` ; `Challenge.lean`, `Solution.lean`, `comparator.json`, `lake-manifest.json` et recherche de motifs dans `Basic.lean` de `KnuthClaudeLean` ; `lakefile.toml` de `leanprover/hex` ;
- les tailles produites par le `zlib` de Python (niveaux 6 et 1) pour cinq des sept jeux, et le contre-exemple `m = 2` de Knuth (détails dans les sections concernées).

Aucune compilation Lean n'a été faite le 2026-12-22. L'API GitHub et `codeload` étaient refusés par le proxy de la session : les dates de commit des révisions et le contenu complet des arbres n'ont pas été recontrôlés.

## Tableau des projets et publications

| Projet / publication | Révision | Licence | Nature | Ancrage CoursIA | Décision et justification |
| --- | --- | --- | --- | --- | --- |
| [`kim-em/lean-zip`](https://github.com/kim-em/lean-zip) | `7fed821e5befcde90be9d9e7f83cd44bf3ef12b3` | Apache-2.0 | DEFLATE en Lean, conteneurs zlib/gzip, CRC-32, Adler-32 ; toolchain v4.37.0 | parcours Compression (LZ77, codecs, compagnon Lean) ; `lean-zip` lui-même absent au 16/12 | **Retenue** (intégration) : matière du pli 03c, [#32465](https://github.com/jsboige/CoursIA/issues/32465) |
| [`kim-em/lean-zip-common`](https://github.com/kim-em/lean-zip-common) | `d52d880df5933416bc495a775d38ad17d8fcea86` | Apache-2.0 | socle partagé, dépendance de `lean-zip` | aucun | **Requise** par `lean-zip`, pas un sujet à part |
| [`kim-em/lean-zlib`](https://github.com/kim-em/lean-zlib) | `3fe776c308e2` | Apache-2.0 | interface FFI vers zlib C, streaming | aucun | **Écartée** : recoupe `lean-zip`, dépendance C |
| [`kim-em/lean-zstd`](https://github.com/kim-em/lean-zstd) | `7177537ed60e` | Apache-2.0 | interface FFI vers libzstd et décompression Zstandard en Lean avec spécifications | aucun | **Écartée pour le pli 03c** : autre format que DEFLATE, exige `libzstd-dev` (voir la correction ci-dessous) |
| [`kim-em/hex-dev`](https://github.com/kim-em/hex-dev) | `bf0df311784d` | Apache-2.0 | monorepo de développement de Hex ; toolchain v4.37.0-rc2 | lakes d'algèbre linéaire, sans usage de Hex | **Veille** : build non tenté |
| [`leanprover/hex`](https://github.com/leanprover/hex) | `d3dc6a9eb4c4` | Apache-2.0 | agrégateur publié ; toolchain v4.37.0-rc2 | [`Lean-11c`](../../MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-11c-Escalier-Algebre-Lineaire.ipynb) (sujet voisin) | **Veille** : build non tenté |
| [`leanprover/hex-lll`](https://github.com/leanprover/hex-lll) | `12a9089e2e` | Apache-2.0 | réduction LLL, avec un fournisseur FFI C ; toolchain v4.37.0-rc2 | aucun | **Veille**, avec Hex |
| [`kim-em/KnuthClaudeLean`](https://github.com/kim-em/KnuthClaudeLean) | `8e4ba6b54466` | Apache-2.0 | formalisation d'une décomposition en trois cycles hamiltoniens ; toolchain v4.37.0 | aucun carnet sur les cycles hamiltoniens en Lean | **Référence narrative** et veille : rejeu Comparator en attente |
| [`kim-em/lean-training-data`](https://github.com/kim-em/lean-training-data) | `518d14b76221` | Apache-2.0 | scripts d'extraction, « unmaintained » ; toolchain v4.16.0 | [`Lean-10`](../../MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-10-LeanDojo.ipynb), Lean-10b, [banc LeanDojo](../lean/18430-volet-b-leandojo-v2-bench.md) | **Écartée** : pas de corpus livré, scripts non maintenus, toolchain ancienne |
| Quatre publications arXiv (0704.1503, 1002.0168, 1501.06869, 2402.03637) | version arXiv non épinglée | droits non qualifiés ; PDF hors dépôt | catégories diagrammatiques et de fusion | Grothendieck, Serre100 | **Veille** : première page lue seulement (voir la piste 5) |

## Piste 1 — compression et preuves (`lean-zip`)

### Démonstration (relevé du 2026-12-16, non rejouée)

Build borné (WSL Ubuntu, `systemd-run --scope -p MemoryMax=8G -p MemorySwapMax=2G`, utilisateur non privilégié) : `lake build` réussi, 346 jobs, sortie 0. `lake env lean --run` échoue sur les primitives C externes (`Could not find native implementation of external declaration 'ByteArray.pushUInt64LE'`) : la démonstration passe par un exécutable natif (`lean_exe`). Le README amont écrit `Zip.Native.deflateRaw`, alors que le module déclare le namespace `Zip.Native.Deflate` (identifiant utilisé à la compilation : `Zip.Native.Deflate.deflateRaw`).

Jeux : [Le Horla](../../MyIA.AI.Notebooks/GenAI/Audio/04-Applications/datasets/le_horla_1887.txt) en fins de ligne LF (16 Kio et 128 Kio de tête) ; pseudo-aléatoire `random.Random(20261216).randbytes(16384)` et `random.Random(20261217).randbytes(65536)` ; mélange de quatre blocs de 4 Kio alternant texte et aléa ; entrée vide et un octet. Comparaison indépendante : module `zlib` de Python, qui s'appuie sur zlib C.

- Aller-retour Lean : réussi pour les 7 jeux et les 4 formats (zlib niveaux 6 et 1, gzip niveau 6, DEFLATE brut niveau 6).
- Interopérabilité : les sorties Python (niveaux 6 et 1) sont relues par `ZlibDecode.decompress` ; les 28 sorties Lean sont relues octet pour octet par Python.

Tailles compressées en octets :

| Jeu | Entrée | Lean zlib L6 | Python zlib L6 | Lean zlib L1 | Python zlib L1 | Lean gzip L6 | Lean DEFLATE L6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| vide | 0 | 8 | 8 | 8 | 8 | 20 | 2 |
| un octet | 1 | 9 | 9 | 9 | 9 | 21 | 3 |
| Horla 16 Kio | 16384 | 7393 | 7369 | 8138 | 8047 | 7405 | 7387 |
| aléatoire 16 Kio | 16384 | 16395 | 16395 | 16395 | 16395 | 16407 | 16389 |
| Horla 128 Kio | 131072 | 51667 | 51425 | 61862 | 60620 | 51679 | 51661 |
| aléatoire 64 Kio | 65536 | 65552 | 65562 | 65552 | 65562 | 65564 | 65546 |
| mélange 16 Kio | 16384 | 8781 | 8768 | 9110 | 9032 | 8793 | 8775 |

**Rejeu du 2026-12-22** (Python 3.13.18, zlib 1.3) : les colonnes « Python zlib » des jeux vide, Horla 16 et 128 Kio, aléatoire 16 et 64 Kio sont retrouvées à l'octet près. Les jeux « un octet » et « mélange » n'ont pas été rejoués (contenu exact non décrit) ; aucune colonne Lean n'a été rejouée.

Sur les jeux structurés, `lean-zip` reste proche de zlib C sans le dépasser ; sur le pseudo-aléatoire, aucun des deux ne compresse. Temps natifs d'une exécution unique au niveau 6 : de 0 à 6 ms selon le jeu. Ce n'est pas un banc de mesure et aucune conclusion de performance n'en est tirée.

### Contre-témoins (relevé du 2026-12-16, non rejoués)

| Jeu | Flux tronqué à la moitié | Octet en position 4 altéré (XOR 0xFF) | `maxOutputSize = taille - 1` |
| --- | --- | --- | --- |
| vide | `Zlib: input too short` | `Zlib: Adler32 mismatch: expected 4278190081, got 1` | sans objet |
| un octet | `Zlib: input too short` | `Inflate: invalid distance code 31` | `Inflate: output exceeds maximum size` |
| Horla 16 Kio | `BitReader: unexpected end of input` | `Inflate: oversubscribed Huffman code` | `Inflate: output exceeds maximum size` |
| aléatoire 16 Kio | `BitReader: unexpected end of input reading bytes` | `Inflate: stored block length check failed` | `Inflate: output exceeds maximum size` |
| Horla 128 Kio | `BitReader: unexpected end of input` | `Inflate: oversubscribed Huffman code` | `Inflate: output exceeds maximum size` |
| aléatoire 64 Kio | `BitReader: unexpected end of input reading bytes` | `Inflate: stored block length check failed` | `Inflate: output exceeds maximum size` |
| mélange 16 Kio | `Inflate: invalid Huffman code` | `Inflate: invalid Huffman code` | `Inflate: output exceeds maximum size` |

Aucun flux altéré de cet essai n'est accepté. Le message d'erreur d'une troncature dépend des données.

### Frontière de preuve et base de confiance

- **Théorème** (`Zip/Spec/ZlibCorrect.lean`, relu le 22/12) : `zlib_decompressSingle_compress (data : ByteArray) (level : UInt8) (maxOutputSize : Nat) (hsize : data.size ≤ maxOutputSize) : ZlibDecode.decompressSingle (ZlibEncode.compress data level) maxOutputSize = .ok data`. L'aller-retour n'est prouvé que sous `data.size ≤ maxOutputSize` (borne par défaut des décompresseurs : 1 Gio).
- **Hors du théorème** : la conformité aux RFC 1950 et 1951. L'accord avec zlib C est mesuré, pas prouvé.
- **Base de confiance** : noyau Lean et primitives C de `c/` (quatre `extern_lib` dans le `lakefile.lean`, sans bibliothèque externe). Selon le relevé, leurs corps de référence Lean sont prouvés et la correspondance C est vérifiée par la suite de conformité : le code C n'est pas prouvé.
- **Axiomes** : le relevé ne rapporte pas de `#print axioms` pour ce théorème. L'absence de `sorry` et les « plus de 1100 théorèmes » sont les annonces du README, non recomptées.
- **Limites** : tampon entier, pas de streaming ; pas de dictionnaire prédéfini ; les bits émis par `deflateRaw` ne font pas partie de l'interface stable ; pas de LZMA ni LZMA2.

**Correction du relevé du 2026-12-16** : il décrit `lean-zstd` comme un binding sans théorème de correction. À la révision `7177537ed60e`, le README annonce une décompression en Lean avec preuves, et `Zstd/Spec/` contient bien des théorèmes. `Zstd/Spec/XxHash.lean` porte trois `sorry` sur des vecteurs de test, que le fichier dit vérifiés à l'exécution. La portée de ces théorèmes n'a pas été examinée ; un futur sujet Zstandard devra le faire avant de conclure.

## Piste 2 — algèbre calculatoire (Hex)

Analyse sans build (relevé du 2026-12-16) :

- `leanprover/hex` est un agrégateur : son `lakefile.toml` requiert à `v0.15.0` 62 bibliothèques Hex (35 de calcul et 27 `*Theory`), plus Mathlib et Batteries (recompté le 22/12). `hex-dev` est le dépôt de développement.
- Les bibliothèques de calcul sont annoncées sans Mathlib, les preuves de correspondance vivant dans les `*-theory`.
- `hex-lll` compile un fournisseur C (`lean_hexlll_provider.c`, `-ldl` hors Windows) : une partie de la chaîne d'exécution n'est pas en Lean.
- Exemples du README, **non exécutés** : `M.det` d'une matrice 3×3 donnant 4 ; `lllNative.firstShortVector L (3/4)` avec `decide +kernel`.
- Hypothèses, axiomes et périmètre des preuves des algorithmes Hex : **non examinés**.

**Décision : veille**, sans sous-issue. Bénéfice distinct possible : du calcul algébrique sans dépendance à Mathlib. **Prochaine étape** : dans un lake jetable, `require hex from git "https://github.com/leanprover/hex" @ "d3dc6a9eb4c4"`, construire une seule cible (`HexMatrix` ou `HexLLL`), rejouer `M.det = 4`, lire `#print axioms`, puis essayer une entrée qui ne satisfait pas les préconditions.

## Piste 3 — `KnuthClaudeLean`

- **Énoncé** (`Challenge.lean`) : sur les sommets `(ZMod m)^3`, avec un arc pour l'ajout de 1 à une coordonnée, le théorème `ClaudesCycles.hamiltonian_arc_decomposition` affirme, sous `Odd m` et `1 < m`, l'existence de trois cycles hamiltoniens orientés qui utilisent chaque arc exactement une fois. Mathlib est épinglé à `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- **Preuve** : `Solution.lean` délègue à `KnuthClaudeLean/Basic.lean` (1732 lignes). La recherche de `sorry`, `native_decide`, `^axiom`, `decide_cbv`, `set_option`, `unsafe`, `implemented_by` et `@[extern]` dans `Basic.lean` ne rend rien (rejouée le 22/12). `Challenge.lean` contient le `sorry` attendu d'un énoncé à remplir.
- **Build et axiomes** (relevé du 16/12, non rejoués) : `lake build Challenge Solution KnuthClaudeLean` réussi, 2559 jobs ; `#print axioms` rend `[propext, Classical.choice, Quot.sound]`, soit la liste `permitted_axioms` de `comparator.json`, sans `sorryAx`.
- **Comparator : non rejoué.** Le README indiquait au 16/12 que Comparator n'était tagué que jusqu'à `v4.35.0`. Le 22/12, `leanprover/comparator` ne sert toujours rien à la référence `v4.37.0`. Rejeu à faire dès que ce tag existe.
- **Base de confiance du contrôle** : noyau Lean, imports Mathlib, `Challenge.lean` comme énoncé à relire par un humain, Comparator avec `landrun` et `lean4export`.

**Hypothèses mises à l'épreuve** : pour `m = 2`, l'énumération exhaustive des permutations des trois directions en chacun des 8 sommets ne donne **aucune** décomposition (279 936 cas en fixant le sommet (0,0,0) ; rejouée le 22/12, ainsi que les 1 679 616 cas sans cette réduction). La parité ne peut donc pas être simplement retirée ; ce cas ne dit rien des autres `m` pairs. Pour `m = 1`, `support = Finset.univ` est impossible, le support de l'identité étant vide.

**Décision : référence narrative et veille.** Un hommage pédagogique (construction, preuve vérifiée, confiance dans l'énoncé) se propose après le rejeu Comparator.

## Piste 4 — données d'entraînement (`lean-training-data`)

Le dépôt livre des scripts (`declaration_types`, `premises`, `goal_comments`, `training_data`, `comment_data`, `tactic_benchmark`, `export_infotree`) et pas de corpus : le relevé du 16/12 n'y trouve que `Examples/calc.json`. Le README amont le déclare « unmaintained ». `goal_comments --edit` **réécrit les fichiers sources** : ne pas le lancer sur un arbre à préserver. Aucun script n'a été exécuté : la fidélité des états exportés n'est pas mesurée. Les droits d'un corpus extrait dépendraient des bibliothèques sources, et la contamination entraînement/test reste à traiter si une extraction était un jour entreprise.

**Décision : écartée**, sans sous-issue.

## Découpage des pistes 1 à 4

Une seule sous-issue : [#32465](https://github.com/jsboige/CoursIA/issues/32465), pli 03c DEFLATE/zlib/gzip sous Lean (`Part of #18706`), avec `lean-zip` épinglé à `7fed821e5befcde90be9d9e7f83cd44bf3ef12b3` : fonctions réelles, mêmes données que ci-dessus, contre-témoins, `#print axioms`, frontière entre aller-retour prouvé et conformité mesurée, exercices en français. Deux préalables au 16/12 :

- le lake [`Compression_lean/`](../../MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/README.md) épingle `v4.33.0` alors que `lean-zip` demande `v4.37.0` : montée de toolchain ou lake dédié ;
- le pli ne s'ouvre qu'après l'arbitrage D6 sur [#18706](https://github.com/jsboige/CoursIA/issues/18706). `lean-zip` n'exige ni 7-Zip ni bibliothèque C externe, mais ne couvre pas le pli 03b (LZMA), pour lequel D6 reste entière.

Aucune source, donnée ni publication amont n'est copiée dans le dépôt. Les licences relevées sont des lectures de fichiers, pas un avis juridique.

## Piste 5 — ce qui est mesuré, et ce qui ne l'est pas

Toutes les affirmations de la piste 5, jusqu'à la fin de cette note, viennent d'une lecture à la source le 2026-12-21 (API arXiv, API GitHub, `git ls-tree`/`git grep` sur `origin/main` `d41d24471e`, première page des quatre PDF archivés) et n'ont pas été rejouées le 22/12. Aucune compilation n'a été faite, aucun énoncé des papiers n'a été vérifié au-delà de l'abrégé lu sur la première page, et aucun PDF n'est redistribué dans le dépôt (bibliographie partagée, hors Git). La lecture profonde des quatre publications archivées est le grain suivant, pas celui-ci.

## Correction d'abord : le catalogue arXiv du body n'est pas celui de Kim Morrison

Le body de #32388 renvoie vers `https://arxiv.org/a/morrison_s_1.html`. Mesuré le 2026-12-21 : cette page est le catalogue de **Scott Morrison** (37 entrées ; première entrée : Freedman, Gompf, Morrison, Walker, *Man and machine thinking about the smooth 4-dimensional Poincaré conjecture*, 0906.5177). `morrison_k_1.html` est celui de **Kent Morrison** (15 entrées). Kim Morrison ne figure sur aucune des deux pages comme auteur principal ; il apparaît en co-auteur sur plusieurs entrées de la page de Scott Morrison, ce qui explique la confusion.

Le catalogue correct a été construit par l'API arXiv (`au:"Kim_Morrison"`, 35 retours). L'API assortit le nom de famille sans toujours exiger le prénom : 7 retours sont des papiers de Scott Morrison sans Kim Morrison dans la liste des auteurs (0808.0764, 1003.0022, 1308.5723, 1701.00567, 1709.05023, 1809.09782, 1810.06076) et ont été écartés. Restent **28 papiers où Kim Morrison figure dans la liste des auteurs**, de 2001 à 2024, dominés par la théorie des subfacteurs, les catégories de fusion et les catégories diagrammatiques.

## Inventaire des publications (28, Kim Morrison auteur)

| Année | arXiv | Titre | Auteurs |
|---|---|---|---|
| 2001 | math/0105161 | An Introduction to Pull-backs of Bundles and Homotopy Invariance | Kim Morrison |
| 2001 | math-ph/0106007 | Classifying Spinor Structures | Kim Morrison |
| 2006 | math/0606542 | The Karoubi envelope and Lee's degeneration of Khovanov homology | Bar-Natan, Morrison |
| 2006 | math/0612754 | On Khovanov's cobordism theory for su(3) knot homology | Morrison, Nieh |
| 2007 | math/0701339 | Fixing the functoriality of Khovanov homology | Clark, Morrison, Walker |
| 2007 | 0704.1503 | A Diagrammatic Category for the Representation Theory of U_q(sl_n) | Kim Morrison (thèse UNSW) |
| 2009 | 0906.5177 | Man and machine thinking about the smooth 4-dimensional Poincaré conjecture | Freedman, Gompf, Morrison, Walker |
| 2009 | 0909.4099 | Constructing the extended Haagerup planar algebra | Bigelow, Morrison, Peters, Snyder |
| 2010 | 1002.0168 | Non-cyclotomic fusion categories | Morrison, Snyder |
| 2010 | 1004.0665 | Cyclotomic integers, fusion categories, and subfactors | Calegari, Morrison, Snyder |
| 2010 | 1007.1730 | Subfactors of index less than 5, part 1: the principal graph odometer | Morrison, Snyder |
| 2010 | 1007.2240 | Subfactors of index less than 5, part 2: triple points | Morrison, Penneys, Peters, Snyder |
| 2010 | 1009.5025 | The blob complex | Morrison, Walker |
| 2011 | 1109.3190 | Subfactors of index less than 5, part 3: quadruple points | Izumi, Jones, Morrison, Snyder |
| 2012 | 1208.3637 | Constructing spoke subfactors using the jellyfish algorithm | Morrison, Penneys |
| 2012 | 1210.6437 | Webs and quantum skew Howe duality | Cautis, Kamnitzer, Morrison |
| 2013 | 1304.6141 | The classification of subfactors of index at most 5 | Jones, Morrison, Snyder |
| 2013 | 1310.8566 | 1-supertransitive subfactors with index at most 6+1/5 | Liu, Morrison, Penneys |
| 2014 | 1406.2389 | Subfactors of index exactly 5 | Izumi, Morrison, Penneys, Peters, Snyder |
| 2014 | 1406.3401 | 2-supertransitive subfactors at index 3+√5 | Morrison, Penneys |
| 2015 | 1501.06869 | Categories generated by a trivalent vertex | Morrison, Peters, Snyder |
| 2015 | 1509.00038 | The classification of subfactors with index at most 5 1/4 | Afzaly, Morrison, Penneys |
| 2019 | 1902.06165 | Rank-finiteness for G-crossed braided fusion categories | Jones, Morrison, Nikshych, Rowell |
| 2019 | 1907.12194 | Invariants of 4-manifolds from Khovanov-Rozansky link homology | Morrison, Walker, Wedrich |
| 2019 | 1910.03178 | Extension theory for braided-enriched fusion categories | Jones, Morrison, Penneys, Plavnik |
| 2021 | 2108.06561 | Kashaev–Reshetikhin Invariants of Links | Chen, McPhail-Snyder, Morrison, Snyder |
| 2024 | 2401.06600 | Invariants of surfaces in smooth 4-manifolds from link homology | Morrison, Walker, Wedrich |
| 2024 | 2402.03637 | Towards the quantum exceptional series | Morrison, Snyder, Thurston |

Périodiques publiés : l'API arXiv ne donne que le préprint ; la qualification de chaque version publiée (journal, année, DOI) n'a pas été faite ici et ne doit pas être déduite de la date arXiv.

## Contributions Mathlib : le dépôt a déménagé, l'activité est massive

`leanprover/mathlib4` répond 404 sur GitHub et sur l'API (mesuré le 2026-12-21). Le dépôt Mathlib 4 vit à **`leanprover-community/mathlib4`** (HTTP 200). L'inventaire a donc été fait sur ce dépôt, endpoint `commits?author=kim-em` : **300 commits sur les trois premières pages** de 100, le plus ancien remontant à 2025-10-25. La profondeur réelle de l'historique n'a pas été épuisée ; le chiffre est un plancher mesuré, pas un total.

La nature du travail, à ce plancher : une large part de maintenance (CI, linters, documentation, `chore`), et des contributions mathématiques substantielles, dont celles qui touchent aux catégories :

| Date | Commit | Travail |
|---|---|---|
| 2026-12-10 | `adb3e4e3` | ModuleCat : cohérence du pushforward sans identifier les bracketings de foncteur (#43569) |
| 2026-09-22 | `a379806d` | CategoryTheory : isomorphismes de compatibilité `Functor.op` manquants (#43567) |
| 2026-09-09 | `141ad76b` | CategoryTheory/Limits : `compEvaluation` dans `limitIsoFlipCompLim` (#43568) |
| 2026-07-02 | `42e335ab` | CategoryTheory/Limits/WeakLimits : renommage des théorèmes de pullbacks faibles (#41266) |
| 2026-07-02 | `a22faf7b` | CategoryTheory/Preadditive/LeftExact : noms de déclarations dans la docstring du module (#41270) |
| 2026-05-29 | `0278d6b7` | CategoryTheory/Monoidal/Rigid : produit tensoriel des pairings exacts (#32942) |
| 2026-04-21 | `9f004422` | RingTheory/HopfAlgebra : l'antipode est un anti-homomorphisme (#34969) |
| 2026-04-07 | `5f1d2372` | Analysis/Polynomial/MahlerMeasure : inégalité de Landau et borne de Mignotte (#37349) |

Ce relevé ne dit rien sur le statut (mainteneur, reviewer) de kim-em : il n'a pas été vérifié ici. Il dit seulement que la contribution Mathlib de Kim Morrison est actuelle, volumineuse et partiellement catégorique — pas un inventaire clos des théorèmes ajoutés.

## Ancres existantes dans CoursIA

Mesurées sur `origin/main` `d41d24471e` :

- **Grothendieck** (`MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/`) : `GROTH-01-Categories-Mathlib-Lean.ipynb` (catégories Mathlib), `GROTH-09-Sites-Topologies-Python.ipynb`, `GROTH-10-SheavesOnSpaces-Python.ipynb` — c'est le réceptacle naturel d'une piste catégories.
- **Serre100** : `04-lemme-yoneda-categories-finies.ipynb`.
- **Une seule mention de Kim Morrison dans tout le dépôt** : `MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean/Conway/CHSHQuantum.lean:16` — « Kim Morrison », à propos de la décomposition en somme de carrés (CHSH). Aucun carnet, aucune documentation ne cite ses papiers de catégories.

## Publications sélectionnées, archivées et lues (première page)

Quatre publications, choisies pour la proximité avec les ancres Grothendieck/Serre100 et la représentativité (thèse diagrammatique, catégories de fusion, catégories trivalentes, série exceptionnelle récente). Toutes archivées dans `Symbolic/Category Theory and Semiphysics/` du gisement partagé, identité vérifiée sur la première page (`pdftotext -f 1 -l 1`), empreintes dans `Bibliographie-travaux/2026-12-21-provenance-morrison-32388.csv`.

| Publication | Chemin GDrive | Ce que porte la première page (abrégé lu, rien au-delà) |
|---|---|---|
| Morrison (2007), arXiv 0704.1503 | `Symbolic/Category Theory and Semiphysics/2007 - Morrison - A Diagrammatic Category for the Representation Theory of Uq(sl_n).pdf` | Thèse de doctorat UNSW ; catégorie diagrammatique pour la représentation de U_q(sl_n). |
| Morrison, Peters, Snyder (2015), arXiv 1501.06869 | `Symbolic/Category Theory and Semiphysics/2015 - Morrison Peters Snyder - Categories generated by a trivalent vertex.pdf` | Classification des catégories trivalentes non-dégénérées sur C, générées par un objet simple auto-dual symétrique ; dimension de Hom bornée. |
| Morrison, Snyder (2010), arXiv 1002.0168 | `Symbolic/Category Theory and Semiphysics/2010 - Morrison Snyder - Non-cyclotomic fusion categories.pdf` | Contre-exemple à la question d'Etingof–Nikshych–Ostrik : des catégories de fusion ne sont pas toutes définies sur un corps cyclotomique. |
| Morrison, Snyder, Thurston (2024), arXiv 2402.03637 | `Symbolic/Category Theory and Semiphysics/2024 - Morrison Snyder Thurston - Towards the quantum exceptional series.pdf` | Une relation de skein quantique à deux paramètres sur les graphes trivalents, spécialisant les algèbres de Lie exceptionnelles. |

Les trois autres papiers proches des ancres — *The blob complex* (1009.5025), *Webs and quantum skew Howe duality* (1210.6437), *Rank-finiteness for G-crossed braided fusion categories* (1902.06165) — restent à archiver avant toute utilisation ; ils ne sont pas cités comme lus.

## Découpage proposé (à arbitrer, non livré)

1. **Lecture profonde des quatre publications archivées** (au-delà de la première page) et confrontation terme à terme avec `GROTH-01` : ce qu'une catégorie diagrammatique apporte que le formalisme Mathlib des catégories ne porte pas déjà. Grain DEEP, sans édition de carnet avant lecture.
2. **Archivage des trois papiers voisins** listés ci-dessus, puis même confrontation.
3. **Inventaire Mathlib exhaustif** (au-delà des 300 commits mesurés) si un carnet GROTH cite du code Mathlib de kim-em : les références exactes (fichier, théorème, révision épinglée) doivent alors être datées, pas seulement les numéros de PR.

Aucune de ces étapes ne justifie un nouveau carnet tant que la lecture profonde n'a pas montré un apport distinct de `GROTH-01`, `GROTH-09` et `Serre100/04`. La question que la piste 5 laisse ouverte est précisément celle-là : Kim Morrison apporte des catégories *diagrammatiques* et des catégories de fusion, là où nos ancres portent les catégories abstraites et les faisceaux — le pont n'est pas établi ici.
