> REFERENCE — vivante — dernière révision 2026-12-22

# Scanner de jetons de chemin cités — `scripts/ci/check_cited_paths.py`

**Tranche T3 de l'issue [#26793](https://github.com/jsboige/CoursIA/issues/26793).**

L'organe des liens (`scripts/check_docs_links.py`) vérifie les **liens markdown**
(`[texte](chemin.md)`). Il ne voit pas les chemins **cités en clair** : une cellule
de carnet qui écrit « voir `…` », un commentaire de code qui nomme `…`, une table
qui liste un fichier. Ces citations meurent aussi — et jusqu'ici, aucun organe ne
les voyait. Deux exemples de la forme que le scanner relèvera :

```text
scripts/ict25a_scaleup_grpo.py
docs/BONDAREVA_FARKAS_PLAN.md
```

Ce scanner couvre ce manque. Il est le **complément** de l'organe des liens, pas
son doublon : le lien markdown est retiré de la ligne avant le scan des jetons,
pour qu'un même chemin ne soit pas compté deux fois.

---

## Ce que l'organe voit

| Surface | Fichiers | Ce qui est lu |
|---|---|---|
| `md-prose` | `.md`, `.qmd` | prose hors lien markdown et hors bloc de code fence |
| `notebook` | `.ipynb` | **toutes** les cellules (markdown **et** code) |
| `code-comment` | `.py`, `.lean`, `.cs` | commentaires (jamais le code lui-même) |

Seuls les fichiers **suivis par git** sont lus : un scratch de lane, un artefact
de build ou une copie de travail ne doivent pas changer le verdict.

## La forme d'un jeton

Un jeton est un chemin : au moins un `/`, une extension connue
(`md`, `qmd`, `ipynb`, `py`, `lean`, `cs`, `json`, `yml`, `yaml`, `sh`, `ps1`,
`txt`, `toml`, `ini`), et des segments qui commencent par une lettre, un chiffre
ou un tiret bas. La forme est celle de l'organe des liens, dont elle étend
seulement l'ensemble des extensions.

**Mesure sur `refs/pull/33751/head` (`5f2cd53b`, 22/12) : 26 835 occurrences
dans 10 594 fichiers** — 15 921 excusées par famille et **400 non résolues**
(la baseline est réécrite à cette mesure, § La baseline).

## L'ancrage : deux politiques, pas une

Un chemin cité se résout par **deux** règles distinctes.

1. **Chemin explicitement ancré** (`./`, `../`) : il se résout contre le fichier
   qui cite, sans plus. L'auteur a dit où il allait.
2. **Chemin non ancré** : il se résout sous **l'échelle des ancêtres** — le
   dossier du fichier qui cite, puis ses parents, jusqu'à la racine du dépôt.
   C'est la convention usuelle des chemins relatifs : `scripts/...` cité depuis
   une série désigne le `scripts/` de **cette** série, pas celui de la racine.

Cette deuxième règle est ce qui distingue une citation résolue d'une citation
morte. Sans elle, un chemin cité depuis un paquet Lean comme
`MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/tests/test_real_geometry_bridge.py`
serait déclaré mort alors qu'il existe dans ce paquet : la mesure l'a montré —
l'échelle des ancêtres fait passer les non-résolus de 733 à 451.

L'**existence** n'est pas réimplémentée : c'est `check_link`, l'oracle des
liens, qui répond à chaque ancrage.

## Les six familles d'exclusion

Chaque famille est **nommée dans le code** (`FAMILLES_EXCLUSION`) et dans cette
page. L'ordre d'application va du plus spécifique au plus général ; une
exclusion plus générale ne masque jamais une raison plus précise.

| Famille | Règle | Occurrences excusées |
|---|---|---|
| `arbre-de-test` | le fichier qui cite est une fixture : une fixture est une valeur, pas une citation | 1 851 |
| `outil-embarque` | le fichier vit dans l'arbre d'un outil tiers livré dans le dépôt (`Roo-Code/`, `Claude-Code/`, `Claw-Systems/`) : ses chemins sont ceux de l'outil | 4 061 |
| `page-generee` | la page porte l'en-tête de production (`<!-- FICHIER GENERE -->`) : elle est régénérée après le merge, la corriger à la main est interdit | 232 |
| `sortie` | le texte précède le chemin d'un marqueur de sortie (`--out`, `open(`, `write_text(`…) : le chemin désigne ce que le code va écrire | 1 176 |
| `sortie-prefixe` | le chemin commence par un répertoire de sortie (`results/`, `outputs/`, `cache/`, `.tmp/`…) | 146 |
| `arbre-tiers` | le premier segment n'est pas une entrée de notre dépôt : le chemin désigne l'arbre d'un tiers | 8 415 |
| `gabarit-illustratif` | la tige du nom de base est un gabarit (`notebook`, `foo`, …) : « corriger » fabriquerait une citation | 33 |
| `local-non-versionne` | chemin propre à une machine, non versionné (`.claude/local/`, …) | 7 |

**Total excusé : 15 921 occurrences.**

## Le reliquat : 400 jetons non résolus

C'est la mesure que la tranche T4 traitera en lots. Elle est produite par
l'organe, elle n'est pas annoncée à l'avance.

| Surface | Jetons |
|---|---|
| `md-prose` | 165 |
| `code-comment` | 120 |
| `notebook` | 115 |

| Premier segment | Jetons |
|---|---|
| `scripts/` | 137 |
| `docs/` | 111 |
| `MyIA.AI.Notebooks/` | 80 |
| `../` | 32 |
| `.github/` | 14 |
| `.claude/` | 8 |
| `tests/` | 8 |
| `slides/` | 8 |
| `.` / `translations/` | 2 |

Le reliquat n'est pas homogène ; un échantillon lu à la main montre au moins
trois classes. T4-b (tranche de #26793) les a triées, classe par classe :

- **exemple illustratif** — `.claude/agents/notebook-validator.md:48` cite un
  gabarit, pas un carnet :

  ```text
  MyIA.AI.Notebooks/ML/notebook.ipynb
  ```

  → famille nommée **`gabarit-illustratif`** : la tige du nom de base
  (`notebook`, `foo`, `new_topic`, …) appartient à un ensemble de gabarits ;
  « corriger » fabriquerait une citation.
- **fichier local non versionné** — un chemin propre à une machine, donc pas
  vérifiable en CI :

  ```text
  .claude/local/arbitrations-user.md
  ```

  → famille nommée **`local-non-versionne`** : liste nommée, pas regexp —
  chaque entrée est une règle gitignore mesurée (`.claude/local/`,
  `.claude/settings.local.json`).
- **chemin relatif au répertoire d'exécution d'un dépôt tiers** — les
  documents de `docs/transients/` issus de la campagne `inventaire externe
  #18220` citent des chemins relatifs au répertoire d'exécution du dépôt
  externe ; ils ne peuvent pas résoudre contre notre arbre, et les « corriger »
  fabriquerait une citation vers chez nous :

  → famille nommée **`inventaire-externe`** : le document porte en en-tête
  (12 premières lignes) le marqueur `inventaire externe #<campagne>` +
  `Source :` ; c'est la déclaration, pas une mention dans le corps, qui ouvre
  la famille.

La troisième classe du reliquat — **déplacement de fichier** — reste à traiter
par correction, pas par exclusion ; elle reste dans la baseline :

- **déplacement de fichier** — `.claude/rules/anti-regression.md:23` cite un
  document qui a changé d'emplacement :

  ```text
  docs/anti-regression-detail.md  ->  docs/reference/anti-regression-detail.md
  ```

  c'est une citation **morte**, invisible pour l'organe des liens puisqu'elle
  n'est pas un lien.

## La baseline et le contrôle positif qui mord

- **Baseline** : `scripts/tests/baseline_cited_paths.json` fige les **400
  jetons connus** mesurés sur `refs/pull/33751/head` (`5f2cd53b`, 22/12) avec
  la détection des chemins par segments ancrés à la racine (#31335) : la
  réécriture absorbe un jeton nouveau que cette détection relève
  (`TWEETY_DIR / "scripts" / "download_tweety_tools.py"`, mort). L'organe sort
  en **1** sur un jeton **nouveau** hors baseline, en **0** sinon. La baseline
  est donc le « contrat de non-régression » de l'organe, et elle se rétrécit à
  mesure que T4 traite le reliquat.
- **Contrôle positif** : `--expect-broken N` sort en **0 si et seulement si** le
  nombre de jetons non résolus vaut exactement `N` **et** qu'aucun jeton
  **nouveau** n'est apparu hors baseline. Le cardinal seul n'est pas une preuve :
  un jeton nouveau compense un jeton disparu, le total reste le même, et le
  contrôle positif dirait « conforme » sur une régression. Sans lui, « aucun
  jeton cassé » serait indiscernable d'un chemin de détection mort — un scanner
  qui ne regarde plus rien rend le même verdict qu'un dépôt sain.
  Mesure du 22/12 : `--expect-broken 400` conforme (0 nouveau hors baseline).
- **Code de sortie de l'instrument** : un **2** dit « je n'ai rien mesuré ».
  Il sort quand `git ls-files` échoue (racine qui n'est pas un dépôt) ou quand
  il ne rend aucun fichier alors que la racine en est un : un scan vide est une
  **panne**, pas le verdict « sain » d'un dépôt que l'organe n'a pas lu. Le **1**
  reste le verdict « j'ai mesuré et j'ai trouvé un défaut ».

La preuve que ce témoin mord est une **contre-épreuve par mutation** : chaque
détection a été désactivée à tour de rôle, et le témoin doit tomber.

| Mutation | Effet mesuré |
|---|---|
| retrait de `.py` dans la liste des extensions | 4 tests tombent, dont le contrôle positif |
| désactivation de l'échelle des ancêtres | 1 test tombe (`test_le_chemin_resolu_par_l_echelle_des_ancetres`) |
| `tracked_files` rend `[]` au lieu de lever (`git ls-files` en échec) | 1 test tombe (`test_un_scan_vide_est_une_erreur_d_instrument`) |
| `tracked_files` rend `[]` sur un dépôt sans fichier suivi | 1 test tombe (idem) |
| retrait du veto « un jeton nouveau échoue le contrôle positif » | 1 test tombe (`test_le_controle_positif_mord_quand_un_jeton_remplace_un_autre`) |

## Commandes

```bash
# verdict complet (rc 1 si un jeton nouveau hors baseline)
python scripts/ci/check_cited_paths.py

# contrôle positif : rc 0 si et seulement si 400 jetons non résolus
# ET aucun jeton nouveau hors baseline
python scripts/ci/check_cited_paths.py --expect-broken 400

# mode diff (#31710) : rc 1 si la PR introduit un jeton nouveau hors baseline ;
# les révisions sont lues par git, sans checkout
python scripts/ci/check_cited_paths.py --base "$BASE_SHA" --head "$HEAD_SHA"

# rc 2 : l'instrument n'a rien mesuré (racine illisible, dépôt sans fichier)
python scripts/ci/check_cited_paths.py --repo-root <racine sans depot>

# re-freezer la baseline (après un traitement du reliquat)
python scripts/ci/check_cited_paths.py --write-baseline

# sortie machine
python scripts/ci/check_cited_paths.py --json
```

Durée mesurée : **~1 min** (scan complet de l'arbre suivi par git, hors baseline).

## Câblage en CI

L'organe est câblé depuis #31710 : le step « Chemins cités (diff de PR) » de
`.github/workflows/always-on-guards.yml` lance `--base "$BASE_SHA" --head
"$HEAD_SHA"` sur les pull requests, sous un plafond interne de 540 s — un
dépassement finit en rouge nommé « mesure incomplète », jamais en vert muet.
Le mode diff ne voit que les fichiers touchés par la PR, ce qui le rend
compatible avec le budget du job ; le scan complet reste la mesure de la
baseline.

Le déplacement de sous-arbre passe par le même organe : `move_subtree.py`
(#31544) appelle `check_cited_paths` en post-contrôle après un déplacement, et
l'invariant I2 y est respecté — les cellules de code ne sont jamais
réécrites par le déploiement, la détection des citations ne porte que sur la
lecture. L'organe frère `check_toplevel_series.py` porte quant à lui la
famille d'allowlist `dead_lines` (#32922) ; ce scanner n'a pas d'équivalent.

## Les chemins par segments ancrés à la racine (#31335)

Une cellule de carnet construit souvent son chemin par segments, jamais en
un seul jeton : `RACINE / "MyIA.AI.Notebooks" / "Compression" /
"symbol_codec_bridge.py"`, `Path.cwd() / ...`, `Path(repo, ...)` en Python,
`Path.Combine(cwd, ...)` en C#. La détection `citations_cellule_code` relève
cette forme quand la base est un **nom non littéral** (`RACINE`, `REPO_ROOT`,
`Path.cwd()`, `cwd`, `repo`…) et que les segments littéraux, pris dans
l'ordre, commencent par une entrée de premier niveau du dépôt
(`MyIA.AI.Notebooks/`, `docs/`, `scripts/`, `slides/`, `.github/`, `.claude/`,
`dotnet/`, `docker-configurations/`, `tests/`). Le jeton reconstruit est
vérifié comme un jeton racine : un déplacement de la série le rend mort,
sans que l'échelle des ancêtres puisse le sauver. Un chemin d'un tiers, ou un
nom nu sans segment racine, reste ignoré.

## Limites déclarées

- **L'arithmétique de niveau est hors périmètre, par nom.** Un carnet qui
  remonte la racine par `NB_DIR.parents[3]` (ou tout autre `parents[n]`)
  n'est pas interprété : le scanner ne sait pas quel niveau `n` désigne la
  racine, et deviner fabriquerait des citations. La forme par segments
  ci-dessus est la voie couverte ; l'arithmétique `parents[n]` reste une
  limite nommée, pas une détection manquante à corriger par extension.
- **Les extensions sont fermées** : une citation vers un fichier sans
  extension connue n'est pas un jeton.
- **Les docstrings Python sont lues**, comme les commentaires `#` : le lexique
  de l'organe des liens (`_python_comment_spans`) en lit les docstrings de
  module, de classe et de fonction, donc un chemin cité dans une docstring
  **est** un finding. Mesure : la docstring de `resout()` cite un chemin de
  test d'un paquet Lean, qui est un finding tant que le chemin cité n'existe
  pas. Un chemin présenté dans un **bloc de code fence** n'est en revanche
  jamais lu, en markdown comme en code.
- La surface `notebook` lit les cellules **code** comprises : un chemin cité
  dans une cellule de code est un finding, même s'il s'agit d'un chemin que le
  code construira à l'exécution.

## Voir aussi

- [scripts-reference.md](scripts-reference.md) — catalogue des scripts du dépôt
- `scripts/check_docs_links.py` — l'organe des liens markdown, dont celui-ci
  réutilise l'oracle d'existence (`check_link`) et le lexique de commentaires
- [docs/README.md](../README.md) — index de la documentation
