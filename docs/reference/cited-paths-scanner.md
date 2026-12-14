> REFERENCE — vivante — dernière révision 2026-12-07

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

**Mesure sur `origin/main` (`232c94df`, 01/12) : 21 574 occurrences** — dont
13 091 excusées par famille et 451 non résolues.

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
| `arbre-de-test` | le fichier qui cite est une fixture : une fixture est une valeur, pas une citation | 1 350 |
| `outil-embarque` | le fichier vit dans l'arbre d'un outil tiers livré dans le dépôt (`Roo-Code/`, `Claude-Code/`, `Claw-Systems/`) : ses chemins sont ceux de l'outil | 4 057 |
| `page-generee` | la page porte l'en-tête de production (`<!-- FICHIER GENERE -->`) : elle est régénérée après le merge, la corriger à la main est interdit | 36 |
| `sortie` | le texte précède le chemin d'un marqueur de sortie (`--out`, `open(`, `write_text(`…) : le chemin désigne ce que le code va écrire | 996 |
| `sortie-prefixe` | le chemin commence par un répertoire de sortie (`results/`, `outputs/`, `cache/`, `.tmp/`…) | 131 |
| `arbre-tiers` | le premier segment n'est pas une entrée de notre dépôt : le chemin désigne l'arbre d'un tiers | 6 521 |

**Total excusé : 13 091 occurrences.**

## Le reliquat : 451 jetons non résolus

C'est la mesure que la tranche T4 traitera en lots. Elle est produite par
l'organe, elle n'est pas annoncée à l'avance.

| Surface | Jetons |
|---|---|
| `md-prose` | 204 |
| `code-comment` | 144 |
| `notebook` | 103 |

| Premier segment | Jetons |
|---|---|
| `scripts/` | 160 |
| `docs/` | 99 |
| `MyIA.AI.Notebooks/` | 88 |
| `../` | 49 |
| `tests/` | 18 |
| `.github/` | 16 |
| `.claude/` | 10 |
| `slides/` | 8 |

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

- **Baseline** : `scripts/tests/baseline_cited_paths.json` fige les 416 jetons
  connus (465 avant T4-b : les trois familles d'exclusion nommées en absorbent
  49 ; les 5 carnets de recherche renommés cités par
  `docs/reference/pyodide-eligibilite.md` restent dans la baseline, leur
  correction étant hors du périmètre de T4-b). L'organe sort en **1** sur un
  jeton **nouveau** hors baseline, en **0** sinon. La baseline est donc le
  « contrat de non-régression » de l'organe, et elle se rétrécit à mesure que
  T4 traite le reliquat.
- **Contrôle positif** : `--expect-broken N` sort en **0 si et seulement si** le
  nombre de jetons non résolus vaut exactement `N` **et** qu'aucun jeton
  **nouveau** n'est apparu hors baseline. Le cardinal seul n'est pas une preuve :
  un jeton nouveau compense un jeton disparu, le total reste le même, et le
  contrôle positif dirait « conforme » sur une régression. Sans lui, « aucun
  jeton cassé » serait indiscernable d'un chemin de détection mort — un scanner
  qui ne regarde plus rien rend le même verdict qu'un dépôt sain.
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

# contrôle positif : rc 0 si et seulement si 416 jetons non résolus
# ET aucun jeton nouveau hors baseline
python scripts/ci/check_cited_paths.py --expect-broken 416

# rc 2 : l'instrument n'a rien mesuré (racine illisible, dépôt sans fichier)
python scripts/ci/check_cited_paths.py --repo-root <racine sans depot>

# re-freezer la baseline (après un traitement du reliquat)
python scripts/ci/check_cited_paths.py --write-baseline

# sortie machine
python scripts/ci/check_cited_paths.py --json
```

Durée mesurée : **~57 s** (scan complet de l'arbre suivi par git, hors baseline).

## Limites déclarées

- **L'organe n'est pas câblé en CI.** Un garde bloquant est une obligation
  nouvelle, soumise à la gouvernance de CLAUDE.md §A. La **condition** d'un
  garde vert est tenue depuis T4-b (`--expect-broken 416` vert, famille
  d'exclusion nommée par classe), mais le câblage lui-même — le workflow et sa
  PR — reste une tranche distincte. En attendant, l'organe se lance à la main
  et son verdict est celui qu'on annonce.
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
