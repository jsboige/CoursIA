# Scripts Notebook Tools

Outillage canon de la partition `notebook_tools` du depot. Couvre la totalite
du cycle de vie notebook : detection anti-regression, validation CI,
execution, parsing, audits pedagogiques. **Cluster worker canonique**
(po-2024 + po-2025 + po-2026) pour les regles H.1-H.7 (validation reelle),
C.1-C.3 (notebooks), D (anti-regression), sota-not-workaround (#3801),
anti-banner (#6309), secrets-hygiene.

Ce README présente l'organisation et l'usage des outils de `notebook_tools`.

| Categorie | Scripts | Role |
|-----------|---------|------|
| **Detecteurs anti-regression** | `detect_blank_figures.py`, `detect_fabricated_outputs.py`, `detect_svg_decimal_commas.py`, `detect_svg_empty_display.py`, `detect_ascii_workaround.py`, `detect_accent_stripping.py`, `detect_link_target_regression.py`, `detect_solution_leaks.py`, `detect_cjk_residue.py`, `detect_paragraph_length.py`, `detect_mermaid_fill_without_color.py` | Flags deterministes par regle C.1 / H.1 / SOTA / #2876 (axe-1 texte + **axe-3 link-targets** triade) / #3801 / #4970 / **#6927** (SVG inline rollout) / **#6891 axe-2 fabrication textuelle** (sibling detector) / **#8428** (CJK LLM-translation residue, regression-guard post-fleet-sweep) / **#15405** (paragraphes markdown > 2000 c, wall-of-text guard) / **#15022** (mermaid fill sans color, clair-sur-clair theme sombre) |
| **Validateurs CI** | `validate_pr_notebooks.py`, `check_c2_compliance.py`, `check_notebook_navlinks.py`, `check_plotly_static_risk.py` | Gates pre-merge, `--check` exit-code CI-ready |
| **Index affiche apres renommage** | `check_stale_index_labels.py`, `reparation/fix_stale_index_labels.py`, `notebook_source_patch.py`, `stale_index_surfaces.py` | Mesure puis reecrit les index AFFICHES perimes apres un renommage de serie (`4.1` -> `CV-01`) : source de verite = registre des renommages ; ecriture chirurgicale, markdown seul (#35635) — voir la section dediee plus bas |
| **Scanners structurels** | `scan_cell_ordering.py`, `scan_md_hierarchy.py`, `scan_figure_visual_signature.py` | Audit hierarchie markdown + ordre cellules pedagogiques + **signature visuelle des figures PNG (consolidation L777-L1/L778-L1/L2/L779-L1/L2/L780-L1/L2/L3/L781-L1/L2/L3 du rollout MANIFEST c.754-c.781, EPIC #5780)** |
| **Execution kernels** | `dotnet_executor.py`, `exec_dotnet_persist.py`, `exec_single_cell.py`, `batch_reexecute.py`, `wsl_papermill.py` | .NET Interactive + Python Papermill via WSL |
| **Relevé runtime kernels** | `measure_kernels_runtime.py` | Lance les kernelspecs Jupyter et exporte les versions Python/numpy effectives en JSON |
| **Versions de bibliothèques** | `notebook_lib_versions.py`, `lib_version_manifest.json` | Recense les littéraux de version des cellules de code (`#r "nuget: X, v"`, `pip install x==v`, URL de build Tweety) et classe chaque site contre les canoniques du manifeste (#23073) |
| **Manifeste des dépendances** | `dependances/dependency_manifest.py`, `dependency_manifest_policy.json` | Table des dépendances par famille de noyau (verdict d'inclusion dans l'image CPU, motifs mesurés ou déclarés, conflits de versions, manifeste consolidé) — Epic #27543 pli 1 (#27544) |
| **QC quantbooks** | `qc_quantbook_execute.py`, `qc_classify.py`, `execute_qcpy_docker.py`, `reparation/fix_qc_notebooks.py` | Subset QuantConnect (QuantBook non-executable via MCP) |
| **Anti-banner / hygiene** | `environnement/strip_probe_banner.py`, `environnement/strip_machine_paths.py`, `environnement/scrub_papermill_paths.py`, `audit_pip_install_cells.py`, `dependances/pip_leak_delta.py` | Stop & Repair (secrets-hygiene §6) + banner #6309 + pip leaks |
| **Catalogue & dashboards** | `generate_catalog.py`, `generate_curriculum_rdf.py`, `curriculum/query_curriculum.py`, `verify_catalog_readme.py`, `catalog_coverage.py`, `catalog_health.py`, `reparation/fix_catalog_drift.py`, `generate_health_dashboard.py`, `weekly_digest.py`, `extract_readme_figures.py` | Catalogue, export RDF interrogeable du cursus, verdict de montrabilité et ledger d'attestations (#29415), figures README + dashboards |
| **Audit & regression** | `audit_c1_c3.py`, `audit_solution_leaks.py`, `regression_scan.py`, `forensic_scan.py`, `diagnose_broken.py`, `check_exercise_numbering.py` | Audits structurels C.1/C.3 + fuite solution (#4970) + regression cluster + diagnostics + **G7 de la grille d'audit pedagogique (#31402) : continuite de la numerotation des exercices lue au niveau du LECTEUR (trou, doublon, suite qui ne repart pas a 1), exemple guide avant l'exercice, contradiction stub/en-tete** |
| **Census Semantic Kernel** | `sk_surface_census.py` | Surface Semantic Kernel **reellement utilisee** par les cellules de code de chaque carnet, et correspondance Microsoft Agent Framework **verifiee par introspection** du paquet installe (`PRESENT` / `ABSENT` / `SANS_EQUIVALENT`) — cartographie de la migration SK → MAF (#34061) |
| **Extraction & parsing** | `notebook_tools.py`, `notebook_helpers.py`, `notebook_lint.py`, `extract_notebook_skeleton.py`, `count_exercises.py`, `count_notebooks_by_series.py`, `expand_catalog_markers.py`, `golden_set.yml`, `golden_set.lock.txt` | CLI multi-famille + helpers parsing + golden set |
| **C# / .NET persistence** | — (archivés : `_exec_bdd_csharp.py`, `_fix_gt15b_compilation.py`, `_fix_lean34_unused_vars.py` → `scripts/notebook_tools/_archive/`) | Diagnostic + fix cibles C# specifiques (GT-15, Lean34) ; voir `_archive/README.md` (palier 1 #18153, 2026-10-01) |
| **Leak-fix batch (legacy)** | `_fix_leaks_batch1.py` (archivé), `restructure_sw_2613.py` | Migration SW (#2613) + de-leak batch 1 legacy 2026 ; batches 2-5 archivés 2026-10-01 (`_archive/README.md` palier 1 #18153) |
| **Divers** | `_alpha_diag.py`, `cell_order_ci.py`, `reparation/fix_audio_dependencies.py`, `flatten_import_notebook.py`, `generate_16e.py`, `generate_parcours.py`, `epita_prcon_autograde.py`, `sudoku_validate_outputs.py` | Cibles specifiques (diagnostics, EPITA autograde, parcours 16e) ; `optimize_dvs.py` archivé 2026-10-01 (`_archive/README.md` palier 1 #18153) |
| **Rendu pédagogique** | `knot_diagram.py` | Diagrammes de nœuds 2D depuis un PD-code SnapPy — Python pur (faces par système de rotation, plongement de Tutte, arcs Bezier, halo sur/sous), substitut portable au rendu POSIX `draw`+`mpost` de Spherogram (#21908) |
| **Exécution confinée d'un programme 3D** | `sand3d_runner.py` | Exécute un programme Sand3D (Python qui pilote `bpy`) comme code non fiable : analyse syntaxique, sous-processus jetable avec délai, export GLB, relecture de l'en-tête glTF côté carnet, rendu depuis le seul fichier exporté (#32346) |

Tests unitaires dans `scripts/notebook_tools/tests/`.

## Ce qu'un agent tape au clavier

Le tableau ci-dessus est **choisi** ; il ne couvre pas les 349 outils du dossier (mesure
du 29/12/2026). La
version exhaustive et mécanique est la page générée
[`docs/reference/notebook-tools-index.md`](../../docs/reference/notebook-tools-index.md)
(une ligne par outil : rôle, fichiers de CI qui citent son nom, régénération par
`python scripts/notebook_tools/notebook_tools_index.py --write`). Cette liste-ci
est l'autre moitié : les outils qu'un agent lance **lui-même**, avec la commande
telle que `--help` la rend (relue le 29/12/2026).

| Script | Quand je le tape | Commande (`--help` relu) |
|---|---|---|
| `notebook_tools.py` | CLI multi-famille : valider, exécuter, squelette, figures | `notebook_tools.py {validate,skeleton,analyze,count-by-subdir,check-env,execute,golden-set,normalize-source-newlines,normalize-source-charsplit,figures-list,figures-extract}` |
| `notebook_lint.py` | Lint d'un carnet ou d'une série | `notebook_lint.py [--serie SERIE] [--maturity {PRODUCTION,BETA,ALPHA,DRAFT}] [--all] [--check CHECK] [--json] [path]` |
| `validate_pr_notebooks.py` | Valider les carnets touchés par une PR | `validate_pr_notebooks.py [--json] [base] [paths ...]` |
| `batch_reexecute.py` | Ré-exécuter un lot (C.2) | `batch_reexecute.py [--serie SERIE] [--path PATH] [--dry-run] [--max MAX] [--timeout TIMEOUT] [--cwd {repo,notebook}]` |
| `check_null_exec.py` | Refuser un carnet non exécuté (H.3) | `check_null_exec.py [--all] [--check] [--explain] [--verbose] [files ...]` |
| `check_kernel_drift.py` | Dérive de noyau entre la base et la PR | `check_kernel_drift.py [--json] [--explain] base_ref` |
| `check_exec_ratchet.py` | Ratchet d'exécution d'une PR | `check_exec_ratchet.py [--json] [--pr-number PR_NUMBER] [--head-sha HEAD_SHA] base` |
| `check_stale_index_labels.py` | Dette des libellés de liens affichés | `check_stale_index_labels.py [--json] [--fail] [--self-test]` |
| `scan_cell_ordering.py` | Ordre et enchaînement des cellules | `scan_cell_ordering.py [--family FAMILY] [--all] [--json] [--severity {LOW,MED,HIGH}] [--fail-on {LOW,MED,HIGH}] [notebook]` |
| `check_twin_parity.py` | Parité des jumeaux Python / C# | `check_twin_parity.py [--registry REGISTRY] [--family FAMILY] [--check] [--json] [--summary-by-verdict]` |
| `check_prose_quantitative_claims.py` | Compteurs écrits à la main dans la prose | `check_prose_quantitative_claims.py (--all \| --diff RANGE) [--class {artifact,machine,env,stochastic,structural,all}] [--strict]` |
| `check_c2_compliance.py` | Conformité C.2 d'un carnet ou d'une série | `check_c2_compliance.py [--serie SERIE] [--path PATH] [--fix] [--json] [notebook]` |
| `reparation/fix_missing_kernelspec.py` | Poser un `kernelspec` manquant | `reparation/fix_missing_kernelspec.py [--root ROOT] [--apply CHEMIN ...] [--align-alias CHEMIN ...] [--json]` |
| `notebook_ids.py` | Identifiants stables d'un carnet | `notebook_ids.py {mint,check,resolve} ...` |
| `measure_kernels_runtime.py` | Mesurer les runtimes des noyaux | `measure_kernels_runtime.py [--timeout TIMEOUT] [--kernel KERNELS] [--output OUTPUT]` |
| `pyodide_eligibility.py` | Éligibilité Pyodide d'un lot | `pyodide_eligibility.py [--repo REPO] [--format {md,json}] [--out OUT] [--limit-series LIMIT_SERIES]` |
| `diagnose_broken.py` | Diagnostiquer les carnets BROKEN | `diagnose_broken.py [--serie SERIE] [--summary] [--json] [--output OUTPUT]` |
| `check_encoding_corruption.py` | Double encodage UTF-8 / cp1252 dans les carnets | `check_encoding_corruption.py [--base BASE] [--self-test] [--json] [paths ...]` |

Les gardes que **seule la CI** appelle restent dans la page générée : elles ne se
tapent pas au clavier.

## Manifester les dépendances du cursus par famille de noyau

`dependances/dependency_manifest.py` repond a la question du pli 1 de l'Epic #27543 :
**que doit contenir l'image d'apprentissage CPU, et qu'en reste-t-il exclu ?**
Il lit `git ls-files` (aucun reseau), enumere les fichiers
`requirements*.txt` / `environment*.yml` du depot, les rattache a leur serie et
sous-serie, lit le `kernelspec` des carnets (famille de noyau : Python, .NET,
Lean, Rust), mesure sur la **source des cellules** les besoins GPU, cle d'API
et service reseau, puis rend pour chaque groupe un **verdict**
(`inclus` / `exclu` / `service optionnel`) **motive**.

Chaque motif porte son **origine** : `mesure` (deduit d'une lecture du depot)
ou `declaration` (regle de la politique versionnee
`dependency_manifest_policy.json`, contestable). Le motif `licence` existe
mais sa liste est vide a dessein : hors ligne, aucune source du depot
n'etablit de contrainte de licence, et simuler un inventaire serait une
invention.

```bash
python scripts/notebook_tools/dependances/dependency_manifest.py --write   # ecrit docs/curriculum/manifeste-dependances.{md,json}
python scripts/notebook_tools/dependances/dependency_manifest.py --print    # table sur la sortie standard
python scripts/notebook_tools/dependances/dependency_manifest.py --check    # garde de fraicheur : 0 frais, 1 perime, 2 incident
```

Les sorties versionnees decrivent l'etat du depot : elles derivent. La mode
`--check` est la **garde de fraicheur** : il regenere le manifeste dans un
depot donne et le compare aux sorties committes. Deux champs sont ignores
dans la comparaison -- `generated_from` (le SHA de generation) et
`counts.tracked_files` (le nombre de fichiers suivis) -- parce qu'ils
**decrivent l'etat du depot, pas le contenu du manifeste** : les ignorer
evite un rouge sur chaque commit sans changement de fond. Tout le reste est
compare, groupe par groupe (indexes par leur nom, pas par leur rang), et le
SHA est neutralise dans le Markdown comme dans le JSON.

Trois verdicts, jamais deux : `frais` (0), `perime` (1) et `incident` (2).
`incident` signifie que la sortie commitee est absente ou illisible : ce
n'est **pas** un verdict de perimetre, c'est un verdict inconnu, et les deux
ne se confondent jamais.

Le **manifeste consolide** produit (paquets des series incluses, version
retenue, series contributrices) est la seule source de paquets de l'image
1.2 ; les **conflits de versions** entre series sont nommes, classes
(`pin_exact_divergent`, `specifier_divergent`, `incompatible`) et proposes.
Les **lacunes de declaration** (paquet importe mais non declare) sont
listees : l'image ne l'installera pas, le carnet echouera a l'execution.
Les besoins de **cle d'API** sont publies comme un **nombre** de variables,
jamais comme des noms : un nom de variable n'est pas un secret, mais il
n'apporte rien a la decision d'image et le scanner de secrets le refuse.

## Recenser les versions de bibliothèques chargées par les carnets

`notebook_lib_versions.py` lit `lib_version_manifest.json` (versions canoniques et
écarts arbitrés, avec motif écrit) et recense, dans les **cellules de code** des
carnets suivis par git, chaque littéral de version : directive
`#r "nuget: X, v"`, `pip install x==v`, URL de build Tweety. Un `#r` sans version
n'est pas un littéral ; une mention en markdown non plus.

Chaque site est classé : `OK` (version canonique), `CONVERGE` (écart non arbitré),
`ALLOWED` (écart arbitré au manifeste), `NO_CANONICAL` (le manifeste ne fixe pas
encore de canonique — arbitrage non tranché), `UNKNOWN` (paquet absent du
manifeste), `CANONICAL_UNRESOLVED` (la source pointée par `canonical_from` n'a pas
pu être lue).

```bash
python scripts/notebook_tools/notebook_lib_versions.py                 # recensement complet
python scripts/notebook_tools/notebook_lib_versions.py --only-dispersed
python scripts/notebook_tools/notebook_lib_versions.py --json
python scripts/notebook_tools/notebook_lib_versions.py --strict        # rc=1 s'il reste un CONVERGE
```

Le recensement sort **0 même quand des écarts existent** : c'est un instrument de
mesure, pas un gate. `--strict` donne au câblage CI son point d'appui, il n'est pas
encore branché sur la fast lane. Une canonique n'est fixée au manifeste que lorsque
la version **majoritaire est aussi la plus récente** ; sinon `canonical: null`, car
choisir la direction est un arbitrage et non une déduction.

## Lancer un service Kernel Gateway depuis un notebook existant

`kernel_gateway_service.py` lance le carnet donné comme seed du serveur officiel
Jupyter Kernel Gateway, en mode `notebook-http`. Les annotations `# GET /...`
ou `# POST /...` du carnet restent la source du contrat : le lanceur transmet le
fichier sans extraire, recopier ou réécrire ses cellules. Le serveur écoute par
défaut sur `127.0.0.1`, port `8899`.

```bash
# Pré-vol : notebook JSON lisible et dépendance installée
python scripts/notebook_tools/kernel_gateway_service.py \
  chemin/vers/carnet-annote.ipynb --check-only

# Démarrage interactif, depuis n'importe quel répertoire
python scripts/notebook_tools/kernel_gateway_service.py \
  chemin/vers/carnet-annote.ipynb --port 8899

# Fumée locale : attend la route annotée, la retrouve dans OpenAPI puis envoie
# une seule requête POST JSON et affiche la réponse du carnet.
python scripts/notebook_tools/kernel_gateway_service.py \
  chemin/vers/carnet-annote.ipynb --port 8899 \
  --probe-path /chemin/annote --probe-json '{"parametre": "exemple"}'
```

Le nom du module Python est `kernel_gateway`; le paquet à installer est
`jupyter_kernel_gateway` (`python -m pip install jupyter_kernel_gateway`). Le
pré-vol vérifie aussi le kernel Jupyter déclaré par le notebook. Une dépendance
ou un kernelspec absent est détecté avant le lancement, avec le nom attendu.
`--check-only` ne démarre pas le service et ne
prétend donc pas vérifier une route ; la sonde démarre réellement le serveur,
vérifie que la méthode et le chemin annotés apparaissent dans son descripteur
OpenAPI, puis interroge l'endpoint sur loopback. Elle affecte au serveur un
jeton aléatoire via `KG_AUTH_TOKEN`, vérifie qu'OpenAPI répond 401 sans ce
jeton, puis signe la requête métier : un serveur déjà présent sur le port ne
peut pas fournir un faux succès. La sonde s'arrête après la réponse ; sans
sonde, le processus reste au premier plan jusqu'à Ctrl-C.

Le lanceur ne valide pas le sens du contrat métier et ne remplace pas les tests
du cœur. Il vérifie que l'endpoint répond en JSON avec un statut HTTP 2xx. Les
secrets LLM doivent rester dans les variables d'environnement du processus ; ne
pas les placer dans `--probe-json`.

---

## Detecteurs anti-regression (l'axe **DETECT**, jamais scrub)

Les 7 detecteurs implementent le **Prong A** de
[`.claude/rules/sota-not-workaround.md`](../../.claude/rules/sota-not-workaround.md) :
detecter les sorties degradees qu'un notebook commit sans avoir execute le
vrai outil SOTA. Chaque detecteur a un **verdict deterministe** (zero faux
positif sur des sorties legitimes) et un mode `--check` CI-ready.

### `detect_blank_figures.py` (#6891)

Flag les figures PNG degenerees (1x1 px, ~70 o, blocks de couleur plats)
dans les outputs `image/png` d'un notebook. 0 faux positif : une vraie
figure PNG fait plusieurs Ko, pas 70 octets.

```bash
python scripts/notebook_tools/detect_blank_figures.py NB.ipynb --check
# exit 1 si defaut, CI-ready
```

**Owner** : QC-session pour les quantbooks (issue #6891) ; partition-mienne
pour les GenAI/Image.

### `detect_fabricated_outputs.py` (#6891, axe-2 sibling)

Sibling textuel de `detect_blank_figures.py` : meme incident fondateur
(#6891, 8 quantbook.ipynb QC avec sorties fabriquees), mais sur
l'**axe 2** — les sorties `text/plain` / `text/html` fabriquees en lieu
et place d'un vrai backtest. Deux signaux deterministes isoles :

- **`row_n_placeholder`** : pattern `^\s*Row\s+\d+(?=\s|$)` (placeholders
  Pandas dataframe par defaut — un backtest qui n'a pas tourne exhibe
  litteralement `Row 0`, `Row 1`, … quand aucun index n'a ete nomme).
- **`zero_stats_dataframe`** : minidataframe "resultat backtest" presentant
  au moins 3 des 4 colonnes canoniques (Sharpe/CAGR/MaxDD/NetProfit) ET
  >= 90 % des tokens numeriques a zero (signature d'un moteur appele
  avec des donnees absentes).

Calibration sur les 8 quantbooks de #6891 : 7/8 notebooks avec `Row N`,
3/8 avec dataframe stats 0.0. Aucun ML ni heuristique floue.

```bash
python scripts/notebook_tools/detect_fabricated_outputs.py NB.ipynb --check
python scripts/notebook_tools/detect_fabricated_outputs.py --family QuantConnect --check
# exit 1 si defaut, CI-ready
```

**Owner** : QC-session pour les quantbooks (#6891 axe-2) ; partition-mienne
pour les notebooks pedagogiques (GenAI/Texte, Search-Py, Probas, ML).

**Blind spots documentes** (le verdict = SIGNAL, pas VERITE) :
sortie partiellement fabriquee (1 ligne `Row N` parmi 50 legitimes ->
flag au niveau cellule), valeurs legitimes nulles (algo buy-and-hold
cash), texte autre langue (colonnes FR non matchees par les noms
anglais canoniques). Cf docstring du detecteur pour le triage complet.

### `detect_svg_decimal_commas.py` (#3801, EPIC #6927)

Flag les sorties SVG inline (`image/svg+xml` ou `text/html`) cassees par
le bug decimal-comma fr-FR : un `:F1` ou `double.ToString()` par defaut
sur machine fr-FR produit `"70,0"` au lieu de `"70.0"` -> SVG zigzag
sur Chromium/GitHub/nbviewer. Incident fondateur : PR #6946 (Infer-17).

```bash
python scripts/notebook_tools/detect_svg_decimal_commas.py --check
# sweep complet : 0/930 au 2026-07-17 post-#6946 amend canon
```

**Canon fix** : utiliser `CultureInfo.InvariantCulture` (ou helper canon
[Infer/SvgChartHelper.cs](../../MyIA.AI.Notebooks/Probas/Infer/SvgChartHelper.cs)
qui formate avec `.` en `private static string F(double v)` ligne 355,
cause-level propagation post-c.628).

### `detect_svg_empty_display.py` (#6971, EPIC #6927)

Flag l'autre mode d'echec du rollout #6927 : une cellule qui INTENDE
d'afficher une figure SVG mais commite un output VIDE (`execution_count`
non-null AND `outputs == []` AND la cellule affiche ou construit un chart
SVG). L'intention se mesure sur une CONSTRUCTION (`new PlotSvg(...)`) ou un
APPEL (`BuildScatterSvg(...)`), pas sur la simple mention d'un builder : une
cellule de preambule C# qui declare `record PlotSvg(...)` et l'enregistre
dans le formatter n'affiche rien (faux positif corrige, #35657).
Complementaire de `detect_svg_decimal_commas.py` et
`check_plotly_static_risk.py` : ces deux-la passent AUSSI sur un output vide
(rien a flaguer) -> ce detecteur mecanise le gate `out_len > 0`.

```bash
python scripts/notebook_tools/detect_svg_empty_display.py NB.ipynb --check
# exit 1 si une figure attendue rend vide
```

**Cause canon** (adjugee firsthand 2026-07-17) : le vide n'est PAS
`display()` vs derniere-expression (les deux rendent), mais le helper /
`Formatter.Register(..., "text/html")` non charge dans l'exec (`#load`
non resolu depuis le cwd reel). Fix RECOVERABLE-LOCAL : resoudre le
`#load` depuis le cwd reel + re-exec + verifier `out_len > 0`.

### `detect_ascii_workaround.py` (#3801 Prong-A)

Detecte les charts ASCII (tableaux de caracteres, blocs Unicode) dans les
outputs de cellule en lieu d'une vraie figure generee. **Verdict Prong-A**
canon : un notebook qui commite de l'ASCII alors que matplotlib / Plotly /
service GenAI est invocable = workaround degrade INTERDIT.

### `detect_accent_stripping.py` (#2876)

Flag les cellules markdown/texte dont les accents francais ont ete
remplaces par leurs equivalentes ASCII (`a -> a`, `e -> e`, etc.) par
un pipeline de strip accidentel. **Rollout accent** : 183/183 cellules
traitees, ferme via Epic #2876.

### `check_identifier_regression.py` (#7157, axe-1 triade accent)

**Axe-1 de la triade accent #2876.** Flag les renommages ou aliasages
d'identifiants de **code** (variables, fonctions, methodes, classes,
constantes) introduits par une cure regex qui ne distingue pas le code
source des cellules markdown. La cure `#2876` restaure les accents
francais dans le texte prose, mais une regex `\b(mot)\b` appliquee en
global touche aussi les noms d'identifiants et casse la compilation
silencieusement (ex: `Bayésien` -> `Bayesien` comme nom de variable).

```bash
python scripts/notebook_tools/check_identifier_regression.py NB.ipynb --check
python scripts/notebook_tools/check_identifier_regression.py --family GenAI --check
# exit 1 si renommage detecte, CI-ready
```

**Sortie** : diagnostics par cellule + mode `--json` machine + scan
multi-famille (`--family GenAI/ML/Probas/Search/...`). Compare les
identifiants extraits d'une PR a la base git (`origin/main`) et
recherche les changements de surface identique-up-to-accents-and-case
mais differents dans la forme canonique.

**Owner** : partition-mienne (axe-1, registre #2876 accent texte/code).
**Calibration** : valide sur les 3 PRs defectueuses de la partition
OWN (incident fondateur c.635 G.1 self-correction) qui ont touche le
code source par accident de strip.

**Complementarite avec les 2 autres axes** :

| Axe | Detecteur | Signal | Issue PR | Owner |
|-----|-----------|--------|----------|-------|
| 1 (identifiants code) | `check_identifier_regression.py` | variables/fonctions/classes renommees par strip accidentel | #7157 MERGED 2026-07-18 | po-2024 |
| 2 (majuscules debut) | `detect_caps_regression.py` | perte de majuscule en debut cellule/ligne/tableau | #7198 MERGED | po-2026 |
| 3 (cibles markdown) | `detect_link_target_regression.py` | cibles `[texte](cible)` cassees par strip accent | #7210 MERGED 2026-07-18 | po-2024 |

Les 3 axes sont **disjoints par signal** (identifiants code /
majuscules / cibles markdown) et **cumulatifs par couverture** (un
notebook peut etre flag par 0, 1, 2 ou 3 detecteurs selon la nature
de l'incident).

**Pourquoi 3 detecteurs et pas 1** : chaque cure `#2876` peut etre
defectueuse sur **plusieurs types de surface** independamment. Une
regex globale `\b(mot)\b` touche simultanement les noms de variables
ET le texte prose ET les cibles de liens ; mais les consequences
varient (compilation cassee pour les identifiants, affichage degrade
pour le texte, lien mort pour les cibles). Un seul detecteur
multi-signal serait trop couplé ; 3 detecteurs mono-signal =
diagnostic clair + triage par owner + evolution separee.

**Voir aussi** : [`.claude/rules/sota-not-workaround.md`](../../.claude/rules/sota-not-workaround.md)
(stop & repair sur les sorties reelles, JAMAIS de hand-edit de cellule).
Section dediee `## Triade accent #2876` ajoutee par c.720 PR #7387
(axe-3) pour la vue d'ensemble 3 axes.

### `detect_link_target_regression.py` (#7210, axe-3 triade accent)

Ferme le **3e axe de la triade accent #2876** : detecte les regressions
d'accents dans les **cibles de liens markdown** (`[texte](cible)`),
la OU `detect_accent_stripping.py` est aveugle. Le registre #2876 a
restaure les accents dans le texte mais la cure regex `\b(mot)\b`
touche aussi les cibles de liens, ce qui casse silencieusement le
lien resolu (exemple canonique : un lien markdown vers un notebook
de la serie `Infer-09-Model-Selection-CSharp.ipynb` perd son `e` majuscule
en cure, devient `Infer-09-Model-sélection-CSharp.ipynb`, et le lien ne
resout plus sur disque).

Methode (deterministe, zero ML) :

1. extraire toutes les cibles de liens markdown en BASE et en HEAD ;
2. matcher par position (cell_idx, line_no) avec fallback strip-accents ;
3. **ACCENT_REGRESSION** : `strip_accents(head_target) == strip_accents(base_target)` ET `head_target != base_target` ;
4. **BROKEN_LINK_ACCENT_REGRESSION** (le pire cas) : `head_target` n'existe pas sur disque ET la version strippee existe.

Calibration sur les 3 PRs defectueuses c.635 (partition OWN po-2024)
detectees via cette methode : 100 % recall sur les cibles accentuees
de #7210, 0 faux positif sur des renommages editoriaux legitimes.

```bash
python scripts/notebook_tools/detect_link_target_regression.py NB.ipynb --check
# exit 1 si regression (CI-ready)
```

**Owner** : partition-mienne (po-2024) — alignement partition CPU/.NET
(registre forensic c.616-c.643 dans MEMORY.md per-machine).

### `detect_solution_leaks.py` (#4970, EPIC #1344)

Detecte les fuites de solution dans les cellules d'exercice :
verifie que les cellules de titre "Exercice" portent un stub
(`pass` / `return None` / `print("Exercice a completer")`) et non une
solution complete. Complementaire a
[.claude/rules/exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md) :
labeling PAR CONTENU, pas par titre.

### `detect_cjk_residue.py` (#8428)

Regression-guard du defect fleet-wide **#8428** : residus de glyphes CJK
(mots chinois inseres mid-prose FR/EN pendant la generation/enrichissement LLM —
`风险管理`, `胜利=1`, `分布式约束优化`, `dataset支撑`). Apres le sweep manuel
(8 PRs 2026-07-25), ce detecteur veille a ce que le reservoir ne se re-remplisse
pas silencieusement. Scanne markdown ET code, allowlist documentee pour le CJK
legitime (demo TTS japonaise multilingue) + le residu gated connu
(QC-Py-Cloud-03, fix = re-exec QC-Cloud). Conservative : signale tout glyphe CJK
non explicitement allowliste.

```bash
python scripts/notebook_tools/detect_cjk_residue.py                    # toute la flotte
python scripts/notebook_tools/detect_cjk_residue.py NB.ipynb --check   # exit 1 si residu (CI-ready)
python scripts/notebook_tools/detect_cjk_residue.py --family Probas    # une famille
```

Baseline c.884 : 937 notebooks, **0 residu inattendu**, 2 allowed (fleet clean
post-sweep). Le guard n'empeche que la recidive ; la correction d'un nouveau
residu reste byte-surgical par notebook (cf #8428 fix pattern).

### `detect_paragraph_length.py` (#15405, organe anti « wall-of-text »)

Detecteur de paragraphes markdown trop longs : un seul bloc contigu de
lignes non-vides > **2000 caracteres** est signale avec sa position et
son extrait. Ignore les fences code (``` / ~~~), les lignes de tableau
(`|`), les titres (`#` ... `######`), les commentaires HTML (`<!--
... -->` dont le marqueur CATALOG-STATUS) et les directives Sphinx.
Listes et blockquotes comptent (un item de liste de 10k c est un mur).
**Un item de liste est un bloc a lui seul** : un run d'items contigus
(`- a` / `- b` / `- c`, sans ligne vide) est mesure item par item, jamais
somme en un bloc unique (markdown les rend en `<li>` distincts) -- cf
#15512, ou six champs de provenance d'un `assets/readme/MANIFEST.md`
(chacun <= 1600 c) declenchaient un finding a 3457 c.

Incident fondateur : le README Probas (PR #15405, commit `76d7a5bc`,
remarque user 2026-09-10) livrait un paragraphe unique de **3336 c / 24
phrases sur une seule ligne physique**. Aucun garde CI ne le detectait.

Calibration 2026-09-10 (rglob sur 791 `*.md` / 23049 paragraphes) :
p50=79, p75=274, p90=536, p95=760, p99=1437, max=13409. Le seuil 2000
capture l'incident avec marge et signale 42 fichiers / 84 paragraphes
(les autres sont de la prose technique legitime, sweeps a venir).

> **Re-mesure #15512 (2026-09-15)** apres la segmentation par-item : sur le
> corpus suivi (`git ls-files '*.md'`), **375 blocs / 124 fichiers -> 157
> blocs / 30 fichiers**. Les vrais murs de prose sont **inchanges : 12
> fichiers** (ensemble identique, verifie en chargeant la version pre-fix) ;
> **0 vrai positif perdu, 0 fichier nouvellement signale**, **94 fichiers
> de-signales**. Le residu restant est legitime : 12 transcripts bruts
> `Roo-Code/**/roo_task_*.md` (murs structurellement legitimes, deja hors
> scope de #15512) et 9 paragraphes de prose reellement longs multi-lignes
> (18 et 26 lignes physiques continues), qui restent de vrais positifs.

```bash
python scripts/notebook_tools/detect_paragraph_length.py README.md              # human-readable
python scripts/notebook_tools/detect_paragraph_length.py --json README.md      # dict agrege CI-ready
python scripts/notebook_tools/detect_paragraph_length.py --self-test           # temoin fondateur tire
python scripts/notebook_tools/detect_paragraph_length.py README.md --fail-on-findings
# exit 2 si au moins un paragraphe > 2000 c
```

Câblé dans `.github/workflows/paragraph-length-advisory.yml` (advisory,
label `paragraph-length`, jamais bloquant a ce stade). Bascule
bloquante = PR dediee apres que le sweep de resorption sur les 42
fichiers pre-existants soit a zero.

**Owner** : partition-mienne pour les PRs docs (relecture fichier-entier
README series), cluster-manager pour la bascule bloquante.
### `detect_mermaid_fill_without_color.py` (#15022, PR #15502)

Regression-guard du defect **#15022** (signale par le user) : une regle mermaid
`style`/`classDef` portant `fill:` sans `color:` force un fond clair en
laissant le libelle heriter la couleur de texte du theme — clair-sur-clair en
mode sombre GitHub. Le fix #15502 avait verifie les 10 regles du README Probas
**a la main** ; ce detecteur mecanise la verification (demande review
NanoClaw : « le motif peut revenir, sur ce fichier comme sur les 24 autres »).
Scanne les `.md` trackes + cellules markdown des `.ipynb`, fence `mermaid`
seulement, commentaires `%%` exclus. Cable en advisory par
`.github/workflows/mermaid-fill-color-advisory.yml` (labels
`mermaid-fill-color` / `mermaid-fill-color-unmeasured`, jamais bloquant).

```bash
python scripts/notebook_tools/detect_mermaid_fill_without_color.py --self-test  # prouve qu'il tire
python scripts/notebook_tools/detect_mermaid_fill_without_color.py README.md    # un fichier
python scripts/notebook_tools/detect_mermaid_fill_without_color.py --check      # exit 1 si finding
```

Baseline fleet (origin/main, 2026-09-11) : **25 fichiers / 90 regles fautives**
sur 204 regles `fill:` — le README Probas porte exactement les 10 regles du
fix #15502 (ground truth retrouve). Le residuel pre-existant fait l'objet
d'une issue de suivi (sweep par familles) ; l'advisory ne flague que les
fichiers modifies par une PR.

---

## Triade accent #2876 — défense outillée (3 axes complémentaires)

Le registre **#2876** (restauration des accents francais dans le depot)
ne tient que si **3 axes** sont outillés, parce qu'un seul detecteur
est structurellement aveugle a un cas que les 2 autres attrapent. La
triade est issue du diagnostic c.635 (3 PRs defectueuses de la
partition OWN po-2024, source du detector axe-3) :

| Axe | Outil | PR | Cible | Incidence |
|-----|-------|----|-------|-----------|
| **Axe 1 — identifiants de code** | [`check_identifier_regression.py`](../../scripts/notebook_tools/check_identifier_regression.py) | #7157 (MERGED) | `class Foo`, `def bar()`, variables dans le source code | Variable renommee silencieusement, API cassee |
| **Axe 2 — majuscules en debut de cellule/ligne/tableau** | `detect_caps_regression.py` | #7198 po-2026 (MERGED) | Premiere lettre d'une ligne ou d'une cellule de tableau markdown | Titre de section qui devient minusucle, hierarchie H2 cassee |
| **Axe 3 — cibles de liens markdown** | `detect_link_target_regression.py` | #7210 (MERGED) | Cible `cible` dans `[texte](cible)` | Lien resolu casse silencieusement, mort a l'affichage |

**Pourquoi 3 axes et pas 1 seul.** `detect_accent_stripping.py` (axe
DETECTION brute du registre #2876) regarde les **mots du source
markdown** sans distinguer texte-cliquable / cible-de-lien. Il est
aveugle aux 3 axes ci-dessus : un accent dans une cible de lien, dans
un nom de variable, ou en debut de cellule de tableau est un signal
distinct que la cure regex globale ne peut attraper. Chaque axe a
besoin de son **propre contexte** (git diff, position de ligne, type
de cellule) pour ne pas gener de faux positifs sur les renommages
editoriaux legitimes.

**Complementarite avec `check_notebook_navlinks.py`.** Le validateur
CI signale les cibles de liens **inexistantes au moment de l'audit**,
mais ne peut pas distinguer une regression accent (cible accentuee
dans la PR alors que la base est desaccentuee + le fichier canonique
n'a pas d'accent) d'une simple typo ou d'un fichier renomme. Axe 3
ferme ce trou en comparant directement `base` vs `head` sur la cible.

**Statut (c.720)** : 3/3 axes MERGED. Le roll-out est complet cote
outillage. Les PRs touchant du markdown FR devraient declencher au
moins 1 des 3 detecteurs en `--check` CI pre-merge.

**Reference canon** : registre SOTA axe-2 (#3801) + sota-not-workaround.md
Prong-A. Mission owner = partition-mienne (po-2024) pour les axes 1
et 3 ; po-2026 pour l'axe 2.

---

## Validateurs CI (l'axe **GATE**, pre-merge)

### `validate_pr_notebooks.py` (H.5 forensique)

Validateur principal pre-merge. Parse le diff et verifie pour chaque
notebook touche :

- **C.2** : `execution_count != null` ET `outputs != []` coherents
  (regle user 2026-04-26, JAMAIS committer un notebook sans outputs)
- **C.3** : scope strict re-exec Papermill (verifie `git diff` cellule
  source modifiee)
- **H.5 verdict** : `EXEC_PROVED` / `STRUCTURAL_ONLY` /
  `SUSPECT_REGRESSION` par parsing JSON du diff

Advisory `.NET execution_count` ≠ outputs vides autorises (#5214) : la CI
ne peut pas Papermill-exec les notebooks .NET, mais une cellule .NET
**DOIT** porter `execution_count != null` (preuve d'execution locale sur
chaque worker `dotnet-interactive`).

### `check_c2_compliance.py` (regle C.2)

Verification legere de la conformite C.2 (outputs presents, exec_count
non-null) sans parsing de diff. Pour audit/inventaire rapide.

### `check_notebook_navlinks.py` (#4959)

Verifie que les liens inter-notebooks d'un parcours (ex: Search Part 1 ->
Part 2) sont **non cassee** : cible renommee (stale-RESOLVES) = lien mort.
Methode : resolution de chemin relatif + check existence de la cible.

### `check_plotly_static_risk.py` (#6927)

Flag les notebooks Plotly.js-CDN (`<script src="https://cdn.plot.ly/...">`)
qui rendent en BLANC en static rendering GitHub/nbviewer. Issue : le
helper canon `SvgChartHelper.cs` (Infer) + pattern MIME `text/html` +
InvariantCulture est la voie de migration (Epic #6927).

### Merge-gate #6927 (sequence deterministe)

Le merge-gate d'une conversion #6927 (Plotly-CDN -> SVG inline) est une
**sequence deterministe**, verifiable par une lane no-vision :

1. `out_len > 0` (le SVG est bien dans l'output) -> `detect_svg_empty_display.py == 0`
2. `detect_svg_decimal_commas.py == 0` (pas de virgule-coord fr-FR)
3. `detect_blank_figures.py == 0` (pas de PNG degenere)
4. `check_plotly_static_risk.py == 0` (plus de `<script src=cdn.plot.ly>`)
5. banniere probeAddresses strippee (`environnement/strip_probe_banner.py --apply` post re-exec)

**Design-gate tranche (ai-01 2026-07-17)** : ces gates deterministes SONT
le merge-gate. Comma + blanc -- les deux seuls defauts vision-only -- sont
desormais mecaniquement detectables (1 + 2), donc le **vision-QA est un
backstop PERIODIQUE** (spot-check de batch) et non un gate par-PR bloquant
chaque merge. Une lane vision (MiniMax / ai-01) self-vision-QA sa propre
figure en bonus ; une lane no-vision merge sur la sequence + spot-check
aval. Reference canon : `svg-6927-canon` (memoire ai-01).

---

## Index affiche apres renommage (#35635)

Un renommage de serie change le NOM du carnet, pas ce que le LECTEUR voit : les
titres, les libelles de liens, les ancres et les cellules de tableau restent
sur l'ancien index (`4.1` pour un carnet devenu `CV-01-...`). La source de
verite est le REGISTRE des renommages (`docs/reference/rename-ledger.d/*.tsv`),
jamais une table d'index ecrite a la main.

| Organe | Role |
|--------|------|
| `check_stale_index_labels.py` | **Mesure** la dette de navigation : les libelles de liens qui portent un index perime, sur tout le depot. `--json`, `--fail` (sortie 1 si une dette est mesuree), `--self-test` |
| `reparation/fix_stale_index_labels.py` | **Reecrit** ces index vers l'index canonique : titres, libelles de liens, cellules de tableau, etiquettes en gras, ancres ; la prose est optionnelle (`--prose`). Perimetre par famille (`--family`) et par cible (`--target`). Ecriture **chirurgicale** dans un `.ipynb` : seuls les litteraux JSON modifies sont reecrits, cellules de code, sorties, `execution_count`, identifiants et metadonnees restent byte-identiques |
| `notebook_source_patch.py` | Module **pur** (ni reseau, ni disque, ni horloge, ni journal) : le patch chirurgical des tableaux `source`, reutilisable par d'autres organes |
| `stale_index_surfaces.py` | Module **pur** (ni reseau, ni disque, ni horloge, ni journal) : les SURFACES markdown (motifs, zones protegees, titres, cellules de tableau, blocs de code) portees hors de l'organe, pour le tenir sous le plafond de taille des scripts neufs ; une fence ne s'y ferme que sur le meme caractere, avec une longueur au moins egale a celle de l'ouverture |

```bash
# mesurer la dette de navigation
python scripts/notebook_tools/check_stale_index_labels.py --json

# reecrire (apres la mesure, sur le perimetre annonce)
python scripts/notebook_tools/reparation/fix_stale_index_labels.py \
    --family MyIA.AI.Notebooks/ML/Vision \
    --target MyIA.AI.Notebooks/ML/Vision --prose --apply

# auto-controle de l'organe
python scripts/notebook_tools/reparation/fix_stale_index_labels.py --self-test
```

Zones protegees (rien ne s'y reecrit) : code en ligne, bloc de code, cible de
lien, commentaire HTML (les deux fermetures, `-->` et `--!>`), fragment
`--keep-file`, URL. Les ancres sont reecrites dans le meme pipeline que les
index : une cellule de CODE d'un carnet n'est jamais donnee au patch (donc
aucune re-execution n'est due), un bloc de code n'est jamais reecrit, et une
fence ne se ferme que sur le MEME caractere, avec une longueur au moins egale
a celle de l'ouverture. La famille est un DOSSIER : `--family A/Vision` ne
contient pas `A/VisionX`. Un ancien index **ambigu** (deux index canoniques
differents) n'est jamais reecrit. Une chaine de CODE qui porte un index exige une
RE-EXECUTION (regle C.2) : elle n'est pas du ressort de cet organe.

---

## Twin parity register (#8057)

Le registre `twin_pairs.yaml` (a cote de `check_twin_parity.py`) decrit chaque
paire de notebooks jumeaux Python/C# (Search/CSP, ML.NET/Python, Z3/SMT,
SemanticWeb, Probas/InferNET-PyMC, GameTheory/.NET-Parity). Pour chaque paire
il enregistre :

- les chemins Python et C# des deux jumeaux,
- le `parity_level` (`surface` | `semantic` | `native-both`),
- le `last_audit` (date + auteur + git blob SHA de chaque notebook au moment
  du dernier audit),
- les `known_differences` documentees (idiomes framework, bibliotheques
  differentes, fix specifiques a un seul cote, etc.).

### `check_twin_parity.py` (#8057, c.801/c.802)

Detecte la **derive silencieuse des jumeaux** : pour chaque paire, compare
le git blob SHA courant (via `git ls-tree HEAD`) au SHA audite. Verdict par
paire :

- **OK** : les deux cotes sont au SHA audite, parite tenue.
- **DRIFT** : un cote a evolue (SHA different) sans re-audit -> la parite
  n'est plus garantie, **re-audit obligatoire**.
- **MISSING** : un chemin est absent de git (typo, deplacement, jumeau
  jamais cree).

```bash
# verifier toutes les paires vs le registre
python scripts/notebook_tools/check_twin_parity.py
# exit 1 si DRIFT/MISSING (CI-ready via --check)
python scripts/notebook_tools/check_twin_parity.py --check
# restreindre a une famille
python scripts/notebook_tools/check_twin_parity.py --family SolveursSMT/Z3
# rebaseline apres audit firsthand (ecrit les SHAs courants)
python scripts/notebook_tools/check_twin_parity.py --update
# sortie machine (json)
python scripts/notebook_tools/check_twin_parity.py --json
```

> **Ordre des outils** (#8957) : `--update` ecrit le **git blob SHA** courant des
> jumeaux. Toute edition du notebook deplace ce blob -- y compris une
> normalisation outillee qui ne touche aucun contenu calcule
> (`environnement/strip_probe_banner.py`, `environnement/strip_machine_paths.py`, `environnement/scrub_papermill_paths.py`).
> Le rebaseline va donc **en dernier**, apres toute mutation du notebook, sinon
> l'attestation est invalidee par le strip qui suit et le gate `--per-pair` sort
> DRIFT-INTRO :
>
>     1. re-exec locale (.net-csharp / papermill)
>     2. normalisations outillees (environnement/strip_probe_banner.py --apply, ...)
>     3. check_twin_parity.py --update   <-- TOUJOURS en dernier
>
> Inverser les etapes 2 et 3 (attester la parite PUIS stripper le banner) est le
> reflexe naturel et le piege exact : la parite est vraie, mais son empreinte a
> bouge, et le worker comme le coordinateur ne peuvent le deviner sans relire
> cette sequence.

### Ce qui a bouge depuis le dernier audit (#22267)

Le registre atteste qu'une paire a ete relue « a parite » ; il ne dit pas si
les deux cotes ont bouge ensemble. Le mode `--fingerprint` mesure ce qui a bouge
cote par cote (empreinte structurelle : cellules, sections, exercices,
corrections, assertions, sorties) et classe le drift :

| Classe | Signification | Effet sur `--update` sans `--reason` |
|---|---|---|
| `ok` | aucun cote n'a bouge | attestation ecrite (no-op refuse sans `--force`) |
| `non-structurel` | **tous** les cotes ont bouge, aucun structurellement | attestation ecrite avec une raison **mesuree** |
| `symetrique` | tous les cotes ont bouge, de facon equivalente | attestation ecrite avec une raison **mesuree** |
| `indetermine` | le **mouvement** d'un cote est impossible a mesurer (carnet illisible a HEAD, aucune reference enregistree pour ce cote) | **REFUSE** d'ecrire : on ignore si ce cote a bouge, l'asymetrie peut se cacher derriere |
| `non-comparable` | le mouvement de chaque cote est mesure, mais la **comparaison** structurelle est impossible (blob d'avant absent de l'historique, clone partiel) | attestation ecrite avec `audit_kind: indeterminate` et une raison qui dit que la comparaison n'a pas ete faite |
| `divergent` | tous les cotes ont bouge, mais differemment | **REFUSE** d'ecrire : deux editions distinctes |
| `asymetrique` | au moins un cote a bouge sans que les autres suivent | **REFUSE** d'ecrire : c'est la forme d'une rupture de parite |

```bash
# ce qui a bouge sur toutes les paires (read-only)
python scripts/notebook_tools/check_twin_parity.py --fingerprint
# sortie machine
python scripts/notebook_tools/check_twin_parity.py --fingerprint --json
# exit 1 si au moins une paire est asymetrique ou divergente
python scripts/notebook_tools/check_twin_parity.py --fingerprint --check
# apres une lecture de TOUS les cotes : la raison se nomme
python scripts/notebook_tools/check_twin_parity.py --update --pair "<nom>" \
    --by "<machine:workspace>" --reason "<ce qui a ete relu>" --audit-kind manual
```

Une variation asymetrique l'est **quel que soit son delta structurel** :
l'empreinte compte cellules, sections, exercices, corrections et assertions,
mais elle ne voit ni la **valeur** d'une sortie re-executee ni le **texte**
d'une cellule de prose ou de code. Un cote seul dont une cellule de prose
change est donc asymetrique avec un delta nul — et c'est bien une divergence
quand l'autre cote dit autre chose (mesure : `Complexity-03d`, une cellule
markdown d'un seul cote, deux formulations differentes — commentaire
7259581133 de #22267). La parite ne se presume pas d'un delta nul : elle se
lit.

Sans `--reason`, l'organe ecrit une raison **mesuree** dans l'attestation
(`audit_kind: measured`) : elle dit ce qui a bouge, cote par cote, et ce
qu'elle n'etablit pas. Il ne l'ecrit que lorsque rien ne s'y oppose : `ok`
sous `--force`, `symetrique`, `non-structurel` ; `asymetrique`, `divergent`
et `indetermine` sont refuses. Le cas `non-comparable` est ecrit avec
`audit_kind: indeterminate` et une raison qui dit que la comparaison
structurelle n'a pas ete faite. L'echappement est explicite et se nomme :
`--reason "<ce qui a ete relu>" --audit-kind manual` apres lecture de tous
les carnets, ou `--reason "<pourquoi>" --audit-kind indeterminate` quand la
mesure est impossible — apres avoir tente de ramener le blob d'avant
(`git fetch origin <sha>`) : une mesure impossible ici ne l'est pas
necessairement ailleurs. Il remplace le
re-stamp aveugle. Une premiere attestation n'est pas un re-stamp : rien n'a
encore ete enregistree, il n'y a ni comparaison ni raison mesuree a ecrire.

La classification se lit en **deux temps**, et c'est la charniere de #22267 :

1. **le mouvement** — chaque cote a-t-il bouge depuis le dernier audit ?
   Cette mesure ne depend pas de la lisibilite du blob d'avant (elle
   compare le contenu courant a l'empreinte enregistree, ou les SHAs de
   blob) : elle est toujours disponible ;
2. **la comparaison structurelle** — qu'est-ce qui a bouge dans chaque cote ?
   Elle exige l'empreinte d'AVANT de chaque cote.

Une variation **asymetrique** se lit sur le mouvement seul : elle reste donc
detectable meme quand le blob enregistre a disparu de l'historique — c'est
precisement la classe que #22267 veut voir passer en premier. `indetermine`
(reserve) signifie « le mouvement d'un cote est inconnu » : on ignore si ce
cote a bouge, donc l'asymetrie peut se cacher derriere. `non-comparable`
(ecrit, `audit_kind: indeterminate`) signifie « le mouvement de chaque cote
est connu, la comparaison ne l'est pas » : l'asymetrie est ecartee par le
mouvement lui-meme, et la raison portee dans l'attestation le dit.

### CI integration (`.github/workflows/twin-parity.yml`, c.818)

Le workflow `.github/workflows/twin-parity.yml` **fail** toute PR qui
introduit DRIFT/MISSING dans le registre. Pour deriver legitimement (par
exemple un fix doc-honesty sur un seul cote), le worker doit :

1. **Re-auditer la paire firsthand** (lecture cellule-par-cellule des deux
   jumeaux, verdict ecrit dans `known_differences` du registre).
2. **Rebaseline les SHAs** : `python scripts/notebook_tools/check_twin_parity.py --update --pair "<nom>"` (ou `--family <f>`). **En dernier** -- apres toute normalisation outillee du notebook (`environnement/strip_probe_banner.py --apply` deplace le blob SHA ; cf. *Ordre des outils* ci-dessus, #8957). Depuis #22267, un cote qui a derive seul est une variation `asymetrique` : l'organe refuse d'ecrire l'attestation tant que la relecture n'est pas nommee -- `--reason "<verdict de la relecture>" --audit-kind manual` (cf. *Ce qui a bouge depuis le dernier audit* ci-dessus) ; le verdict de l'etape 1 est cette raison.
3. Committer le registre rebaseline **dans la meme PR** que l'edit du cote
   modifie (le PR porte a la fois le diff du notebook et le diff du
   registre).

**Anti-pattern** : editer un cote sans toucher au registre = la CI fail
avec un message explicite pointant vers la paire et le cote qui a drift.
Le check est **bloquant** (contrairement a `catalog-drift.yml` qui est
read-only) parce que la derive silencieuse casse la promesse de parite
bilingue (#4956).

**Owner** : po-2024 (registre + check) + po-2025 (re-audit + rebaseline sur
les paires Search/CSP, SMT/Z3, SemanticWeb, Probas/InferNET). Voir
`docs/reference/twin-parity.md` pour la procedure complete.

---

## Cartographier la surface Semantic Kernel par carnet (#34061)

`sk_surface_census.py` mesure, **carnet par carnet**, la surface Semantic Kernel reellement utilisee par les **cellules de code**, et verifie chaque correspondance Microsoft Agent Framework annoncee par **introspection** du paquet installe. Il alimente le §7 de [`docs/reference/agentic-engines-deep-eval.md`](../../docs/reference/agentic-engines-deep-eval.md) (cartographie de la migration SK → MAF).

```bash
# Tableaux markdown prets a coller (legende des correspondances + table par carnet)
python scripts/notebook_tools/sk_surface_census.py --root MyIA.AI.Notebooks --markdown

# Donnees brutes
python scripts/notebook_tools/sk_surface_census.py --root MyIA.AI.Notebooks --json
```

**Regle d'extraction — litterale, sans jugement.** Un symbole entre dans la surface s'il est importe depuis `semantic_kernel` (module ou sous-module), s'il est reference comme attribut `semantic_kernel.<attr>`, ou s'il est reference apres son import. Le commentaire de fin de ligne n'est pas une importation ; un symbole importe d'un autre module n'est pas de la surface SK. Aucun carnet n'est deduit d'un autre.

**Quatre etats de correspondance, distincts par nature.** `PRESENT` : la cible existe dans le paquet installe. `ABSENT` : la cible n'est pas resoluble **localement** (paquet non installe, API renommee) — donc **a verifier** ailleurs, pas a conclure. `SANS_EQUIVALENT` : la correspondance est **connue absente**. `NON_CARTOGRAPHIÉ` : le symbole n'est pas encore dans la table — la table est incomplete, ce qui n'est pas la meme chose qu'une absence d'equivalent.

Le temoin est `tests/test_sk_surface_census.py` : il fixe la regle d'extraction et la forme des correspondances, sans exiger ni `agent_framework` ni le reseau.

## Scanners structurels (l'axe **PEDAGOGIE**)

### `scan_cell_ordering.py`

Verifie l'ordre logique des cellules (markdown intro -> code exemple ->
markdown interpretation -> code exercice -> ...) selon la convention
[.claude/rules/notebook-conventions.md](../../.claude/rules/notebook-conventions.md).

### `scan_md_hierarchy.py`

Audit hierarchie markdown : pas de saut H1->H3, titres uniques, structure
progressive pedagogique.

- Cible **obligatoire** : sans argument / chemin errone / repertoire sans
  notebook -> **exit 2**, jamais `0/0 notebooks flagged` (un scan vide n'est
  pas un scan propre).
- `--fail-on-findings` : exit 1 des qu'un notebook est flague. Par defaut mode
  recensement (exit 0), ce qu'attend le job informationnel de
  `.github/workflows/markdown-rendering-guard.yml`.

---

## Anti-banner / hygiene (Stop & Repair, secrets-hygiene §6)

### `environnement/strip_probe_banner.py` (#6309, #6312)

Le banner `probeAddresses` du kernel .NET Interactive est injecte dans
le PREMIER output `text/html` d'un notebook et embed les **interfaces
reseau de la machine hote** (LAN 192.168.x, Docker/WSL 172.x, IPv6
publique parfois). C'est un **leak machine-fingerprint** committe avec
les outputs.

- `--apply NB.ipynb` : strip chirurgical du banner (output-only surgical
  strip, conforme Stop & Repair, PAS un hand-edit de cellule)
- `--scan-all --check` : CI-ready gate
- Hook CI : `.github/workflows/banner-guard.yml`

**Hook executant** : la re-execution d'un notebook .NET re-injecte le
banner. Toujours `--apply` apres chaque re-exec .NET avant commit. Si le
notebook a un jumeau (registre `twin_pairs.d/`), `--apply` deplace son git
blob SHA : rebaselinez la parite (`check_twin_parity.py --update`) **apres**
le strip, jamais avant -- sinon le strip invalide l'attestation et le gate
sort DRIFT-INTRO (#8957).

### `environnement/strip_machine_paths.py`, `environnement/scrub_papermill_paths.py`

Normalisent les chemins absolus machine dans les outputs :
`metadata.papermill.input/output_path` au `basename` (autorise par
secrets-hygiene §6 : metadata, pas un scrub d'output).

### `audit_pip_install_cells.py`, `dependances/pip_leak_delta.py`

Detecte les `!pip install` dans les cellules code avec fuite de cle
API / token / chemin machine. Hook CI : `.github/workflows/pip-leak-guard.yml`.

---

## QC quantbooks (subset QuantConnect)

`QuantBook()` requiert le SDK QC charge -- non-executable via MCP
`quantconnect/mcp-server`. Cf [docs/qc/quantconnect.md](../../docs/qc/quantconnect.md)
pour le fallback Playwright + execution **via QC Cloud** (`mcp__qc-mcp-lite__*`).

- `qc_quantbook_execute.py` : scaffolding execution locale (test mock)
- `qc_classify.py` : classifie un notebook QC (quantbook vs explore vs
  recherche)
- `execute_qcpy_docker.py` : variante Docker QuantConnect Lean engine
- `reparation/fix_qc_notebooks.py` : fix structures communes (imports,
  AddEquity calls)

**Regle user 2026-04-26** : QC quantbooks = exigence d'execution
**via QC Cloud**, JAMAIS de "markdown explicatif" comme contournement.

---

## Catalogue & dashboards (artefacts automatisation)

`generate_catalog.py`, `verify_catalog_readme.py`, `catalog_coverage.py`,
`reparation/fix_catalog_drift.py` : regeneration du catalogue (`COURSE_CATALOG.generated.json`,
marqueurs `<!-- CATALOG-STATUS:START -->...:END -->`).

**Regle d'exclusion du scan** (#15606) : le generateur n'indexe PAS tout
l'arbre — l'ecart arbre/catalogue est structurel et deliberé. Le scan itere
les repertoires de serie sous `MyIA.AI.Notebooks/` puis ecarte chaque notebook
sous le PREMIER motif applicable, dans cet ordre de précédence :

1. `git_non_tracke` — fichier non suivi par git (quand `--git-tracked-only`,
   le mode du cron) ;
2. `suffixe_executed` — stem finissant par `_executed` ;
3. `segment_exclu:<segment>` — un segment du chemin est dans `EXCLUDE_ALWAYS`
   (`.ipynb_checkpoints`, `obj`, `bin`, `__pycache__`, `.git`) ;
4. `pedagogical:<motif>` — le chemin relatif a la serie CONTIENT un substring
   de `EXCLUDE_PEDAGOGICAL` (`research`, `archive`, `_archive`, `_archives`,
   `_output`, `output`, `partner-course`, `examples`) ;
5. `serie_exclue:<nom>` — serie entiere dans `EXCLUDE_ALWAYS` ou cachée (dot).
6. `racine_non_parcourue` — un `.ipynb` pose directement a la racine de
   `MyIA.AI.Notebooks/` n'est jamais visite (le scan itere les series, pas
   les fichiers racine ; `GradeBook.ipynb` est l'instance vivante) ;
7. `json_illisible` — notebook que `analyze_notebook` ne peut pas parser.

Le generateur EMET ce compte a chaque run (`excluded N <motif>` par ligne,
visible dans les logs de `catalog-cron.yml`) : la reconciliation
`arbre = indexes + exclus par motif` se fait par construction, sans document
humain a maintenir. Toute alarme « catalogue incomplet » doit d'abord
confronter ce compte — un notebook absent du catalogue ET d'aucun motif est
seulement alors un vrai oubli. Mesure de reference (2026-09-11, origin/main,
attribution deterministic par tri des motifs) : 1254 ipynb trackes =
1136 indexes + 117 `pedagogical:*` (98 research, 8 _archive, 6 examples,
3 partner-course, 2 output) + 1 racine_non_parcourue. Le catalogue commis
(1130) est en retard de 6 sur ce compte (notebooks du jour non encore
ingeres par le cron de 16:00 — rattrapes au tick suivant).

**Regle HARD catalog-pr-hygiene R1** : JAMAIS regenerer le catalogue sur
une branche feature (propriete de l'automatisation). Qui regenere alors :

- `.github/workflows/catalog-cron.yml` (cron quotidien sur main, `[skip ci]`)
- `.github/workflows/catalog-drift.yml` (par-PR, auto-commit meme branche)

`generate_health_dashboard.py`, `weekly_digest.py`, `extract_readme_figures.py` :
dashboards cluster (etat sante, digest hebdomadaire, inventaire figures).
Sortie = dashboard RooSync / artefacts CI, JAMAIS dans le repo.

### Export et requêtes RDF du cursus

`generate_curriculum_rdf.py` transforme le catalogue généré en Turtle et
valide sa structure avec `curriculum-shapes.ttl`. `curriculum/query_curriculum.py`
consomme **un ou plusieurs exports Turtle** réunis en un graphe local
(`--graph fichier.ttl` se répète). Il ne relit pas le catalogue et n'entretient
pas un second index. Cela permet aussi
d'interroger les concepts et prérequis explicites fournis par une taxonomie
RDF complémentaire.

Les indicateurs d'exécution réellement présents dans le catalogue sont
exportés (`requires_api`, `requires_gpu`, `requires_cloud`, `requires_wsl`,
`duree_estimee`, `status`). Ils indiquent si une API ou une classe de
ressource est requise, sans identifier un fournisseur ou une clé API. Les
prérequis pédagogiques ne sont affichés que s'ils existent explicitement dans
l'export ; l'absence de déclaration est rendue comme « non renseignée », pas
comme un graphe complet sans prérequis.

La durée est portée deux fois (#32111) : `cursus:estimatedDuration` reste le
libellé français affiché (`15min`, `1h30`, …) et `cursus:estimatedDurationMinutes`
en donne la valeur en minutes entières (`xsd:integer`, au moins 1) pour qu'un
`ORDER BY` ou un filtre comparent des nombres — sur le libellé, `15min` se trie
avant `1h`. Les formes SHACL lient les deux propriétés (`sh:xone`, #33370) : un
carnet porte le libellé et les minutes, ou ni l'un ni l'autre. Le catalogue ne
connaît pas de durée au-delà de `2h` : `2h+` y est une borne inférieure et
s'exporte en `120` minutes — un carnet de plus de deux heures n'est donc pas
distingué d'un carnet de deux heures exactement.

Les deux axes de qualification du cursus suivent la même règle (#29007) :
`difficulte` (`D1` à `D4`) et `recherche` (`R0` à `R3`) sont deux échelles
indépendantes, donc deux prédicats (`cursus:difficulte`,
`cursus:dimensionRecherche`), jamais une note unique qui les fondrait. Un carnet
non qualifié n'émet aucun des deux, et aucun niveau n'est déduit du titre, de la
maturité ou du chemin ; un niveau hors échelle est refusé par les formes SHACL,
qui portent l'énumération. Les valeurs et leur justification vivent dans
[`docs/curriculum/qualification/`](../../docs/curriculum/qualification/README.md) ;
le graphe ne porte que les niveaux, jamais le pourquoi.

Installer la pile RDF utilisée par le générateur et les tests, puis générer
l'export hors du dépôt :

```bash
python -m pip install 'rdflib>=7.0.0,<8.0.0' 'pyshacl>=0.27.0'
python scripts/notebook_tools/generate_curriculum_rdf.py --output /tmp/cursus.ttl
```

Exemples de requêtes locales sur ce Turtle :

```bash
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl series
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl list --series SymbolicAI --subseries SemanticWeb
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl resources api --limit 10
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl resources cloud --state not-required --limit 10
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl --graph /tmp/taxonomie.ttl concepts --query graphe
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl show SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Python.ipynb
python scripts/notebook_tools/curriculum/query_curriculum.py --graph /tmp/cursus.ttl prerequisites SymbolicAI/SemanticWeb/SW-11-KnowledgeGraphs-Python.ipynb
```

Les chemins de parcours reflètent la structure disponible (série, sous-série,
carnet), pas un ordre pédagogique ni des prérequis inférés. Un chemin de
carnet inconnu est refusé. Les cycles entre liens URI de prérequis explicites
font échouer toute requête au chargement de l'export.

---

## Audit & regression

- `audit_c1_c3.py` : audit structurel conformite C.1 (pas d'erreur
  volontaire) + C.3 (scope re-exec). Verdict par notebook.
- `audit_solution_leaks.py` : audit fuite solution pedagogique (#362,
  Planners de-leak #4970/#1344, classe (h) markdown #14327) — 5 patterns
  detectes : function body leak (>3 lignes logique sous `# Exercice N`),
  commented-out solution leak (`#` blocks >3 lignes code/data), pre-resolved
  cells (`# Solution` / `# Exemple resolu` reponse complete), candidats C#
  `// Exercice` / `// Solution` (FLAG, revue manuelle), protocole de preuve
  complet dans une cellule markdown en fenetre d'exercice (FLAG, classe (h)
  PR #14161 — l'annexe finale « solutions des exercices » est exoneree).
  Sortie = JSON par notebook + rapport agrege
  `audit_solution_leaks_results.json`.
- `regression_scan.py` : scan cluster des symbols touches dans un diff
  vs reste du depot (regle B.5 anti-regression).
- `forensic_scan.py` : scanner forensics pour audit automatise (avec
  `regression_allowlist.json` pour les faux positifs reconnus).
- `diagnose_broken.py` : diagnostic notebook casse (execution_traceback
  et analyse statique).

---

## Extraction & parsing (la couche `lib`)

- `notebook_tools.py` : **CLI multi-famille** -- point
  d'entree canon pour les operations structurelles (`validate`,
  `execute`, `skeleton`, `analyze`).
- `notebook_helpers.py` : helpers parsing nbformat.
- `notebook_lint.py` : linting structurel.
- `extract_notebook_skeleton.py` : extrait squelette (markdown +
  cellules stub) pour catalogues.
- `count_exercises.py`, `count_notebooks_by_series.py` : metriques
  regle #2161 (>= 3 exercices/nb pedagogique).
- `expand_catalog_markers.py` : expansion marqueurs `<!-- @dsCard -->` etc.
- `golden_set.yml` + `golden_set.lock.txt` : golden set de notebooks
  canoniques (regression baseline).

## Exécution confinée d'un programme 3D

### `sand3d_runner.py` (#32346)

Un programme Sand3D (bibliothèque `sand3d`, posée sur `bpy`) est du Python qui
pilote Blender. Quand il vient d'un modèle de langue ou d'un étudiant, il ne
s'exécute pas dans le noyau du carnet. Le runner l'analyse, l'exécute dans un
sous-processus jetable, exporte un GLB et relit l'en-tête du fichier.

```python
import importlib.util  # depuis une cellule du carnet

spec = importlib.util.spec_from_file_location("sand3d_runner", chemin)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)

rapport = runner.executer(programme, sortie_glb)  # statut : ok, refuse_analyse, erreur_programme, echec, delai_depasse
en_tete = runner.lire_glb(sortie_glb)             # magic, version, noeuds, maillages, materiaux
verbes = runner.verbes()                          # vocabulaire public de sand3d, lu dans un interpreteur jetable
                                                # (meme environnement reduit que l'execution confinee, sauf si env= est donne)
```

Trois étapes, et ce que chacune garantit :

| Étape | Garantie | Non-garantie |
|-------|----------|--------------|
| `analyse(source)` | les imports hors `sand3d` et `math`, et les noms ou attributs qui ouvrent sur le système (`open`, `exec`, `__builtins__`, `__init__`, `system`, `environ`…), sont refusés avant exécution | ce n'est pas un bac à sable : le capteur refuse les deux voies qu'il connaît (`getattr(__builtins__, '__import__')`, `s3d.box.__init__`), mais un programme décidé peut en construire une autre |
| `executer(programme, sortie, rendre=True, delai_s=180)` | interpréteur séparé, répertoire de travail vide, environnement réduit ; un programme qui boucle est tué au délai ; un plantage de Blender n'emporte pas le noyau | aucun confinement au niveau du système d'exploitation : le programme a l'accès disque et réseau du compte qui lance le carnet |
| `lire_glb(chemin)` | l'en-tête glTF lu côté carnet, sans importer Blender | ce n'est pas un parseur glTF (copie pédagogique déclarée) |

Le rendu (option `--render`) part d'une scène vide dans laquelle le seul GLB
exporté est réimporté : il montre ce que contient le **fichier**. Le statut
`ok` ne dit rien de la conformité de l'objet à une demande ; les
avertissements de la bibliothèque (par exemple `MissedCut`, une coupe qui ne
touche pas la pièce) sont rapportés et doivent se lire.

Prérequis, dans l'environnement du noyau : `bpy` (GPL-3.0, Python 3.13) et
`sand3d` (Apache-2.0). Consommateur :
`MyIA.AI.Notebooks/GenAI/3D/Gen3D-14-Dust-Sand3D-Programme-3D-Python.ipynb`.

---

## Regle d'usage (HARD)

**Ne JAMAIS reecrire un script d'execution / validation / maintenance
ad-hoc.** Si un script manque, l'ajouter ICI (pas dans la racine
`scripts/`). Cette consigne est la propriete de la partition-mienne
Outillage commun canon (po-2024 + po-2025 + po-2026).

## Tests

`scripts/notebook_tools/tests/` : tests unitaires detecteurs + validateurs.
Lancer avant tout PR touchant cette partition :

```bash
python -m pytest scripts/notebook_tools/tests/ -v
```

## Voir aussi

- [.claude/rules/sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) -- Prong A (vrai outil SOTA) + Prong B (probleme non-trivial)
- [.claude/rules/secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md) -- Stop & Repair §6 + scan gitleaks
- [.claude/rules/notebook-conventions.md](../../.claude/rules/notebook-conventions.md) -- C.1/C.2/C.3 (stubs sans erreur volontaire, outputs, scope re-exec)
- [.claude/rules/anti-regression.md](../../.claude/rules/anti-regression.md) -- preservation code production
- [.claude/rules/catalog-pr-hygiene.md](../../.claude/rules/catalog-pr-hygiene.md) -- catalogue propriete automatisation
- [docs/reference/scripts-reference.md](../../docs/reference/scripts-reference.md) -- catalogue scripts depot (vue d'ensemble)
- **EPIC #3801** -- registre SOTA axe-2 + problem-richness
- **EPIC #6927** -- SVG inline rollout (helper canon SvgChartHelper.cs)
- **EPIC #6309** -- anti-banner probeAddresses durable
- **EPIC #2876** -- accents francais rollout
- **EPIC #2161** -- convention >= 3 exercices/nb
- **EPIC #4959** -- hubs + navlinks inter-notebooks
- **EPIC #4970** -- Planners de-leak + labelling
