# CSV de synchro traduction — source de vérité multilingue

**Statut** : T1 baseline multi-familles (Epic #4957 / #1650). Arborescence des CSV source de vérité pour la synchronisation traduction des notebooks pédagogiques. Chaque CSV capture l'extraction (`src_lang=fr`, colonne pivot `text_fr`) d'une série. Les colonnes cibles (`text_en`…`text_pt`) sont vides dans la plupart des CSV : le moteur de traduction (T3, `scripts/translation/translate_csv.py`) existe mais reste verrouillé. Aucune nouvelle tranche n'est lancée : le coordinateur les a suspendues le 2026-11-01 (#1650), et le mainteneur réserve son feu vert avant toute traduction (2026-12-13, #29530). Les colonnes déjà remplies viennent des tranches livrées avant cette suspension. Mesure du 2026-12-16 : `text_en` est remplie en partie dans `complexity/complexity.csv`, `genai/casestudies.csv`, `genai/finetuning.csv`, `genai/image.csv` et `partner-course-quant-trading/partner-course.csv`, et `text_ru` dans `genai/casestudies.csv` et `genai/image.csv`. Les autres colonnes cibles sont vides partout.

## Structure

```text
translations/
├── README.md                 ← ce fichier
├── casestudies/              ├─ gametheory/        ├─ genai/ (7 séries : audio, casestudies, finetuning, image, posttraining, texte, video)
├── iit/                      ├─ ml-datascience/    ├─ mlnet/
├── partner-course-quant-...  ├─ planners/          ├─ probas-decinfer/
├── probas-infer/             ├─ probas-pymc/       ├─ quantconnect/
├── rl/                       ├─ search-applications/ ├─ search-part1/
├── search-part2/             ├─ search-part3/      ├─ search-part4/      ├─ search-part5/
├── semanticweb/              ├─ smartcontracts/    ├─ smt/ (z3-api, z3-linq2z3)
├── sudoku/                   ├─ symbolicai/        ├─ symbolicai-lean/
├── symboliclearning/         └─ tweety/
```

Sous-répertoire par famille (`translations/<famille>/`), un CSV par série pédagogique. `smt/` porte deux séries (`z3-api`, `z3-linq2z3`) et `genai/` en porte **sept** (`audio`, `casestudies`, `finetuning`, `image`, `posttraining`, `texte`, `video` — consolidation 2026-07-17, cf `genai/README.md`).

Convention : `translations/<famille>/<série>.csv`, une ligne par cellule de notebook. Cf. `scripts/translation/README.md` pour le schéma détaillé.

## Familles couvertes (T1 baseline)

**33 CSV / 24 470 cellules au 2026-08-06** (extraction `src_lang=fr`, comptage enregistrements `csv.reader` hors en-tête, audit Python `csv.DictReader` c.1252) — mesure d'époque conservée pour l'historique ; les comptes courants (nombre de CSV, enregistrements, schéma) se mesurent directement dans les CSV eux-mêmes, aucun organe ne tient cette prose à jour. Regroupement par domaine pédagogique :

| Domaine | CSV | Cellules (au 2026-08-06) | Série source |
|---------|-----|---------:|--------------|
| SymbolicAI — Tweety | `tweety/tweety.csv` | 864 | `SymbolicAI/Tweety/` |
| SymbolicAI — SemanticWeb | `semanticweb/semanticweb.csv` | 1367 | `SymbolicAI/SemanticWeb/` |
| SymbolicAI — Planning | `planners/planners.csv` | 1006 | `SymbolicAI/Planners/` |
| SymbolicAI — SolveursSMT/Z3 | `smt/z3-api.csv` | 541 | `SymbolicAI/SolveursSMT/Z3/` |
| SymbolicAI — SolveursSMT/Z3.Linq | `smt/z3-linq2z3.csv` | 525 | `SymbolicAI/SolveursSMT/Z3-Linq2Z3/` |
| SymbolicAI — Argument | `symbolicai/argumentanalysis.csv` | 421 | `SymbolicAI/ArgumentAnalysis/` |
| SymbolicAI — Lean | `symbolicai-lean/symbolicai-lean.csv` | 1178 | `SymbolicAI/Lean/` |
| SymbolicLearning | `symboliclearning/symboliclearning.csv` | 738 | `ML/ApprentissageSymbolique/` |
| SmartContracts | `smartcontracts/smartcontracts.csv` | 965 | `SymbolicAI/SmartContracts/` |
| CaseStudies | `casestudies/casestudies.csv` | 149 | `CaseStudies/` |
| Search — Part 1 | `search-part1/search-part1.csv` | 1170 | `Search/Part1-Foundations/` |
| Search — Part 2 | `search-part2/search-part2.csv` | 784 | `Search/Part2-CSP/` |
| Search — Part 3 | `search-part3/search-part3.csv` | 627 (mesuré 2026-12-13) | `Search/Part3-Cas-pratiques/` |
| Search — Part 5 | `search-part5/search-part5.csv` | 1014 (mesuré 2026-12-12) | `Search/Part5-Frontieres/` |
| Search — Part 4 | `search-part4/search-part4.csv` | 453 | `Search/Part4-Metaheuristics/` |
| Search — Applications | `search-applications/search-applications.csv` | 1468 | `Search/Applications/` |
| Probas — Infer.NET | `probas-infer/probas_infer.csv` | 940 | `Probas/Infer/` |
| Probas — PyMC | `probas-pymc/probas_pymc.csv` | 571 | `Probas/PyMC/` |
| Probas — Decision (Infer.NET) | `probas-decinfer/probas_decinfer.csv` | 424 | `Probas/DecisionTheory/DecInfer/` |
| IIT / ICT | `iit/iit.csv` | 776 | `IIT/ICT-Series/` |
| ML.NET | `mlnet/mlnet.csv` | 599 | `ML/ML.Net/` |
| ML — Data Science with Agents | `ml-datascience/ml-datascience.csv` | 708 | `ML/DataScienceWithAgents/` |
| RL | `rl/rl.csv` | 514 | `ML/ApprentissageParRenforcement/` |
| Sudoku | `sudoku/sudoku.csv` | 1337 | `Sudoku/` |
| GameTheory | `gametheory/gametheory.csv` | 1897 | `GameTheory/` |
| Complexity | `complexity/complexity.csv` | 242 | `Complexity/` |
| Compression | `compression/compression.csv` | 31 | `Compression/` |
| NLP | `nlp/nlp.csv` | 229 | `NLP/` |
| GenAI — Audio | `genai/audio.csv` | 1128 | `GenAI/Audio/` |
| GenAI — CaseStudies | `genai/casestudies.csv` | 113 | `GenAI/CaseStudies/` |
| GenAI — FineTuning | `genai/finetuning.csv` | 161 | `GenAI/FineTuning/` |
| GenAI — Image | `genai/image.csv` | 533 | `GenAI/Image/` |
| GenAI — PostTraining | `genai/posttraining.csv` | 171 | `GenAI/PostTraining/` |
| GenAI — Texte | `genai/texte.csv` | 718 | `GenAI/Texte/` |
| GenAI — Video | `genai/video.csv` | 486 | `GenAI/Video/` |
| QuantConnect — Python | `quantconnect/quantconnect-py.csv` | 1436 | `QuantConnect/Python/` |
| QuantConnect — Partner Course | `partner-course-quant-trading/partner-course.csv` | 198 | `QuantConnect/partner-course-quant-trading/` |

> Note : les séries **QuantConnect C# / QuantBooks** et **partner-course** ne sont pas couvertes par l'extraction T1 (exécution gated QC Cloud). Les sous-séries QC-Py-Cloud-* et partner-course sont en follow-up.

## Workflow (T1 → T4)

| T# | Script | Statut |
|----|--------|--------|
| **T1** | `scripts/translation/extract_cells_to_csv.py` | **Livré** (Phase 1 INFRA, PR #5657) — 29 séries extraites à la livraison |
| **T2** | `scripts/translation/check_translation_sync.py` | **Livré**, CI non-bloquante `.github/workflows/translation-drift.yml` |
| **T3** | `scripts/translation/translate_csv.py` — fork de l'outil de traduction du jeu Argumentum (`tools/dnn_i18n/translate_game_rules.py`), PR #6976 ; le moteur .NET `DatasetUpdater` d'Argumentum n'est pas repris ([mapping](../docs/translation/argumentum-fork-mapping.md)) | **Livré, verrouillé** : sans `TRANSLATE_ENABLED=1`, `--apply` et une clé lue dans l'environnement, il n'appelle aucune API (#10043). Tranches suspendues depuis le 2026-11-01 (#1650) |
| **T4** | `scripts/translation/render_notebook.py` | **Livré** : rend le jumeau `<carnet>_<lang>.ipynb` depuis le CSV (cellules markdown traduites, cellules de code copiées telles quelles). Les jumeaux `_en` déjà rendus restent dans ce dépôt comme matériau du futur dépôt de langue (décision du mainteneur du 2026-11-01, suite opérationnelle #29530) |

Le code des carnets : T1 extrait aussi les cellules de code dans le CSV, mais T3 ne les traduit que sur l'option `--include-code` (défaut : markdown seul), et T4 recopie le code tel quel. Aucune cellule de code du corpus n'a de colonne cible remplie (mesure du 2026-12-16). La décision du mainteneur du 2026-12-13, consignée sur #29530, étend la traduction au code : le contrat de T3 et de T4 changera avec elle.

Pour resynchroniser un CSV après modification du notebook source (T1, non-destructif tant que les colonnes cibles sont vides) :

```bash
python scripts/translation/extract_cells_to_csv.py --src-lang fr --repo-root . \
  -o translations/<famille>/<série>.csv <notebooks...>
python scripts/translation/check_translation_sync.py   # 0 anomalie attendue
```

## Doctrine c.31 — pas de PR *resync-only* tant que le moteur T3 est gated

Érigée par po-2023 (c.31, 2026-07-22) sur [#6949](https://github.com/jsboige/CoursIA/issues/6949), entérinée par décision coordinateur (myia-ai-01, même thread) :

> Tant que `scripts/translation/translate_csv.py` reste `ENABLED = False` (ligne 53), une PR de type *resync CSV* qui zerote un compteur `SRC_DRIFT` sans livrer de cellule traduite est **indiscernable d'un travail fait** — c'est une falsification du signal de dérive (cf. incidents fondateurs #8678 et #8680). Elle **doit rester visible** : `N cellules modifiées depuis la dernière traduction` est un signal vrai et utile au moment du GO.

Le verrou cité a changé de forme depuis : ce n'est plus la constante `ENABLED = False` du script, mais la variable d'environnement `TRANSLATE_ENABLED` (#10043). La doctrine s'applique tant que cette variable n'est pas posée pour une tranche décidée.

**Règle, effective immédiatement (c.31 → c.1252)** : plus de PR *resync-only* sur `translations/**/*.csv` jusqu'au GO moteur T3. `check_translation_sync.py` continue de **détecter** la dérive ; on cesse de la **zeroter**. Un resync reste légitime **couplé** à une livraison qui le consomme (extraction d'un notebook neuf, ou première traduction réelle).

**Application post-clôture textuelle #6949** : PR [#8431](https://github.com/jsboige/CoursIA/pull/8431) (2026-07-25) a zeroté 100 SRC_DRIFT sur Planners **après** la clôture textuelle (#7967, 2026-07-22). **Violation documentée** : le compteur `100 → 0` a été publié sans livraison de traduction. Cet incident **renforce** la doctrine (ne la renverse pas) et reste **ouvert** comme exemple pour les futurs agents qui évalueraient un resync.

Voir le diagnostic de référence : [docs/transients/2026-08-06-translations-root-diagnostic.md](../docs/transients/2026-08-06-translations-root-diagnostic.md) (c.1252, 2026-08-06).

## Voir aussi

- Issue #4957 — design infrastructure
- Epic #1650 — traduction multilingue du dépôt
- Issue #6949 — T3 moteur fork Argumentum (fermée ; le moteur est `translate_csv.py`)
- Epic #29530 — dépôts localisés : génération par langue et synchronisation dans les deux sens
- `scripts/translation/README.md`
- `docs/transients/2026-08-06-translations-root-diagnostic.md` — diagnostic de l'état + options de disposition
