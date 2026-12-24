# CSV de synchro traduction — série ML/DataScienceWithAgents

**Statut** : Phase 2 rollout (Epic #4957 / #1650). La série Data Science with Agents (Python + agentic labs) est couverte par l'infrastructure i18n.

Tous les chiffres de ce README sont mesurés dans le CSV et dans l'arborescence de la série. Chaque tableau donne la commande qui le recalcule. Mesure au 2026-12-24.

## Couvert

| Fichier | Série | Sous-dossiers de premier niveau | Carnets (CSV) | Entrées de cellules (CSV) | Colonnes |
|---------|-------|-------------------------------|---------------|---------------------------|----------|
| [`ml-datascience.csv`](ml-datascience.csv) | `MyIA.AI.Notebooks/ML/DataScienceWithAgents/` | 7 | 140 | 5 085 | 29 |

Une entrée = une ligne de CSV = une cellule de carnet. Le pivot FR en compte 3 167 markdown et 1 918 code.

### Répartition par sous-dossier

| Sous-dossier | Carnets dans l'arborescence | Carnets dans le CSV | Entrées de cellules | Ce que la sous-série apporte |
|---|---|---|---|---|
| `01-Python-For-Data-Science` | 10 | 6 | 266 | Le Python utile à la data science, NumPy, Pandas, la visualisation, le nettoyage d'un jeu réel (manchots de Palmer) et les statistiques descriptives. Jumeaux C# pour PyDS-01, PyDS-02, PyDS-05 et PyDS-06. |
| `02-ML-Cours` | 61 | 56 | 1 967 | Le socle machine learning : workflow scikit-learn, descente de gradient, régressions, arbres et ensembles, biais-variance et ROC, non supervisé, SVM, théorie PAC, grokking ; puis les gestes du praticien : hyperparamètres, LASSO et ADMM, classes déséquilibrées, analyse d'erreurs, explicabilité, la donnée comme responsabilité. Des carnets existent en C# et en Rust. |
| `03-Deep-Learning` | 38 | 36 | 1 365 | Le deep learning couche par couche : rétropropagation et optimiseurs écrits à la main, attention, grokking, modèles génératifs, distillation, quantification ; puis le passage à l'échelle (DDP, ZeRO, FSDP, budget mémoire, diagnostic d'un entraînement qui n'apprend pas). |
| `04-Vision` | 16 | 15 | 551 | Le neurone convolutif écrit à la main, la ConvNet profonde, le transfer learning, puis la détection d'objets jusqu'aux scènes difficiles. |
| `05-Wavelet-Scattering` | 7 | 6 | 185 | La transformée en ondelettes et la transformée de scattering construites à la main, confrontées aux bibliothèques de référence, puis comparées aux caractéristiques apprises d'un ResNet18. |
| `06-Agents-de-Donnees` | 7 | 7 | 189 | Sept labs d'agents de données (LangChain / LangGraph) : AgD-01 (Python pour la data science), Lab2 (analyse d'un appel d'offres), AgD-03 (screening de CV), AgD-04 (data wrangling), AgD-05 (visualisation et ML), AgD-06 (premier agent), AgD-07 (agent d'analyse de données). |
| `07-Orchestration-d-Agents` | 14 | 14 | 562 | Quatorze carnets d'orchestration (Google ADK), de OA-08 (introduction ADK) à OA-17 (projet final) : analyseur de fichiers, boucle planificateur-codeur, atelier DS-Star, orchestration séquentielle, passage d'un agent à l'autre, consommation de jetons, persistance de session, recherche web SOTA, ablation, défi Kaggle, agent de production. |

Le parcours de la série est décrit dans le [README de la série](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/README.md).

### État de synchronisation

Le CSV commité est en retard sur l'arborescence de la série.

| Mesure | Compte |
|---|---|
| carnets de l'arborescence absents du CSV | 13 |
| entrées dont le texte pivot a changé depuis la dernière extraction (`SRC_DRIFT`) | 180 |
| entrées du CSV dont la cellule n'existe plus dans son carnet (`ORPHAN_ROW`) | 69 |
| entrées dont le hash pivot ne correspond pas à leur texte (`PIVOT_HASH_MISMATCH`) | 1 |

Les 13 carnets absents du CSV sont :

- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/01-Python-For-Data-Science/notebooks/PyDS-01-Python_pour_la_Data_Science-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/01-Python-For-Data-Science/notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/01-Python-For-Data-Science/notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/01-Python-For-Data-Science/notebooks/PyDS-06-Statistiques_Descriptives-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.11e-CVXPY-Optimisation-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.16-FGD-Representations-Adaptatives-Python.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Rust.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-05b-Calibration-Probabilites-Rust.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-CSharp.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.0c-Le-Neurone-Formel-Python.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.15-Reseau-Recurrent-a-la-Main.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/CV-01-Conv-NumPy-Torch-Allclose-Rust.ipynb`
- `MyIA.AI.Notebooks/ML/DataScienceWithAgents/05-Wavelet-Scattering/WS-00d-Scattering-1D-from-scratch-Python.ipynb`

Le compte des trois verdicts de dérive vient de l'organe T2 (voir plus bas). Il bouge à chaque modification d'un carnet de la série : c'est un état, pas une constante.

**Schéma** : 29 colonnes. Les 21 premières sont le schéma ratifié (#4957 §1, détaillé dans `scripts/translation/README.md`) : `notebook`, `cell_id`, `cell_type`, `src_lang`, `src_hash`, les 8 colonnes `text_<lang>` et les 8 colonnes `hash_<lang>`. S'y ajoutent 7 colonnes `src_hash_<lang>` et 1 colonne `translate_policy`, vides.

Remplies sur toutes les entrées : `notebook`, `cell_id`, `cell_type`, `src_lang`, `src_hash`, `text_fr`, `hash_fr`. `src_lang` vaut `fr` partout. Les colonnes cibles (`text_en`, `text_es`, `text_ar`, `text_fa`, `text_zh`, `text_ru`, `text_pt`) sont vides : le moteur T3 Argumentum (#1650 Phase 1) n'a rien déposé sur cette table.

## Régénération (extraction T1)

Depuis la racine du dépôt :

```bash
python scripts/translation/extract_cells_to_csv.py \
    MyIA.AI.Notebooks/ML/DataScienceWithAgents \
    -o translations/ml-datascience/ml-datascience.csv \
    --src-lang fr
```

L'extraction est déterministe : deux exécutions successives produisent le même fichier (sha256 identique, mesuré le 2026-12-24).

La commande réécrit le CSV au fil de l'arborescence. Au 2026-12-24, elle extrait 5 547 entrées de 153 carnets, contre 5 085 entrées et 140 carnets dans le CSV commité. Relancer la commande modifie donc le CSV commité : c'est une resynchronisation, pas une mise à jour de documentation.

La doctrine « resync-only » du dépôt interdit une PR qui ne fait que resynchroniser un CSV sans livrer de traduction (cf [README des traductions](../README.md) et `scripts/translation/README.md`). Une régénération du CSV se couple à une livraison qui la consomme.

L'extraction prend tous les `.ipynb` de la série, jumeaux C# et Rust compris. Les dossiers `assets/` et `data/` ne contiennent pas de carnet et ne sont donc pas extraits.

## Vérification de dérive (T2)

Depuis la racine du dépôt :

```bash
python scripts/translation/check_translation_sync.py translations/ml-datascience/ml-datascience.csv --no-json
```

`--no-json` limite la sortie aux lignes de signal ; sans lui, l'organe écrit un rapport JSON complet sur la sortie standard. La ligne de synthèse qui compte, mesurée au 2026-12-24 :

```
DRIFT DETECTE (250 anomalie(s) sur 1 CSV) : SRC_DRIFT=180, ORPHAN_ROW=69, PIVOT_HASH_MISMATCH=1
```

Codes de sortie : 1 quand l'organe détecte une dérive, 0 avec `--check` (mode CI, non bloquant, même sortie).

L'organe signale aussi que le taux de remplissage des langues cibles est de 0 % : tant que rien n'est traduit, le compte de dérive mesure surtout le mouvement des carnets sources, pas une perte de traduction.

## Comptage (recalculer les chiffres de ce README)

Les trois commandes qui produisent les tableaux ci-dessus :

```bash
# Carnets, entrées et colonnes du CSV
python -c "import csv; r=list(csv.DictReader(open('translations/ml-datascience/ml-datascience.csv', newline='', encoding='utf-8'))); print('carnets', len({x['notebook'] for x in r}), '| entrees', len(r), '| colonnes', len(r[0]))"

# Carnets de la série dans l'arborescence
python -c "import os; root='MyIA.AI.Notebooks/ML/DataScienceWithAgents'; print('carnets', sum(len([f for f in fs if f.endswith('.ipynb')]) for _,_,fs in os.walk(root)))"

# Carnets de l'arborescence absents du CSV
python -c "import csv,os; rows=list(csv.DictReader(open('translations/ml-datascience/ml-datascience.csv', newline='', encoding='utf-8'))); tree={os.path.join(d,f).replace(os.sep,'/') for d,_,fs in os.walk('MyIA.AI.Notebooks/ML/DataScienceWithAgents') for f in fs if f.endswith('.ipynb')}; print('\n'.join(sorted(tree-{x['notebook'] for x in rows})))"
```

## Pre-flight secret

Les labs agentiques (ADK, DS-Star, MLE-Star, recherche web SOTA) utilisent des API LLM. Scan du CSV avant toute mise à jour :

```bash
grep -c -E 'sk-ant-|sk-[A-Za-z0-9]{20,}|ghp_|hf_[A-Za-z0-9]{20,}|AIza' translations/ml-datascience/ml-datascience.csv
grep -c -E 'os\.getenv\([^)]*, *"[^"]+"' translations/ml-datascience/ml-datascience.csv
```

Mesure au 2026-12-24 : 0 pour les deux motifs. `grep -c` affiche le compte et sort avec le code 1 quand le motif ne matche pas : un compte de 0 avec le code 1 est le résultat attendu ici. Les clés sont lues via `os.getenv` sans valeur par défaut littérale (les carnets utilisent les environnements dédiés). Le hook `gitleaks` installé par `python scripts/setup_hooks.py` couvre le même terrain (cf [CONTRIBUTING.md](../../CONTRIBUTING.md)).

## Note owner

`ML/DataScienceWithAgents/` = famille Python (ML partition). L'extraction i18n est **safe cross-owner** : artefact dérivé (CSV de cellules upstream en lecture seule), aucune modification des notebooks source (cf note identique dans `translations/genai/README.md` et `translations/search-applications/README.md`).

## Hors scope

- `ML/ML.Net/` — série .NET distincte, déjà couverte par `translations/mlnet/`.
- `ML/learning_theory_lean/` — série Lean (hors scope i18n notebooks, cf EPIC #4980).
- `ML/DataScienceWithAgents/**/assets/`, `data/` — supports non pédagogiques (exclus par le glob `.ipynb` récursif).

## Voir aussi

- [README des traductions](../README.md) — état des CSV de traduction du dépôt et doctrine « resync-only ».
- `scripts/translation/README.md` — schéma détaillé des colonnes et commandes T1, T2, T3.
- [README de la série](../../MyIA.AI.Notebooks/ML/DataScienceWithAgents/README.md) — le parcours des sept sous-séries.
- [Catalogue des types de PR d'agents visiteurs](../../docs/reference/catalogue-pr-types-agents-visiteurs.md) — le type T5 s'applique à ce fichier.
