# CSV de synchro traduction — série Probas/DecisionTheory/DecInfer

**Statut** : Phase 2 rollout (Epic #4957 / #1650). La série Decision Theory via Infer.NET (C# .NET Interactive) est couverte par l'infrastructure i18n.

## Couvert

| Fichier                                          | Série                                                    | Notebooks     | Cellules                                            |
|--------------------------------------------------|----------------------------------------------------------|---------------|-----------------------------------------------------|
| [`probas_decinfer.csv`](probas_decinfer.csv)     | `MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/`      | 8 (non-Lean)  | toutes les cellules couvertes (markdown + code)     |

La série couvre la théorie de la décision avec Infer.NET :

- **DecInfer-01-Utility-Foundations-CSharp** — fondements de l'utilité, rationalité, axiomes von Neumann–Morgenstern.
- **DecInfer-02-Utility-Money-CSharp** — utilité de la richesse, aversion au risque, fonction d'utilité CRRA.
- **DecInfer-03-Multi-Attribute-CSharp** — utilité multi-attributs, pondération, trade-offs.
- **DecInfer-04-Decision-Networks-CSharp** — réseaux de décision (influence diagrams), valeur de l'information structurelle.
- **DecInfer-05-Value-Information-CSharp** — valeur espérée de l'information (EVPI/EVSI), Infer.NET inference.
- **DecInfer-06-Expert-Systems-CSharp** — systèmes experts probabilistes, règles bayésiennes.
- **DecInfer-07-Sequential-CSharp** — décision séquentielle, équations de Bellman, horizon fini.
- **DecInfer-07c-Thompson-Sampling-CSharp** — échantillonnage de Thompson, compromis exploration/exploitation.

**Schéma** : 21 colonnes (#4957 §1). `src_lang=fr`, `src_hash` (sha256-16) + `text_fr` remplies ; colonnes cible (`text_en/es/ar/fa/zh/ru/pt`) vides pour le moteur T3 Argumentum (#1650 Phase 1).

## Régénération

```bash
# Depuis la racine du dépôt :
python scripts/translation/extract_cells_to_csv.py \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-01-Utility-Foundations-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-02-Utility-Money-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-03-Multi-Attribute-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-04-Decision-Networks-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-05-Value-Information-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-06-Expert-Systems-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-07-Sequential-CSharp.ipynb \
    MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer/DecInfer-07c-Thompson-Sampling-CSharp.ipynb \
    -o translations/probas-decinfer/probas_decinfer.csv \
    --src-lang fr
```

L'extraction est **déterministe byte-identique** (mêmes hash sha256-16 sur texte normalisé) — re-exécuter produit le même CSV.

## Vérification de drift (T2)

```bash
python scripts/translation/check_translation_sync.py translations/probas-decinfer/probas_decinfer.csv
```

Résultat à l'extraction : `anomaly_count: 0` (IN_SYNC par construction).

## Pre-flight secret

DecInfer est une série .NET (Infer.NET probabilistic programming) sans labs agentic ni appels d'API LLM. Scan systématique sur le CSV avant commit : `sk-*`, `sk-ant-*`, `ghp_*`, `hf_*`, `AIza*`, `getenv("KEY", "<literal>")` = **0 hit**.

## Note owner

`Probas/DecisionTheory/DecInfer/` = famille Infer.NET C# (partition .NET de po-2024). L'extraction i18n est **safe cross-owner** : artefact dérivé (CSV de cellules upstream en lecture seule), aucune modification des notebooks source (cf note identique dans `translations/probas-infer/README.md` et `translations/probas-pymc/README.md`).

## Hors scope

- `DecInfer-01b-ExpectedUtility-Lean.ipynb`, `DecInfer-01c-Coherence-Lean.ipynb`, `DecInfer-07b-Gittins-Lean.ipynb` — notebooks **Lean 4** exclus (EPIC #4980, sibling-pair FR-first, piste i18n distincte gérée par po-2026). Convention cohérente avec `probas_infer.csv` / `probas_pymc.csv` (aucun notebook Lean en CSV).
- `Probas/DecisionTheory/PyMC/` (DecPyMC-01..07) — série Python PyMC, owner po-2025 (cf owner-lock `Probas-DecPyMC`). Non incluse ici.
- `Probas/Causalite/` — série causale Python standalone, non encore seedée.
