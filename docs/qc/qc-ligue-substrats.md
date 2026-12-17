# Recensement durable — substrats de recherche de la ligue QC

> REFERENCE — vivante — dernière révision 2026-12-15

**Périmètre** : `MyIA.AI.Notebooks/QuantConnect/research/` + `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/`

**Issue** : [#26318](https://github.com/jsboige/CoursIA/issues/26318) (sous-grain **D4** de [#24282](https://github.com/jsboige/CoursIA/issues/24282), programme de mesure de la ligue [#19821](https://github.com/jsboige/CoursIA/issues/19821), protocole [#22828](https://github.com/jsboige/CoursIA/issues/22828))

**Dernière re-vérification** : 2026-12-04, contre `origin/main` (`222aef6633`) — lane `myia-po-2028:CoursIA-2` (instantanée initiale du 2026-11-19, lane `myia-po-2023:CoursIA-2`)

---

## Ce que ce document est — et n'est pas

Ce document est le **recensement durable** des substrats de recherche de la ligue QuantConnect : la liste complète des carnets `research_*` du dossier `research/` et du pipeline `ML-Training-Pipeline/`, leur **statut de conservation**, et le **principe de séparation substrat / doctrine** qui les gouverne.

Il **n'ouvre pas de chantier de correction**. Ces carnets appartiennent au programme de mesure de la ligue (#19821, protocole #22828) où le verdict `NO BEATS`, accompagné de sa lecture honnête, **est la méthode**, pas un symptôme de substrat mal choisi — les marchés ne se réécrivent pas comme un terrain pédagogique. Tout ce qui, lu en surface, ressemble ici à un « défaut » est d'abord une **mesure**.

L'instruction **D1–D3** promise par l'issue (séparer l'éventuel residu corrigeable de la doctrine) est un grain `qc` **distinct et ultérieur** ; ce document ne la précède pas, il lui fournit la **carte à jour** sur laquelle elle portera.

---

## Principe substrat / doctrine

Le scan D4 (2026-11-13, lane `myia-po-2024:CoursIA`) sépare **deux parts** dans chaque carnet :

- **La part substrat** — le choix d'univers, de fenêtre, d'horizons, de features. C'est la part *qualifiable* : c'est elle que l'instruction D1–D3 doit, **une fois**, séparer pour en dégager le residu éventuellement corrigeable.
- **La part doctrine** — le verdict lui-même (`NO BEATS`, « B&H 1.1504 », « Edge moyen sur majority : −0.0277 »). C'est la *méthode* de la ligue : un verdict négatif **documenté** est un résultat, pas une erreur.

Exemples représentatifs portés par l'issue :

- `research_l1_tsmom` c.8 — « NO BEATS 0/4 ; B&H 1.1504 » avec « Coupable = la rotation quotidienne » ;
- `m9_tft_vol_research` c.4 — « Edge moyen sur majority : −0.0277 » avec « pourquoi le Transformer échoue ».

**Toute correction qui toucherait le protocole pré-enregistré** (fenêtres, univers, seeds) est **hors du périmètre** de ce recensement — elle relèverait d'un grain `qc` dédié, jamais d'un geste de conservation.

---

## Recensement re-vérifié (2026-12-04)

**44 carnets** sur `origin/main` : **26** dans `research/` + **18** dans `ML-Training-Pipeline/`.

Colonne **Origine** :

- `scan 11-13` — présent dans le recensement one-shot de l'issue (2026-11-13), avec sa qualification CONFIRME / PLAUSIBLE ;
- `+ post-11-13` — ajouté **après** ce scan, donc absent du recensement d'origine.

### `QuantConnect/research/` (26)

| Carnet | Origine |
|---|---|
| `QCResearch-01-Intraday-Volume-Periodicity-Python` | + post-11-13 |
| `QCResearch-19-BTC-ML-Python` | + post-11-13 |
| `QCResearch-09-Composite-FF-AW-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-10-Composite-Mom-Regime-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-02-Day-Of-Week-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-05-Fifty-Two-Week-High-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-06-Idio-Vol-Anomaly-Python` | + post-11-13 |
| `QCResearch-13-IV-Rank-Strike-Clusters-Python` | + post-11-13 |
| `QCResearch-20-M11ef-Ensemble-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-15-M12-HAR-RV-J-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-16-M12-HAR-RV-J-Minute-Python` | + post-11-13 |
| `QCResearch-17-M12-HF-BTC-Local-Python` | + post-11-13 |
| `QCResearch-18-M12-HF-DM-Test-Python` | + post-11-13 |
| `QCResearch-03-Month-Of-Year-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-07-Quality-Lowvol-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-11-Regime-Pairs-Python` | + post-11-13 |
| `QCResearch-08-Risk-Parity-Python` | + post-11-13 |
| `QCResearch-26-RL-GRPO-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-21-RL-Intro-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-24-RL-Multi-Asset-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-22-RL-PPO-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-23-RL-Reward-Shaping-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-25-RL-Tactical-Overlay-Python` | scan 11-13 (PLAUSIBLE) |
| `QCResearch-14-ST-Reversal-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-04-Turn-Of-Month-Python` | scan 11-13 (CONFIRME) |
| `QCResearch-12-VRP-Putwrite-Python` | + post-11-13 |

### `QuantConnect/ML-Training-Pipeline/` (18)

| Carnet | Origine |
|---|---|
| `ML-Research-Template` | + post-11-13 (template, pas un substrat de stratégie) |
| `hmm_alpha_dm_research` | + post-11-13 |
| `hmm_alpha_research` | scan 11-13 (CONFIRME) |
| `m11e_ensemble_research` | scan 11-13 (CONFIRME) |
| `m12_har_rv_j_research` | scan 11-13 (CONFIRME) |
| `m15_lstm_rv_research` | scan 11-13 (CONFIRME) |
| `m15_lstm_rv_sc_validation` | scan 11-13 (CONFIRME) |
| `m3_har_asymmetric_semivariance` | + post-11-13 |
| `m4_dlinear_vol_research` | + post-11-13 |
| `m4_dlinear_vol_sc_validation` | scan 11-13 (CONFIRME) |
| `m5_hmm_regime_research` | scan 11-13 (CONFIRME) |
| `m9_tft_vol_research` | scan 11-13 (CONFIRME) |
| `research_l1_tsmom` | scan 11-13 (CONFIRME) |
| `research_l2_dual_momentum` | scan 11-13 (CONFIRME) |
| `research_l3_trend` | scan 11-13 (CONFIRME) |
| `research_l4_decision_transformer` | scan 11-13 (CONFIRME) |
| `research_what_dl_can_predict` | + post-11-13 |
| `xrp_dt_foldwise_research` | + post-11-13 |

> **Note de re-qualification** : `m5_hmm_regime_research` est porté **CONFIRME** (et non PLAUSIBLE, comme le classait le scan du 11-13). L'instruction D1–D3 du fil [#26318](https://github.com/jsboige/CoursIA/issues/26318) (commentaire 6875532524) l'a requalifié : sa section dédiée, multi-phrases, interprétant le verdict existait déjà. La répartition effective sur les 28 d'origine est donc **19 CONFIRME / 9 PLAUSIBLE**.

---

## Conservation

**28/28** du recensement d'origine (scan 11-13) sont **présents** sur `origin/main` à la date de cette re-vérification ; **16** carnets ont été ajoutés depuis (15 substrats de stratégie + 1 template `ML-Research-Template`) ; **44** au total. **Aucun carnet du recensement d'origine n'a été perdu.**

Le recensement d'origine de l'issue (2026-11-13) comptait **28** carnets (18 CONFIRME + 10 PLAUSIBLE, avant la re-qualification de `m5_hmm_regime_research`) ; la dérive mesurée ici est donc de **+16** entre le 13/11 et le 04/12 — cohérent avec un programme de mesure de la ligue **en production** (de nouveaux substrats s'ajoutent au fil des grains `qc`).

---

## Maintien du recensement

Ce document est une **instantanée datée**, pas un invariant : la ligue étant un programme vivant, le décompte dérivera à nouveau. Pour le re-vérifier, la commande de référence est :

```bash
git ls-tree -r --name-only origin/main \
  -- MyIA.AI.Notebooks/QuantConnect/research/ \
     MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/ \
  | grep '\.ipynb$'
```

La colonne « Origine » d'une re-vérification ultérieure se lit contre **cette** instantanée : un carnet `+ post-11-13` ici qui serait absent plus tard serait une **suppression** à signaler ; un carnet nouveau serait un `+ post-<date>`.

---

## Voir aussi

- [#19821](https://github.com/jsboige/CoursIA/issues/19821) — programme de mesure de la ligue QC (le verdict `NO BEATS` est la méthode)
- [#22828](https://github.com/jsboige/CoursIA/issues/22828) — protocole de la ligue
- [qc-strategies-status.md](qc-strategies-status.md) — état des stratégies QC (vue complémentaire, orientée verdicts)
- [quantconnect.md](quantconnect.md) — structure et conventions QuantConnect du dépôt
