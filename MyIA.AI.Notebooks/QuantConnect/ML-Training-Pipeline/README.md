---
pagetitle: "QuantConnect ML Training Pipeline — Carnets de recherche"
---

<!-- CATALOG-STATUS
series: QuantConnect-ML-Training-Pipeline
pedagogical_count: 4
breakdown: ML-Training-Pipeline=4
maturity: DRAFT=2, BETA=1, TEMPLATE=1
-->

[← QuantConnect](../README.md) | [→ research/](../research/README.md)

Cette sous-série est le **pipeline d'entraînement ML** de la famille QuantConnect : un cadre complet pour entraîner, valider et documenter des modèles de machine learning sur données financières OHLCV — du HAR économétrique aux Transformers à attention, du LSTM séquentiel au Decision Transformer. Conçu pour l'entraînement GPU avec validation CPU en dry-run. Contrairement au [parcours principal](../README.md) (qui s'exécute sur QC Cloud), ces carnets sont des **recherches standalone de type (c)** : ils tournent en local sur données publiques (yfinance, Binance) et explorent une question méthodologique précise. Le fil rouge est l'**empirisme honnête** : chaque carnet applique un protocole strict (walk-forward 5-fold, multi-seed, Diebold-Mariano, coûts de transaction) et publie un verdict net — `BEATS`, `NO BEATS` ou `INCONCLUSIVE` — sans maquillage.

Tous les scripts GPU partagent l'entraînement sécurisé thermiquement via `shared/gpu_training.py` (MAX_TEMP=80C, AMP, `batch_thermal_check`).

## Comment lire ce README

- **Vous voulez comprendre la démarche** : lisez [Ce que ce pipeline démontre](#ce-que-ce-pipeline-démontre) — l'empirisme honnête appliqué au ML financier, et pourquoi la plupart des idées ne battent pas le buy-and-hold.
- **Vous voulez relire un verdict** : la table [Les carnets de recherche](#les-carnets-de-recherche) récapitule chaque carnet, la question qu'il pose et le verdict mesuré.
- **Vous voulez comprendre les fils méthodologiques** : [Approfondissements](#approfondissements) indexe les axes qui traversent les carnets (le triptyque des échecs vol, le contraste action vs forecast, le registre §C).
- **Vous voulez re-entraîner un modèle** : [Démarrage rapide](#démarrage-rapide) et [Modèles](#modèles) documentent les scripts, leurs hyperparamètres et les commandes GPU recommandées.
- Les nombres d'inventaire (carnets par catégorie, maturité) vivent dans le [catalogue généré](../../../COURSE_CATALOG.generated.md) et le bloc `CATALOG-STATUS` en tête ; ce README ne les recopie pas.

## À quelle date cette variable était-elle disponible ?

Le [carnet de départ](QCPipeline-01-ML-Research-Template-Python.ipynb) organise les données et les fenêtres de validation. Repérez la règle du [momentum temporel](QCPipeline-04-L1-TSMOM-Python.ipynb) puis ce que le [LSTM de tendance](QCPipeline-06-L3-Trend-Python.ipynb) apprend à prédire à 60, 120 et 252 jours. Pour chaque essai, relevez le panier, les coûts, les fenêtres et la règle de décision. Une expérience à construire en classe consiste à soumettre ces deux stratégies au même protocole.

Dans [l’expérience du Decision Transformer](QCPipeline-07-L4-Decision-Transformer-Python.ipynb), une partie de l’entrée indique le rendement que l’agent cherche encore à atteindre, le *return-to-go*. Pour décrire une trajectoire d’entraînement achevée, on peut additionner ses récompenses futures. À la première date du test, le rendement qui sera effectivement réalisé est inconnu. Le lui fournir, même sous la forme d’un objectif, revient à lui donner une partie de la réponse.

La première comparaison avantageait le modèle qui prédit les actions. Une fois ce renseignement retiré du test, ni le Decision Transformer ni PatchTST ne franchissent les critères retenus. Le [découpage par fenêtres sur XRP](QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb) complète l’enquête. Deux modèles peuvent donner le même Sharpe si, une fois leurs sorties transformées en ordres, ils détiennent les mêmes positions. Retrouvez le premier instant où les prévisions diffèrent et celui où les portefeuilles divergent réellement.

## Aperçu — la diversité méthodologique du pipeline en images

Les notebooks de ce répertoire explorent une gamme de familles de modèles — du HAR économétrique aux Transformers à attention — appliqués à la prévision de la variance réalisée et à la détection de régimes. Plutôt qu'une galerie séparée du propos, les six sorties de diagnostic ci-dessous sont présentées par paradigme, au plus près de la question qu'elles tranchent ; la plupart documentent des **résultats négatifs** (prévisions pures, sophistication structurelle qui nuit, dilution d'ensemble), reflet honnête du ladder expérimental. Provenance et poids de chaque figure : [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md).

### Détection de régimes et structure de la variance

Deux diagnostics ouvrent le ladder : la **détection de régimes** par HMM et la **structure de la variance** par HAR-RV-J. Le HMM ([m5](QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb)) produit les probabilités postérieures par état (bull/bear/neutral/vol) ; le HAR-RV-J ([m12](QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb)) décompose la variance réalisée en composante continue et sauts discontinus :

<p align="center">
  <a href="QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb"><img src="assets/readme/mltp-hmm-regime.png" alt="Scatter HAR-RV-J vs HAR : 18 points coloré par horizon (h=1 vert, h=5 rouge, h=10 bleu) sur axes Δ-MSE et Δ-Sharpe. Pattern pedagogue : HRJ degrade la precision point (Δ-MSE +60 a +240% pour h=10) mais ameliore le sizing (Δ-Sharpe +0.10 a +0.22), quadrant haut-droit peuples par h=10 (sizing sauve la prevision), haut-gauche par h=1 (HRJ gagne des deux cotes)." width="380"/></a>
  <a href="QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb"><img src="assets/readme/mltp-har-rv.png" alt="Scatter Log-LSTM vs HAR : pattern dense ~75 points (25 configurations × 3 horizons) sur axes Δ-MSE et Δ-Sharpe. Axes croises a (0,0) en gris tirets ; majorite des points a droite de l'axe Y=0 (LSTM perd en MSE, +5 a +25%) mais au-dessus de l'axe X=0 (LSTM gagne en Sharpe, delta +0.05 a +0.15). h=10 bleus plus disperses, h=5 rouges concentres autour de (10%, 0%), h=1 verts repartis sur tout l'axe X. Conclusion visuelle : LSTM est moins bon en prediction point mais meilleur en allocation sizing." width="380"/></a><br>
  <em>Sorties des notebooks <a href="QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb">m5</a> (gauche, cellule 6) et <a href="QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb">m12</a> (droite, cellule 6) : régimes HMM et décomposition HAR-RV-J de la variance.</em>
</p>

### Prévisions de volatilité : DL linéaire vs séquentiel

Sur la prévision de variance réalisée, le **DLinear** ([m4](QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb)) teste si un simple réseau linéaire bat la baseline HAR — un résultat négatif typique (la sophistication linéaire n'apporte pas gain net). Le **Log-LSTM** ([m15](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb)) explore la piste de la mémoire séquentielle :

<p align="center">
  <a href="QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb"><img src="assets/readme/mltp-dlinear-vol.png" alt="Bar chart DLinear vs HAR par crypto (7 cryptos, Reduction MSE %) : BTC-USD vert dominant 27.5% (seul gain substantiel, mesure sur 2278 jours), tous les autres gris non significatifs (ADA-USD ~4.5%, DOT-USD ~0.8%, ETH-USD ~4.3% sur 1495j, LTC-USD ~7.5%, SOL-USD ~5.5%, XRP-USD ~2.7%, tous sur ~725 jours). Pattern pedagogue : BTC a assez d'historique pour distinguer DLinear du HAR classique (27.5% reduction), les autres cryptos n'ont pas assez de donnees (periode trop courte)." width="380"/></a>
  <a href="QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb"><img src="assets/readme/mltp-lstm-vol.png" alt="Bar chart HMM regime-switching vs HAR classique (Reduction MSE %) sur 3 horizons × 2 cryptos, baseline 0% ligne horizontale verte tirets. BTC-USD (orange) : +7% (h=1), -11% (h=5), -28% (h=10). ETH-USD (violet) : +10% (h=1), -18% (h=5), -53% (h=10). Pattern pedagogue : la sophistication regime-switching nuit aux horizons longs (passage de benefique court terme a destructif long terme), confirmant la these 'HMM nuit aux longs horizons' documentee dans le README." width="380"/></a><br>
  <em>Sorties des notebooks <a href="QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb">m4</a> (gauche, cellule 6) et <a href="QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb">m15</a> (droite, cellule 6) : prévisions DLinear et Log-LSTM de la variance réalisée.</em>
</p>

### Attention temporelle et diagnostic d'ensemble

Enfin, le **TFT** ([m9](QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb)) apporte l'attention temporelle (pondération des variables d'entrée), tandis que le diagnostic d'**ensemble HAR-Kelly** ([m11e](QCPipeline-14-M11e-Ensemble-Research-Python.ipynb)) illustre un résultat négatif central : la dilution des performances quand on combine des experts :

<p align="center">
  <a href="QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb"><img src="assets/readme/mltp-tft-vol.png" alt="Boxplot diagnostic ensemble HAR-Kelly : 5 strategies × 35 combinaisons comparees sur Sharpe, ligne horizontale grise tirets a 0 (baseline). K60 (single best) vert mediane -0.65, K30 mu120 bleu clair mediane -0.35 (la moins mauvaise), Vol-target HAR orange mediane -0.85, Ensemble (equal-w) violet mediane -0.80, Buy & hold gris mediane -0.85. Conclusion visuelle : Ensemble (violet) quasi superpose a Vol-target HAR (orange), pas de diversification, juste une moyenne ponderee qui dilue la performance du K60 ; toutes les strategies sous-performent Buy & hold en mediane." width="380"/></a>
  <a href="QCPipeline-14-M11e-Ensemble-Research-Python.ipynb"><img src="assets/readme/mltp-ensemble.png" alt="Line plot Edge vs n_train (taille du jeu d'entrainement par fold 500-2500+) sur baseline majority-class (ligne pointillee verte horizontale Y=0, edge=0). 4 series principales : BTC h=1 orange + ETH h=1 violet. Catastrophe du fold 1 (708 echantillons, BTC -0.09, ETH -0.075), tendance croissante vers 0 apres ~1500 echantillons, oscillation entre -0.02 et +0.01 sans devenir systematiquement positif. Pattern pedagogue : performance depend fortement de la taille du jeu, fold 1 catastrophe, asymptote a 0 (modele atteint la baseline sans la surpasser)." width="380"/></a><br>
  <em>Sorties des notebooks <a href="QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb">m9</a> (gauche, cellule 6) et <a href="QCPipeline-14-M11e-Ensemble-Research-Python.ipynb">m11e</a> (droite, cellule 6) : attention TFT et diagnostic d'ensemble HAR-Kelly.</em>
</p>

## Les carnets de recherche

Les carnets de ce répertoire sont des **recherches indépendantes (c)** — analyses utilisant des données locales (yfinance, sklearn, PyTorch), sans dépendance QuantConnect Cloud. Chaque recherche définit son témoin et sa règle de décision. Retrouvez selon la tâche la validation chronologique en cinq fenêtres, les répétitions sur plusieurs graines, le test de Diebold-Mariano et le traitement des coûts. Le gabarit d’exécution et la synthèse servent à préparer et à lire ces expériences.

| Carnet | Question | Ce qu'on y apprend | Verdict mesuré |
|--------|----------|--------------------|----------------|
| [ML-Research-Template](QCPipeline-01-ML-Research-Template-Python.ipynb) | Template de recherche réutilisable | Le squelette d'un carnet : chargement, feature engineering, dry-run, évaluation d'un checkpoint | Template (dry-run) |
| [m3_har_asymmetric_semivariance](QCPipeline-02-M16-HAR-Asymmetric-Semivariance-Python.ipynb) | M16 — le signal HAR survit-il une fois le biais retiré ? | Contrôle de stabilité 4-seed, test Diebold-Mariano, décomposition MSE = biais² + variance | 2/3 BEATS, 1/3 INCONCLUSIVE |
| [m4_dlinear_vol_research](QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb) | M4 — un réseau linéaire simple bat-il la baseline HAR ? | La longueur des données comme facteur décisif : seul BTC (2278 j) distingue le DLinear du HAR | 5/21 BEATS (BTC-dominant) |
| [m4_dlinear_vol_sc_validation](QCPipeline-17-M4-DLinear-Vol-SC-Validation-Python.ipynb) | M4 — entrée §C du registre | Conjonction multi-seed + DM sur perte de précision ; le contrôle de biais par de-biaisage symétrique | 2/3 BEATS (recentré) |
| [m5_hmm_regime_research](QCPipeline-12-M5-HMM-Regime-Research-Python.ipynb) | M5 — quand la sophistication structurelle nuit | Dégradation croissante avec l'horizon, sensibilité à l'initialisation HMM | 1/6 BEATS, 4/6 INCONCLUSIVE |
| [m9_tft_vol_research](QCPipeline-13-M9-TFT-Vol-Research-Python.ipynb) | M9 — l'échec du surparamétrage | La catastrophe du fold 1 (overfitting), la courbe d'expressivité inversée | 0/6 BEATS, edge négatif |
| [m11e_ensemble_research](QCPipeline-14-M11e-Ensemble-Research-Python.ipynb) | M11e — l'ensemble dilute-t-il les performances ? | Ne pas confondre ensemble et diversification : des experts corrélés ne diversifient pas | DILUTION (0/35 p<0.05) |
| [m12_har_rv_j_research](QCPipeline-15-M12-HAR-RV-J-Research-Python.ipynb) | M12 — décomposition de sauts (Andersen-Bollerslev-Diebold 2007) | Revalidation cluster sept actifs, confrontation rendement/précision par horizon | NO BEATS (0/7) |
| [m15_lstm_rv_research](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb) | M15 — mémoire séquentielle pour la variance réalisée | Le paradoxe MSE-Sharpe : gains de Sharpe sans la conjonction §C | NO BEATS (44/84, p=0.372) |
| [m15_lstm_rv_sc_validation](QCPipeline-18-M15-LSTM-RV-SC-Validation-Python.ipynb) | M15 — entrée §C du registre | Les trois jambes du protocole §C ; la jambe mse comme vraie mesure de perte de précision | 3/3 BEATS (jambe mse) |
| [hmm_alpha_research](QCPipeline-09-HMM-Alpha-Research-Python.ipynb) | HMM gaussien pour alpha trading (Broad Ch6 Ex4) | Générer un signal directionnel par Markov cachés, de 2 à 4 états, validation walk-forward | 9 NO BEATS / 9 |
| [hmm_alpha_dm_research](QCPipeline-10-HMM-Alpha-DM-Research-Python.ipynb) | HMM-alpha : validation rigoureuse (test de Diebold-Mariano) | Le stress 50 bps et le test DM face à l'heuristique du carnet d'origine | 2 BEATS, 7 INCONCLUSIVE / 9 |
| [research_l1_tsmom](QCPipeline-04-L1-TSMOM-Python.ipynb) | L1 — TSMOM, baseline momentum temporelle | Le sweep des 4 lookbacks (21/63/126/252 j) et le stress coûts ×5 | 4/4 NO BEATS |
| [research_l2_dual_momentum](QCPipeline-05-L2-Dual-Momentum-Python.ipynb) | L2 — Cross-Sectional + Dual Momentum | Top-5 mensuel, filtre absolu (cash = SHY), sélection par outliers winsorisés | 0/6 `BEATS` |
| [research_l3_trend](QCPipeline-06-L3-Trend-Python.ipynb) | L3 — Trend long-horizon (LSTM directionnel) | AUC ≡ hasard, pire que la baseline majority-class | NO BEATS (0/75) |
| [research_l4_decision_transformer](QCPipeline-07-L4-Decision-Transformer-Python.ipynb) | L4 — Decision Transformer (action-based) | Le protocole causal, l'imitation du teacher momentum | NO BEATS (0/25 selon la règle sigma du carnet, 24 testables statistiquement). Le registre causal ci-dessous porte sur un autre panel de 26 symboles. |
| [xrp_dt_foldwise_research](QCPipeline-08-XRP-DT-Foldwise-Research-Python.ipynb) | XRP Decision Transformer : validation fold-wise §C | Pourquoi des modèles différents rendent le même Sharpe ; fresh vs aged | NO-BEATS (4 buckets) |
| [research_what_dl_can_predict](QCPipeline-03-What-DL-Can-Predict-Python.ipynb) | Ce que le DL peut réellement prédire en finance | Cibles candidates, preuve académique, faiblesses méthodologiques de la littérature | (carnet de synthèse) |

Classification complète par carnet : [docs/qc/qc-strategies-status.md](../../../docs/qc/qc-strategies-status.md).

## Approfondissements

Au-delà du verdict de chaque carnet, quelques fils méthodologiques traversent la série. Cette table les indexe ; chacun est développé dans les sections qui suivent ([Ladder de recherche](#ladder-de-recherche--verdicts), [Modèles](#modèles), [Ce que ce pipeline démontre](#ce-que-ce-pipeline-démontre)).

| Fil | Carnets | Ce qu'on y apprend |
|-----|---------|--------------------|
| Le triptyque des échecs vol | m5, m9, m11e, m12, m15 | Richer features ≠ meilleur modèle : la sophistication structurelle (HMM, TFT, ensemble, HAR-RV-J) ne bat pas la baseline HAR une fois les coûts appliqués |
| Le contraste action vs forecast | l1, l2, l3, l4 | Prédire une action discrète ou le rendement continu — les deux paradigmes restent NO BEATS sous protocole causal |
| Le registre §C | m4_sc, m15_sc, xrp | La conjonction multi-seed + Diebold-Mariano comme critère unique de passage, et la jambe mse comme mesure de perte de précision |
| Le ladder L1–L5 | l1, l2, l3, l4 (+ PatchTST) | L'évaluation systématique des générateurs de signaux, verdicts nets de frais |

## Architecture

Le pipeline enchaîne ingestion → features → entraînement (4 familles de modèles) → validation walk-forward → checkpointing reproductible. Chaque étape est découplée et cache ses sorties (Parquet, `.pt`+`metadata.json`) pour permettre itérations rapides sans relancer l'amont.

```mermaid
flowchart TD
    DATA["Donnees OHLCV<br/>yfinance / Binance / QC lean-cli"] --> FE["Feature Engineering<br/>features.py (cache Parquet)"]
    FE --> DS["Dataset V2<br/>panier + cross-asset + labels regime"]
    DS --> TRAIN{"Famille de modele"}
    TRAIN -->|"Core direction"| C["RF / XGBoost / LSTM / DQN"]
    TRAIN -->|"Advanced"| A["MoE / PatchTST / iTransformer / Mamba / DT"]
    TRAIN -->|"Volatilite & regime"| V["GARCH+DL / HMM / HAR-RV-J (M12)"]
    TRAIN -->|"Graph"| G["GCN / GAT / MTGNN / ST-GAT"]
    C & A & V & G --> WF["Validation walk-forward<br/>5-fold expanding, 4-seed"]
    WF --> VERD{"Verdict BEATS / NO BEATS<br/>(sign-test, p<0.05, win>=60%)"}
    VERD --> CKPT["Checkpoint<br/>model.pt + metadata.json"]
    VERD -.-> NO["NO BEATS<br/>(documente honnetement)"]
    CKPT --> REG["REGISTRY.md"]
    style VERD fill:#fff3e0,color:#bf360c
    style CKPT fill:#e8f5e9,color:#1b5e20
    style NO fill:#ffebee,color:#721c24
```

Ci-dessous, l'arborescence des scripts qui implémente ce pipeline.

```
scripts/
  # --- Data & Features ---
  features.py                      # Feature engineering réutilisable (indicateurs + cache)
  build_dataset_v2.py              # Builder dataset V2 : panier + cross-asset features + labels regime
  data_utils.py                    # Chargement données, génération synthétique, hachage
  garch_baseline.py                # GARCH(1,1) rolling refit (sans fuite de données) + comparaison leaky
  regime_detector.py               # Détection regime prix-based (uptrend/downtrend/vol/black_swan)
  baselines.py                     # Baselines majority-class, buy-hold, momentum + calcul Sharpe

  # --- Training: Core models ---
  train_classification.py          # RandomForest + XGBoost (CPU/GPU)
  train_lstm.py                    # PyTorch LSTM/GRU (GPU recommandé)
  train_transformer.py             # Transformer financier (GPU requis pour full scale)
  train_dqn_rl.py                  # DQN Reinforcement Learning (GPU recommandé)

  # --- Training: Advanced architectures ---
  train_moe_regimes.py             # MoE avec routing régime-aware (Phase B)
  train_moe.py                     # MoE avec gating network
  train_patchtst.py                # PatchTST (Nie et al., ICLR 2023)
  train_itransformer.py            # iTransformer (Li et al., ICLR 2024)
  train_mamba.py                   # Mamba SSM baseline
  train_rl_dt.py                   # Decision Transformer pour RL

  # --- Training: Volatility & regime ---
  train_volatility_garch_dl.py     # GARCH+DL hybrid prévision volatilité
  train_volatility_regime.py       # Classifieur regime volatilité
  train_regime_classifier.py       # Détection regime HMM
  train_har_baseline.py            # HAR(1,5,22d) vs GARCH-rolling vs naive sur crypto RV (M2)
  train_realized_garch.py          # Realized GARCH (M10, Hansen et al. 2012)

  # --- Volatility sweep series (M10-M15) ---
  realized_variance.py             # RV quotidien à partir de OHLCV intraday + transformée log
  intraday_loader.py               # Loader données horaires yfinance avec cache Parquet
  har_model.py                     # Modèle HAR(1,5,22) + walk-forward pour baseline
  simulate_har_kelly.py            # HAR Kelly sweep (baseline M2)
  m11g_fee_aware_kelly.py          # Framework Kelly fee-aware (shared par tous M-series)
  m11c_sharpe_test.py              # Ledoit-Wolf Sharpe diff SE + sign-test
  m12_har_rv_j.py                  # HAR-RV-J jump-augmented (M12)
  m13_ms_har.py                    # Markov-Switching HAR (M13, Hamilton 1989)
  m14_heavy.py                     # HEAVY bivariate (M14, Shephard & Sheppard 2010)
  m15_lstm_rv.py                   # Log-LSTM RV (M15, neural sur log-realized variance)

  # --- Training: Graph Neural Networks ---
  train_gnn.py                     # GNN (GCN/GAT/RGCN) sur crypto panier
  train_mtgnn.py                   # Multivariate Time-series GNN
  train_stgat.py                   # Spatial-Temporal GAT

  # --- Training: Baselines ---
  train_baselines_crypto_panier.py # Baselines Stage 0 (10 coins, WF 5-fold x 4 seeds)

  # --- Evaluation ---
  eval_rl_dt.py                    # Harness évaluation checkpoint Decision Transformer
  eval_chronos_bolt.py             # Évaluation zero-shot Chronos-Bolt (Amazon, ~200M params)
  eval_kronos_zeroshot.py          # Évaluation zero-shot Kronos (AAAI 2026, 4 tailles)
  eval_finstsb.py                  # Évaluation per-regime style FinTSB (4 régimes)
  eval_existing_checkpoints.py     # Pipeline complet : WF + baselines + régimes + coûts transaction
  shadow_replay.py                 # Suivi en ombre : candidates gelées par SHA, rejeu mensuel, CSV en ajout seul

  # --- Infrastructure ---
  checkpoint_utils.py              # Shared sauvegarde checkpoint PyTorch (model.pt + metadata.json)
  launch_po2025_track_a1.py        # Launcher séquentiel : Transformer -> DQN -> LSTM
  launch_ai01_track_b.py           # Launcher Track B (ai-01 RTX 4090 baselines)
  validate_training_package.py     # Valider les 4 scripts de base avec --dry-run (classification, lstm, transformer, dqn_rl)
  registry_update.py               # Construire REGISTRY.md depuis checkpoints
  walk_forward.py                  # Splitter walk-forward (expanding window, 5-fold)

checkpoints/                       # Modèles sauvés + metadata (auto-created)
  classification/<timestamp>/
  lstm/<timestamp>/
  transformer/<timestamp>/
  dqn/<timestamp>/
  moe_regimes/<timestamp>/
outputs/                           # Logs d'entraînement et artefacts de run
REGISTRY.md                        # Catalogue checkpoint auto-généré
```

## Démarrage rapide

### Valider le pipeline (CPU, pas de données requises)

```bash
python scripts/validate_training_package.py --verbose
```

### Entraîner sur données réelles

```bash
# Classification (RF/XGBoost)
python scripts/train_classification.py --data-dir ../datasets/yfinance --symbol SPY --start 2010-01-01

# LSTM
python scripts/train_lstm.py --data-dir ../datasets/yfinance --symbol SPY --hidden-size 256 --epochs 100

# Transformer (full scale pour GPU 24GB)
python scripts/train_transformer.py --data-dir ../datasets/yfinance --symbol SPY \
    --d-model 256 --nhead 8 --num-layers 6 --dim-ff 1024 --epochs 100 --batch-size 64

# DQN RL agent
python scripts/train_dqn_rl.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-episodes 500
```

### Dry-run de n'importe quel script

```bash
python scripts/train_<model>.py --dry-run
```

Utilise des données synthétiques, epochs minimales. Valide le pipeline complet sans GPU ni données réelles.

## Modèles

### Core (prédiction direction)

| Script | Modèle | Tâche | GPU | Target 24GB |
|--------|-------|------|-----|-------------|
| train_classification.py | RandomForest / XGBoost | Classification de direction (haut/bas) | Optionnel | 200+ arbres, profondeur 12 |
| train_lstm.py | LSTM / GRU | Régression de rendement | Recommandé | hidden=512, layers=4 |
| train_transformer.py | Transformer encoder | Régression de rendement | Requis | d_model=256, heads=8, layers=6 |
| train_dqn_rl.py | DQN | Actions de trading (buy/sell/hold) | Recommandé | hidden=512, 500 épisodes |

### Architectures avancées

| Script | Modèle | Tâche | GPU | Notes |
|--------|-------|------|-----|-------|
| train_moe_regimes.py | MoE + routeur regime | Direction via experts régime-aware | Recommandé | Experts LSTM/GRU/Transformer par régime (bull/bear/neutral/vol) |
| train_moe.py | MoE + gating network | Direction via mixture of experts | Recommandé | Routing soft via gating |
| train_patchtst.py | PatchTST | Prévision multivariée | Requis | Patch tokenization (ICLR 2023) |
| train_itransformer.py | iTransformer | Prévision multivariée | Requis | Inverted attention sur variates (ICLR 2024) |
| train_mamba.py | Mamba SSM | Modélisation séquentielle | Recommandé | Baseline state-space model |
| train_rl_dt.py | Decision Transformer | RL via modélisation séquentielle | Recommandé | Offline RL, return-conditioned |

### Volatilité & régime

| Script | Modèle | Tâche | GPU | Notes |
|--------|-------|------|-----|-------|
| train_volatility_garch_dl.py | GARCH(1,1) + DL hybrid | Prévision volatilité | Recommandé | Correction LSTM/Transformer/TFT sur résidus GARCH |
| train_volatility_regime.py | Regime LSTM | Détection régime volatilité | Optionnel | HMM + classifieur LSTM |
| train_regime_classifier.py | HMM | Détection régime (bull/bear/neutral/vol) | CPU | Hidden Markov Model |

### Graph Neural Networks (crypto panier)

| Script | Modèle | Tâche | GPU | Notes |
|--------|-------|------|-----|-------|
| train_gnn.py | GCN / GAT / RGCN | Spillover cross-asset | Requis | Panier crypto 10 coins, adjacency corr rolling |
| train_mtgnn.py | MTGNN | Apprentissage graph multivarié | Requis | Apprend structure de graphe |
| train_stgat.py | ST-GAT | Attention spatio-temporelle | Requis | Attention sur dims spatial + temporal |

### Baselines volatilité

| Script | Modèle | Tâche | GPU | Notes |
|--------|-------|------|-----|-------|
| train_har_baseline.py | HAR(1,5,22d) | Prévision Realized Variance | CPU | Walk-forward 5-fold vs GARCH-rolling, crypto OHLCV horaire (M2) |

### Série volatilité sweep (M10--M15)

Comparaison systématique de modèles de volatilité contre HAR Classic Kelly sur 7 crypto coins (BTC-USD, ETH-USD, SOL-USD, LTC-USD, XRP-USD, ADA-USD, DOT-USD), 3 horizons (h=1,5,10), 4 seeds (0,1,7,42), walk-forward 5-fold expanding. Kelly cap=1.0, fee=50bps. Verdict : sign-test apparié Sharpe-diff vs HAR Classic, BEATS requiert p<0.05 AND win>=60%.

| Script | Doc | Modèle | Params | Verdict |
| ------ | --- | ----- | ------ | ------- |
| train_realized_garch.py | M10_REALIZED_GARCH_VOL.md | Realized GARCH (Hansen et al. 2012) | ~8 | NO BEATS (MSE +62%) |
| simulate_har_kelly.py | M2_HAR_BASELINE.md | HAR Classic Kelly (Corsi 2009) | 4 | **Baseline** (Sharpe +0.313 vs BH) |
| m12_har_rv_j.py | M12_HAR_RV_J.md | HAR-RV-J (jump-augmented) | 7 | NO BEATS (revalidation cluster 0/7, p=1,0) |
| m13_ms_har.py | M13_MS_HAR.md | Markov-Switching HAR (Hamilton 1989) | 11 | NO BEATS (39/84, p=0.7774) |
| m14_heavy.py | M14_HEAVY.md | HEAVY (Shephard & Sheppard 2010) | 6 | NO BEATS (48/84, p=0.1149) |
| m15_lstm_rv.py | M15_LSTM_RV.md | Log-LSTM RV (Hochreiter 1997) | ~4.8K (h=32) / ~17.7K (h=64) / ~68.2K (h=128) | NO BEATS h=32 (44/84, p=0.372, §C) / NO BEATS h=64/128 (runs non trackes) |

Modules support : `har_model.py`, `realized_variance.py`, `intraday_loader.py`, `m11g_fee_aware_kelly.py`, `m11c_sharpe_test.py`. Roadmap complète : `docs/M_NEXT_VOL_PROPOSAL.md`.

### Harness d'évaluation

| Script | Purpose | Notes |
|--------|---------|-------|
| eval_rl_dt.py | Évaluation checkpoint DT | Walk-forward OOS, comparaison majority-class, analyse coûts transaction |
| eval_chronos_bolt.py | Chronos-Bolt zero-shot | T5-based Amazon, ~200M params, 250x plus rapide que Chronos original |
| eval_kronos_zeroshot.py | Kronos zero-shot | AAAI 2026, pre-trained sur 12B K-lines, 4 tailles modèle (4M-499M) |
| eval_finstsb.py | Évaluation per-regime | 4 régimes (uptrend/downtrend/volatility/black_swan) |
| eval_existing_checkpoints.py | Évaluation pipeline complet | WF + baselines + per-regime + coûts transaction pour tout checkpoint |
| shadow_replay.py | Suivi en ombre des candidates | Gel par SHA, rejeu mensuel du code gelé (local, ou backtest QC via `plan-qc` puis `ingest-qc`), CSV en ajout seul ; règles et commandes dans `shadow/README.md` |

### Diagnostic du budget de completion (DAPO/GRPO)

| Script | Purpose | Notes |
|--------|---------|-------|
| analyse_dapo_saturation.py | Saturation du budget de completion d'un bras GRPO | Lit les artefacts JSON de run, regroupe par bras (`model_key`), rend `SIGNAL_UTILE` / `SIGNAL_PARTIEL` / `SIGNAL_NUL` ; code de sortie 1 si tous les bras sont nuls |

Une generation tronquee au budget `max_completion_length` voit sa perte
annulee par `mask_truncated_completions` : le run continue, le code de sortie
reste nul, le log se remplit de metriques -- et l'echantillon utile se limite
aux steps qui n'ont pas ete tronquees. L'organe mesure la fraction de steps
saturees, le nombre de steps qui ont reellement porte un gradient, et le gain
d'evaluation rapporte a ces steps : un bras qui n'a appris que sur deux steps
ne se compare pas a un bras qui en a appris sur vingt-quatre.

```bash
python scripts/analyse_dapo_saturation.py scripts/results/m19_minicpm5_grpo/*_seed*.json scripts/results/m19_minicpm5_grpo/summary.json
```

L'agregat mesure par bras est versionne dans
`scripts/results/m19_minicpm5_grpo/saturation_par_bras.json` ; il se regenere
avec la commande ci-dessus (la liste est **explicite** : l'agregat lui-meme
n'est pas un artefact de run, et le `summary.json` y est passe pour montrer
la quarantaine des fichiers qui ne sont pas des graines). Le verdict par bras
se lit la, la prose ne le refige pas.

Deux conventions y sont explicites, parce qu'elles décident du verdict :

- le seuil de saturation est **inclusif** -- une fraction de steps saturées
  exactement égale à `0,95` est un `SIGNAL_NUL` (c'est le cas mesuré du bras
  `qwen35`, graine 0) ;
- à effectif **pair**, le bras suit le verdict le **moins grave** des deux
  centraux (convention optimiste : un bras dont une graine sur deux sature
  porte encore du signal). La convention est dans le code et épinglée par un
  test.

Le champ `gain_eval_par_step_avec_gradient` est la **médiane des ratios par
graine**, chacun divisé par les steps qui ont porté un gradient *de cette
graine* : il ne se rederive pas de `gain_eval_recompense / steps_avec_gradient`,
dont le diviseur est une médiane de comptes. Quand cette médiane vaut moins de
1 (le bras `qwen35` : `0,5`), la métrique vaut `null` et
`gain_eval_par_step_comparable` vaut `false` — le gain par step n'y est pas
comparable entre bras.

### Construction de dataset

| Script | Purpose | Notes |
|--------|---------|-------|
| build_dataset_v2.py | Builder dataset V2 panier | 26 symboles, 7 classes d'actifs, features cross-asset, labels régime HMM+price (Phase C) |

### Utilitaires partagés

| Script | Purpose | Notes |
|--------|---------|-------|
| features.py | Moteur feature engineering | Indicateurs composables avec cache Parquet |
| data_utils.py | Utilitaires I/O données | Load yfinance/Binance, génération synthétique, hachage SHA256 |
| baselines.py | Modèles baseline | Majority-class, buy-hold, momentum. Calcul Sharpe |
| garch_baseline.py | Utilitaires GARCH | Rolling refit (sans fuite de données) vs comparaison leaky. Calcul vol realized |
| regime_detector.py | Détection régime | Prix-based : uptrend/downtrend/volatility/black_swan |
| checkpoint_utils.py | I/O checkpoint | `save_pytorch_checkpoint()`: model.pt + metadata.json avec architecture/metrics/history |
| walk_forward.py | Splitter walk-forward | Expanding window, n_splits configurable |

### Baselines

| Script | Purpose | Notes |
|--------|---------|-------|
| train_baselines_crypto_panier.py | Baselines Stage 0 (10 coins) | Majority, buy-hold, momentum, RF. WF 5-fold x 4 seeds, 10bps coûts |

## Variables explicatives

Tous les indicateurs sont disponibles via `scripts/features.py` — fonctions composables avec cache Parquet :

```python
from features import FeatureEngineer

engineer = FeatureEngineer(lookback=20)
features = engineer.transform(df, cache_path="cache/spy.parquet")
```

| Feature | Description |
|---------|-------------|
| ret_1d, ret_5d, ret_10d, ret_20d | Rendements multiples horizons |
| vol_5d, vol_20d | Volatilité réalisée |
| vol_ratio | Volume vs moyenne 20 jours |
| ma_ratio_5/10/20/60 | Prix vs ratio moyenne mobile |
| rsi_14 | Relative Strength Index (14 périodes) |
| macd, macd_signal | Indicateur MACD |
| bb_width | Largeur Bollinger Band |
| true_range, atr_14 | True Range et ATR (requiert OHLC) |
| obv | On-Balance Volume (normalisé rolling-std) |

## Points de contrôle (checkpoints)

Chaque run d'entraînement sauve dans `checkpoints/<model>/<timestamp>/` :

```
checkpoints/lstm/20260430_143022/
  model.pt (ou model.joblib pour sklearn)
  metadata.json
```

### Structure metadata.json

```json
{
  "timestamp": "20260430_143022",
  "model_type": "lstm",
  "hyperparams": { ... },
  "metrics": { "mse": 0.000123, "direction_accuracy": 0.5432, ... },
  "history": { "train_loss": [...], "val_loss": [...] },
  "data_hash": "a1b2c3d4e5f6g7h8",
  "architecture": { "input_size": 14, "hidden_size": 128, "num_layers": 2 },
  "files": ["model.pt", "metadata.json"]
}
```

### Charger un checkpoint

```python
import torch, json
from pathlib import Path

ckpt = Path("checkpoints/lstm/20260430_143022")
metadata = json.loads((ckpt / "metadata.json").read_text())

# Pour modèles PyTorch (LSTM, Transformer, DQN)
from train_lstm import build_model
model = build_model(
    input_size=metadata["architecture"]["input_size"],
    hidden_size=metadata["architecture"]["hidden_size"],
    num_layers=metadata["architecture"]["num_layers"],
)
model.load_state_dict(torch.load(ckpt / "model.pt", weights_only=True))

# Pour modèles sklearn (classification)
import joblib
model = joblib.load(ckpt / "model.joblib")
```

## Sources de données

Conçu pour fonctionner avec datasets de `scripts/datasets/` (Track A) :

| Source | Script | Path par défaut |
|--------|--------|--------------|
| yfinance | `download_yfinance.py` | `../datasets/yfinance/` |
| Binance | `download_binance_klines.py` | `../datasets/binance/` |
| Crypto archive | `manage_crypto_archive.py` | `../datasets/crypto_archive/` |
| QC lean-cli | `download_qc_data.py` | `../datasets/qc/` |

## Sécurité thermique (entraînement GPU)

Tous les scripts d'entraînement GPU importent de `shared/gpu_training.py` pour protection thermique :

```python
from shared.gpu_training import batch_thermal_check, setup_amp, get_gpu_temp
```

| Function | Usage | Défaut |
|----------|-------|---------|
| `batch_thermal_check(temp, max_temp)` | Pause 30s si GPU dépasse seuil | max_temp=80C |
| `thermal_check(max_temp)` | Check entre épisodes (DQN) | max_temp=80C |
| `setup_amp(model, optimizer)` | Activer Automatic Mixed Precision | Activé par défaut |
| `get_gpu_temp()` | Lire température GPU via nvidia-smi | n/a |

**Comportement thermique** : Quand GPU dépasse MAX_TEMP, l'entraînement pause 30s. Sur laptops (MSI GE76 RTX 3080 Ti), attendre ~80C baseline, donc pauses thermiques fréquentes. L'efficacité d'entraînement est ~2-5% wall time sur hardware thermiquement contraint.

## Dépendances

### Core (tous les scripts)

```
numpy
pandas
scikit-learn
joblib
```

### PyTorch (LSTM, Transformer, DQN)

```
torch>=2.0
```

### Optionnel

```
xgboost      # Classification améliorée (fallback vers RF)
arch         # Modèles volatilité GARCH (garch_baseline.py, train_har_baseline.py)
hmmlearn     # Détection régime HMM (train_regime_classifier.py)
fastparquet  # I/O Parquet pour dataset V2 (build_dataset_v2.py)
pyarrow      # Parquet backend (build_dataset_v2.py)
```

## Commandes GPU recommandées (RTX 4090 24GB)

```bash
# LSTM - full scale
python scripts/train_lstm.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-layers 4 --dropout 0.3 \
    --seq-len 60 --epochs 200 --batch-size 128 --lr 5e-4

# Transformer - utilisation max
python scripts/train_transformer.py --data-dir ../datasets/yfinance --symbol SPY \
    --d-model 256 --nhead 8 --num-layers 6 --dim-ff 1024 --dropout 0.15 \
    --seq-len 60 --epochs 150 --batch-size 64 --lr 3e-4

# DQN - entraînement étendu
python scripts/train_dqn_rl.py --data-dir ../datasets/yfinance --symbol SPY \
    --hidden-size 512 --num-episodes 1000 --replay-size 200000 \
    --batch-size 128 --lr 5e-4 --eps-decay 0.997
```

## Validation (dry-run)

Tous les scripts supportent `--dry-run` (données synthétiques, 2 epochs) sauf `train_moe.py`, `train_volatility_garch_dl.py`, et `train_regime_classifier.py` (pas de flag dry-run).

```bash
# Valider les 4 scripts couverts par le validateur (TRAINING_SCRIPTS : classification, lstm, transformer, dqn_rl)
python scripts/validate_training_package.py --verbose
```

Résultats dry-run (CPU, Python 3.13, torch 2.11.0+cpu) :

| Script | Status | DirAcc / Metric | Time |
|--------|--------|-----------------|------|
| train_classification.py | PASS | Acc=0.427 | ~2s |
| train_lstm.py | PASS | DirAcc=0.476, MSE=0.001 | ~7s |
| train_transformer.py | PASS | DirAcc=0.512, MSE=0.002 | ~7s |
| train_dqn_rl.py | PASS | OOS Sharpe OK | ~120s |
| train_moe_regimes.py | PASS | DirAcc=0.462, 2 folds | ~15s |
| train_gnn.py | PASS | Edge=-0.035 (FAILS baseline) | ~5s |
| train_patchtst.py | PASS | Edge=-0.169 (FAILS baseline) | ~5s |
| train_itransformer.py | PASS | Edge=-0.120 (FAILS baseline) | ~5s |
| train_mamba.py | PASS | Edge=-0.177 (FAILS baseline) | ~5s |
| train_mtgnn.py | PASS | Edge=-0.004 (FAILS baseline) | ~5s |
| train_stgat.py | PASS | Edge=-0.034 (FAILS baseline) | ~5s |
| train_rl_dt.py | PASS | Edge=+0.223 (BEATS baseline) | ~5s |
| train_volatility_regime.py | PASS | Acc=0.663, Edge=-0.266 | ~5s |

Note : dry-run utilise des données aléatoires synthétiques. FAILS baseline est attendu avec random walks. Les résultats données réelles sont dans `results/` et sur le dashboard cluster.

### Lire les mesures à la bonne échelle

- **Prévision.** Comparez l’erreur du modèle à celle de la référence sur les mêmes observations. Une moyenne favorable peut masquer des inversions selon les fenêtres.
- **Décision.** Retrouvez le seuil ou la règle qui convertit la prévision en exposition. L’étude de [la volatilité réalisée](QCPipeline-16-M15-LSTM-RV-Research-Python.ipynb) montre pourquoi dénombrer des victoires locales et franchir un critère statistique conjoint sont deux opérations différentes.
- **Portefeuille.** Séparez la contribution du signal de celle de la taille des positions. Dans les ablations ci-dessous, le ciblage de volatilité rapproche le risque réalisé de la cible. Pour lui attribuer un gain de rendement ajusté du risque, il faudrait encore montrer un avantage face à la stratégie comparable sans cet ajustement.

La mention `NO BEATS` se lit avec la cible, la référence et la règle de validation de l’expérience. Elle reste compatible avec une amélioration sur une fenêtre isolée ou avec l’utilité d’un module pour maîtriser le risque.

## Ladder de recherche — verdicts

Évaluation systématique d'approches de génération de signaux de trading, 7 disciplines strictes (walk-forward 5-fold expanding, multi-seed >= 4, univers anti-FAANG, coûts tx explicites + 50bps stress, Sharpe déflaté, verdict honnête).

Le ladder contraste **deux paradigmes de formulation du signal** : prédire la **direction/action discrète** (Buy/Hold/Sell) vs prédire le **rendement futur continu** puis seuiller. Re-mesurés sous protocole causal, les deux sont NO BEATS — face au buy-and-hold, aucun ne passe le seuil BEATS. Le graphe ci-dessous résume les deux chaînes et leur verdict.

```mermaid
flowchart LR
    subgraph PARA["Deux paradigmes de signal"]
        direction TB
        P1["Paradigme action<br/>RF / DT / DQN"]
        P2["Paradigme prevision<br/>PatchTST / LSTM / Transformer"]
    end
    P1 --> ACT["Sortie = action discrete<br/>(Buy / Hold / Sell)"]
    P2 --> RET["Sortie = rendement<br/>(regression continue)"]
    ACT --> TR1["Trading direct"]
    RET --> TH["Seuillage / conversion<br/>en position"]
    TH --> TR2["Trading differe"]
    TR1 --> RES1["L4 DT : 0/26 BEATS<br/>sous protocole causal"]
    TR2 --> RES2["PatchTST : 0/26 seeds BEATS<br/>Signal noye dans le bruit"]
    style P1 fill:#ffebee,color:#721c24
    style P2 fill:#ffebee,color:#721c24
    style RES1 fill:#ffcdd2,color:#721c24
    style RES2 fill:#ffcdd2,color:#721c24
```

L'hypothèse était qu'un classifieur d'action capte une **non-linéarité directionnelle** qu'un régresseur de rendement lisse et perd dans le seuillage. La mesure causale ne la soutient pas : 0/26 avec signal, AUC médian 0.496, 104 combinaisons (`scripts/results/l4_decision_transformer/results.json`, protocole `causal-v1`). Le carnet montre en outre que le DT imite son teacher momentum (corrélation de 0.936 entre leurs expositions) : le conditionnement par le return-to-go oriente l'imitation, il ne crée pas de signal. Verdict consolidé : tous les échelons sont NO BEATS, qu'ils prédisent une action ou un rendement.

| Rung | Modèle | Approche | Verdict | Métrique clé | Doc |
|------|-------|----------|---------|--------------|-----|
| L1 | TSMOM | Momentum time-series | NO BEATS | Sharpe net -2.56 à -2.26 (coûts tuent le signal) | `docs/L1_tsmom.md` |
| L2 | CS+DM | Carry + momentum dual | NO BEATS | meilleur CS 252d delta -0.153 | `docs/L2_dual_momentum.md` |
| L3 | Trend | Regime + trend long-horizon | NO BEATS | 0/75 signal, AUC médian 0.509, 300 combos | `results/l3_trend_long_horizon/` |
| L4 | Decision Transformer | Action-based (buy/hold/sell) | NO BEATS | 0/26 signal, AUC médian 0.496, 104 combos, protocole causal | `docs/L4_decision_transformer.md` |
| L5 | Composite vol-targeted | Filtre trend + vol-targeting 10% sur composite S7 | NO BEATS | delta -0.236 vs S4 v2 (t=-2.49), DSR 0.074 | `docs/L5_vol_targeted_composite.md` |
| (side) | PatchTST | Forecast-based (prédiction rendement) | NO BEATS | 0/26, AUC médian 0.501 | `results/l5_patchtst/` |

**Key findings** :

1. **Ni action-based ni forecast-based** : l'avance du DT (classifie buy/hold/sell) sur PatchTST (prédit la magnitude du rendement) venait d'un return-to-go de test tiré des rendements futurs réalisés. Re-mesurés sous protocole causal, les deux sont NO BEATS.
2. **Trend overlays systématiquement destructeurs** sur cet univers/période : L1, L2, L3 tous NO BEATS, et l'ablation L5 isole le filtre TSMOM 12-1 comme cause de son déficit (-0.260 seul vs -0.025 pour vol-targeting seul).
3. **Vol-targeting = outil de risque, pas alpha** : le vol-target 10% de L5 atteint son objectif de risque (vol réalisée 10.3% vs 16.6%, MaxDD réduit) à coût Sharpe ~nul. À garder comme overlay de risque sur une stratégie candidate, pas comme signal.

Résultats : `scripts/results/{l1_tsmom,l2_dual_momentum,l3_trend_long_horizon,l4_decision_transformer,l5_vol_targeted,l5_patchtst}/results.json`.

## Reproductibilité

- **Hachage données** : SHA256 du dataset d'entrée stocké dans metadata
- **Hyperparams** : Tous les args sauvés verbatim
- **Historique entraînement** : Courbes de perte par epoch
- **Seeds** : Données synthétiques utilisent seed=42 ; pour production, configurer `PYTHONHASHSEED` et `torch.manual_seed()`

### Convention de stockage des résultats

Trois familles d'artefacts, trois emplacements distincts, **un seul verdict canonique par expérience** :

| Type | Emplacement canonique | Contenu | Exemple |
|---|---|---|---|
| **Verdict canonique** | `scripts/results/<exp>/results.json` (+ `seed_significance.json` si multi-seed) | Métriques finales (Sharpe, edge, BEATS/NO BEATS) + per-seed | `scripts/results/m11c_dm_test/results.json`, `scripts/results/baselines_zeroshot/seed_significance.json` |
| **Poids du modèle** | `checkpoints/<famille>/<timestamp>/` | `model.pt` + `metadata.json` (args, hash, courbe de perte) | `checkpoints/lstm/20260501_123516/metadata.json` |
| **Logs de run** | `outputs/<run_id>/` (auto-créé) | stdout/stderr, gradients, telemetry GPU | (générés par `shared/gpu_training.py`) |

**Règle d'or** : un répertoire `<exp>/` = une expérience = un verdict. Pas de JSON plats au racine de `scripts/results/`.

---

## Ce que ce pipeline démontre

Ce pipeline matérialise **l'empirisme honnête appliqué au ML financier** : plutôt que de revendiquer un edge sur un backtest unique, il teste systématiquement des familles de modèles (HAR-RV, LSTM, Transformer, DQN, Decision Transformer, GNN, HMM regime) sous une méthodologie stricte et publie les verdicts — y compris les échecs.

- **La rigueur méthodologique d'abord** : walk-forward 5-fold expanding, 4-seed block bootstrap, coûts de transaction réalistes (10bps rebalance + 50bps stress), univers anti-FAANG/Mag7 pour éviter le beta-loading déguisé. Sans ces garde-fous, un Sharpe spectaculaire n'est qu'un artefact.
- **Le paradigme ne crée pas le signal** : qu'un modèle prédise une action discrète (buy/hold/sell) ou le rendement continu, les échelons du ladder restent NO BEATS sous protocole causal.
- **Trend overlays systématiquement destructeurs** sur cet univers/période ; **vol-targeting = outil de risque, pas d'alpha** (atteint sa cible de volatilité, réduit le MaxDD, à coût Sharpe quasi nul).
- **La transparence sur les échecs** : le ladder documente publiquement que la plupart de ses échelons sont NO BEATS. C'est tout aussi instructif qu'un edge — **la plupart des idées ML ne battent pas le buy-and-hold**, et le savoir vaut mieux que l'illusion.

> **Rappel honnête** : ce pipeline est un **standalone research** (type (c), données yfinance locales). Les verdicts (BEATS, NO BEATS) sont valables sur l'univers et la période testés. Un edge en research standalone n'est pas un edge en production — la migration QC Cloud avec les données du fournisseur, les frais effectifs et le slippage est l'étape de validation obligatoire avant tout déploiement.

## Pour aller plus loin

- **La méthode complète** — design d'ablation, courbes, leçons : [`docs/Curriculum_V2_Meta_Analysis.md`](docs/Curriculum_V2_Meta_Analysis.md).
- **Le plan d'apprentissage** qui ordonne les carnets : [`CURRICULUM.md`](CURRICULUM.md).
- **Le registre des runs** (checkpoints, verdicts, provenance) : [`REGISTRY.md`](REGISTRY.md).
- **La rigueur méthodologique de la famille** (baselines vérifiées, échelle de complexité) : [QuantConnect — Pour aller plus loin](../README.md#pour-aller-plus-loin).
- **Version anglaise** : [`README.en.md`](README.en.md).