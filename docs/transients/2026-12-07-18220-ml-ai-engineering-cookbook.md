# ML & AI Engineering Cookbook — catalogue des modules

> RAPPORT — 2026-12-07 — inventaire externe #18220 — figé

- Source : https://github.com/NotHarshhaa/ml-ai-engineering-cookbook
- Référence vérifiée : branche `master`, commit `1ff7e98d966359c634bf9bfddbf9c2127787c410` (commit du 2026-11-17T06:00:00Z, « feat: Implement CI/CD pipeline and add unit tests for ML pipeline functionality »). `master` pointe sur ce commit à la consultation du 2026-12-07 ; ré-inspection des carnets 08 à 16 le 2026-12-07.
- Sources lues : README racine, `CONTRIBUTING.md`, `datasets/README.md`, `requirements.txt`, les 16 README de module, les 35 carnets des modules 08 à 16 et leurs 35 README compagnons, `tests/test_notebook_integrity.py`, `tests/test_ml_pipeline_example.py`, `.github/workflows/tests.yml`.
- Méthode : arbre GitHub au commit épinglé (inventaire des chemins), lecture intégrale du JSON des 35 carnets 08–16 et de leurs README compagnons, comptages mécaniques (sections, cellules de code, listes numérotées, puces, métadonnées, `execution_count`, `outputs`). Les modules 01 à 07 ne sont décrits que depuis leurs guides de module et un contrôle mécanique (voir Limites).
- Pas de comparaison CoursIA : hors périmètre de ce document.

## Inventaire du dépôt au commit épinglé

- 64 carnets `.ipynb` : 5 pour le module 01, 4 pour chacun des modules 02 à 11 et 13 à 16 (14 modules), 3 pour le module 12.
- 64 README compagnons `README_NN_<slug>.md` (un par carnet), 16 `README.md` de module, `datasets/README.md`, `requirements.txt`, `CONTRIBUTING.md`, README racine, `LICENSE`.
- `tests/test_notebook_integrity.py`, `tests/test_ml_pipeline_example.py`, `.github/workflows/tests.yml`, `tests/__pycache__/` (4 binaires versionnés).
- Le compte de 64 carnets est celui de l'arbre au commit épinglé ; `tests/test_notebook_integrity.py` exige au moins 60 carnets (il ne verrouille donc pas le compte exact).

## Structure pédagogique commune (mesurée sur les 35 carnets des modules 08 à 16)

Titre `# NN — Titre`, puis `## Notebook Learning Structure` (10 étapes canoniques), puis 10 sections numérotées `## N. <Nom canonique> — <sous-titre>` séparées par `---` :

1. Concept Overview — markdown seul (2 cellules)
2. Mathematical Foundation — markdown seul (2 cellules)
3. Implementation from Scratch — 1 à 2 cellules de code
4. Library Implementation — 1 à 2 cellules de code
5. Dataset Exploration — 1 cellule de code
6. Visualization — 1 cellule de code
7. Model Evaluation — 1 cellule de code de métrique + 3 à 5 puces de critères
8. Experiments — 4 items numérotés, markdown seul
9. Hands-on Challenges — 5 items numérotés, markdown seul
10. Interview Questions — 8 items numérotés, markdown seul

Mesures : 206 cellules de code au total ; chacune est précédée d'une cellule markdown portant `**What this does:**` (206/206), et les annotations `**Why it matters:**` et `**What to watch for:**` comptent 206 occurrences chacune (`**Takeaway:**` : 37). S1 porte une ligne « Beginner track » et une ligne « Advanced track » sur 35/35 carnets.

Le gabarit est très littéral : dans les modules 08 à 15, les sections 2 à 10 répètent le nom canonique en sous-titre (`## 2. Mathematical Foundation — Mathematical Foundation`, etc.) et le sous-titre spécifique n'apparaît qu'en S1. Le module 16 dévie : S3 à S8 deviennent `### Step 1` à `### Step 6`, avec du code en Step 6 (à la place des 4 items d'expériences), et S9/S10 gardent 5 et 8 items.

## Modules

| Module | Notebooks et sujets déclarés |
| --- | --- |
| 01 — Python for Machine Learning | `01_python_essentials`: structures de données, fonctions, classes; `02_numpy_fundamentals`: tableaux n-dimensionnels, vectorisation, broadcasting, algèbre linéaire; `03_pandas_fundamentals`: DataFrames, group-by, jointures, remodelage, valeurs manquantes; `04_statistics`: statistiques descriptives, distributions, tests, intervalles; `05_visualization`: Matplotlib, Seaborn, visualisations diagnostiques. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/01-python-for-ml/README.md) |
| 02 — Machine Learning Fundamentals | modèles paramétriques/non paramétriques, biais-variance, ERM; pertes MSE/MAE/Huber/log-loss/hinge; optimisation GD, momentum, Nesterov, AdaGrad, RMSProp, Adam; descentes batch/mini-batch/stochastique. Notebooks `01_models_overview`, `02_loss_functions`, `03_optimizers`, `04_gradient_descent`. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/02-machine-learning-fundamentals/README.md) |
| 03 — Feature Engineering | prétraitement, manquants/outliers, imputation, ColumnTransformer; sélection filter/wrapper/embedded et fuite; scaling Standard/MinMax/Robust/MaxAbs; encodages one-hot/ordinal/target et cardinalité. Notebooks `01_data_preprocessing` à `04_feature_encoding`. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/03-feature-engineering/README.md) |
| 04 — Supervised Learning | régressions OLS/Ridge/Lasso/ElasticNet; classification logistique binaire/multinomiale, cross-entropy, ROC/PR, calibration; arbres Gini/entropie/élagage; Random Forest, bagging, OOB, permutation importance. 4 notebooks. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/04-supervised-learning/README.md) |
| 05 — Unsupervised Learning | K-means/Lloyd/k-means++, scores elbow/silhouette/Davies-Bouldin; clustering hiérarchique, liens, dendrogrammes, ARI/AMI; PCA/valeurs propres/scree/variance expliquée; Kernel PCA, MDS, Isomap, LLE, t-SNE, UMAP. 4 notebooks. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/05-unsupervised-learning/README.md) |
| 06 — Deep Learning | MLP from scratch, activations, softmax; rétropropagation manuelle et gradcheck; PyTorch, autograd, Module, Dataset/DataLoader, boucle d’entraînement; initialisation, BatchNorm, Dropout, schedules et early stopping. 4 notebooks. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/06-deep-learning/README.md) |
| 07 — Computer Vision | CNN from scratch/cross-correlation/MNIST; classification CIFAR-10/augmentation; transfer learning ResNet-18; IoU, NMS, Faster R-CNN, COCO, mAP. 4 notebooks. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/07-computer-vision/README.md) |
| 08 — NLP | 4 carnets : tokenisation/vocabulaire/BoW/BPE, cooccurrence-SVD/Word2Vec/GloVe, RNN/LSTM caractère, attention Bahdanau/Luong. Livrables par carnet en §08. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/08-natural-language-processing/README.md) |
| 09 — Transformers & LLMs | 4 carnets : self-attention/masque/entropie, multi-head/positionnel/bloc, BERT MLM 80/10/10 et fine-tuning, GPT causal/top-k/top-p/distilgpt2. Livrables en §09. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/09-transformers-and-llms/README.md) |
| 10 — Generative AI Engineering | 4 carnets : zero/few-shot/CoT/ReAct et évaluation de prompt, RAG/retrieval/recall@k/MRR, index exact/IVF/HNSW (FAISS, ChromaDB), BM25/hybride RRF/reranking. Livrables en §10. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/10-generative-ai/README.md) |
| 11 — Agentic AI Engineering | 4 carnets : boucle ReAct/registre d’outils/coût tokens, JSON Schema/Pydantic/appels, LangGraph/état/arêtes, superviseur researcher-writer-critic. L'index racine mentionne MCP (roadmap et lien de ressource) ; mesure des surfaces en §11 et « Surfaces MCP ». [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/11-agentic-ai/README.md) |
| 12 — MLOps Engineering | 3 carnets : MLflow tracking/autolog/artefacts/Pareto, registry/promotions/lineage, DAG/cache/reprise/sklearn Pipeline-GridSearch. Livrables en §12. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/12-mlops/README.md) |
| 13 — LLMOps & AI Evaluation | 4 carnets : exact match/BLEU/ROUGE/LLM-as-judge, garde-fous PII/injection/toxicité/format, tracing OpenTelemetry-Langfuse/coûts, observabilité/SLO/anomalies. Livrables en §13. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/13-llmops-and-evaluation/README.md) |
| 14 — AI Infrastructure | 4 carnets : GPU/FLOPS/précision mixte, int8/int4/NF4, PagedAttention/batching/cache, serving HTTP/FastAPI/Pydantic/SSE/charge. Livrables en §14. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/14-ai-infrastructure/README.md) |
| 15 — Fine-Tuning & Advanced AI | 4 carnets : LoRA/fusion/PEFT, QLoRA/NF4/double quant, SFT/masquage/chat templates, DPO/préférences/beta/IPO-KTO. Livrables en §15. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/15-fine-tuning/README.md) |
| 16 — End-to-End AI Projects | 4 carnets en `Step 1` à `Step 6` : churn (pipeline + MLflow + FastAPI + dérive KS), RAG Q&A, agent de recherche outillé et évalué, pipeline ML avec cache/registre/CI. Livrables en §16. [Guide](https://github.com/NotHarshhaa/ml-ai-engineering-cookbook/blob/1ff7e98d966359c634bf9bfddbf9c2127787c410/16-end-to-end-projects/README.md) |

## Détail mesuré des modules 08 à 16

Chemins relatifs au dépôt, au commit épinglé. Chaque carnet a la structure commune ci-dessus sauf mention contraire ; « S3 »/« S4 » désignent Implementation from Scratch / Library Implementation, « S7 » Model Evaluation.

### 08 — NLP (`08-natural-language-processing/`), 4 carnets

- `01_text_preprocessing_tokenization.ipynb` (31 cellules dont 6 de code) : S3 `clean_text`, `tokenize`, `class Vocab(min_freq=1, max_size=10000)` avec jeton `<unk>` ; S4 `CountVectorizer(stop_words="english")` (sklearn) puis `BertTokenizer.from_pretrained("bert-base-uncased")` sous `except ImportError` ; S5 `load_dataset("imdb", split="train[:500]")` avec repli synthétique 3 documents × 50 ; S6 top-20 des jetons en échelle log ; S7 critères taille de vocabulaire, taux OOV, performance aval, la cellule calcule le taux OOV ; S8 4 items ; S9 5 ; S10 8.
- `02_word_embeddings.ipynb` (30 cellules dont 6 de code) : S3 matrice de cooccurrence (fenêtre 2) puis SVD tronquée `np.linalg.svd`, `def cosine` ; S4 8 vecteurs jouets 4-D construits à la main et analogie roi−homme+femme (le seul mot « GloVe » des 206 cellules de code du corpus est un commentaire « without requiring a 1GB GloVe download ») ; S5 gensim `Word2Vec(vector_size=20, window=3, min_count=1, epochs=50, seed=0)` sous `ImportError` ; S6 PCA 2-D ; S7 corrélation de Spearman sur 3 paires ; imports collections, gensim.models, matplotlib, numpy, scipy.stats, sklearn.decomposition.
- `03_rnn_lstm.ipynb` : S3 `class RNNCellScratch`, `sigmoid`, `class LSTMCellScratch` (NumPy) ; S4 `class LSTMClassifier(nn.Module)` Embedding→LSTM→Linear (vocab 10000, batch 32×50, comptage de paramètres) ; S5 données caractères synthétiques ; S6 `class CharLSTM`, `torch.manual_seed(0)`, entraînement puis génération de 20 caractères ; S7 perplexité.
- `04_attention_mechanism.ipynb` : S3 `softmax`, `bahdanau_attention`, `luong_attention` ; S4 `class BahdanauAttention(nn.Module)` ; S5 `make_seq(n_samples=200, seq_len=5, vocab=10)` (inversion de séquence) ; S6 heatmap d'attention ; S7 démonstration qualitative « anti-diagonale parfaite » + 3 puces.

### 09 — Transformers & LLMs (`09-transformers-and-llms/`), 4 carnets

- `01_self_attention.ipynb` : S3 `softmax`, `scaled_dot_product_attention(Q, K, V, mask=None)` ; S4 `class ScaledDotProductAttention(nn.Module)` (batch 2, 1 tête, seq 4, d 8) ; S5 jouet « retrouver le jeton lié » ; S7 entropie d'attention `def entropy(p, axis=-1, eps=1e-12)` + 3 puces.
- `02_transformer_architecture.ipynb` (33 cellules dont 7 de code) : S3 `multi_head_attention`, `sinusoidal_pe(max_len, d, seed=0)` ; S4 `class TransformerBlock` (post-norm) et `class PreNormTransformerBlock` ; S5 micro-langage caractère ; S6 `class TinyTransformer(V, d=32, h=4, d_ff=64, n_blocks=2)` entraîné 200 pas, génération de 100 caractères ; S7 perplexité + 4 puces.
- `03_bert_mlm.ipynb` : S3 `mask_tokens(... mask_prob=0.15, seed=0)` règle 80/10/10 + cross-entropy sur les positions masquées ; S4 `BertModel`/`BertTokenizer` et `BertForMaskedLM` (top-5 sur `[MASK]`), sous `except ImportError` puis `except Exception` (« no network? ») ; S5 `load_dataset("glue", "sst2")` avec repli synthétique ; S6 PCA des embeddings `[CLS]` pour 4 phrases ; S7 squelette de fine-tuning `BertForSequenceClassification` + `Trainer` qui n'appelle pas `train()` (le code imprime « training skipped in this notebook », le markdown cite ~30 min sur GPU) + ses critères.
- `04_gpt_clm.ipynb` : S3 `causal_lm_loss`, `top_k_sample(probs, k=40, temperature=1.0, seed=0)`, `top_p_sample(probs, p=0.9, ...)` ; S4 `GPT2LMHeadModel.from_pretrained("distilgpt2")`, 50 jetons top_p=0.9 température 0.8, sous `except Exception` ; S5 Tiny Shakespeare via `urllib.request` (~1 Mo) avec repli synthétique ; S6 top-15 des jetons suivants ; S7 perplexité distilgpt2.

### 10 — Generative AI Engineering (`10-generative-ai/`), 4 carnets

- `01_prompt_engineering.ipynb` : S3 `zero_shot`, `few_shot`, `chain_of_thought`, `react_prompt` ; S4 distilgpt2 sur 3 gabarits sous `except Exception` (« skipped LLM demo ») ; S5 10 questions de calcul ; S6 comparaison d'exactitude simulée ; S7 `evaluate_prompt(template_fn, eval_set, generate_fn=None)` — exact-match par préfixe normalisé, générateur mock (prédiction = réponse de référence) quand `generate_fn is None`.
- `02_rag_fundamentals.ipynb` : S3 `mock_embed(dim=8, seed=0)`, `retrieve(query, k=2)`, `rag_prompt`, `mock_generate` ; S4 `SentenceTransformer("all-MiniLM-L6-v2")` + `faiss.IndexFlatIP` ; S5 10 documents / questions-réponses ; S6 heatmap de similarité ; S7 `recall_at_k`, `reciprocal_rank` + 2 puces.
- `03_vector_databases.ipynb` (33 cellules dont 7 de code) : S3 `class ExactVectorDB`, `kmeans(X, k, n_iter=10, seed=0)`, `class IVFIndex(n_clusters=10, n_probe=3)` ; S4 FAISS `IndexFlatIP` / `IndexIVFFlat(nlist=50, nprobe=5)` / `IndexHNSWFlat(64, 16)` sur 5000×64, et `chromadb.Client()` ; S5 10 000 vecteurs synthétiques 1024-D pour le benchmark ; S6 recall vs latence ; S7 recall@10 IVF vs exact sur 100 requêtes + 4 puces.
- `04_advanced_rag.ipynb` : S3 `class BM25Scratch(k1=1.5, b=0.75)`, `rrf(rankings, k=60)` ; S4 `rank_bm25.BM25Okapi` + SentenceTransformer + FAISS + RRF, et `CrossEncoder("cross-encoder/ms-marco-MiniLM-L-6-v2")` pour le reranking ; S5 jeu d'évaluation à négatifs difficiles ; S6 recall@3 BM25/vecteur/hybride ; S7 `faithfulness_heuristic(answer, context)` + 4 puces.

### 11 — Agentic AI Engineering (`11-agentic-ai/`), 4 carnets

- `01_ai_agents_fundamentals.ipynb` (29 cellules dont 5 de code) : S3 `class MockLLM`, `tool_search`, `tool_calculator`, `react_agent(question, llm, max_steps=5)` ; S4 imports langchain sous `ImportError` et impression du gabarit `ChatOpenAI(model='gpt-4o-mini')`, sans appel réel (le code dit « We skip the live demo to avoid requiring an API key ») ; S5 5 questions multi-étapes ; S6 coût cumulé en jetons par étape ; S7 taux de succès, nombre d'étapes, exactitude d'appel d'outil par recherche de sous-chaîne + 4 puces.
- `02_tool_calling.ipynb` : S3 `get_weather`, `get_population`, `mock_tool_calling_llm`, `tool_calling_agent(query, max_steps=3)` ; S4 dictionnaire `tools_schema` au format OpenAI imprimé (pas d'appel) et modèles pydantic `WeatherArgs`/`PopulationArgs` avec `model_json_schema()`/`model_validate` réellement exécutés ; S5 5 tâches multi-étapes ; S6 trace en diagramme ; S7 exactitude d'analyse d'arguments, JSON valide ou invalide + 4 puces.
- `03_langgraph.ipynb` : S3 `class TinyGraph` (`add_node`, `add_edge`, `add_conditional_edge`, `set_entry`, `set_exit`, `run(max_steps=20)`) ; S4 `langgraph.graph.StateGraph` réel (compilé et invoqué, `class AgentState(TypedDict)`) sous `ImportError` ; S5 tâches facile/moyen/difficile ; S6 diagramme du graphe ; S7 exactitude de chemin — le code ne vérifie que l'étiquette du graphe dans la réponse finale + 4 puces.
- `04_multi_agent_systems.ipynb` : S3 `class Agent`, LLM mock researcher/writer/critic, `supervisor(task, max_rounds=5)` ; S4 imports crewai et impression du motif (« We don't construct a real crew here because it requires a live LLM ») ; S5 3 tâches ; S6 diagramme de superviseur ; S7 tours avant convergence et longueur de sortie + 4 puces.

### 12 — MLOps Engineering (`12-mlops/`), 3 carnets

- `01_mlflow_experiment_tracking.ipynb` : S3 `class MiniMLflow` (stockage JSON : `set_experiment`, `start_run`, `log_param`, `log_metric`, `log_artifact`, `end_run`, `search_runs`) ; S4 `mlflow.sklearn.autolog()` réel sur Iris et runs imbriqués RandomForest sur n_estimators×max_depth (`log_param`, `log_metric`, `train_seconds`) sous `ImportError`/`NameError` ; S5 California Housing `iloc[:1000]` ; S6 `pareto_mask(accs, times)` ; S7 requête du meilleur run + 3 puces.
- `02_model_registry.ipynb` : S3 `class MiniRegistry` (`register`, `transition_stage`, `get_latest`) ; S4 `MlflowClient` réel (`create_registered_model`, `search_runs`, `create_model_version`, `transition_model_version_stage("Staging")`), dépendant de l'expérience `iris_logreg` ; S5 5 entraînements simulés ; S6 machine à états None→Staging→Production→Archived ; S7 `promotion_guard(... metric="test_acc")` + 3 puces.
- `03_ml_pipelines.ipynb` : S3 `class MiniPipeline` (`add_node`, `add_edge`, `_hash` md5+pickle, `run`, `_topo_sort`, cache `pipeline_cache`), `load_data(seed=0)`, `preprocess`, `train` ; S4 sklearn `Pipeline(StandardScaler→PCA(2)→LogisticRegression)` + `GridSearchCV(..., cv=5)` ; S5 churn simulé ; S6 DAG ; S7 test de reprise (succès de cache, un seed différent re-exécute l'aval) + 4 puces. La classe `MiniPipeline` est celle que `tests/test_ml_pipeline_example.py` extrait et teste.

### 13 — LLMOps & AI Evaluation (`13-llmops-and-evaluation/`), 4 carnets

- `01_llm_evaluation.ipynb` : S3 `exact_match`, `bleu(pred, gold, max_n=4)`, `llm_as_judge_mock` ; S4 `nltk.translate.bleu_score.sentence_bleu` + `rouge_score.RougeScorer(["rouge1", "rougeL"])` sous `ImportError` (seule occurrence de `nltk` dans les 206 cellules de code du corpus) ; S5 5 paires (question, référence) ; S6 distribution des scores parfait/partiel/faux ; S7 `mock_llm(q)` puis EM/BLEU/juge par question et agrégat + 3 puces.
- `02_guardrails.ipynb` : S3 `check_pii`, `check_prompt_injection`, `check_toxicity`, `check_json_format` ; S4 `guardrails_pipeline(user_input, llm_fn, output_schema_keys=None)` avec mocks, import `guardrails` (guardrails-ai) et motif imprimé ; S5 jeu d'évaluation positif/négatif ; S6 diagramme du pipeline ; S7 exactitude par garde-fou + 4 puces.
- `03_tracing_observability.ipynb` (33 cellules dont 7 de code) : S3 `class Span`, `class Tracer`, `render_span` ; S4 import `langfuse` et motif imprimé sous `ImportError`, plus OpenTelemetry réel `TracerProvider` + `ConsoleSpanExporter` + spans imbriqués ; S5 requêtes RAG de complexité variable ; S6 graphique en barres des traces (`flatten`) ; S7 P50/P95/P99, taux d'erreur, coût par requête, nombre de spans (`collect`) + 4 puces.
- `04_ai_observability.ipynb` (29 cellules dont 5 de code) : S3 `Counter`, `Gauge`, `Histogram(quantile)` ; S4 `prometheus_client` Counter/Histogram réels (sans démarrer de serveur) ; S5 série temporelle simulée sur 200 min (pic de latence 100–110, pic de jetons 150–160) ; S6 séries avec anomalies ; S7 `detect_anomalies(values, window=20, threshold=3.0)` règle des 3 sigma + 4 puces.

### 14 — AI Infrastructure (`14-ai-infrastructure/`), 4 carnets

- `01_gpu_computing.ipynb` : S3 `matmul_kernel`, `gpu_style_matmul(A, B, threads_per_block=16)` (simulation) ; S4 PyTorch réel `device = "cuda" if torch.cuda.is_available() else "cpu"`, `torch.cuda.synchronize()`, `torch.autocast(dtype=torch.float16)` ; S5 tailles de matmul CPU vs GPU ; S6 graphique de croisement ; S7 FLOPS atteints à n=2000 (`2*n^3`) + 4 puces.
- `02_quantization.ipynb` (33 cellules dont 7 de code) : S3 `quantize_int8`, `dequantize_int8`, `quantize_per_channel` ; S4 `BitsAndBytesConfig` NF4 en motif imprimé, puis `torch.quantization.quantize_dynamic(..., dtype=torch.qint8)` réel avec erreur max absolue ; S5 chiffres simulés LLaMA-7B/MMLU ; S6 Pareto VRAM vs MMLU ; S7 erreur max absolue int8 vs fp32 + 4 puces.
- `03_vllm_inference.ipynb` : S3 `class PagedKVCache(n_pages=64, page_size=4)` (`allocate` avec pages partagées, `free`, `used_pages`) ; S4 import vLLM et motif imprimé (« requires CUDA GPU »), plus simulation batching continu vs naïf sur 5 prompts (10/20/30/40/50) ; S5 100 prompts / 10 utilisateurs simulés ; S6 graphique en escalier des complétions ; S7 débit et latence + 4 puces.
- `04_model_serving.ipynb` : S3 `predict`, `class Handler(BaseHTTPRequestHandler)` avec `do_POST` (stdlib `http.server`) ; S4 FastAPI `PredictRequest`/`PredictResponse`, `@app.post("/predict")`, `@app.get("/health")`, `StreamingResponse` SSE sur `/stream` (`async def stream_tokens`, sortie mock) ; S5 profil de charge de 100 requêtes ; S6 motif d'arrivée ; S7 pilote de test de charge mock (30 requêtes) + 4 puces.

### 15 — Fine-Tuning & Advanced AI (`15-fine-tuning/`), 4 carnets

- `01_peft_lora.ipynb` (29 cellules dont 5 de code) : S3 `class LoRALinear(base, rank=8, alpha=16)` avec `merge()` (PyTorch) ; S4 import `peft` et `LoraConfig(r=8, lora_alpha=16, lora_dropout=0.05, target_modules=['q_proj', 'v_proj'], task_type='CAUSAL_LM')` en motif imprimé ; S5 10 paires (invite, complétion) ; S6 Pareto rang vs paramètres ; S7 `lora_param_count(d_in, d_out, r)` + 5 puces (seul carnet de la série à 5). S8 ne compte que 3 items numérotés sur 4 (voir « Défauts de source »).
- `02_qlora.ipynb` : S3 `quantize_int4(w, levels=16)`, `nf4_levels`, `quantize_nf4`, `dequantize_nf4` ; S4 `BitsAndBytesConfig` QLoRA (double quantification, bfloat16) en motif imprimé ; S5 `format_chat(messages)` ; S6 barres VRAM simulées ; S7 qualité vs VRAM simulée ; S8 item 4 tronqué en source.
- `03_sft.ipynb` : S3 masquage de loss sur la complétion seule — `labels` à −100 sur l'invite puis `F.cross_entropy(..., ignore_index=-100)` sur des logits simulés (`torch.manual_seed(0)`) ; S4 import `trl` et motif `SFTConfig(... packing=True)` / `SFTTrainer(... formatting_func=format_chat)` imprimé ; S5 jeu SFT de 100 exemples (`random.seed(0)`) ; S6 courbe de loss simulée ; S7 `mock_sft_model(prompt)` — contrôle sur invite tenue à l'écart.
- `04_dpo.ipynb` : S3 `per_token_log_probs`, `dpo_loss(...)` ; S4 import `trl.DPOTrainer` et `DPOConfig(beta=0.1, ...)` imprimé ; S5 jeu de préférences (chosen/rejected) ; S6 paysage de loss DPO ; S7 reward accuracy + 4 puces.

### 16 — End-to-End AI Projects (`16-end-to-end-projects/`), 4 carnets

Structure déviante : `### Step 1` à `### Step 6` remplacent S3 à S8, S7 et S8 portent du code et non des puces de critères ou des items d'expériences ; S9 garde 5 défis et S10 8 questions.

- `01_end_to_end_ml_churn.ipynb` (32 cellules dont 7 de code) : Step 1 chargement d'un churn synthétique (5 % de `monthly_charge` manquants) et nettoyage (médiane par `contract_type`, encodage ordinal monthly=0/annual=1/biennial=2) ; Step 2 `ColumnTransformer` + `Pipeline`, `cross_val_score(cv=5, scoring="roc_auc")` pour logreg/rf/gbm ; Step 3 modèle final ROC-AUC/PR-AUC/matrice de confusion ; Step 4 logging MLflow sous `except ImportError` — section `Step 4`, pas S6 ; Step 5 schémas pydantic `ChurnRequest`/`ChurnResponse` et `POST /predict` (application FastAPI laissée en commentaire, `predict_proba` réel) ; Step 6 détecteur de dérive par test KS (`scipy.stats.ks_2samp`, seuil p<0.05) ; puis S9 5 défis, S10 8 questions.
- `02_end_to_end_genai_rag.ipynb` (31 cellules dont 6) : Step 1 5 documents simulés et `chunk_text(text, chunk_size=100, overlap=20)` ; Step 2 `embed(text, dim=64, seed_offset=0)` par hachage et base vectorielle NumPy ; Step 3 `retrieve(query, db, k=3)` ; Step 4 `build_rag_prompt`, `mock_llm` ; Step 5 `rag_answer(question, db, k=3)` et évaluation par sous-chaîne ; Step 6 API FastAPI `Question`/`Answer`.
- `03_end_to_end_agentic_research.ipynb` (30 cellules dont 6) : Step 1 décorateur `register_tool(name)` et outils `search`, `summarise`, `write` (mocks) ; Step 2 `class ResearchAgent(topic, max_steps=10)`, machine à états codée en dur ; Step 3 3 sujets ; Step 4 `evaluate_agent(topic, final_state)` ; Step 5 API FastAPI `ResearchRequest`/`ResearchResponse` sur `POST /research` ; Step 6 `run_with_monitoring(topic)`.
- `04_end_to_end_mlops_pipeline.ipynb` (30 cellules dont 6) : Step 1 fonctions pures `load_data(seed=42)`, `train_model(X, y, n_estimators=100)`, `evaluate_model`, `register_model(..., model_name="churn_v1")` ; Step 2 `hash_args`/`cached_step(name, fn, args)` (md5 de pickle, `CACHE_DIR "pipeline_cache"`) et `run_pipeline(seed=42, n_estimators=100)` exécuté deux fois ; Step 3 `class ModelRegistry`/`maybe_promote(candidate, threshold=0.0)` ; Step 4 bout en bout avec garde ; Step 5 `log_pipeline_run(metrics, promoted)` ; Step 6 motif CI (try/except, « run on git push »).

## Types d'exercices et d'évaluation (mesure exacte)

| Emplacement | Type | Volume mesuré |
| --- | --- | --- |
| S3 « Implementation from Scratch » | écrire ou réparer l'implémentation NumPy/PyTorch d'une brique (fonctions et classes nommées) | 1 à 2 cellules de code par carnet |
| S4 « Library Implementation » | exécuter la version bibliothèque réelle ; à défaut lire le motif imprimé, sous garde `ImportError`/`Exception` | 1 à 2 cellules par carnet |
| S7 « Model Evaluation » | 1 cellule de métrique exécutable + puces de critères à retrouver dans la sortie | 114 puces sur 31 carnets ; 5 dans `15-fine-tuning/01_peft_lora.ipynb`, 2 dans `10-generative-ai/02_rag_fundamentals.ipynb`, 3 à 4 ailleurs ; module 16 : 0 puce |
| S8 « Experiments » | 4 items numérotés à essayer (hyperparamètre ou variante d'architecture), sans code fourni | 4 items × 31 carnets (08 à 15) ; seuls 3 dans `15-fine-tuning/01_peft_lora.ipynb` (source tronquée) ; module 16 : remplacé par `Step 6` avec code |
| S9 « Hands-on Challenges » | 5 exercices à résoudre seul, markdown | 5 × 35 = 175 |
| S10 « Interview Questions » | 8 questions théoriques ou d'ingénierie, markdown | 8 × 35 = 280 |

Aucune clé de solution ni corrigé, ni dans les carnets ni dans les README compagnons : le mot « solution » n'y apparaît que dans « Time-to-solution » et « resolution ». Les S8/S9/S10 sont posés sans réponse, ce qui rend le dépôt utilisable comme banque d'exercices mais pas comme corrigé.

## README compagnons (35 fichiers)

- Un `README_NN_<slug>.md` par carnet, 12 454 à 17 796 caractères.
- Structure : H1 `Code Walkthrough — <carnet>.ipynb` ; H2 `Notebook overview` (total, markdown, code) et `10-point learning structure` (« Every notebook in this cookbook follows this structure wherever applicable: ») ; citation en bloc de tous les markdown du carnet, dont les 10 titres de section (350 = 35 × 10) ; puis 206 titres `### Code cell #N` — un par cellule de code — chacun suivi de `**What this code does:**` (Headline / Defines / Key imports / Notable calls).
- Ce sont des parcours de lecture du code, pas des corrigés : aucune réponse aux S8/S9/S10.

## Tests, CI et doctrine de contribution

- `tests/test_notebook_integrity.py` : au moins 60 carnets, nbformat 4, liste `cells` présente, chaque cellule de code analysable par `ast.parse`.
- `tests/test_ml_pipeline_example.py` : extrait par AST la classe `MiniPipeline` de `12-mlops/03_ml_pipelines.ipynb` et exécute 3 tests (la sortie ne contient que la sortie demandée ; une cible absente lève `KeyError` « missing » ; la clé de cache change quand les valeurs d'entrée changent).
- `.github/workflows/tests.yml` : `python -m unittest discover --start-directory tests --verbose` sur ubuntu et windows × Python 3.11 et 3.13. Aucune exécution de carnet en CI.
- `CONTRIBUTING.md` impose (citation) : « Graceful Fallbacks: For external services (e.g., LLM APIs, GPU inference), provide offline mock examples or fallback explanations when keys/hardware are unavailable » ; « Valid JSON & Clean Metadata: Ensure Jupyter notebooks (.ipynb) have clean execution counts and are valid nbformat 4 » ; « Self-Contained: Use public dataset URLs or library-bundled datasets » ; « Make sure any modified or new notebook executes cleanly without unhandled exceptions ». Sa section « Notebook Pedagogical Structure » nomme les 10 étapes « wherever applicable » et définit S7 (métriques significatives : courbes de loss, précision/rappel, perplexité, latence), S8 (balayages d'hyperparamètres ou variations d'architecture montrant des compromis), S9 (exercices actionnables) et S10 (questions d'entretien). Le mode de contribution 2 est « Adding Exercises & Interview Questions ».
- `datasets/README.md` ne liste de jeux publics que pour les modules 01 à 09 (IMDB pour 08 ; GLUE SST-2 et Tiny Shakespeare pour 09) ; les modules 10 à 16 travaillent sur données synthétiques ou mocks dans les carnets.
- `requirements.txt` : blocs par module — 08 nltk/gensim/datasets ; 09 transformers/tokenizers/sentence-transformers ; 10 faiss-cpu/chromadb/rank-bm25 ; 11 langchain/langgraph/langchain-openai/crewai/pydantic ; 12 mlflow/prefect/dvc ; 13 rouge-score/nltk/prometheus-client/opentelemetry-api et -sdk/langfuse/guardrails-ai/presidio-analyzer ; 14 vllm/bitsandbytes/auto-gptq/autoawq/fastapi/uvicorn ; 15 peft/trl/accelerate ; plus gunicorn.

## Surfaces MCP

- README racine : deux mentions — ligne 11 du `Learning Roadmap` (« AI Agents, Tool Calling, LangGraph, MCP, Multi-Agent Systems ») et lien de ressource vers modelcontextprotocol.io.
- Aucune occurrence de « MCP » ou « Model Context Protocol » dans : les sources des 35 carnets 08–16, `11-agentic-ai/README.md`, les 4 README compagnons du module 11, `CONTRIBUTING.md`, `requirements.txt`.
- L'arbre épinglé ne contient aucun carnet dont le nom évoque MCP. Les 29 carnets des modules 01 à 07 n'ont pas été cherchés sur ce mot (contrôle mécanique seulement) : la mesure ne vaut que pour les surfaces nommées.

## Défauts de source mesurés (au commit épinglé)

- `15-fine-tuning/01_peft_lora.ipynb`, S8 : la source brute fusionne l'item 1 tronqué (`1. Replace \`target_modules=[`) avec le début de l'item 2, et la liste ne compte que 3 lignes numérotées au lieu de 4.
- `15-fine-tuning/02_qlora.ipynb`, S8 : l'item 4 s'arrête net sur `4. Use paged optimizers (\`optim=`.
- `08-natural-language-processing/02_word_embeddings.ipynb`, S4 : le markdown annonce « Loads pretrained GloVe embeddings (6B, 100d) … graceful fallback », mais la cellule ne construit que 8 vecteurs jouets 4-D ; le seul mot « GloVe » des 206 cellules de code est le commentaire « without requiring a 1GB GloVe download ».
- `08-natural-language-processing/01_text_preprocessing_tokenization.ipynb`, S4 : le markdown mentionne `nltk`, le code n'importe que sklearn `CountVectorizer` et transformers `BertTokenizer` (seule occurrence de `nltk` dans les 206 cellules de code : `13-llmops-and-evaluation/01_llm_evaluation.ipynb`, pour BLEU).
- Aucun appel réel à une API OpenAI dans les 206 cellules : `langchain_openai` n'apparaît que dans `11-agentic-ai/01_ai_agents_fundamentals.ipynb` (import sous garde et gabarit imprimé).

## État d'exécution mesuré

- Les 35 carnets des modules 08 à 16 : 0 cellule de code avec `execution_count`, 0 sortie. Contrôle mécanique des 29 carnets des modules 01 à 07 : même état. Soit 0 exécution sur les 64 carnets de l'arbre.
- nbformat 4.5 sur les 35 ; `kernelspec` `python3` / « Python 3 » ; `language_info.version` 3.10 ; métadonnées limitées à `colab` (provenance vide), `kernelspec`, `language_info` ; aucune métadonnée de cellule (pas de tags).
- Conséquence : les sorties affichées ne prouvent aucune exécution ; les carnets sont distribués comme code à exécuter, avec les replis documentés par `CONTRIBUTING.md`.

## Limites de l'échantillon — aucune conclusion d'absence

- Lu intégralement : les 35 carnets des modules 08 à 16 (JSON complet) et leurs 35 README compagnons ; les 9 README de module 08–16, le README racine, `CONTRIBUTING.md`, `datasets/README.md`, `requirements.txt`, les 2 fichiers de tests, `.github/workflows/tests.yml`.
- Non inventoriés : le contenu des 29 carnets des modules 01 à 07 (contrôle mécanique seulement : 10 sections canoniques, état d'exécution) ; la table les décrit depuis leurs guides de module. Les workflows GitHub autres que `tests.yml`, `LICENSE` et `tests/__pycache__/` n'ont pas été lus.
- Aucune conclusion d'absence : un élément non trouvé sur les surfaces lues n'est pas déclaré absent du dépôt. L'absence de contenu MCP ne vaut que pour les 35 carnets 08–16 et les fichiers nommés.
- Les chiffres portent sur le commit épinglé ; `master` peut avancer après le 2026-12-07.
- Pas de comparaison CoursIA : hors périmètre de ce document.
