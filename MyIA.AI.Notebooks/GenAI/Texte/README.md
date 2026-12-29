# GenAI Texte - Maîtrise des LLMs : Fondement de tout Génératif

<!-- CATALOG-STATUS
series: GenAI-Texte
pedagogical_count: 63
breakdown: Texte=63
maturity: BETA=52, DRAFT=7, ALPHA=4
-->

[← Documentation GenAI](../README.md) | [↑ ..](../README.md) | [→ Semantic Kernel](../SemanticKernel/README.md)

La maîtrise des LLMs constitue la pierre angulaire de toute expertise en Génératif. Chaque image générée, chaque instruction d'agent et chaque requête RAG trouve son origine dans le texte. Cette série vous guide à travers une progression pédagogique complète pour transformer votre interaction avec l'IA.

## Convention de titre

Cette série nomme la **technique** dans le titre de ses carnets, jamais le modèle : le modèle est un paramètre d'exécution, dont l'état de référence (OBS/CUR/PED) vit dans [docs/genai/model-mapping.md](../../../docs/genai/model-mapping.md). La convention est posée par #25845 et documentée dans le README [Image/01-Foundation](../Image/01-Foundation/README.md#convention-de-titre) ; le modèle réellement exécuté reste cité en prose, dans les paramètres et dans les sorties commises. Un titre peut nommer un outil ou un modèle quand il **est** le sujet : c'est le carve-out déclaré de `10e` (bake-off de bindings .NET), écrit en prose dans le carnet.

## Ce que vous apprendrez

À travers cette série pratique, vous acquerrez une expertise complète :
- **Art du prompt engineering** : du zéro-shot au chain-of-thought
- **Structuration des réponses** : JSON Schema, Pydantic, extraction de données
- **Intelligence augmentée** : function calling, RAG moderne, code interpreter
- **Raisonnement avancé** : modèles o4-mini, gpt-5-thinking
- **Production enterprise** : gestion de sessions, retry, batch processing
- **Déploiement local** : vLLM, quantification, optimisation des coûts
- **Test-time scaling (ICR)** : routeur agentique, évaluation d'agents (succès, coût, ablation, sûreté), mémoire persistante, Tree-of-Thoughts sur CSP, courbes de scaling, raisonnement natif, plugins Semantic Kernel (notebooks 13 à 18, arc approfondi au-delà de NB-12)
- **Analyse linguistique (TAL)** : lemmatisation, dépendances syntaxiques, entités nommées avec spaCy, et leur comparaison à la tokenisation BPE (notebook 23)

## Contenu détaillé

## Comment lire ce README

Choisissez votre vitesse de lecture : suivez les numéros nus dans le parcours principal, puis ouvrez les approfondissements d’un palier quand vous souhaitez creuser. Les sous-séries et les sections « Pour aller plus loin » donnent accès aux prolongements de recherche. Voir aussi [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- Vous découvrez : suivez le parcours principal de haut en bas.
- Vous creusez un palier : ouvrez les approfondissements associés à son numéro.
- Vous cherchez la recherche en cours : consultez les sous-séries et « Pour aller plus loin ».

### Une réponse bien formée peut-elle être utilisée automatiquement ?

Pour trier des demandes, un extrait de texte libre peut suffire à la personne chargée du dossier. Un programme qui doit choisir la prochaine étape a besoin d’une réponse parmi les décisions autorisées et d’une manière de traiter le doute. Les [sorties structurées](Texte-03-Structured_Outputs-Python.ipynb) fixent la forme. Avec [les décisions typées](Texte-03b-Typed_Decisions_System1-Python.ipynb), les têtes de classification donnent toujours une classe autorisée. Comptez les décisions correctes et les cas transmis à un lecteur. Pour le témoin génératif, comptez aussi les réponses hors vocabulaire.

Sur le [banc des moteurs de décision](Texte-03b-Typed_Decisions_System1-Part1-MoteursExternes-Python.ipynb), classez les exemples par confiance annoncée. Si vous transférez la moitié la moins sûre, le programme a-t-il gardé les cas qu’il sait vraiment résoudre ? À cette couverture, l’exactitude sur les dossiers conservés atteint 0,667 pour le modèle de langage gelé et 0,333 pour `jevlike`, malgré une exactitude brute de 0,583 pour ce dernier. Le banc est petit. Relisez les cas qui ont changé de groupe et la sortie associée à chaque moteur avant de tirer une conclusion sur le routage.

## Parcours principal (Découverte → Avancé)

| # | Notebook | Ce qu’on y apprend | Public | Durée | Pour approfondir |
|---|---|---|---|---|---|
| 1 | [Texte-01-OpenAI_Intro-Python.ipynb](Texte-01-OpenAI_Intro-Python.ipynb) | Introduction à l'API OpenAI, tokens, Chat Completions, Responses API | Découverte | 45 min | — |
| 2 | [Texte-02-PromptEngineering-Python.ipynb](Texte-02-PromptEngineering-Python.ipynb) | Zero-shot, few-shot, Chain-of-Thought, modèles raisonnants | Découverte | 50 min | — |
| 3 | [Texte-03-Structured_Outputs-Python.ipynb](Texte-03-Structured_Outputs-Python.ipynb) | JSON Schema, Pydantic, mode strict, extraction de données | Intermédiaire | 55 min | [Autour de 3](#autour-de-03) |
| 4 | [Texte-04-Function_Calling-Python.ipynb](Texte-04-Function_Calling-Python.ipynb) | Tools API, appels parallèles, boucle agentique | Intermédiaire | 60 min | — |
| 5 | [Texte-05-RAG_Modern-Python.ipynb](Texte-05-RAG_Modern-Python.ipynb) | RAG, embeddings, chunking, Responses API multi-turn, citations | Intermédiaire | 65 min | — |
| 6 | [Texte-06-PDF_Web_Search-Python.ipynb](Texte-06-PDF_Web_Search-Python.ipynb) | Support PDF (base64/file_id), web_search intégré | Intermédiaire | 50 min | — |
| 7 | [Texte-07-Code_Interpreter-Python.ipynb](Texte-07-Code_Interpreter-Python.ipynb) | Code interpreter, analyse de données, génération de graphiques | Intermédiaire | 55 min | — |
| 8 | [Texte-08-Reasoning_Models-Python.ipynb](Texte-08-Reasoning_Models-Python.ipynb) | o4-mini, gpt-5-thinking, reasoning_effort, comparaisons | Avancé | 60 min | — |
| 9 | [Texte-09-Production_Patterns-Python.ipynb](Texte-09-Production_Patterns-Python.ipynb) | Conversations API, background mode, retry, batch processing | Avancé | 70 min | [Autour de 9](#autour-de-09) |
| 10 | [Texte-10-Inference-LLM-Locale-Python.ipynb](Texte-10-Inference-LLM-Locale-Python.ipynb) | Serveur OpenAI-compatible auto-hébergé (vLLM) : 3 étages honnêtement nommés (local étudiant / auto-hébergé du cours / repli distant OpenRouter), multi-endpoints, benchmarking | Avancé | 60 min | [Autour de 10](#autour-de-10) |
| 11 | [Texte-11-Quantization-Python.ipynb](Texte-11-Quantization-Python.ipynb) | AWQ, GPTQ, llmcompressor, modèles vision, déploiement vLLM | Avancé | 60 min | [Autour de 11](#autour-de-11) |
| 12 | [Texte-12-Test_Time_Scaling-Python.ipynb](Texte-12-Test_Time_Scaling-Python.ipynb) | Best-of-N, Tree-of-Thoughts (BFS/DFS), Reflexion, routeur adaptatif (cf ICR) | Avancé | 60 min | — |
| 13 | [Texte-13-Agentic_Orchestration-Python.ipynb](Texte-13-Agentic_Orchestration-Python.ipynb) | Routeur agentique : function calling (pont NB-04) pour laisser un LLM choisir le moteur par sous-tâche (mode "Agentic" d'ICR) | Avancé | 60 min | [Autour de 13](#autour-de-13) |
| 14 | [Texte-14-Persistent_Memory-Python.ipynb](Texte-14-Persistent_Memory-Python.ipynb) | Mémoire vectorielle persistante (baseline BoW + cosine, pont NB-05 RAG) qui rétrocède les leçons aux runs suivants (agent "Memory" d'ICR) | Avancé | 55 min | [Autour de 14](#autour-de-14) |
| 15 | [Texte-15-Tree_of_Thoughts_Search-Python.ipynb](Texte-15-Tree_of_Thoughts_Search-Python.ipynb) | Tree-of-Thoughts sur cryptarithmes (SEND+MORE=MONEY) : recherche DFS colonne par colonne avec propagation de retenue (pont séries Search/Sudoku) | Avancé | 60 min | — |
| 16 | [Texte-16-Scaling_Test_Time_Compute-Python.ipynb](Texte-16-Scaling_Test_Time_Compute-Python.ipynb) | Courbes de scaling Snell 2024 : estimateur pass@k, BoN vs Reflexion, frontière compute-optimale selon la difficulté | Avancé | 65 min | — |
| 17 | [Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb](Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb) | Raisonnement natif (deepseek-r1, reasoning tokens) vs scaling hand-rolled (BoN), comparaison cost-normalisée en tokens | Avancé | 60 min | — |
| 18 | [Texte-18-Semantic_Kernel_Plugins-Python.ipynb](Texte-18-Semantic_Kernel_Plugins-Python.ipynb) | Moteurs exposés en plugins Semantic Kernel (`@kernel_function`) composables via le kernel (pont série SemanticKernel) | Avancé | 60 min | — |
| 19 | [Texte-19-OWUI_Orchestration-Python.ipynb](Texte-19-OWUI_Orchestration-Python.ipynb) | Orchestration sans code via Open WebUI v0.9.0 (Automations RRULE / Task Management / Calendar) ; trois niveaux d'abstraction (produit OWUI vs LangGraph vs CrewAI) ; migration async 0.8→0.9 ; skeleton API OpenAI-compatible avec graceful skip (`OWUI_API_KEY`) | Avancé | 60 min | — |
| 20 | [Texte-20-OWUI_Native_API-Python.ipynb](Texte-20-OWUI_Native_API-Python.ipynb) | Compagnon du 19 : introspection de la **vraie surface API native** OWUI v0.9.6 (routes REST auth-free : santé/version/config ; couche authentifiée Bearer) via `urllib` standard ; graceful skip honnête si `OWUI_API_KEY` absente (Stop & Repair, pas de sortie fabriquée) | Avancé | 60 min | — |
| 21 | [Texte-21-LoRA_FineTuning-Python.ipynb](Texte-21-LoRA_FineTuning-Python.ipynb) | **QLoRA** (NF4 4-bit + double quant, bf16) sur Qwen2.5-0.5B-Instruct : fil rouge = format balisé `[T]/[D]/[E]` que le base échoue à produire ; adaptateurs LoRA via `peft` + `bitsandbytes` + `trl` + `datasets`, GPU CUDA requis (pont PostTraining / #10247) | Avancé | 75 min | — |
| 22 | [Texte-22-Evaluating_Generated_Text-Python.ipynb](Texte-22-Evaluating_Generated_Text-Python.ipynb) | Évaluation des sorties générées : **BLEU** (précision n-gram avec clipping) et **ROUGE** (rappel) construits à la main et mesurés — deux métriques lexicales aveugles au sens — puis **juge LLM** avec protocole anti-biais (paire évaluée dans les deux ordres à T=0, ne tranche que si les deux passes coïncident), 3 exercices C.1 | Intermédiaire | — | [Autour de 22](#autour-de-22) |
| 23 | [Texte-23-Du_Notebook_A_L_Application-Python.ipynb](Texte-23-Du_Notebook_A_L_Application-Python.ipynb) | **Servir le RAG du 05** : extraction fidèle du pipeline (corpus Lincoln-Douglas, chunking, embeddings, k-NN, génération citée) puis passage au service — API **FastAPI** (`/health`, `/query`) sur port dynamique testée par appels `httpx` réels, UI **Gradio** passant uniquement par l'API (test des sources déterministes : deux canaux, mêmes chunks), mesure du coût par couche (transport pur de l'ordre de la milliseconde, surcout `/query` noyé dans la variance de génération — négatif sur 2 questions sur 3 au run commis), normalisation des scalaires numpy pour le contrat JSON, arrêt propre des services, 3 exercices C.1 | Avancé | — | — |
| 24 | [Texte-24-Generative_Agents_MiniMonde-Python.ipynb](Texte-24-Generative_Agents_MiniMonde-Python.ipynb) | **Simuler un petit monde** : 5 agents, grille 5×5, deux jours — flux de mémoire noté par le LLM, récupération à trois composantes (récence 0,995/h, importance, pertinence par embeddings), réflexion au seuil dont les insights citent leurs preuves, planification journalière, boucle d'action avec dialogues conditionnés par la récupération propre à chaque agent ; expérience de propagation rejouée avec vérification anti-hallucination — au run commis 50 appels LLM réels, vernissage 40 % / candidature 0 % contre 52 % / 32 % au papier (écart d'échelle, mesuré), 3 exercices C.1 | Avancé | 60 min | — |

## Approfondissements (Approfondissement)

Les lettres prolongent le numéro nu du même palier. Les prérequis techniques propres à une extension sont indiqués avec sa description et détaillés dans la section « Prérequis ».

### Autour de 03
- **3b — [Texte-03b-Typed_Decisions_System1-Python.ipynb](Texte-03b-Typed_Decisions_System1-Python.ipynb)** : Décisions typées « système 1 » : contrat choice/score/noul, LLM gelé lu sur ses logits contre témoin classique, banc tiers CC0 hors domaine (v1/v2, chute mesurée), 3 exercices C.1 — **capstone** du 3b : les quatre moteurs de décision externes, leur calibration, la décision sélective et le témoin génératif sont portés par l'accrétion [3b-Part1](Texte-03b-Typed_Decisions_System1-Part1-MoteursExternes-Python.ipynb) — **60 min**
- **3b-Part1 — [Texte-03b-Typed_Decisions_System1-Part1-MoteursExternes-Python.ipynb](Texte-03b-Typed_Decisions_System1-Part1-MoteursExternes-Python.ipynb)** : **Accrétion du 3b** : les quatre moteurs de décision externes servis sur le **même contrat** et le **même banc** que le capstone — jevlike (§5, tête d'attention fine-tunée), laya (§6, moteur pré-entraîné : zéro-shot puis fine-tuné), von (§7, moteur de décision pré-entraîné), kev (§8, adaptateur LoRA au-dessus d'un modèle de base gelé + tête de pointeur) — puis la **calibration des six familles** (NLL, Brier, ECE, température), la **décision sélective** par escalade et le **témoin génératif** (§12), qui confronte la voie que le dépôt enseigne partout ailleurs — demander au modèle de produire la réponse — à la porte « système 1 ». Autonome : contrat, banc et les deux références légères y sont repris.
- **3c — [Texte-03c-Constrained_Decoding-Python.ipynb](Texte-03c-Constrained_Decoding-Python.ipynb)** : Décodage contraint au niveau du token : automate fini (DFA) codé à la main pour le format date ISO `\d{4}-\d{2}-\d{2}`, dérivation du masque de logits depuis les états de l'automate, génération pas à pas d'une date valide — le complément token-level du 3 (JSON Schema agit au niveau API, le masque agit sur la distribution elle-même)
- **3d — [Texte-03d-JEPA_PredictionLatente_System1-Python.ipynb](Texte-03d-JEPA_PredictionLatente_System1-Python.ipynb)** : Prédiction latente sans génération : DM-JEPA 1.7 (moteur non-autorégressif, 349 M paramètres) exécuté via le harnais de validation local (#21997) — le distracteur qui partage l'ancre coule (rang moyen 5,7 sur 6), la négation reste au rang du hasard (3,75 contre 3,5), baseline du tri aléatoire à côté ; les chiffres de la page de validation reproduits en direct — **35 min**
- **3e — [Texte-03e-DecisionAutoregressive-Comparaison-Python.ipynb](Texte-03e-DecisionAutoregressive-Comparaison-Python.ipynb)** : Le palier autoregressive 4-9B du banc typé (le run committé mesure un candidat de 4,21 milliards de paramètres), servi localement sur la carte : même contrat que 3b (48 tickets, split 24/12/12), exactitude dedans et hors domaine (banc tiers épinglé par empreinte), NLL / Brier / ECE avant et après température, latence locale ; verdict nommé par comparaison avec les six familles de 3b — **INCONCLUSIVE** sur 12 tickets, exécution unique, sans multi-seed ni test de Diebold-Mariano

### Autour de 09
- **9b — [09b_Prompt_Security_RedTeam.ipynb](09b_Prompt_Security_RedTeam.ipynb)** : Versant **adversarial** du 9 : taxonomie de l'injection (directe / indirecte RAG / jailbreak / exfiltration), 3 attaques mesurées sur le routeur DeepSeek self-hosted (≥1 réussie avant défense), défenses testées + tableau attaque × défense, suite de tests rejouable (propriété « PWNED jamais délivré »), 3 exercices stubs C.1 — **70 min**
- **9c — [Texte-09c-Production_Routage_Repli-Python.ipynb](Texte-09c-Production_Routage_Repli-Python.ipynb)** : Choisir le bon modèle au bon moment : catalogue et prix, banque de questions à réponse vérifiable, baselines locale et distante, routage par politique (coût × difficulté × budget), cascade petit-vers-grand sur seuil de confiance, repli sur panne fournisseur simulée, synthèse du coût par stratégie
- **9d — [Texte-09d-Production_Caches-Python.ipynb](Texte-09d-Production_Caches-Python.ipynb)** : Payer une fois, servir mille fois : remplissage du cache sur inférence réelle, embeddings et similarité, cache exact, cache sémantique (seuil et prix), cache de préfixe fournisseur lu dans `cached_tokens`
- **9e — [Texte-09e-Production_Exploitation-Python.ipynb](Texte-09e-Production_Exploitation-Python.ipynb)** : L'exploitation en production : coût par requête mesuré sur appels réels, budget (trajectoire, seuil d'alerte, date de franchissement), shadow, canary et auto-rollback sur erreurs réelles, SLO et error budget
- **9f — [Texte-09f-Tatouage_Textes_Generes-Python.ipynb](Texte-09f-Tatouage_Textes_Generes-Python.ipynb)** : La provenance par construction : tatouage doux vert/rouge (Kirchenbauer et al. 2023) appliqué **dans la boucle d'échantillonnage** d'un mini-LM mot à mot entraîné sur Le Horla (copie pédagogique déclarée du 3.4), partition du vocabulaire par hachage blake2b à clé du mot précédent, biais delta sur les logits avant le tirage, détection par test z (12/12 détectés, 0/12 faux positifs à 200 mots), compromis détectabilité/qualité par balayage de delta, robustesse à la délétion (au-dessus du seuil jusqu'à 40 % de mots retirés), 3 exercices C.1 — **30 min**

### Autour de 10
- **10b — [Texte-10b-Inference_Mechanics-Python.ipynb](Texte-10b-Inference_Mechanics-Python.ipynb)** : KV-cache from scratch, exactitude des logits, speedup/mémoire, TTFT et ITL mesurés sur vLLM — **75 min**
- **10c — [Texte-10c-Long_Context_Strategies-Python.ipynb](Texte-10c-Long_Context_Strategies-Python.ipynb)** : Stratégies pour contextes longs : budget de tokens (comptage avec le tokenizer réel), biais de position, map-reduce, prefix caching — quatre mesures sur notre vLLM — **50 min**
- **10d — [Texte-10d-TensorSharp_DotNet_Inference-CSharp.ipynb](Texte-10d-TensorSharp_DotNet_Inference-CSharp.ipynb)** : Bake-off bindings .NET en deux parties : pilote TensorSharp (défaut `<pad>` rendu falsifiable, `RECOVERABLE-LOCAL`), puis jambe ORT GenAI (ONNX int4, EP CUDA prouvée) qui rejoue le protocole commun, dresse le tableau à trois moteurs et tranche le go/no-go par axe — **100 min**
- **10e — [Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb](Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb)** : Bake-off Phase 2 du [#12353](https://github.com/jsboige/CoursIA/issues/12353) : binding .NET de `llama.cpp` 0.27.0, charge Qwen3-4B Q4_K_M en local sur RTX 3080 Ti 16 Go, produit 4 réponses Phase 1 en français avec 0% pad à 70,11 tok/s GPU (vs 99.4% pad TensorSharp) — subprocess .NET 8 self-contained, harnais versionné `tools/llamasharp-bakeoff/` (#15570) — **50 min**. **Carve-out de titre déclaré** (#25845, principe 4) : le bake-off est le sujet — le carnet compare trois moteurs d'inférence .NET sur le même GPU, les mêmes invites et la même quantification, donc le titre nomme le binding comparé ; ce n'est pas le régime de la série.
- **10g — [Texte-10g-Speculative_Decoding-Python.ipynb](Texte-10g-Speculative_Decoding-Python.ipynb)** : Décodage spéculatif from scratch : un b-gramme (draft) propose *k* tokens, un 4-gramme (cible) les vérifie en un passage ; taux d'acceptation **décroissant** avec *k* (0,59 → 0,17), tokens par passage qui **sature** (→ 2,3), et speedup `mu/(1+k.r)` balayé sur k×r — le point de bascule où le décodage redevient plus lent que la cible seule. Auto-contenu, CPU, sans vLLM ; le speedup réel sur endpoint est `RECOVERABLE-MACHINE` — **55 min**
- **10h — [Texte-10h-Roofline_Memory_Bandwidth-Python.ipynb](Texte-10h-Roofline_Memory_Bandwidth-Python.ipynb)** : Roofline from scratch sur CPU : les deux plafonds (calcul et bande passante) et l'intensité arithmétique qui tranche — le décodage (1 token) est limité par la **bande passante**, le prefill par le **calcul** ; le batch et le décodage spéculatif (10g) comme deux leviers qui élèvent l'intensité vers la crête, mesures à l'appui *(prérequis : voir la description et la section « Prérequis » ci-dessus ; les lettres prolongent le palier 10.)* — **40 min**

### Autour de 11
- **11b — [Texte-11b-Materiel_Debit_Cout-Python.ipynb](Texte-11b-Materiel_Debit_Cout-Python.ipynb)** : Ferme la chaîne format → VRAM → bande passante → coût : roofline construit sur les débits et pics **mesurés** de la carte (stream triad, matmul fp16/fp32), empreinte VRAM par format (fp32/fp16/bf16 natifs + int8/int4 `bitsandbytes`), débits préfill/décodage relevés des timings Ollama (`qwen3.5:4b`), fermeture du toit (débit prédit par `bande passante / taille des poids` vs débit observé, écart lu), coût local par million de jetons (watts `nvidia-smi` mesurés + hypothèses déclarées, seuil de bascule face aux grilles API) — chaque grandeur étiquetée Mesuré/Cité, 3 exercices C.1 — **60 min**

### Autour de 13
- **13b — [Texte-13b-Agent_Evaluation-Python.ipynb](Texte-13b-Agent_Evaluation-Python.ipynb)** : Versant **mesure** du 13 : taux de succès par correcteur déterministe, coût par trajectoire (tours/appels/tokens/latence), delta d'ablation (retrait d'un moteur de la boîte à outils) et sûreté (instruction hostile dissimulée dans le contenu d'un outil) ; route LLM déclarée à l'exécution (routeur DeepSeek self-hosted, repli OpenAI gpt-5.2 affiché), juge LLM avec garde-fou anti-biais A/B puis B/A, 3 exercices C.1 — **45 min**
- **13c — [Texte-13c-Agent_Gouvernance-Python.ipynb](Texte-13c-Agent_Gouvernance-Python.ipynb)** ([version C#](Texte-13c-Agent_Gouvernance-CSharp.ipynb)) : Versant **contrôle** du 13 : une boucle d'outils simulée et instrumentée (trace, coût, horloge), trois dérives qu'une garde sur le nombre de tours ne voit pas, trois détecteurs qui lisent la trace et coupent tôt (répétition, série d'échecs, vitesse de dépense) avec le coût évité mesuré, un gouverneur de budget à trois échelles (accepter, dégrader, refuser, arrêter), fiabilité d'une chaîne d'appels (`p ** n`) et effet des réessais vérifié par Monte Carlo ; CPU seul, sans appel réseau ni clé, 3 exercices C.1 — **60 min**

### Autour de 14
- **14b — [Texte-14b-Paginated_Memory-Python.ipynb](Texte-14b-Paginated_Memory-Python.ipynb)** : Mémoire paginée d'agent (Python) — fenêtre glissante, résumé progressif, éviction LRU/MRU, mémoire vectorielle paginée, mémoire multi-domaine ; 3 exercices (#18330) — **70 min**
  Son [jumeau C#](Texte-14b-Paginated_Memory-CSharp.ipynb) reprend les mêmes structures en BCL, sans modèle ni service externe ; son [portage Rust](Texte-14b-Paginated_Memory-Rust.ipynb) (std seul, kernel evcxr) les reprend en structures pures `VecDeque`/`Rc` avec sorties conformes au Python (#27968) ; les coûts sont des unités pédagogiques en caractères et l’archive reste O(N).

### Autour de 22
- **22b — [Texte-22b-Profil_Cognitif_CHC-Python.ipynb](Texte-22b-Profil_Cognitif_CHC-Python.ipynb)** : Approfondit le 22 : on évalue le **générateur** plutôt que sa sortie. **Profil cognitif CHC** (Hendrycks et al., 2025) mesuré par une mini-batterie à correction mécanique sur 8 domaines (mémoire de travail générée, stockage long terme, hallucinations, fluence, vitesse...) sur 4 modèles réels (Qwen3.5-0.8B local + 3 API), avec IC bootstrap ; profil « jagged » vs score agrégé ; **contortions de capacité** mesurées (carnet de mémoire réinjecté, RAG) ; types d'IA stratégiques et cube **A×G×I** du *Singapore Consensus* 2026, 3 exercices C.1
- **22c — [Texte-22c-DSPy_Prompt_Compile-Python.ipynb](Texte-22c-DSPy_Prompt_Compile-Python.ipynb)** : **Du prompt écrit au prompt compilé** : le pipeline RAG de `Texte-05-RAG_Modern-Python` (même document, même chunking) passe du prompt f-string fixe à un **programme DSPy** compilé contre une métrique. Organe natif branché bout en bout (`dspy.Signature`, `dspy.ChainOfThought`, `BootstrapFewShot`) — pas de réimplémentation. Mesure honnête sur un **jeu de test séparé** du jeu d'optimisation : fidélité moyenne 0.95 (manuel) → 1.00 (compilé), coût de compilation compté en appels au modèle ; limites montrées par la mesure (saturation de la métrique sur un jeu réduit, longueurs de réponse qui doublent selon la métrique choisie). Endpoint **Ollama local** par défaut (reproductible sans clé API), 3 exercices C.1


### Quand une décision devient une chaîne d’actions

[L’orchestration](Texte-13-Agentic_Orchestration-Python.ipynb) fait dépendre la dernière réponse de plusieurs résultats intermédiaires. Dans [l’évaluation d’agent](Texte-13b-Agent_Evaluation-Python.ipynb), le vérificateur juge la tâche terminée. La trace indique les outils employés et leur coût. Pour repérer une divergence étape par étape, il faudrait définir en plus un chemin de référence. Le [carnet de gouvernance](Texte-13c-Agent_Gouvernance-Python.ipynb) et sa [version C#](Texte-13c-Agent_Gouvernance-CSharp.ipynb) donnent un ordre de grandeur. Si les appels réussissent indépendamment avec une probabilité de 99 % et qu’il faut vingt-cinq succès successifs, la probabilité d’achever la chaîne descend à 77,78 %.

Fixer un plafond de tours borne le travail autorisé. Pour savoir si l’agent peut reprendre après une erreur, conservez aussi les actions déjà réalisées, les sorties des outils et le coût des tentatives. Une réponse finale correcte peut cacher deux exécutions d’une action qui ne devait avoir lieu qu’une fois.

## Sous-séries

### TransformerVariants — variantes modernes du Transformer

La sous-série part du notebook [TV-00a — RoPE from scratch](TransformerVariants/TV-00a-RoPE-from-scratch-Python.ipynb), puis confronte les variantes codées à la main aux modèles industriels. Son [README](TransformerVariants/README.md) donne le parcours détaillé, les prérequis d’exécution et les résultats mesurés. Le notebook MoE du parcours initial a été livré dans la série [DataScienceWithAgents](../../ML/DataScienceWithAgents/03-Deep-Learning/3.4c-MoE-from-scratch.ipynb), comme le documente le README de la sous-série.

| # | Notebook | Ce qu’on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| TV-00a | [RoPE from scratch](TransformerVariants/TV-00a-RoPE-from-scratch-Python.ipynb) | Rotation par paires de dimensions, invariance de position relative mesurée et comparaison au PE additif | Bloc A (CPU) | [README de la sous-série](TransformerVariants/README.md) |
| TV-00b | [Attention variants from scratch](TransformerVariants/TV-00b-Attention-Variants-from-scratch-Python.ipynb) | Comparaison MHA, MQA, GQA et fenêtre glissante SWA | Bloc A (CPU) | [README de la sous-série](TransformerVariants/README.md) |
| TV-00d | [Encodeurs from scratch](TransformerVariants/TV-00d-Encodeurs-from-scratch-Python.ipynb) | Encodeur seul et encodeur-décodeur, avec ablations de position, transfert de masque et génération seq2seq | Bloc A (CPU) | [README de la sous-série](TransformerVariants/README.md) |
| TV-01 | [Attention variants SOTA](TransformerVariants/TV-01-Attention-Variants-SOTA-Python.ipynb) | Mesures d’attention, KV-cache, champ réceptif, préremplissage et décodage sur Mistral-7B | Bloc B (GPU) | [README de la sous-série](TransformerVariants/README.md) |
| TV-02 | [MoE SOTA](TransformerVariants/TV-02-MoE-SOTA-Python.ipynb) | Routage et charge mesurés sur OLMoE, comparés au notebook 3.4c | Bloc B (GPU) | [README de la sous-série](TransformerVariants/README.md) |
| TV-03 | [Internalisation du CoT](TransformerVariants/TV-03-Internalisation-CoT-Python.ipynb) | Comparaison multi-seed entre CoT supervisé et entraînement answer-only | Recherche | [README de la sous-série](TransformerVariants/README.md) |
| TV-04 | [DiscoLoop](TransformerVariants/TV-04-DiscoLoop-Python.ipynb) | Boucles et canaux mixtes sur une tâche d’indirection double | Recherche | [README de la sous-série](TransformerVariants/README.md) |
| TV-05 | [Modèles bouclés](TransformerVariants/TV-05-ModelesBoucles-Python.ipynb) | À nombre de paramètres fixé, que gagne-t-on à répéter le calcul ? | Recherche | [README de la sous-série](TransformerVariants/README.md) |
| TV-06 | [White Matter](TransformerVariants/TV-06-WhiteMatter-Python.ipynb) | Ordre d’itération du cache clés-valeurs et recherche d’un point fixe sur un mini-décodeur | Recherche | [README de la sous-série](TransformerVariants/README.md) |

### Réutiliser les poids, augmenter le calcul

Dans [les modèles bouclés](TransformerVariants/TV-05-ModelesBoucles-Python.ipynb), un même bloc reçoit plusieurs fois le résultat de son propre calcul. Pour 52 928 paramètres et quatre graines, le score mesuré passe de 0,505 à une passe à 0,608 à quatre, puis à 0,551 à huit. Dessinez séparément la taille des paramètres et le nombre d’applications du bloc. Le premier reste fixe, le second modifie le calcul et son coût.

[White Matter](TransformerVariants/TV-06-WhiteMatter-Python.ipynb) prolonge l’expérience en faisant porter l’attention sur les échanges entre étapes. Qu’est-ce qui a déjà été mis à jour au moment où une autre partie du réseau lit l’information ? Ce retour vers l’architecture complète le travail sur les appels d’agents. La répétition intervient ici à l’intérieur même du modèle.

### Résultats mesurés de l’arc Test-Time Scaling approfondi (ICR)

Le notebook 12 introduit en Python pur les quatre moteurs d'inférence au moment du test (Best-of-N, Tree-of-Thoughts, Reflexion, routeur adaptatif). Les notebooks 13 à 18 approfondissent cet arc en s'inspirant du projet de référence [Iterative-Contextual-Refinements (ICR)](https://github.com/ryoiki-tokuien/Iterative-Contextual-Refinements) : on passe d'un routeur codé en dur à une orchestration agentique, on rend la mémoire persistante, on attaque des problèmes de recherche où le single-shot échoue, on quantifie les compromis de scaling, on compare au raisonnement natif, puis on expose le tout comme plugins réutilisables.


**Figures clés de l'arc test-time scaling.** Trois sorties matplotlib des notebooks [16](Texte-16-Scaling_Test_Time_Compute-Python.ipynb) et [17](Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb) matérialisent les compromis quantifiés par Snell 2024 — le cœur pédagogique du Tier 5.

**pass@k : la frontière s'ouvre avec le budget.** L'estimateur pass@k mesure le taux de succès quand on autorise *k* échantillons indépendants. Snell 2024 montre que cette frontière dépend fortement de la difficulté : les problèmes *faciles* saturent presque immédiatement, tandis que les *difficiles* continuent de monter avec *k* — d'où l'intérêt d'investir le compute là où le single-shot échoue.

<p align="center">
  <img src="assets/readme/texte-scaling-passk.png" alt="Line plot matplotlib « Scaling du test-time compute (BoN) par difficulte » (axe X Budget d'echantillons k = 1/2/4/6, axe Y pass@k 0.0→1.0) ; 3 courbes (Facile vert + Moyen bleu en plateau saturé 1.0 dès k=1 ; Difficile rouge en montée 0.50→0.58→0.67→0.75, encore croissante à k=6) — révèle que seules les questions difficiles bénéficient du budget k, sans converger vers 1.0 dans la plage observée." width="420"/><br>
  <em><b>pass@k vs budget k</b> ([16](Texte-16-Scaling_Test_Time_Compute-Python.ipynb)) — 3 courbes (taux de succès Y, budget d'échantillons k X), une par bucket de difficulté : le <i>facile</i> sature dès k=1, le <i>difficile</i> monte de 0.50 à 0.75 de k=1 à k=6 sans plafonner dans la plage observée (résultat central de Snell).</em>
</p>

**BoN vs Réflexion : sur ce run, la frontière apparaît sur « difficile ».** Comparer Best-of-N parallèle (plusieurs essais indépendants) à la Réflexion séquentielle (un essai qui se corrige) est la comparaison compute-optimale de Snell. Sur le run committé, facile et moyen rendent **1.00/1.00** — plafond commun, ces régimes saturés ne pouvaient pas départager les stratégies — et sur **difficile** le séquentiel gagne : **BoN 0.67 contre Réflexion 0.75** (annotation committée `<- Reflexion`). La frontière de Snell apparaît exactement là où elle est prédite : le séquentiel (affiner par le retour du vérificateur) paie sur le bucket difficile, le parallèle suffit là où le modèle est déjà fiable.

Ce verdict décrit **une réalisation, pas une loi** : la Réflexion résout ici 3 énoncés sur 4 au bucket décisif, l'écart avec BoN tient dans la marge d'un seul énoncé, et le décodage est échantillonné (`temperature=0.7`) sans graine — un seul échantillon qui bascule renverse le verdict (le notebook le pose en règle en section 4, limites honnêtes G.2). Six appels vides côté Réflexion sont de surcroît comptés comme des échecs : le 0.75 est une borne inférieure. Ce run est conforme à la prédiction de Snell ; il ne l'établit pas statistiquement — la figure documente le run committé, elle ne tranche pas la frontière compute-optimale, ce qui demande des n plus grands et des problèmes plus discriminants.

<p align="center">
  <img src="assets/readme/texte-bon-vs-reflex.png" alt="Grouped barplot matplotlib « Compute-optimal : strategie gagnante selon la difficulte » (axe Y Taux de succes 0.0→1.0, axe X 3 buckets discret facile/moyen/difficile) ; 6 barres par paires (BoN orange + Reflexion violette) : facile et moyen = egalite a 1.00 pour les deux strategies, et difficile = BoN 0.67 contre Reflexion 0.75 — le sequentiel gagne sur le bucket difficile pour CE run committe ; le verdict varie d'un run a l'autre (bucket decisif = 4 enonces, decodage echantillonne)." width="420"/><br>
  <em><b>BoN vs Réflexion par difficulté</b> ([16](Texte-16-Scaling_Test_Time_Compute-Python.ipynb)) — diagramme en barres groupées (taux de succès Y) : plafond commun 1.00 sur facile/moyen, et sur difficile BoN 0.67 contre Réflexion 0.75 pour ce run committé. L'écart tient dans un seul énoncé et le décodage est échantillonné — la figure documente une réalisation, elle ne tranche pas (cf. texte).</em>
</p>

**Raisonnement natif vs scaling hand-rolled.** La comparaison cost-normalisée — en *tokens dépensés* plutôt qu'en échantillons — oppose le BoN « fait maison » (courbes) au raisonnement natif de deepseek-r1 (croix) : à coût token égal, la croix r1 se place au-dessus de la courbe BoN, le raisonnement natif exploite donc mieux chaque token que le simple parallélisme.

<p align="center">
  <img src="assets/readme/texte-reason-vs-scale.png" alt="Plot matplotlib « Raisonnement natif vs scaling hand-rolled (cost-normalise) » (axe X Tokens depenses 0→~1250, axe Y Taux de succes 0.0→1.0) ; 6 séries : BoN facile/moyen (vert/bleu cercles) plateau 1.0 sur x=30→386, r1 facile (X vert) a 1.0 en single-shot a x=232 et r1 moyen (X bleu) a x=553, BoN difficile (rouge cercles) en montee 0.25→0.40→0.50→0.50 sur x=73→438 vs r1 difficile (X rouge) qui atteint 1.0 en single-shot a x=1213 — le raisonnement natif bat le BoN cost-normalisé pour le bucket difficile (Snell 2024)." width="500"/><br>
  <em><b>Raisonnement natif vs scaling hand-rolled</b> ([17](Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb)) — courbes (BoN) et croix (r1) du taux de succès vs <b>tokens dépensés</b> (comparaison cost-normalisée) : la croix au-dessus de la courbe au même coût = le raisonnement natif gagne.</em>
</p>

Provenance et poids de chaque figure : [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md).

### Repères sur le fine-tuning

Les tiers 1 à 5 exploitent un LLM **tel quel** (prompting, structuration, augmentation, scaling au moment du test). Le notebook 21 franchit le pas suivant : **adapter le modèle lui-même** à une tâche précise sans tout réentraîner. La technique est **LoRA / QLoRA** (Low-Rank Adaptation) : on gèle les poids du modèle de base et on n'entraîne que de petits *adaptateurs* de bas rang — quelques millions de paramètres au lieu de quelques milliards — ce qui tient dans 8 Go de VRAM et évite l'oubli catastrophistique des connaissances pré-entraînées.

Le fil rouge est volontairement discriminant : enseigner au modèle un **format balisé arbitraire** (`[T]Terme[/T][D]Définition[/D][E]Exemple[/E]`) que le modèle de base ne produit **jamais** spontanément. On observe d'abord l'échec du base (prose avec deux-points, balises ignorées), puis on quantifie en 4-bit (NF4 + double quantification, calcul en bf16 via `BitsAndBytesConfig`), on greffe les adaptateurs LoRA avec `peft`, et on entraîne avec `trl` sur un petit jeu d'exemples bien formatés. Le vrai outil SOTA est branché bout en bout (`peft`, `bitsandbytes`, `trl`, `datasets`, `transformers`) — aucun substitut. Ce notebook fait pont avec la série [PostTraining](../PostTraining/README.md) et l'EPIC [#10247](https://github.com/jsboige/CoursIA/issues/10247) (fine-tuning/training). **GPU CUDA requis** (environnement `coursia-ml-training`).

Le notebook **22c** ferme la boucle ouverte par le 22 : après avoir *mesuré* les sorties générées, on les *optimise*. Il ne réécrit ni le pipeline RAG de `Texte-05-RAG_Modern-Python` ni les métriques du 22 — il les branche sur DSPy et compare, sur un jeu de test que l'optimiseur n'a jamais vu, le prompt écrit à la main et le prompt compilé. La leçon centrale est mesurée, pas affirmée : un gain modeste (+0.05 de fidélité moyenne, dont +0.20 sur une question) obtenu pour un coût de compilation compté en appels, et deux limites démontrées — une métrique qui sature ne peut pas guider l'optimisation, et le choix de la métrique change la sortie.


### Repère : analyse linguistique

Les notebooks TAL classiques (23–26 : pipeline spaCy, n-grammes, CRF, PCFG/CYK) ont migré vers leur série dédiée : [`MyIA.AI.Notebooks/NLP/`](../../NLP/README.md) (EPIC [#16271](https://github.com/jsboige/CoursIA/issues/16271)). Cette série-ci reste centrée sur l'ingénierie des LLM — prompts, RAG, fine-tuning, scaling — et renvoie à la série NLP pour la tradition symbolique/probabiliste du traitement des langues.

### Repère : du notebook à l’application

Le notebook **23** franchit le dernier mur : le pipeline qui vivait dans des cellules devient un **service**. Le RAG du `Texte-05-RAG_Modern-Python` (même corpus, même chunking, mêmes fonctions — extraction fidèle, chaque cellule citant son origine) est servi par une API **FastAPI** locale sur un port dynamique, testée par des appels `httpx` réels, puis exposé par une UI **Gradio** qui ne connaît que l'URL de l'API — jamais le pipeline. La leçon centrale est mesurée, pas affirmée : le transport pur HTTP coûte quelques millisecondes (médiane 2.0 ms sur 20 appels de `GET /health` au run commis), et sur `/query` le surcout de l'API est noyé dans la variance de génération — parfois négatif. Servir est une décision d'usage (qui peut appeler), pas de performance. Tous les services s'arrêtent proprement en fin de carnet. Le numéro 23 est réutilisé — les TAL historiques qui le portaient ont migré en série NLP (tier 7 ci-dessus).


### Repère : agents génératifs — mémoire, réflexion et planification

Le carnet **24** descend d'un cran dans l'échelle après le service du tier 8 : il simule un **petit monde** — 5 agents sur une grille 5×5, deux jours de jeu — d'après Park et al. 2023 (*Generative Agents: Interactive Simulacra of Human Behavior*, UIST '23, arXiv 2304.03442). L'architecture du papier est reproduite terme à terme sur le vrai moteur : flux de mémoire noté par le LLM à la création, récupération à trois composantes (récence qui décroît de 0,995 par heure de jeu depuis le dernier accès, importance 1-10, pertinence par similarité d'embeddings), réflexion au seuil d'importance cumulée dont les insights citent leurs preuves, planification journalière rejouée chaque matin, et boucle d'action où un dialogue n'existe que si deux agents partagent une case. L'expérience de propagation du papier est rejouée à notre échelle, avec sa vérification anti-hallucination : un agent qui « dit » savoir ne compte que si sa mémoire porte effectivement l'information. Au run commis, 50 appels LLM réels au stack vLLM local donnent une propagation de 40 % sur le vernissage et 0 % sur la candidature, contre 52 % et 32 % chez les 25 agents du papier — l'écart est un effet d'échelle, et le carnet dit lequel. 3 exercices C.1.


## Prérequis

### Configuration API
1. Copier `.env.example` vers `.env`
2. Ajouter votre clé API OpenAI : `OPENAI_API_KEY=sk-...`
3. Les paramètres d'échantillonnage ne sont pas universels : `gpt-5-mini` refuse `temperature` (HTTP 400) quand `gpt-4o-mini` l'accepte. La table mesurée [docs/genai/parametres-par-modele.md](../../../docs/genai/parametres-par-modele.md) dit, par modèle utilisé dans les carnets, ce que chaque paramètre devient — et la garde `param_guard` (série 00-GenAI-Environment) le signale dans le carnet plutôt que de perdre le paramètre en silence.

### Route Structured Outputs par Kernel Gateway

Le cœur de la §5 du [carnet 3](Texte-03-Structured_Outputs-Python.ipynb) accepte un JSON Schema racine objet ou une classe Pydantic v2, prépare le schéma pour le mode strict, appelle un endpoint OpenAI-compatible puis valide la réponse contre le schéma strict envoyé avant de la retourner. Le mode strict rend obligatoires toutes les propriétés déclarées, même celles qui étaient optionnelles dans le schéma d'origine ; si une propriété peut être absente, déclarez-la nullable et attendez une valeur `null`. Les références `$ref` externes sont rejetées pour que la validation reste autonome. Le carnet expose ce cœur sur `POST /texte/extract` par Kernel Gateway. Depuis la racine du dépôt, installez les dépendances du carnet et le kernel Python, puis lancez le service sur la boucle locale :

```bash
python -m pip install -r MyIA.AI.Notebooks/GenAI/Texte/requirements-structured-outputs.txt jupyter_kernel_gateway ipykernel python-dotenv
export OPENAI_API_KEY='…'
export OPENAI_MODEL='gpt-4.1-mini'  # ou un modèle compatible disponible
export EXECUTION_MODEL="$OPENAI_MODEL"  # modèle disponible pour les exemples au démarrage
export PYTHONUTF8=1  # nécessaire sous Windows si le codage par défaut n'est pas UTF-8
python scripts/notebook_tools/kernel_gateway_service.py MyIA.AI.Notebooks/GenAI/Texte/Texte-03-Structured_Outputs-Python.ipynb --port 8899
```

La passerelle exécute le carnet au démarrage ; ses exemples contactent le fournisseur configuré. Le modèle des exemples est choisi, par ordre de priorité, par la variable d'environnement `EXECUTION_MODEL`, le paramètre Papermill homonyme enregistré dans le carnet, puis `OPENAI_MODEL`. Le paramètre enregistré vaut `gpt-5.4-mini` : définissez la variable d'environnement comme ci-dessus si ce modèle n'est pas disponible chez votre fournisseur. Pour les requêtes HTTP, le champ `model` prime ; à défaut, le cœur utilise `OPENAI_MODEL`. Le lanceur écoute par défaut sur `127.0.0.1:8899`. Configurez explicitement l'authentification de Kernel Gateway avant toute exposition au-delà de la machine locale.

`OPENAI_BASE_URL` et `OPENAI_MODEL` sont facultatifs. En leur absence, le SDK OpenAI utilise son URL par défaut et le cœur choisit `gpt-5.4-mini`, le modèle enregistré dans le carnet. Une valeur présente mais invalide pour la clé, l'URL ou le modèle provoque une erreur ; aucune clé ne doit figurer dans le corps HTTP.

Contrat de la requête :

```json
{
  "prompt": "Extrais le score et le commentaire de ce texte.",
  "schema": {
    "type": "object",
    "properties": {
      "score": {"type": "integer", "minimum": 0, "maximum": 100},
      "commentaire": {"type": "string"}
    },
    "required": ["score", "commentaire"]
  },
  "model": "nom-du-modele"
}
```

`model` est facultatif. Les réponses ont toujours un des trois corps ci-dessous : succès (`200`, JSON validé), entrée ou schéma invalide (`422`) et échec de configuration, d'API ou de validation de la réponse (`502`). Les clés inconnues dans le corps de la requête sont rejetées.

```json
{"status": "ok", "data": {"score": 88, "commentaire": "Réponse validée."}}
{"status": "invalid", "error": "entrée invalide : vérifiez prompt, schema et model"}
{"status": "error", "error": "échec de l'extraction structurée"}
```

Les messages HTTP restent génériques pour ne pas exposer les détails des exceptions ou du contenu fourni. Le cœur Python conserve ses exceptions détaillées pour les usages locaux.

Les tests du cœur chargent les définitions du carnet et injectent un client OpenAI-compatible déterministe. Le test loopback lance Uvicorn et fait une vraie requête HTTP locale, sans contacter de LLM ; les tests de la cellule Gateway vérifient également les codes et les réponses avec un client injecté. Une exécution réelle nécessite les accès et un modèle compatible configurés.

### Pour les notebooks locaux (10, 10b et 11)
- Docker avec support GPU pour servir le modèle réel avec vLLM
- Ollama ou vLLM installé pour les notebooks de déploiement
- PyTorch CPU suffit pour la partie from scratch de `10b`; un endpoint vLLM authentifié est requis pour ses mesures TTFT/ITL

### Harnais de mesure LLamaSharp (10e, `tools/llamasharp-bakeoff/`)

Le binaire `Test.exe` que le notebook `Texte-10e-LLamaSharp_DotNet_BakeOff-Python.ipynb` mesure en
processus externe est **compilé depuis la source versionnée** dans
`tools/llamasharp-bakeoff/` (`test.csproj` + `Program.cs`, LLamaSharp 0.27.0,
self-contained .NET 8 + backend CUDA 12). Reproduction sur une machine propre :

1. **Modèle** — télécharger `Qwen3-4B-Q4_K_M.gguf` (2,4 Go) depuis
   [`Qwen/Qwen3-4B-GGUF`](https://huggingface.co/Qwen/Qwen3-4B-GGUF) vers
   `tools/llamasharp-bakeoff/models/` (gitignoré). sha256 de la lignée officielle :
   `7485fe6f11af29433bc51cab58009521…`.
2. **Compiler** — `dotnet publish -c Release -r win-x64 --self-contained true -o publish`
   depuis `tools/llamasharp-bakeoff/` (le RID est obligatoire, cf §4 du notebook).
3. **Runtime CUDA** — le paquet `LLamaSharp.Backend.Cuda12.Windows` ne livre pas
   `cudart64_12`/`cublas64_12`/`cublasLt64_12` ; les wheels
   `nvidia-cuda-runtime-cu12==12.4.127` et `nvidia-cublas-cu12==12.4.5.8` (canal
   officiel, sans CUDA Toolkit ni UAC) les fournissent, à colocaliser auprès de
   `ggml-cuda.dll` (`publish/runtimes/win-x64/native/cuda12/`).
4. **Sonde de détection** — sans CUDA Toolkit, LLamaSharp n'énumère jamais le candidat
   CUDA : poser `%CUDA_PATH%` pointant vers un `version.json` portant la clé
   `libcublas` (le notebook, cellule 4bis, fait les étapes 3-4 automatiquement).

Le notebook exécute ces étapes lui-même (cellules 3, 4bis, 4ter) : exécuté depuis ce
dossier de série, il recompile, répare et mesure sans dépendre d'aucun artefact hors
dépôt.

## Parcours suggéré

```mermaid
flowchart LR
    N1["1_OpenAI_Intro"] --> N2["2_PromptEngineering"]
    N1 --> N3["3_Structured_Outputs"]
    N2 --> N8["8_Reasoning_Models"]
    N3 --> N4["4_Function_Calling"]
    N4 --> N5["5_RAG_Modern"]
    N4 --> N7["7_Code_Interpreter"]
    N4 --> N9["9_Production"]
    N5 --> N6["6_PDF_Web_Search"]
    N9 --> N9b["9b_RedTeam<br/>(attack/defend stack self-hosted)"]
    N9 --> N9c["09c_Routage_Repli"]
    N9c --> N9d["09d_Caches"]
    N9d --> N9e["09e_Exploitation"]
    N9e --> N9f["09f_Tatouage_Textes"]
    N10["Texte-10-Inference-LLM-Locale-Python<br/>(indépendant, prérequis: 1)"] --> N10b["Texte-10b-Inference_Mechanics-Python"]
    N10b --> N10c["Texte-10c-Long_Context_Strategies-Python"]
    N10b --> N11["Texte-11-Quantization-Python"]
```

## APIs couvertes

| API | Notebooks | Description |
|-----|-----------|-------------|
| **Chat Completions** | 1-4, 8 | API classique, toujours supportée |
| **Responses API** | 1, 5, 9 | Nouvelle API avec persistance |
| **Embeddings** | 5 | text-embedding-3-large |
| **Tools/Functions** | 4, 6, 7 | Function calling moderne |
| **File Upload** | 6, 7 | Support PDF et fichiers |
| **Reasoning** | 2, 8 | Modèles o4-mini, gpt-5-thinking |

## Décodage spéculatif — deux implémentations 10g

[Python](Texte-10g-Speculative_Decoding-Python.ipynb) · [C#](Texte-10g-Speculative_Decoding-CSharp.ipynb). Les mêmes n-grammes, corpus et budgets exposent les taux d'acceptation et les coûts modélisés. Trois exercices ouverts portent sur un sampler avec traces P/Q/résidu, le choix de k avec callback observé, et la génération d'arbres avec parcours et compteurs reconstruits. La BCL conserve les algorithmes pédagogiques du source ; aucun endpoint LLM n'est mesuré.

## Technologies et écosystème

- **OpenAI API** : GPT-5, GPT-5-mini, o4-mini, gpt-5-thinking
- **Python** : openai, pydantic, tiktoken, semantic-kernel
- **Local** : vLLM, KV-cache et PagedAttention, métriques TTFT/ITL, Qwen3.5-35B-A3B, ZwZ-8B, llmcompressor, AWQ/GPTQ
- **Bases vectorielles** : scikit-learn (demo), Pinecone, Qdrant, Chroma

## Mode batch

Tous les notebooks supportent un mode batch pour les tests automatisés :

```bash
# Dans .env
BATCH_MODE=true
```

Ce mode désactive les interactions utilisateur et utilise des exemples prédéfinis.

## Validation

```bash
# Valider la structure
python scripts/notebook_tools/notebook_tools.py validate GenAI/Texte --quick

# Exécuter tous les notebooks
python scripts/notebook_tools/notebook_tools.py execute GenAI/Texte --timeout 300
```

## Recette : maîtriser les LLMs pour piloter tout le génératif

Le fil rouge de cette série est la progression de l'interaction basique avec un LLM vers la maîtrise complète en production. Voici comment les tiers s'articulent :

1. **Tier 1** (fondations) : [1_OpenAI_Intro](Texte-01-OpenAI_Intro-Python.ipynb) couvre l'API OpenAI et les tokens. [2_PromptEngineering](Texte-02-PromptEngineering-Python.ipynb) explore les techniques de prompting (zero-shot, few-shot, chain-of-thought). À la fin, vous savez interagir efficacement avec un LLM.

2. **Tier 2** (sorties structurées) : [3_Structured_Outputs](Texte-03-Structured_Outputs-Python.ipynb) maîtrise les formats JSON et Pydantic. [4_Function_Calling](Texte-04-Function_Calling-Python.ipynb) connecte le LLM à des outils externes. Ces deux notebooks sont essentiels pour tout système qui pilote d'autres modèles génératifs (image, audio, video).

3. **Tier 3** (augmentation) : [5_RAG_Modern](Texte-05-RAG_Modern-Python.ipynb) et [6_PDF_Web_Search](Texte-06-PDF_Web_Search-Python.ipynb) enrichissent le LLM avec des sources externes. [7_Code_Interpreter](Texte-07-Code_Interpreter-Python.ipynb) lui donne la capacité d'exécuter du code.

4. **Tier 4** (production et local) : [8_Reasoning_Models](Texte-08-Reasoning_Models-Python.ipynb) exploite les modèles raisonnants. [9_Production_Patterns](Texte-09-Production_Patterns-Python.ipynb) couvre les patterns enterprise, complété par son **versant adversarial** [9b_Prompt_Security_RedTeam](09b_Prompt_Security_RedTeam.ipynb) qui attaque puis défend la stack self-hosted (injection directe/indirecte RAG, jailbreak, exfiltration). [Texte-10-Inference-LLM-Locale-Python](Texte-10-Inference-LLM-Locale-Python.ipynb) déploie le service (3 étages honnêtement nommés : local chez l'étudiant, auto-hébergé du cours, repli distant OpenRouter), [9c_Production_Routage_Repli](Texte-09c-Production_Routage_Repli-Python.ipynb) arbitre ensuite quel modèle servir et vers qui se replier, [9d_Production_Caches](Texte-09d-Production_Caches-Python.ipynb) évite l'appel par les caches (exact, sémantique, préfixe) et [9e_Production_Exploitation](Texte-09e-Production_Exploitation-Python.ipynb) gouverne le service en production (coût, budget, shadow, canary, SLO), [9f_Tatouage_Textes_Generes-Python](Texte-09f-Tatouage_Textes_Generes-Python.ipynb) referme la chaîne côté sortie en tatouant la génération (partition vert/rouge à clé, détection par test z), [Texte-10b-Inference_Mechanics-Python](Texte-10b-Inference_Mechanics-Python.ipynb) construit le KV-cache puis relie son coût aux TTFT/ITL réels, [Texte-11-Quantization-Python](Texte-11-Quantization-Python.ipynb) réduit l'empreinte des poids servis par vLLM, et [Texte-11b-Materiel_Debit_Cout-Python](Texte-11b-Materiel_Debit_Cout-Python.ipynb) referme la chaîne jusqu'au coût : format → VRAM mesurée → bande passante → débit observé (toit fermé) → prix par million de jetons sur le matériel de la flotte.

5. **Tier 5** (test-time scaling approfondi) : partant de [Texte-12-Test_Time_Scaling-Python](Texte-12-Test_Time_Scaling-Python.ipynb) (les quatre moteurs en Python pur), l'arc NB-13..18 décompose chaque facette de l'inférence au moment du test — orchestration agentique via function calling ([13](Texte-13-Agentic_Orchestration-Python.ipynb)), évaluation d'agents — succès, coût, ablation, sûreté ([13b](Texte-13b-Agent_Evaluation-Python.ipynb)), mémoire persistante par similarité ([14](Texte-14-Persistent_Memory-Python.ipynb)), mémoire paginée d'agent ([14b](Texte-14b-Paginated_Memory-Python.ipynb) : fenêtre glissante, résumé progressif, éviction, mémoire vectorielle paginée, mémoire multi-domaine), Tree-of-Thoughts sur des problèmes de recherche ([15](Texte-15-Tree_of_Thoughts_Search-Python.ipynb)), courbes de scaling de Snell ([16](Texte-16-Scaling_Test_Time_Compute-Python.ipynb)), raisonnement natif vs scaling hand-rolled ([17](Texte-17-Native_Reasoning_vs_Scaling-Python.ipynb)), puis intégration Semantic Kernel ([18](Texte-18-Semantic_Kernel_Plugins-Python.ipynb)).

Le schéma ci-dessous résume comment les cinq tiers s'enchaînent pour maîtriser les LLMs : du prompt one-shot (tier 1) aux patterns de production puis à l'arc test-time scaling approfondi (tiers 4-5), en passant par les sorties structurées (tier 2) et l'augmentation RAG/code interpreter (tier 3).

```mermaid
flowchart TD
    subgraph T1["Tier 1 · Fondations"]
        A1["1 : API OpenAI & tokens"]
        A2["2 : Prompt engineering"]
    end
    subgraph T2["Tier 2 · Sorties structurées"]
        B1["3 : Structured Outputs"]
        B2["4 : Function Calling"]
    end
    subgraph T3["Tier 3 · Augmentation"]
        C1["5-6 : RAG & PDF/Web"]
        C2["7 : Code Interpreter"]
    end
    subgraph T4["Tier 4 · Avancé & production"]
        D1["8-9 : Reasoning & Production"]
        D1b["9b : Red-team sécurité LLM (sibling adversarial de 9)"]
        D2["10-11b : Local, KV-cache, Quantization & coût"]
        D3["12 : Test-Time Scaling"]
    end
    subgraph T5["Tier 5 · Test-time scaling approfondi (ICR)"]
        E1["13-14 : Agentic & Mémoire"]
        E2["15-17 : ToT, Scaling, Native"]
        E3["18 : Plugins Semantic Kernel"]
    end
    T1 --> T2 --> T3 --> T4 --> T5
```

## FAQ

### Chat Completions vs Responses API — laquelle utiliser ?

Les notebooks couvrent les deux APIs OpenAI :

- **Chat Completions** (notebooks 1-4, 8) : l'API classique `client.chat.completions.create()`. Toujours supportée, simple d'usage, stateless. Idéale pour les requêtes unitaires et les prototypes.
- **Responses API** (notebooks 1, 5, 9) : la nouvelle API `client.responses.create()`. Ajoute la persistance automatique des conversations, le support natif du RAG multi-turn, et les citations. Recommandée pour les workflows multi-étapes.

En pratique, commencez avec Chat Completions (notebook 1), puis migrez vers Responses API quand vous avez besoin de persistance ou de RAG (notebook 5).

### Structured Outputs échoue en mode strict

Le mode strict (`strict=True`) impose des contraintes sur les schémas JSON :

- **Tous les champs** doivent être `required` (pas de champ optionnel `Optional`).
- **Pas de types union** complexes (`str | int | None`).
- **Pas de profondeur excessive** (> 5 niveaux d'imbrication).
- Le schéma doit être **déterministe** : chaque champ a exactement un type possible.

Si le mode strict échoue, retirer `strict=True` et utiliser le mode par défaut (moins strict, mais le schéma est quand même respecté dans ~95% des cas). Le notebook [3_Structured_Outputs](Texte-03-Structured_Outputs-Python.ipynb) montre les deux approches.

### Function calling : le modèle appelle un outil inexistant

Ce phénomène (hallucination d'outils) arrive quand :

- La description de l'outil est ambiguë ou incomplète.
- Le prompt utilisateur est vague et le modèle "invente" un outil pour répondre.
- Trop d'outils sont déclarés simultanément (> 10).

Mitigation : fournir des descriptions précises pour chaque outil, valider les arguments côté client avant exécution, et limiter le nombre d'outils actifs. Le notebook [4_Function_Calling](Texte-04-Function_Calling-Python.ipynb) montre le pattern de validation.

### RAG : les réponses sont hors-sujet ou inventées

Les causes les plus fréquentes :

- **Chunking trop grand** : les segments dépassent 512 tokens, diluant le contenu pertinent. Utiliser des chunks de 200-400 tokens avec chevauchement de 50 tokens.
- **Embedding inadapté** : `text-embedding-3-small` est plus rapide mais moins précis que `text-embedding-3-large` pour le RAG technique.
- **Pas de citation** : sans vérification, le modèle peut halluciner des sources. La Responses API (notebook 5) génère automatiquement des citations.
- **Top-k trop élevé** : injecter trop de contexte noie le signal. Commencer avec `top_k=3` et ajuster.

### Modèles raisonnants (o4-mini, gpt-5-thinking) : tokens et coût

Les modèles raisonnants consomment des **reasoning tokens** (non visibles) en plus des tokens d'entrée/sortie. Implications :

- **Coût** : le coût réel peut être 3-10x supérieur à un modèle non-raisonnant pour le même prompt. Utiliser `reasoning_effort="low"` pour les tâches simples.
- **Latence** : les modèles raisonnants prennent plus de temps (10-60s vs 2-5s). Pas adaptés au temps réel.
- **Usage** : excellents pour les tâches de planification, l'analyse multi-étapes, et la décomposition de problèmes complexes. Inutiles pour le simple formatage ou l'extraction.

Le notebook [8_Reasoning_Models](Texte-08-Reasoning_Models-Python.ipynb) compare les coûts et la qualité entre modèles raisonnants et classiques.

### LLM local (vLLM) : erreur CUDA ou OOM

Les notebooks 10, 10b et 11 utilisent vLLM : le 10 déploie et compare les endpoints, le 10b mesure TTFT/ITL et le 11 sert des modèles quantifiés. Problèmes courants :

- **VRAM insuffisante** : Qwen3.5-35B-A3B en FP16 nécessite ~70 GB. Utiliser la quantification AWQ (notebook 11) pour réduire à ~12 GB.
- **Version CUDA** : vLLM requiert CUDA 12.1+. Vérifier avec `nvidia-smi` et `nvcc --version`.
- **Port déjà occupé** : vLLM utilise le port 8000 par défaut. Utiliser `--port 8001` si besoin.
- **Timeout au premier appel** : le chargement du modèle prend 30-120s au démarrage. Les appels suivants sont instantanés.

## Ressources

- [OpenAI Documentation](https://platform.openai.com/docs)
- [Responses API](https://platform.openai.com/docs/api-reference/responses)
- [Reasoning Models](https://platform.openai.com/docs/guides/reasoning)
- [Function Calling](https://platform.openai.com/docs/guides/function-calling)

## Roofline : deux implémentations CPU

[10h en Python](Texte-10h-Roofline_Memory_Bandwidth-Python.ipynb) et [10h en C#](Texte-10h-Roofline_Memory_Bandwidth-CSharp.ipynb) mesurent une somme et un produit matriciel en Float32 avant de projeter une couche analytique. NumPy et TorchSharp exploitent des noyaux différents : leurs débits ne sont pas des pics matériels certifiés ni des mesures de LLM.
