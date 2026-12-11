# Start AI Engineering — inventaire du README

> RAPPORT — 2026-12-07 — inventaire externe #18220 — figé

- Source : <https://github.com/louisfb01/start-ai-engineering>
- Référence : branche `main`, README brut (`https://raw.githubusercontent.com/louisfb01/start-ai-engineering/main/README.md`), 94 086 octets. Premier relevé le 2026-12-06; reprise vérifiée le 2026-12-07.
- SHA de la révision : `017f6673568aec19dd790ec8bae8533c99c073ad` (tête de `main`, lue le 2026-12-07T02:01Z par `git ls-remote` anonyme). URL épinglée : `https://raw.githubusercontent.com/louisfb01/start-ai-engineering/017f6673568aec19dd790ec8bae8533c99c073ad/README.md`, identique octet pour octet à l'URL `main` au moment de la reprise.
- Limite : le SHA n'était pas vérifié lors du relevé du 2026-12-06 (limite de débit GitHub) et `main` reste une branche mobile. Les lignes ci-dessous se rapportent au contenu épinglé ci-dessus, soit 883 lignes terminées par LF.
- Méthode : relever la hiérarchie complète des titres du README et les plages de lignes; détailler, par catégorie demandée, les sous-thèmes, les ressources nommées et les activités de projet. Les URL des ressources ne sont pas retranscrites.
- Aucun jugement de couverture CoursIA.

## Frontière de récupération

Relevés du 2026-12-07, entre 02:01Z et 02:24Z (UTC), par requêtes HTTP directes, sans écriture sur disque.

| Élément | Valeur |
| --- | --- |
| URL mobile | `https://raw.githubusercontent.com/louisfb01/start-ai-engineering/main/README.md` : HTTP 200, `Date` 2026-12-07T02:01:14Z, `Content-Length: 94086`, `ETag: "7d5a2ee3c5ab3a6742658f811939d820bc8021a0bfff4efa1553e815a63103f2"`. |
| URL épinglée | `https://raw.githubusercontent.com/louisfb01/start-ai-engineering/017f6673568aec19dd790ec8bae8533c99c073ad/README.md` : HTTP 200, relevée à 02:06:20Z puis lue ligne à ligne; même contenu que l'URL mobile. |
| SHA de `main` | `017f6673568aec19dd790ec8bae8533c99c073ad` sur `refs/heads/main` et `HEAD`, lu par `git ls-remote` sans assistant d'identification. |
| Date du commit | 2026-08-03T16:29:43Z, d'après le flux Atom public du dépôt (`https://github.com/louisfb01/start-ai-engineering/commits/main.atom`); valeur rapportée, à réserve de force-push près. |
| Empreinte du contenu | SHA-256 `8432bfa3cf83b1e9bb5bd5e6f5b98939591415396866c2ce68322a50fa44bbf8`, identique pour l'URL mobile et l'URL épinglée. |
| Contenu | 94 086 octets; 883 lignes terminées par LF, dernier octet `\n`; ni CR, ni tabulation, ni caractère de contrôle. |
| Hors récupération | tout ce que le README lie (dépôts, articles, cours, pages de documentation) et les autres fichiers du dépôt. |
| API GitHub | non utilisée lors de la reprise. |

## Sections et sous-sections

**Numérotation.** Les plages sont celles du fichier brut épinglé (à partir de 1, lignes terminées par LF), de la ligne du titre jusqu'au séparateur `----` qui ferme la section. Le relevé du 2026-12-06 plaçait chaque titre de section deux lignes plus loin (RAG à 369 au lieu de 367) et annonçait 887 lignes : même nombre d'octets aux deux dates, convention de numérotation différente, origine de l'écart non établie. La table a été recalée le 2026-12-07. Conversion d'une ancienne référence : ancien début = ligne brute du titre + 2; ancienne fin = ligne brute du séparateur + 2, sauf la première section (34 au lieu de 31) et la dernière (887 au lieu de 883).

| Section (lignes) | Sous-sections |
| --- | --- |
| `Start AI Engineering in 2026 - Build real AI systems, mostly for free!` (1–31) | titre de niveau 1 (L1); sous-titre (L3); vidéo d'introduction (L23–27). |
| Table of Contents (33–60) | index des sections (L35–58, 24 entrées). |
| Prerequisites and learning path (62–114) | avertissement LLM/coding agents (L66); définition AI engineering en 2026 (L72); parcours suggéré (L78); guide de difficulté (L91); personnalisation avec un agent IA (L95); débutants en code (L105). |
| Start with short YouTube and video introductions (116–157) | jugement AI engineering (L120); explications fondamentales (L124); chaînes (L133). |
| Books and long-form reading (159–209) | livres (L163); explications longues gratuites (L172); articles essentiels 2025–2026 (L182); boucle de lecture (L205). |
| Online courses (211–254) | programmes complets (L215); parcours documentaires gratuits (L222); cours courts DeepLearning.AI (L230); choix d'offres Towards AI (L244). |
| Practice and projects (256–298) | premiers projets (L264); dépôts/tutoriels (L274); questions à se poser sur chaque projet (L287). |
| Prompting and structured outputs (300–321) | sous-thèmes (L304); ressources (L308). |
| Reasoning models and test-time compute (323–343) | sous-thèmes (L327); ressources (L331). |
| Context engineering and long context (345–365) | sous-thèmes (L349); ressources (L353). |
| Retrieval-Augmented Generation (RAG) (367–391) | sous-thèmes (L371); ressources (L375); conseil de clôture (L389). |
| Embeddings, rerankers, and vector databases (393–418) | embeddings/rerankers (L397); bases vectorielles (L405); retours de praticiens (L414). |
| Tools, MCP, and computer use (420–454) | sous-thèmes (L424); ressources (L428); API de recherche (L444). |
| Workflows, agents, and multi-agent systems (456–488) | sous-thèmes (L460); ressources (L464). |
| Evaluations, observability, and harnesses (490–521) | sous-thèmes (L494); ressources (L498). |
| Fine-tuning and data curation (523–545) | sous-thèmes (L527); ressources (L531). |
| Multimodal and document understanding (547–567) | sous-thèmes (L551); ressources (L555); idées de projets (L565). |
| Voice agents and realtime AI (569–587) | sous-thèmes (L573); ressources (L577). |
| Deployment, inference, and open-weight models (589–637) | sous-thèmes (L593); serving/inference (L597); cloud GPU et inférence managée (L607); passerelles et routage (L617); familles open-weight 2026 (L625); questions de compréhension (L633). |
| AI coding agents and developer tools (639–663) | outils (L643); articles (L652). |
| AI safety, security, and guardrails (665–700) | sous-thèmes (L669); cadres/références (L673); lectures (L679); bibliothèques (L689). |
| Communities, subreddits, and Discords (702–739) | Discord (L706); subreddits (L716); fiches pratiques (L731). |
| Newsletters, podcasts, and blogs (741–799) | newsletters (L743); podcasts (L758); blogs praticiens (L769); sélections (L782); documentation officielle (L789). |
| People to follow (801–829) | personnes à suivre (L805–827, 23 entrées). |
| How to find an AI engineering job (831–853) | attentes des entreprises (L835); ressources (L839); actions concrètes (L849). |
| Learn more and build more with AI (855–871) | boucle d'auto-apprentissage (L859). |
| Final note (873–883) | conclusion (fin de fichier). |

## Détail par catégorie

Notation : `L377 (4)` = ligne 377 du fichier brut, indice de difficulté 4; le titre du README suit, puis une glose française après un tiret. L'indice est celui du README (L93) : 1 débutant absolu, 3 vocabulaire AI débutant, 5 matériau pratique de constructeur, 7 profondeur d'ingénierie de production, 9 systèmes avancés ou recherche, 10 niveau senior. Les auteurs sont cités quand le README les nomme.

### RAG — `Retrieval-Augmented Generation (RAG)` (L367–391)

- Sous-thèmes à couvrir (L373) : stratégies de découpage, embeddings, recherche vectorielle, recherche hybride avec BM25, reranking, citations et provenance, filtres de métadonnées, réécriture de requête, RAG correctif, évaluation de la qualité de récupération, récupération agentic, et reconnaître quand RAG est la mauvaise réponse.
- Ressources (L377–387, 11 entrées) :
  - L377 (4) Why RAG Is Not Training Your AI — Louis-François Bouchard
  - L378 (4) LlamaIndex Introduction to RAG
  - L379 (4) Pinecone RAG guide
  - L380 (5) Is RAG Still Needed in the Era of Long Context LLMs?
  - L381 (6) Contextual Retrieval in AI Systems — Anthropic
  - L382 (6) Hybrid Search RAG That Actually Works — code prêt pour la production combinant BM25, vecteurs et reranking
  - L383 (7) Context Engineering, Not Retrieval: Why Your Agentic RAG Fails in Production
  - L384 (7) Why Most RAGs Stay POCs — How to Take Your Data Pipelines to Production
  - L385 (7) Vectorless RAG: Your RAG Pipeline Doesn't Need a Vector Database
  - L386 (7) Systematically Improving RAG — Jason Liu
  - L387 (8) Evolve or perish: The new RAG paradigm — Paul Iusztin
- Activité recommandée (L389) : construire une application RAG sérieuse, avec citations, débogage de la récupération, choix de découpage réfléchis, filtres de métadonnées, un jeu d'évaluation et un moyen d'inspecter les ratés.
- Section sœur `Embeddings, rerankers, and vector databases` (L393–418) :
  - modèles d'embedding et rerankers (L399–403) : L399 (4) Cohere Embed and Rerank; L400 (4) Voyage AI; L401 (4) Jina Embeddings + Jina Reranker; L402 (4) Nomic Embed; L403 (5) Hugging Face MTEB Leaderboard.
  - bases vectorielles (L407–412) : L407 (4) Qdrant docs; L408 (4) Weaviate docs; L409 (4) LanceDB docs; L410 (4) Pinecone; L411 (4) pgvector; L412 (4) Chroma.
  - retour de praticien : L416 (7) Inside Vector Databases: Engineering High-Dimensional Search — mécanique HNSW et IVF.
- Ressources rattachées hors section : projet L266; tutoriel L278 (4) LlamaIndex Starter Tutorial + Understanding LlamaIndex; articles L192 (7) Context Engineering for LLMs: Build Reliable, Production-Ready RAG Systems; L360 (7) Context engineering for LLMs: Production-Ready RAG Systems; L196 (7) Systematically Improving RAG; évaluation L503 (5) Ragas; chaîne L137 (3) DeepLearning.AI.

### Évaluation et observabilité — `Evaluations, observability, and harnesses` (L490–521)

- Sous-thèmes à couvrir (L496) : jeux de données de référence, contrôles par règles, LLM-as-a-judge, tests de non-régression, traces et spans, versionnement des prompts, analyse d'erreurs, évaluation hors ligne et suivi en ligne, conception du harnais, testabilité du comportement d'un agent.
- Ressources (L500–517, 18 entrées) :
  - L500 (5) Your job is to deliver code you have proven to work — Simon Willison
  - L501 (5) Your AI Product Needs Evals + LLM Evals FAQ — Hamel Husain
  - L502 (5) Automated Testing for LLMOps — cours court DeepLearning.AI, gratuit
  - L503 (5) Ragas — bibliothèque open source d'évaluation de RAG
  - L504 (5) LangSmith + LangSmith Evaluation — traçage et évaluation hébergés par LangChain
  - L505 (5) Braintrust — plateforme commerciale d'évaluation et d'observabilité
  - L506 (5) Arize Phoenix — observabilité open source pour applications LLM
  - L507 (5) Pydantic AI and Logfire
  - L508 (6) Harness Engineering: The Missing Layer Behind AI Agents — Louis-François Bouchard
  - L509 (6) Harness engineering — OpenAI
  - L510 (6) Testing Agent Skills Systematically with Evals — OpenAI
  - L511 (6) Effective harnesses for long-running agents — Anthropic
  - L512 (6) A Field Guide to Rapidly Improving AI Products — Hamel Husain
  - L513 (6) Task-Specific LLM Evals that Do & Don't Work + Evaluating LLM-Evaluators — Eugene Yan
  - L514 (6) In Defense of AI Evals, for Everyone + Data Flywheels for LLM Applications — Shreya Shankar
  - L515 (7) Agent Observability and Evaluation: A 2026 Developer's Guide — Divy Yadav
  - L516 (7) MLflow Observability for Generative AI: A Deep Dive with Text2SQL + RAG + WebSearch using LangGraph
  - L517 (8) Inspect AI — UK AI Safety Institute
- Clôture (L519) : sans moyen de dire si le système s'améliore, on déplace des impressions au lieu d'ingénier.
- Ressources rattachées hors section : étape 6 du parcours suggéré (L87); articles L187 (5) Your AI Product Needs Evals; L188 (6) A Field Guide to Rapidly Improving AI Products; L190 (6) Harness Engineering: The Missing Layer Behind AI Agents; L193 (7) Effective harnesses for long-running agents; L194 (7) Agent Observability and Evaluation: A 2026 Developer's Guide; cours L233 (4) Building Systems with the ChatGPT API — chaînes multi-étapes, modération et évals; L234 (5) Improving Accuracy of LLM Applications — passer de 70 % à 95 % de précision; atelier L282 (6) Designing Real-World AI Agents Workshop — boucles évaluateur-optimiseur et LLM-as-judge; questions de projet L291 et L292; étape 5 de la boucle d'auto-apprentissage (L865); attentes de portfolio (L851); passerelle L623 (5) Portkey — observabilité.

### Agents — `Workflows, agents, and multi-agent systems` (L456–488)

- Sous-thèmes à couvrir (L462) : workflow ou agent, agent unique ou multi-agent, ReAct et boucles d'outils, routage et orchestration, planification et réflexion, humain dans la boucle, état et mémoire, modes de défaillance, et quand renoncer à l'autonomie.
- Ressources (L466–484, 19 entrées) :
  - L466 (5) AI Agents in LangGraph — Harrison Chase et DeepLearning.AI, gratuit
  - L467 (5) LangGraph docs
  - L468 (5) LlamaIndex Workflows
  - L469 (5) CrewAI + AutoGen + Agno — documentations de trois frameworks alternatifs
  - L470 (6) Building Effective AI Agents — Anthropic
  - L471 (6) Stop Building Agent Demos — Louis-François Bouchard
  - L472 (6) Agents and Workflows — Louis-François Bouchard
  - L473 (6) What Makes an AI Agent Actually Agentic? — refonte d'un assistant LangGraph en agent ReAct avec checkpointing SQLite
  - L474 (6) Agent Architecture Guide — cadre de décision en 13 questions
  - L475 (7) LLM Powered Autonomous Agents — Lilian Weng
  - L476 (7) Agents — Chip Huyen
  - L477 (7) 12-Factor Agents — Dex Horthy
  - L478 (7) Creating an Advanced AI Agent From Scratch with Python in 2026
  - L479 (7) The Two Things Every Reliable Agent Needs — conception mémoire d'abord et tableau de bord anti-Goodhart
  - L480 (7) LangChain Middleware: The Missing Layer Between Your Agent and Production
  - L481 (7) Google's A2A Protocol using LangGraph: Build Agent Systems That Actually Communicate — Divy Yadav
  - L482 (7) Agentic AI Engineering — Towards AI, payant
  - L483 (8) How we built our multi-agent research system — Anthropic
  - L484 (8) Building Production Text-to-SQL for 70,000+ Tables: OpenAI's Data Agent Architecture
- Clôture (L486) : la plupart des équipes devraient commencer par un workflow et n'ajouter l'autonomie que là où elle rapporte clairement.
- Section sœur `Tools, MCP, and computer use` (L420–454) :
  - sous-thèmes à couvrir (L426) : appels de fonction et d'outils, schémas d'outils, sélection et réessais, permissions et frontières de sûreté, formatage des résultats, clients et serveurs MCP, outils de recherche web et d'exécution de code, computer use, authentification.
  - ressources (L430–442) : L430 (5) Anthropic Tool use overview; L431 (5) Introducing the Model Context Protocol; L432 (5) Model Context Protocol Getting Started; L433 (5) Hugging Face MCP Course; L434 (5) Introduction to Model Context Protocol — cours court Anthropic; L435 (6) Anthropic Web search tool + Code execution tool; L436 (6) Anthropic Skills + Agent Skills open standard; L437 (6) Anthropic Computer use; L438 (6) MCP Architecture overview + Server concepts + Build an MCP server + Build an MCP client; L439 (7) Writing effective tools for agents; L440 (7) Code execution with MCP; L441 (7) Model Context Protocol (MCP): Why Every AI Developer Needs MCP in 2026; L442 (8) Model Context Protocol has Prompt Injection Security Problems — Simon Willison.
  - API de recherche (L448–450) : L448 (4) Tavily; L449 (4) Exa; L450 (4) Brave Search API.
- Ressources rattachées hors section : articles L189 (6) Building Effective AI Agents; L191 (6) Agents; L195 (7) 12-Factor Agents; L197 (8) How we built our multi-agent research system; cours L220 (7) Agentic AI Engineering — payant; L226 (5) Hugging Face Agents Course; L227 (5) Hugging Face MCP Course; L228 (5) LangChain Academy; L235 (6) Agent Skills with Anthropic; L236 (6) Agent Memory: Building Memory-Aware Agents; L237 (6) A2A: The Agent2Agent Protocol; L238 (6) Semantic Caching for AI Agents; L239 (6) NVIDIA NeMo Agent Toolkit: Making Agents Reliable; L240 (6) Building Coding Agents with Tool Execution; projets L267, L268, L271 et L272; documentations L280 (5) Pydantic AI docs; L281 (6) DSPy Tutorials; fiche L735 (4) Agent Architecture Guide.

### Fine-tuning — `Fine-tuning and data curation` (L523–545)

- Introduction (L525) : le fine-tuning n'est plus le premier marteau en 2026 (modèles de raisonnement, cache de prompts, contexte long, modèles de base peu coûteux et de qualité).
- Sous-thèmes à couvrir (L529) : quand le prompting suffit, quand RAG suffit, quand le fine-tuning supervisé aide, génération de données synthétiques, nettoyage et formatage des jeux de données, optimisation de préférences et fine-tuning par renforcement, LoRA et DoRA, adaptation de domaine, arbitrages coût et maintenance.
- Ressources (L533–541, 9 entrées) :
  - L533 (5) Building LLMs for Production — Towards AI, payant
  - L534 (5) Hugging Face smol fine-tuning course — gratuit, centré sur le code, petits modèles
  - L535 (5) OpenAI model optimization guide — fine-tuning et distillation au niveau de l'API
  - L536 (6) Hugging Face PEFT docs
  - L537 (6) Using and Finetuning Pretrained Transformers — Sebastian Raschka
  - L538 (7) How to Fine-Tune LLMs in 2025 with Hugging Face — Philipp Schmid
  - L539 (7) LoRA vs Full Fine-Tuning — Florin Andrei
  - L540 (7) What SFT, DPO, RLHF, and RAG Actually Do in an AI Agent — Shenggang Li
  - L541 (8) Improving LoRA: Implementing DoRA from Scratch — Sebastian Raschka
- Clôture (L543) : ne fine-tuner qu'après connaître la baseline et disposer d'évaluations.
- Ressources rattachées hors section : livres L165 (5) Building LLMs for Production; L170 (8) Build a Large Language Model (From Scratch) — couple au dépôt LLMs-from-scratch; cours L218 (3) 10-Hour LLM Fundamentals — quand choisir prompting, RAG, fine-tuning ou agents; L219 (5) Full Stack AI Engineering — payant; L224 (4) Hugging Face LLM Course; article L199 (8) How to Fine-Tune LLMs in 2025 with Hugging Face; chaîne L152 (7) Umar Jamil — implémentations ligne à ligne de LoRA; newsletter L754 (6) Interconnects — post-training et RLHF; dépôt L283 (7) Paul Iusztin's hands-on-llms repo — entraînement, serving et suivi; attentes de portfolio (L851) — comparer prompting, RAG, fine-tuning, workflow et agent.

### Multimodal — `Multimodal and document understanding` (L547–567)

- Sous-thèmes à couvrir (L553) : entrées visuelles, compréhension de la mise en page au-delà de l'OCR, prompting multimodal, extraction ancrée dans l'image, extraction de tableaux et de graphiques.
- Ressources (L557–563, 7 entrées) :
  - L557 (4) Anthropic Vision docs
  - L558 (4) OpenAI vision guide
  - L559 (4) Google Gemini multimodal capabilities — documents longs et vidéo
  - L560 (5) Docling — boîte à outils open source d'IBM, disposition et reconstruction de tableaux
  - L561 (5) Document AI: From OCR to Agentic Doc Extraction — cours court DeepLearning.AI par LandingAI avec Andrew Ng, gratuit
  - L562 (5) LlamaIndex Structured Prediction
  - L563 (8) Multimodal Large Language Models: Architectures, Training, and Real-World Applications
- Idées de projets (L565) : extraction de factures avec validation; analyseur de reçus avec sorties structurées; assistant de capture d'écran vers action; workflow de recherche qui extrait et cite les figures de PDF.
- Ressources rattachées hors section : projet L270; L277 (4) Google Gemini Cookbook — multimodal, contexte long et usage d'outils; L605 (6) Efficient Inference with SGLang — cours court DeepLearning.AI dont le chemin de lien vise la génération de texte et d'image; L583 (5) Gemini Live API — endpoint temps réel multimodal; chaîne L152 (7) Umar Jamil — modèles vision-langage; communauté L727 (4) r/computervision.

### Voix et temps réel — `Voice agents and realtime AI` (L569–587)

- Sous-thèmes à couvrir (L575) : choix de la reconnaissance et de la synthèse vocales, gestion des tours et des interruptions, gestion de session, budget de latence, usage d'outils dans un tour vocal, et quand la voix est préférable au texte.
- Ressources (L579–585, 7 entrées) :
  - L579 (4) Anthropic voice guidance — Claude associé à une chaîne vocale externe (ElevenLabs, Deepgram, etc.)
  - L580 (4) ElevenLabs docs — clonage vocal et synthèse en flux
  - L581 (4) Deepgram — reconnaissance vocale à faible latence
  - L582 (5) OpenAI Realtime API — speech-to-speech natif avec usage d'outils
  - L583 (5) Gemini Live API — endpoint temps réel multimodal de Google
  - L584 (5) Pipecat — framework open source d'agents vocaux
  - L585 (5) LiveKit Agents — infrastructure d'agents temps réel, WebRTC

### Déploiement et inférence — `Deployment, inference, and open-weight models` (L589–637)

- Sous-thèmes à couvrir (L595) : déploiement par API, conteneurs, concurrence, serving compatible OpenAI, usage du cache de prompts et du cache KV, vLLM et autres serveurs d'inférence, modèles locaux et arbitrages de confidentialité, coût, latence et débit, auto-hébergé ou serverless, fiabilité, mise à l'échelle et rollbacks.
- `Serving and inference` (L599–605, 7 entrées) : L599 (4) Ollama + Ollama docs; L600 (4) LM Studio; L601 (6) vLLM docs + vLLM Quickstart; L602 (6) SGLang; L603 (6) Text Generation Inference (TGI); L604 (6) llama.cpp — CPU et edge, quantification GGUF; L605 (6) Efficient Inference with SGLang — cours court DeepLearning.AI, gratuit.
- `Cloud GPU and managed inference` (L609–615, 7 entrées) : L609 (4) RunPod; L610 (4) Together AI; L611 (4) Fireworks AI; L612 (4) Groq; L613 (4) Cerebras; L614 (5) Modal docs + Developing with LLMs on Modal; L615 (7) BentoML docs + LLM Inference Handbook + OpenAI-compatible API guide + Serverless vs. self-hosted + Inference optimization — guide gratuit sur l'économie de l'inférence.
- `LLM gateways and routing layers` (L621–623, 3 entrées) : L621 (5) LiteLLM; L622 (5) OpenRouter; L623 (5) Portkey — cache, observabilité et garde-fous. Introduction (L619) : replis, limites de débit, suivi des coûts et choix du modèle à chaque requête.
- `Open-weight model families in 2026` (L627–631, 5 entrées) : L627 (4) Meta Llama + Hugging Face Llama pages; L628 (4) DeepSeek on Hugging Face + DeepSeek GitHub; L629 (4) Qwen on Hugging Face; L630 (4) Mistral + Mistral on Hugging Face; L631 (4) GLM (Zhipu).
- `Questions you should be able to answer cleanly` (L635) : choix entre API et poids ouverts; arbitrage latence et coût; sûreté suffisante pour des utilisateurs réels; débogage d'une mauvaise sortie en production; comportement quand une dépendance tombe.
- Ressources rattachées hors section : étape 6 du parcours suggéré (L87); cours L220 (7) Agentic AI Engineering — conteneurs et déploiement; dépôt L283 (7) Paul Iusztin's hands-on-llms repo — serving et suivi; article L384 (7) Why Most RAGs Stay POCs — How to Take Your Data Pipelines to Production — pipelines de données livrables (Databricks Asset Bundles, artefacts Python Wheel, Clean Architecture); listes L785 (5) Agents Towards Production — déploiement Docker, endpoints FastAPI, passage à l'échelle GPU; L786 (6) Awesome-LLM — outils de déploiement, sous-listes inférence et compression; L787 (7) The 2025 AI Engineering Reading List — thème inference; communautés L714 (5) Modular (MAX) Discord; L726 (4) r/LocalLLaMA.

### Sûreté et sécurité — `AI safety, security, and guardrails` (L665–700)

- Introduction (L667) : la partie n'est pas facultative dès que le système cherche sur le web, appelle des outils, touche des données privées ou déclenche des actions dans d'autres logiciels.
- Sous-thèmes à couvrir (L671) : injection de prompts, traitement des données sensibles, fuite du prompt système, permissions des outils, agence excessive, dépendance excessive, validation des sorties, seuils de revue humaine, red teaming et gouvernance.
- `Core frameworks and references` (L675–677, 3 entrées) : L675 (6) OWASP Top 10 for LLM Applications 2025; L676 (6) OWASP GenAI Security Project + LLM01: Prompt Injection; L677 (7) NIST AI Risk Management Framework + Generative AI Profile.
- `Practitioner reading` (L681–687, 7 entrées) : L681 (6) OpenAI Safety Evaluations Hub; L682 (7) The Lethal Trifecta for AI Agents — Simon Willison; L683 (7) Google's Approach to AI Agent Security; L684 (7) Embrace The Red blog — Johann Rehberger, red teaming et exploits d'agents; L685 (8) Design Patterns for Securing LLM Agents against Prompt Injections; L686 (8) Anthropic Constitutional Classifiers + Mitigate jailbreaks and prompt injections; L687 (9) CaMeL: a promising direction for mitigating prompt injection.
- `Guardrail libraries` (L691–696, 6 entrées) : L691 (6) Guardrails AI; L692 (6) Red Teaming LLM Applications — cours court DeepLearning.AI, gratuit; L693 (7) NVIDIA NeMo Guardrails; L694 (7) Meta LlamaFirewall; L695 (7) PyRIT — Microsoft; L696 (7) Invariant Labs Guardrails.
- Clôture (L698) : traiter la sortie d'un LLM comme le travail d'un stagiaire rapide.
- Ressources rattachées hors section : article L442 (8) Model Context Protocol has Prompt Injection Security Problems — Simon Willison; permissions et frontières de sûreté des outils (L426); article L190 (6) Harness Engineering: The Missing Layer Behind AI Agents — outils, permissions, garde-fous; cours L239 (6) NVIDIA NeMo Agent Toolkit: Making Agents Reliable — garde-fous et fiabilité à l'échelle; cours L233 (4) Building Systems with the ChatGPT API — modération; passerelle L623 (5) Portkey — garde-fous; vidéo L122 (4) AI Engineering Foundations: What Developers Actually Need to Know Today — évaluations et sécurité avant la production; liste L785 (5) Agents Towards Production — garde-fous de sécurité; question de déploiement (L635); blog L777 (6) Lilian Weng — agents, raisonnement et sûreté.

## Projets et activités d'apprentissage — `Practice and projects` (L256–298) et passages dispersés

- Vidéo d'introduction (L260–262) : What I Look For When Hiring AI Engineers — ce que le mainteneur évalue chez les candidats.
- `Good first projects` (L266–272, 7 entrées) :
  - L266 (difficulté 4) assistant de question-réponse sur documents, avec citations et un vrai jeu d'évaluation
  - L267 (difficulté 4) workflow de support client avec outils et sorties structurées
  - L268 (difficulté 5) assistant de recherche qui planifie, cherche, lit et rédige une note courte
  - L269 (difficulté 5) assistant de codage limité à une tâche interne étroite
  - L270 (difficulté 5) analyseur multimodal de factures ou de reçus, avec validation
  - L271 (6) Designing Real-World AI Agents Workshop — dépôt `iusztinpaul/designing-real-world-ai-agents-workshop` : un agent Deep Research et un workflow d'écriture LinkedIn en serveurs MCP, avec code, diapositives, vidéo, schémas d'évaluation et chemin `implement_yourself/` à reconstruire avec des outils de codage agentic
  - L272 (difficulté 6) petit agent qui planifie, agit, vérifie et réessaie dans un budget
- `Reference repos and tutorials` (L276–283, 8 entrées) : L276 (3) OpenAI Cookbook; L277 (4) Google Gemini Cookbook; L278 (4) LlamaIndex Starter Tutorial + Understanding LlamaIndex; L279 (4) AI Engineering Cheatsheets; L280 (5) Pydantic AI docs; L281 (6) DSPy Tutorials; L282 (6) Designing Real-World AI Agents Workshop — système multi-agent avec serveurs MCP, boucles évaluateur-optimiseur, recherche ancrée, sorties structurées et évaluation LLM-as-judge; L283 (7) Paul Iusztin's hands-on-llms repo — projet de production de bout en bout (entraînement, serving, suivi).
- Note (L285) : les documentations des frameworks d'agents (LangGraph, CrewAI, AutoGen, Agno) sont dans la section Agents.
- `Questions to force yourself to answer on every project` (L289–294) : pourquoi ce prompt, cet outil ou cette architecture; où et comment cela échouera; comment l'évaluer hors ligne et en ligne; quoi journaliser et inspecter en cas de mauvais comportement; quel est le dessin le moins cher qui franchit la barre; agent ou simple workflow.
- Parcours suggéré (L82–87, 6 étapes) : regarder quelques vidéos fondamentales; choisir un cours gratuit et un framework dont on lit la documentation de bout en bout; choisir un ou deux livres; à sa guise, un ou deux cours appliqués avancés avec vrais projets; construire deux ou trois petits projets réels; ajouter évaluations, traçage et déploiement avant de qualifier un système de prêt pour la production.
- Boucle de lecture (L207) : un article conceptuel, une page de documentation officielle, une mini-version construite soi-même, puis relecture de l'article.
- Boucle d'auto-apprentissage (L861–867, 7 étapes) : donner son objectif au modèle; demander trois approches plausibles; en choisir une et l'implémenter; la faire tourner de bout en bout; l'évaluer sur un petit jeu de référence; faire expliquer les cas d'échec; répéter.
- Portfolio attendu (L851) : deux à quatre projets publics, petits mais sérieux; README avec choix d'architecture, arbitrages coût et latence, modes de défaillance; tests et au moins un jeu d'évaluation; traces, suivi ou journaux d'expérience; savoir justifier de ne pas utiliser un agent; comparer prompting, RAG, fine-tuning, workflow et agent.
- Cours à capstone : L219 (5) Full Stack AI Engineering — plus de 90 leçons, un capstone de production, payant; L220 (7) Agentic AI Engineering — 34 leçons, deux agents de production (agent de recherche et workflow d'écriture), payant.
- Personnalisation du parcours (L99–103) : prompt à coller dans un agent pour obtenir un plan hebdomadaire avec projets, points de contrôle et objectifs de réalisation.
- Ressources transverses : L785 (5) Agents Towards Production — tutoriels code-first pour agents de production (workflows avec état, mémoire vectorielle, MCP, déploiement Docker, endpoints FastAPI, garde-fous, passage à l'échelle GPU, automatisation navigateur, coordination multi-agent, observabilité, évaluation); L786 (6) Awesome-LLM — index (articles fondateurs, modèles, frameworks d'entraînement, outils de déploiement, cours, sous-listes RAG, inférence, compression, MoE); L787 (7) The 2025 AI Engineering Reading List — classée par thèmes (agents, evals, RAG, fine-tuning, inference, coding agents); L733 (4) AI Engineering Cheatsheets; L734 (4) AI Engineering Playbook — tables de décision pour choisir techniques, modèles, approches d'évaluation et optimisations de production.
- Section adjacente, non détaillée ici : `AI coding agents and developer tools` (L639–663), outils L645–650 et articles L654–659.

## Limites de portée

Cet inventaire porte sur le README du dépôt, dans l'état épinglé au SHA ci-dessus. Les contenus des ressources liées ne sont pas audités et leur disponibilité n'est pas vérifiée au-delà de ce qu'en dit le README. La liste des URL n'est pas reproduite. Les catégories détaillées sont les huit demandées; les autres sections ne sont couvertes que par la table des titres. Une ressource peut relever de plusieurs thèmes : les rattachements « hors section » suivent les descriptions du README.
