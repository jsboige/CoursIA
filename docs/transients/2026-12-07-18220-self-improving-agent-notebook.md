# Self-Improving Agent Notebook — catalogue de l’outline anglais

> RAPPORT — 2026-12-07 — inventaire externe #18220 — figé

- Source : https://github.com/walkinglabs/self-improving-agent-notebook
- Référence vérifiée : branche `main`, commit `92cd3b2f9850f5021e46fa9cca0438a58d353b03`, 2026-10-01T02:33:39Z (consultation 2026-12-06).
- Source principale : [`OUTLINE.en.md`](https://github.com/walkinglabs/self-improving-agent-notebook/blob/92cd3b2f9850f5021e46fa9cca0438a58d353b03/OUTLINE.en.md), parties 1–4; plan annonce 4 parties / 17 notebooks.
- Méthode : relever l’outline complet, les chemins des notebooks anglais et les sections listées.
- Complément (relevé 2026-12-07) : contenu interne des 17 carnets anglais lu cellule par cellule, voir la section finale ; la révision épinglée était encore la tête de `main` à cette date.
- Limites : les notebooks chinois, notes de cours et application web ne sont pas catalogués au niveau du contenu interne; aucun jugement de couverture CoursIA.

## Part 1 — Foundation (L1–L5)

| Notebook | Sections annoncées |
|---|---|
| 01 — What is an AI Agent (`part1-foundation/01-course-overview.ipynb`) | Applications LLM vers agents; définition/composants; boucle d’agent; écosystème; parcours; résumé; exercices. |
| 02 — Test-time compute (`02-test-time-compute.ipynb`) | Calcul après entraînement; échantillonnage (Large Language Monkeys); self-consistency et best-of-n; scaling compute-optimal (Snell); combinaison/recherche d’architecture (Archon); résumé, exercices, références. |
| 03 — Answer verification (`03-robust-verification.ipynb`) | Écart génération-vérification; verifier mathématique (Cobbe); ORM/PRM; vérification étape par étape (Lightman); Math-Shepherd; combiner verifiers et sampling; résumé, exercices, références. |
| 04 — Tool use and code feedback (`04-tool-code-feedback.ipynb`) | ReAct; définir/appeler des outils; exécution de code comme feedback; RLEF; Constitutional AI; résumé, exercices, références. |
| 05 — Multi-step reasoning and planning (`05-multi-step-planning.ipynb`) | Limites du raisonnement mono-étape; décomposition ADaPT; recherche arborescente LATS; planification/exécution parallèle SPRINT; branching adaptatif Wider or Deeper; résumé, exercices, références. |

## Part 2 — Training & Evolution (L6–L9)

| Notebook | Sections annoncées |
|---|---|
| 06 — Train-time scaling and reinforcement learning (`part2-training/06-train-time-scaling-rl.ipynb`) | Train-time vs test-time scaling; STaR; DeepSeekMath/GRPO; DAPO; RL vers entraînement d’agents; résumé, exercices, références. |
| 07 — Open-ended evolution of self-improving agents (`07-open-ended-evolution.ipynb`) | ADAS; AI Scientist; AlphaEvolve; modes d’échec et risques d’évolution ouverte; résumé, exercices, références. |
| 08 — Search and deep-research agents (`08-search-deep-research.ipynb`) | AlphaCode; AlphaCode 2; Search-o1; workflow deep-research; résumé, exercices, références. |
| 09 — Post-training evolution (`09-post-training-evolution.ipynb`) | Post-training; SFT/RLHF à l’ère chatbot; post-training d’agents (outils, exécution, feedback); roadmap d’évolution; résumé, exercices, références. |

## Part 3 — Agent Engineering (L10, L11, L14)

| Notebook | Sections annoncées |
|---|---|
| 10 — Software engineering agents (`part3-engineering/10-swe-agents.ipynb`) | Test-time compute sur code (CodeMonkeys); kernels efficaces (KernelBench); interface agent-système; boucle SWE-Agent; résumé, exercices, références. |
| 11 — Agent memory (`11-agent-memory.ipynb`) | Pourquoi mémoire; MemGPT; Cartridges; CacheBlend; ingénierie des systèmes mémoire; résumé, exercices, références. |
| 14 — Agent evaluation and long-horizon tasks (`14-agent-evaluation.ipynb`) | Difficulté d’évaluer les agents; tâches longues (Measuring Long Tasks); tâches économiquement utiles (GDPval); DeepScholar-Bench; construire un harness d’évaluation; résumé, exercices, références. |

## Part 4 — Frontiers (L12, L13, L15–L17)

| Notebook | Sections annoncées |
|---|---|
| 12 — LLM reasoning (`part4-frontiers/12-llm-reasoning.ipynb`) | Origine du raisonnement; CoT/self-consistency; émergence; développement des modèles de raisonnement; résumé, exercices, références. |
| 13 — Mathematical reasoning agents (`13-alphaproof-math.ipynb`) | Mathématiques et raisonnement; AlphaGeometry; AlphaProof/RL pour preuves formelles; IMO gold/Gemini; résumé, exercices, références. |
| 15 — Building autonomous agents (`15-autonomy-agents.ipynb`) | Démos vers autonomie; fiabilité (détection/récupération d’erreurs); supervision et limites de confiance; questions ouvertes; résumé, exercices, références. |
| 16 — Multimodal robotics agents (`16-multimodal-robotics.ipynb`) | Intelligence incarnée/VLA; modèles VLA; collecte de données robot; feedback du monde physique; résumé, exercices, références. |
| 17 — Future research directions (`17-future-research.ipynb`) | Limites des systèmes; problèmes ouverts; pistes de recherche; participation; résumé, exercices, références. |

L’outline indique que les présentations intermédiaires L10–L12 de la numérotation Stanford d’origine sont omises et que la numérotation locale L1–L17 suit l’ordre d’apprentissage. L’arbre GitHub était `truncated:false`. Le catalogue n’inventorie pas les corps individuels des notebooks chinois, notes de lecture et ressources de l’application.

## Contenu réel des carnets anglais — relevé cellule par cellule (2026-12-07)

**Méthode.** Les 17 carnets de `notebooks-en/` ont été lus à la révision épinglée `92cd3b2f…` via l’API GitHub (`git/trees` puis `contents`), décodés et analysés en mémoire. **Aucun carnet n’a été exécuté** : les chiffres ci-dessous sont mesurés sur le JSON (cellules, `execution_count`, `outputs`, imports, `assert`), pas lus dans le README. À la date du relevé, cette révision était encore la tête de `main`.

### 1. L’outline est un plan de titres, pas une description du contenu

- `OUTLINE.en.md` (5 488 octets) liste, pour chaque carnet, des titres de sections ; il ne décrit ni le code, ni les exercices, ni les conditions d’exécution.
- Volume mesuré : **486 cellules markdown** (92 815 mots, de 4 217 dans 01 à 7 184 dans 09), **309 cellules de code**, **431 fonctions ou classes** définies au niveau supérieur, **70 cellules** fixant une graine explicite (`np.random.seed`, `default_rng` ou `RandomState`).
- Titres réels (`## N.`) contre outline :
  - 11 carnets portent tous leurs titres numérotés (01–04, 06, 09–11, 13, 15, 16), mais aucun ne reprend les titres de l’outline verbatim (04 en approche : 4 titres sur 5, « action » devenant « acting »).
  - 6 carnets en portent moins : 05 (seulement `## 5.` et `## 6.` ; sections 1–4 en prose sans titre), 07 et 12 (aucun titre numéroté), 08 (aucun, seulement trois H3), 14 (sections 1 et 5 sans titre), 17 (sections 3 et 4 sans titre).
  - Le carnet 05 ajoute une section 6 « Turning planning experience into training data » (SWiRL, texte seul, sans code) absente de l’outline ; le carnet 13 remplace la section « IMO gold: Gemini’s path » par « Trade-offs between natural-language reasoning and formal proof ».
- Le trio final `## Summary` → `## Exercises` → `## References` est présent dans les 17 carnets ; la checklist `- [ ]` du résumé manque dans 08 et 16.

### 2. Chemins, volume et dépendances (chemins relatifs à `notebooks-en/`)

| N | Carnet | Octets | MD / code | Cellules avec `client.chat(` | Hors numpy + matplotlib | Notes (`papers/lecture-NN/NOTES.en.md`) |
|---|---|---|---|---|---|---|
| 01 | `part1-foundation/01-course-overview.ipynb` | 54 306 | 22 / 16 | 2 (c.5, c.36) | — | lecture-01 (20 243 o) |
| 02 | `part1-foundation/02-test-time-compute.ipynb` | 67 851 | 31 / 15 | 1 (c.39) | — | lecture-02 (29 941 o) |
| 03 | `part1-foundation/03-robust-verification.ipynb` | 73 447 | 25 / 21 | 1 (c.35) | scipy, torch | lecture-03 (29 795 o) |
| 04 | `part1-foundation/04-tool-code-feedback.ipynb` | 75 162 | 30 / 17 | 3 (c.14, 33, 36) | — | lecture-04 (28 531 o) |
| 05 | `part1-foundation/05-multi-step-planning.ipynb` | 77 137 | 33 / 19 | 2 (c.10, 23) | networkx | lecture-05 (30 864 o) |
| 06 | `part2-training/06-train-time-scaling-rl.ipynb` | 71 809 | 25 / 21 | 1 (c.12) | torch | lecture-06 (24 398 o) |
| 07 | `part2-training/07-open-ended-evolution.ipynb` | 76 733 | 33 / 20 | 2 (c.18, 25) | — | lecture-07 (24 170 o) |
| 08 | `part2-training/08-search-deep-research.ipynb` | 78 973 | 34 / 20 | 3 (c.35, 39, 43) | — | lecture-08 (23 369 o) |
| 09 | `part2-training/09-post-training-evolution.ipynb` | 83 035 | 36 / 17 | 2 (c.36, 39) | — | lecture-09 (24 260 o) |
| 10 | `part3-engineering/10-swe-agents.ipynb` | 62 424 | 26 / 15 | 2 (c.31, 32) | subprocess, tempfile (stdlib) | lecture-10 (32 106 o) |
| 11 | `part3-engineering/11-agent-memory.ipynb` | 85 995 | 26 / 25 | 2 (c.17, 45) | scipy, torch | lecture-11 (30 830 o) |
| 14 | `part3-engineering/14-agent-evaluation.ipynb` | 63 846 | 28 / 19 | 1 (c.34) | scipy | lecture-14 (26 139 o) |
| 12 | `part4-frontiers/12-llm-reasoning.ipynb` | 62 686 | 31 / 15 | 1 (c.8) | — | lecture-12 (23 128 o) |
| 13 | `part4-frontiers/13-alphaproof-math.ipynb` | 73 736 | 23 / 20 | 1 (c.31) | — | lecture-13 (24 496 o) |
| 15 | `part4-frontiers/15-autonomy-agents.ipynb` | 57 100 | 22 / 17 | 1 (c.11) | — | lecture-15 (27 742 o) |
| 16 | `part4-frontiers/16-multimodal-robotics.ipynb` | 73 991 | 33 / 18 | 1 (c.41) | torch | lecture-16 (21 381 o) |
| 17 | `part4-frontiers/17-future-research.ipynb` | 75 452 | 28 / 14 | 1 (c.31) | networkx | lecture-17 (31 103 o) |

Les 17 notes anglaises (`NOTES.en.md`, 452 496 octets au total) sont annoncées comme la matière première des carnets ; seul l’en-tête de `lecture-01` a été lu, pas leur contenu.

### 3. Contenu exécutable — ce que le code construit réellement

Lu dans les définitions (noms mesurés) :

- **Partie 1.** 01 : `AgentLoop` (`step`, `run`), `parse_response`, outils `calc`/`reverse`, cerveau scripté, comptage d’appels d’outils, carte du cours. 02 : benchmark synthétique, estimateur pass@k non biaisé, ajustement de loi de puissance, vote majoritaire biaisé, allocation de budget par difficulté, recherche en grille/aléatoire sur 96 configurations. 03 : générateur de solutions à étapes, vérifieur MLP (torch), réductions PRM (produit, minimum), auto-étiquetage Math-Shepherd (HE/SE), estimation d’exactitude des vérifieurs sans étiquettes (`scipy.optimize.least_squares`). 04 : `MiniWiki`, `run_react`, `run_tests`, récompense RLEF, `code_to_fn` (`exec`), prompts Constitutional AI. 05 : contrôleur ADaPT, `lat_search` (LATS : UCT, expansion, sauvegarde de valeur) sur le jeu « 24 », numéros d’étape SPRINT (`networkx`), Thompson sampling « élargir ou approfondir ».
- **Partie 2.** 06 : STaR (générer/filtrer/rationaliser), avantage GRPO, KL non biaisé, perte GRPO/PPO clippée, DAPO (Clip-Higher, échantillonnage dynamique, perte par jeton, façonnement de longueur), entraînement d’une politique jouet (torch). 07 : ADAS (`compile_agent` par `exec`, `adas_loop`), boucle « AI Scientist », mutation par diff façon AlphaEvolve (approximation de sin x + 0.5 cos 2x), démonstration de reward hacking et reprise avec jeu de validation. 08 : 3 programmes corrects et 6 défectueux (test de primalité), signature de comportement et regroupement (échantillonner-filtrer-regrouper), simulation de taux de résolution log-linéaire, Search-o1 (jetons `<|begin_search_query|>`), RAG simple contre workflow de deep research. 09 : continuateur, pertes SFT/RLHF/GRPO, `ppo_step`/`grpo_update`, RL sur trajectoires (récompense finale contre récompense par jalon), `reinforce_grad`, vérification par réécriture.
- **Partie 3.** 10 : couverture par répétition, sélection de kernels (`fast_p`), deux harnais de mesure, dépôt temporaire (`tempfile`) exécuté par `subprocess` (`sys.executable`), machine à états « test » et machine à états « édition », vérification oracule indépendante. 11 : politiques d’éviction (FIFO, importance, LRU), `MainContext`/`ExternalContext`, agent MemGPT (`ingest`, `maintain`, `ask`), `TinyGPT` avec clés/valeurs virtuelles (torch), objectif NTP contre distillation de contexte, calculs CacheBlend (attention, recalcul, corrélation inter-couches). 14 : ajustement logistique d’horizon temporel (numpy/scipy), régression date de sortie, revue en aveugle, biais de position d’un juge LLM, harnais (8 tâches, 5 outils, agent « le LLM décide », agrégation pass@1).
- **Partie 4.** 12 : prompts standard/CoT, self-consistency, vote par grappes (distance d’édition), température et diversité, émergence selon la métrique. 13 : `GeoEngine` (chaînage avant sur clauses de Horn), vérificateur de preuve ligne à ligne, démonstration de falsification, recherche DFS de preuve, boucle « le LLM propose, le vérificateur garde ». 15 : modèle multiplicatif de fiabilité, `NoisyBrain` (LLM + erreur 35 %), auto-vérification faible (94 %), boucle self-check/retry, points de reprise, escalade par seuil, protocole de contrôle avec budget d’audit. 16 : jetons d’action façon RT-2 (7 dimensions × 256 classes), classes quantiles contre min-max, `MiniVLA` et co-fine-tuning (torch), trajectoire de téléopération synthétique, masque d’attention, démo « Plan + Action ». 17 : pile de capacités, lecture d’`OUTLINE.md`, graphe de dépendances de concepts (`networkx`), horizons temporels par génération, inventaire de 10 problèmes ouverts, simulation Goodhart, coût de coordination multi-agents, conseiller de recherche (LLM).

### 4. Exercices et livrables — 51 exercices, 3 par carnet

Forme mesurée :
- **45 exercices** dans 15 carnets : une cellule de code par exercice, **réponse de référence déjà remplie** ; la cellule s’exécute telle quelle et ses assertions passent sans travail étudiant. La consigne, identique partout (« You may ask an AI to explain the idea. Do not ask it to finish the exercise for you. »), demande de compléter sur papier d’abord.
- **6 exercices** (carnets 02 et 10) : seulement des blocs de code markdown à trous `____`, sans cellule exécutable.
- **125 assertions** dans les sections d’exercices, dont 10 dans les blocs markdown de 02 et 10 ; un `Hint` par exercice dans 16 carnets (3 chacun), indices en commentaire `# Hint:` dans le carnet 12.
- **2 exercices dépendent de l’API LLM** : 01 exercice 3 (appel simple contre boucle) et 11 exercice 1 (résumé récursif via `client.chat`).

| N | Exercice 1 | Exercice 2 | Exercice 3 |
|---|---|---|---|
| 01 | Boucle `TinyLoop` : observation réécrite, message d’échec (3 asserts) | `parse_action` : `(kind, name, args)`, priorité `Final Answer` (6 asserts) | `count_tool_calls` : boucle > 1 appel, appel simple = 0 (3 asserts, **API**) |
| 02 | Estimateur pass@k non biaisé, pass@5 ≈ 0,806 (2 asserts) | Exposant de loi de puissance proche de −0,4 (1 assert) | Plateau du vote majoritaire (1 assert) |
| 03 | Réductions produit et minimum d’un PRM (2 asserts) | Estimations dure et souple (HE/SE) (2 asserts) | Sélecteur par vérifieur (A) contre vote (B) (2 asserts) |
| 04 | Une étape ReAct complète (1 assert) | `LookupEngine` à curseur (3 asserts) | Récompense RLEF avec terme KL (3 asserts) |
| 05 | Formule UCT, 4ᵉ enfant sélectionné (indice 3) (1 assert) | Sauvegarde de valeur, moyenne incrémentale (2 asserts) | Numéros d’étape SPRINT, S5 = 2 (2 asserts) |
| 06 | Avantage GRPO dans le groupe (2 asserts) | Objectif clippé, trois cas (3 asserts) | Filtrage STaR et vivier rationalisé (4 asserts) |
| 07 | `select_top_k` et mise à jour d’archive (4 asserts) | `compile_agent` par `exec`, (7,8) → « 56 » (2 asserts) | Seuil de revue et moyenne des revues (3 asserts) |
| 08 | Filtre par tests d’exemple, un survivant (2 asserts) | Regroupement par signature, plus grande grappe [0,1] (2 asserts) | Extraction de requêtes et injection de résultats (3 asserts) |
| 09 | Classification des 4 étapes de post-entraînement (6 asserts) | Avantage intra-groupe et signal nul (5 asserts) | Récompense de trajectoire contre jalons (4 asserts) |
| 10 | `trajectory_success(p, r, eta)` (2 asserts) | `fast_p` au seuil p (3 asserts) | `vote_select`, indice 1 (1 assert) |
| 11 | `should_flush` et résumé récursif (3 asserts, **API**) | Top r % de déviation KV, corrélation de Spearman (2 asserts) | KL de distillation de contexte (1 assert) |
| 14 | Ajustement d’horizon à 50 %, h ≈ 1 h (2 asserts) | Taux de victoire 0,5625, A_HA < A_HH (2 asserts) | Couverture de nuggets (1 assert) |
| 12 | Expression régulière de réponse et p_step**L (3 asserts) | Vote majoritaire et distance d’édition (4 asserts) | Métriques d’émergence (2 asserts) |
| 13 | Vérificateur ligne à ligne, ligne falsifiée rejetée (2 asserts) | `find_proof` en DFS avec retour arrière (4 asserts) | `parse_steps` et vérification en ordre (2 asserts) |
| 15 | Fiabilité multiplicative 0,9⁵ (2 asserts) | Transfert humain au seuil, (2, 3) (1 assert) | Budget d’audit par suspicion, [1, 3] (1 assert) |
| 16 | Classes quantiles (1–99 %) et aller-retour (2 asserts) | Chaîne de jetons d’action, 8 entiers (2 asserts) | Masquage du vocabulaire d’action (3 asserts) |
| 17 | Problème ouvert vers leçons (L11, L15) (2 asserts) | Horizon temporel METR à 50 %/80 % (2 asserts) | Point de divergence de Goodhart (2 asserts) |

### 5. Limites et écarts mesurés

1. **Aucune sortie committée.** Les 17 carnets anglais ont `execution_count` nul dans toutes leurs cellules de code et zéro `outputs` (309 cellules) ; les cellules à figure (`matplotlib`) n’ont pas de figure enregistrée. Les jumeaux chinois (`notebooks/`) ont les mêmes comptes de cellules par carnet et, eux aussi, zéro sortie ; leur contenu n’a pas été relevé.
2. **Le README « RAPPORTE » deux états qui ne se recoupent pas** : « Execution | Real-API execution verified across the course » et, dans la feuille de route, « Widen real-API verification across all notebooks ». Aucun run n’est publié dans le dépôt ; le seul workflow (`.github/workflows/deploy.yml`) installe Node, construit `web/` et déploie Pages — il n’exécute aucun carnet.
3. **Dépendance à une API LLM réelle.** 27 cellules contiennent un appel `client.chat(` (1 à 3 par carnet) via `llm_client.py` : point d’accès par défaut `https://api.deepseek.com`, modèle par défaut `deepseek-v4-flash`, clé lue dans `AGENT_LLM_API_KEY` ou `ANTHROPIC_API_KEY`. Sans clé valide, la fonction lève une erreur (401 puis `RuntimeError`, autre code puis `raise_for_status`) ; aucun repli. Chaque carnet construit son client (`get_llm()`) une fois, sauf 04 (deux cellules). Seule la cellule 03 (c.35) enveloppe l’appel dans un `try/except` (lecture directe) ; 05 (c.23) et 07 (c.25) portent aussi un `try/except`, mais l’ordre des lignes relevé le place sur le décodage, avant l’appel ; ailleurs, l’échec interrompt la cellule.
4. **Mode « scripted » fantôme.** Le guide d’écriture (`.claude/CLAUDE.en.md`) prescrit à la fois « fail rather than return a placeholder answer » et un « `llm_client` scripted mode » pour les démos hors-ligne ; le `llm_client.py` épinglé n’implémente que le premier (aucun paramètre de mode). Les carnets gardent des traces de l’ancien mode : 22 blocs `if False:`, 2 blocs `if True:` forcés (05, 07), des commentaires et chaînes imprimées annonçant « scripted », et un commentaire citant `force_scripted=True` (01, c.4 ; aucun appel ne passe ce paramètre).
5. **Dépendances non déclarées.** `requirements.txt` liste numpy, matplotlib, torch, transformers, datasets, requests ; `scipy` (03, 11, 14) et `networkx` (05, 17) sont importés sans y figurer, tandis que `transformers` et `datasets` n’apparaissent dans aucun code des carnets anglais (recherche de sous-chaîne : 0). Une éventuelle dépendance transitive tirée par torch/datasets n’a pas été vérifiée.
6. **Exécution de code produit.** 04 (c.28, `code_to_fn`) et 07 (`compile_agent`, appelé sur du source produit par le modèle en mode réel) passent du texte à `exec` sans bac à sable ; 10 exécute `subprocess.run([sys.executable, "_run_test.py"], cwd=repo_dir)` dans un dossier temporaire. À prendre en compte avant toute réutilisation.
7. **Non relevé** : corps des 17 notes de lecture au-delà de l’en-tête de `lecture-01`, contenu du lecteur web (`web/`, build committé sous `docs/`), PDF des articles (gitignorés, reproductibles par `scripts/download_papers.py`).
8. **Non exécuté.** Ce relevé est une lecture de source : aucun carnet n’a été lancé, aucune valeur affichée par une cellule n’a été observée. Les chiffres cités sont des comptages sur le JSON ; les assertions décrites sont celles du code, pas un résultat de test.
