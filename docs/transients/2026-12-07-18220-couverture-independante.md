# Analyse indépendante de couverture — CoursIA et huit catalogues

> RAPPORT — 2026-12-07 — comparaison bornée de couverture pour #18220 — figé

## Périmètre et méthode

Cette analyse distingue (a) thèmes présents dans les huit inventaires externes, (b) preuves ponctuelles de contenu dans CoursIA, (c) sujets qui demandent encore une vérification. Elle ne mesure pas l’exhaustivité pédagogique du dépôt. Un titre, un nom de fichier ou un résultat de recherche ne suffit pas à prouver la profondeur d’un enseignement ni l’absence d’un thème.

Les huit fiches datées sont conservées dans `docs/transients/2026-12-07-18220-<slug>.md` : `ai-agent-guidebook`, `zero-to-ai`, `generative-ai`, `ml-ai-engineering-cookbook`, `100-days-ai-engineer`, `robot-learning-from-scratch`, `self-improving-agent-notebook` et `start-ai-engineering`. Elles combinent des lectures intégrales et des inventaires bornés; leurs méthodes et limites détaillées font foi. En particulier, le cookbook comporte 64 carnets, dont les 35 des modules 08–16 lus intégralement; Generative-AI comprend 5 carnets et 3 roadmaps lus; Self-Improving comprend 17 carnets anglais lus; 100Days a une analyse approfondie mais non intégrale de 100 checklists et 14 revues; Zero-to-AI compte 2 478 carnets, sans lecture intégrale de tous; Robot Learning documente les leçons inspectées mais pas les 70 dossiers journaliers individuellement; le guidebook décrit 107 Markdown mais laisse plusieurs corps et artefacts non-Markdown hors périmètre; Start AI Engineering est épinglé à un SHA vérifié, mais ses liens externes et autres fichiers ne sont pas audités.

Les inventaires sont donc substantiellement approfondis, mais ne constituent pas une extraction exhaustive de chaque artefact de ces huit dépôts.


La recherche sémantique du corpus CoursIA est explicitement partielle et périmée (collection writer-less, couverture éligible mesurée à 2 222/7 510, soit 29,6 %, liveness 48 %). Elle sert à trouver des candidats, jamais à prouver une absence. Les vérifications de contenu ci-dessous reposent sur les cellules/sections lues, pas seulement sur les résultats de cette recherche.

## Couverture directement étayée

### RAG : retrieval, classement et mesure

Les inventaires `2026-12-07-18220-ml-ai-engineering-cookbook.md` (modules 10, lignes 74–79) et `2026-12-07-18220-zero-to-ai.md` (phases 05–08, lignes 20–23 et modules détaillés 90–95) annoncent embeddings, bases vectorielles et RAG; le Cookbook ajoute Recall@k, MRR, index, recherche hybride et reranking.

Dans CoursIA, `MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/RAG-02-Retrieval-Avance-Python.ipynb` (nommé `02-Retrieval-Avance` à la date de ce rapport, renommage #31804) contient les cellules markdown `df441695` et `fa3463d5` sur Recall@k/nDCG@k, bi-encoder, HyDE et cross-encoder, et une section 5 avec benchmark comparatif. `RAG-01-Hands-On-Grounding-Python`, cellule `7540adfd`, met en œuvre un corpus, la recherche sémantique, des filtres et un index vectoriel.

**Classement : couverture étayée** des notions de retrieval/ranking et de comparaison. Pas de preuve ici que chaque méthode externe (p. ex. MRR, RAGAS, MMR ou filtres avancés) soit enseignée de manière équivalente.

### Abstention face aux questions hors corpus

Dans `02-Retrieval-Avance.ipynb`, cellules markdown `fa3463d5` et `34885014`, puis code `05e0f46f`, le corpus et l’exercice traitent les questions hors corpus et l’abstention. L’exercice demeure un TODO étudiant.

**Classement : couverture partielle** — le problème pédagogique est explicitement présenté, mais cette vérification n’établit pas une solution complète ni une calibration/mesure de l’abstention.

### Transformer et mini-modèle de langage

Les inventaires cookbook (modules 09 et 15), `100DaysOfAIEngineer` (semaines 8–9) et Self-Improving Agent (carnets 02 et 12) annoncent attention, Transformers, modèles de langage et raisonnement.

Dans `MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4-Attention-Transformer-From-Scratch.ipynb`, la cellule d’introduction documente encodages positionnels, attention mono/multi-tête, masque causal, bloc Transformer et mini-GPT entraîné; la référence d’identifiant `titre` de la version précédente était invalide.

**Classement : couverture étayée** de cette séquence précise. Cela ne prouve pas la couverture de tous les modèles ou techniques cités par les catalogues.

## Qualification complémentaire par lecture directe (06/12/2026)

Les lectures suivantes sont faites sur `origin/main` du worktree isolé `D:/Dev/CoursIA-18220-catalogs-20261204` (HEAD `0e476ae066e8`), pas sur le clone principal en retard. Elles qualifient le contenu pédagogique des candidats, sans certifier que chaque catalogue externe est exhaustif.

### Couvertures directement étayées

- **Agents, outils et orchestration.** `MyIA.AI.Notebooks/GenAI/Texte/13_Agentic_Orchestration.ipynb` expose trois moteurs par schémas JSON de function-calling, implémente une boucle ReAct bornée avec observations et garde-fou, puis demande des exercices d’ajout d’outil, de budget et de chaînage multi-outils. `13b_Agent_Evaluation.ipynb` mesure succès sur une suite de tâches vérifiées mécaniquement, coûts (tours/outils/tokens/latence), ablation et résistance à l’injection via contenu d’outil. **Couverture étayée** des agents outillés et de leur évaluation, pas preuve d’équivalence à chaque architecture/framework des catalogues.
- **Sécurité LLM / red-teaming.** `MyIA.AI.Notebooks/GenAI/Texte/09b_Prompt_Security_RedTeam.ipynb` confronte injections directe/indirecte et jailbreak au routeur self-hosted, compare délimitation et filtrage et construit une suite rejouable; ses mesures sont explicitement propres au modèle et aux scénarios choisis. La série `MyIA.AI.Notebooks/GenAI/Security/` étend le parcours à l’injection dans descriptions d’outils MCP, au rug pull et aux collisions de noms, aux jailbreaks, à l’empoisonnement RAG/entraînement, au typosquatting/intégrité des dépendances et aux permissions/bac à sable d’agents. Elle mesure aussi la séparation plan/données; des limites observées comprennent l’exfiltration possible par écritures autorisées et l’échelle limitée de certains bancs. **Couverture étayée** de ces menaces et défenses précises, non d’une couverture générale de la sécurité IA ni de tous référentiels OWASP.
- **Prompts et données structurées.** `02_PromptEngineering.ipynb` traite zero-/few-shot, CoT, self-refine et mesure de contraintes; `03_Structured_Outputs.ipynb` traite JSON Schema, sorties structurées, Pydantic, validation et exemples/exercices sur absence, types et erreurs. **Couverture étayée** des pratiques effectivement présentes.
- **Quantification / inférence locale.** `11_Quantization.ipynb` couvre calcul de mémoire, BitsAndBytes INT8/INT4, recette GPTQ, déploiement vLLM, qualité et compromis, avec exercices. `10b_Inference_Mechanics.ipynb`, `10h_Roofline_Memory_Bandwidth.ipynb` et `LLMs-Locaux-Serving/` sont des prolongements; une couverture complète de l’exploitation du serving reste à comparer au contenu externe.
- **Observabilité et déploiement d’infrastructure GenAI.** `MyIA.AI.Notebooks/Probas/PyMC/PyMC-Observabilite-OTel.ipynb` instruit les traces/spans OpenTelemetry, leur hiérarchie, attributs de configuration, compilation/échantillonnage, export console et capture mémoire, avec exercices d’instrumentation. `MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-04-Filters-Observability-Python.ipynb` ajoute filtres de fonctions/prompts, logging, conventions `gen_ai.*` et un exercice de span personnalisé comparant latences cache-hit/cache-miss. `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/03-Aspire-Observabilite.ipynb` couvre Serilog structuré, corrélation logs-traces, `ActivitySource`, métriques et export OTLP vers un dashboard Aspire, avec exercices. `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment/README.md` documente aussi la gestion et surveillance de services Docker ainsi que le déploiement local de l’infrastructure GenAI. **Couverture étayée** de l’observabilité applicative et d’opérations locales de services; pas preuve d’un cursus complet MLOps.
- **Prévision temporelle.** `MyIA.AI.Notebooks/ML/ML.Net/ML-05-TimeSeries-Python.ipynb` couvre une série de ventes, séparation temporelle et méthodes STL/SARIMA, avec exercices. **Couverture étayée** pour cet exemple de forecast; pas nécessairement les outils précis des catalogues.
- **Décision non générative / démonstration apparentée à JEPA.** `MyIA.AI.Notebooks/GenAI/Texte/03d_JEPA_PredictionLatente_System1.ipynb` mesure, sur 60 cas déterministes, un moteur non autorégressif à choix fermé et le compare à une baseline aléatoire; il documente notamment l’échec sur la négation et le fait que les benchmarks annoncés par la fiche ne sont pas validés. **Couverture étayée** de cette démonstration et de sa mesure locale; cela ne prouve ni une formation générale JEPA/V-JEPA, ni VLA/robotique.
- **Sim-to-real / RL.** `MyIA.AI.Notebooks/RL/RL-18-Randomisation-Domaine-Sim-to-Real-Python.ipynb` entraîne A2C sur CartPole paramétrable, compare politiques avec/sans domain randomization sur interpolation/extrapolation, teste latence et dimensions physiques non vues; exercices sur curriculum et transfert zéro-shot. **Couverture étayée** du principe sim-to-real en simulation contrôlée; ce n’est pas une preuve de robot matériel, VLA, manipulation ou déploiement edge.
- **Causalité.** `MyIA.AI.Notebooks/Probas/Causalite/Causalite-02-DoWhy-Estimand-Intervention-Python.ipynb` distingue association et intervention, identifie un estimand, mesure le biais de confusion et teste la sensibilité au graphe; `Causalite-07-Quasi-Experimentales-Python.ipynb` couvre DiD, contrôle synthétique, RDD et variables instrumentales avec effets vrais simulés. **Couverture étayée** de l’inférence causale et de méthodes quasi-expérimentales.
- **Génération/diffusion.** Inventaire de chemins : `3.6-Modeles-Generatifs.ipynb` et `3.6c-Modeles-Generatifs-Diffusion-from-scratch.ipynb` existent. **Candidat identifié seulement** dans cette passe; contenus internes non lus, donc non classé en couverture.

### Pli précis restant à instruire, non « absence » générale

- **Segmentation sémantique d’images** : lecture de l’index complet `MyIA.AI.Notebooks/ML/DataScienceWithAgents/04-Vision/README.md` (parcours 4.1–4.6 et approfondissements) : la série présente CNN, transfert et détection (from scratch, anchor-free, Focal Loss, torchvision, Ultralytics, scènes difficiles/adversariales), sans annoncer de segmentation d’images. La recherche de contenu dans cette série retourne 14 fichiers, tous liés à la détection ou à l’index; les correspondances « segmentation » sont du vocabulaire de détection/camouflage, pas un cours de segmentation. **Pli confirmé dans le périmètre de la série 04-Vision**; l’absence d’un enseignement ailleurs dans le dépôt reste non démontrée. La source externe `100DaysOfAIEngineer` annonce segmentation sémantique et d’instances (catalogue, lignes 19–20); cela soutient le pli thématique sans prouver l’équivalence d’exercices. Une recherche de contenu lexicale à l’échelle de `MyIA.AI.Notebooks` a remonté beaucoup de faux positifs (dont SIG, segmentation audio, marqueurs base64) et n’est donc pas une mesure d’absence globale.
- **Robotique incarnée / VLA / transfert sur matériel réel** : la lecture directe établit une leçon sim-to-real sur CartPole, mais non robotique physique ou VLA. Classer **partiel/non établi**, pas absent.
- **MLOps au sens large** : l’index de `MyIA.AI.Notebooks/ML/DataScienceWithAgents/07-Orchestration-d-Agents/README.md` annonce MLflow et Optuna; les Labs 13–14 portent sur recherche SOTA et ablation/raffinement, et les Labs 16–17 sur un agent data et son pipeline de production. Vérification des notebooks : le Lab 14 estime l’importance des blocs via un LLM, sans ablation expérimentale mesurée; le Lab 16 met en œuvre un agent NL→SQL/Python, puis une jambe BigQuery/BQML réelle conditionnée par des credentials, tandis que son chemin de production simulé ne constitue pas un déploiement Vertex AI. Le README affirme un objectif de déploiement BigQuery/Vertex AI, mais les lectures ici ne prouvent pas ce déploiement. **Couverture partielle** de pipelines d’agents et d’intégration BigQuery/BQML; utilisation réelle de MLflow/Optuna, tracking/registry, Vertex AI et CI/CD non établie. Comparer les exercices externes avant de formuler un pli plus précis.
- **RAG et retrieval** : déjà qualifiés lignes 21–27 ci-dessus; ne pas le recompter comme pli absent.

## Candidats externes restant à qualifier

Les fiches externes ont été approfondies depuis la première rédaction de cette note, mais leur profondeur de lecture diffère selon les dépôts. Les thèmes des tableaux ci-dessous peuvent donc orienter une comparaison ciblée; ils ne constituent pas une matrice exhaustive de toutes les ressources ou de toutes les catégories antérieurement proposées. `start-ai-engineering` est désormais épinglé à une révision vérifiée. Aucune de ces limites ne permet de conclure à l’absence globale d’un thème dans CoursIA.

### Comparaison indépendante des candidats de plis

| Catégorie externe | Preuve CoursIA relue | Conclusion bornée |
| --- | --- | --- |
| Segmentation d’images | `04-Vision/README.md` et recherche de contenu dans la série : parcours entier décrit comme détection; aucun enseignement de segmentation n’y est établi. Le catalogue `100Days` annonce segmentation sémantique et d’instances. | **Pli confirmé dans 04-Vision**; hors-série à vérifier. |
| Robotique / VLA | `RL-18` : A2C/CartPole et domain randomization, transfert uniquement en simulation. | **Partiel**; VLA, robot matériel, manipulation et safety layer non établis. |
| MLOps | `09e_Production_Exploitation` : coûts, shadow/canary, rollback, SLO; service RAG FastAPI/Gradio testé; registre/pipeline QuantConnect documenté. Le Cookbook annonce MLflow tracking, registry, promotions, lineage et pipeline. | **Couverture adjacente réelle**, mais exercices MLflow/model registry/CI-CD ne sont pas prouvés équivalents; pli à préciser sur cycle de vie ML hors exploitation LLM. |
| NLP moderne | L’index `MyIA.AI.Notebooks/NLP/README.md` décrit une progression plate 01–11 : analyse linguistique, modèles n-grammes, CRF, PCFG/CYK, HMM/Viterbi, recherche d’information, représentations distributionnelles, Word2Vec/FastText et classification Naive Bayes/logistique. Le NER est présent dans le carnet 01 (pipeline spaCy et mesure sur jeu d’or, 2/5 strictement corrects) et l’étiquetage séquentiel est approfondi par le CRF du carnet 03 : ne pas les déclarer absents. En revanche, la progression ne décrit pas de tâches de génération/compréhension comme traduction, résumé ou question-réponse, ni de fine-tuning de modèles préentraînés; la recherche exacte dans les notebooks numérotés n’a trouvé aucune occurrence pertinente hors bruit. `100Days` annonce NER, modèles séquentiels/attention et plusieurs tâches avancées (fiche `2026-12-07-18220-100-days-ai-engineer.md`, lignes 21–27). Le cookbook décrit NLP classique, Transformers, BERT/GPT, RAG et agents (fiche `2026-12-07-18220-ml-ai-engineering-cookbook.md`, lignes 60–80). | **Pli candidat circonscrit** : prolonger la progression au-delà des fondations NLP classiques vers des tâches modernes de compréhension/génération ou l’adaptation évaluée d’un modèle préentraîné. Constat limité à la série NLP et aux tâches vérifiées; aucune absence globale du dépôt n’est établie, et les ressources détaillées du catalogue externe restent à comparer. |
| SQL et ingénierie des données | Lab4 nettoyage Pandas; Lab16 BigQuery/BQML conditionnel aux identifiants. | **Partiel/adjacent**; SQL avancé, orchestration (Airflow/Spark/dbt/Kafka) non établis dans les éléments lus. |
| Validation matérielle et benchmarks système | Pas d’inventaire exhaustif ciblé des notebooks GPU. | **Non évalué**; ne pas recopier le « 0 noyau » de l’audit par titres comme absence confirmée. |
| Cloud/DevOps | Déploiement local Docker GenAI, Aspire pour orchestration/observabilité applicative. | **Couverture locale réelle**; Kubernetes/Terraform/cloud ne sont pas établis par les lectures ciblées, pli à valider. |
| Préparation aux entretiens / quiz | Les catalogues annoncent quiz, drills et préparation; aucun inventaire complet des 100 checklists/journaux externes ni vérification globale du dépôt sur ce thème. | **Candidat**, distinct de l’auto-évaluation déjà portée par #18207/#18223; préciser après comparaison de contenu. |

Cette matrice ne prétend pas reprendre exhaustivement les 65 catégories du classement antérieur. Elle sépare les constats indépendants vérifiés des catégories seulement reprises de cet audit; elle sert à corriger les formulations excessives du complément, pas à ouvrir des filles supplémentaires.

## État de la comparaison avec #18220

Le body de l’issue et ses commentaires ont été lus et le complément distant a été modifié le 06/12, selon le relevé de session précédent. Cette note corrige les descriptions des inventaires et maintient les conclusions prudentes; **elle ne constitue pas une relecture actuelle du fil GitHub**, qui doit être faite avant tout nouvel edit distant. Aucun nouvel edit, commentaire ou issue fille n’a été publié dans cette passe documentaire.

## Ce qui ne peut pas être conclu

1. Aucun thème n’est déclaré **absent** de CoursIA sur la seule base de ce travail; segmentation sémantique est confirmée comme pli dans 04-Vision, mais l’absence globale dans le dépôt n’est pas établie.
2. L’existence d’un carnet ou d’un répertoire ne mesure pas à elle seule sa profondeur, son actualité, son exécutabilité ni l’équivalence à un catalogue.
3. Les rapprochements proposés n’impliquent pas de copier les cursus externes; comparer des notions, exercices et livrables précis.
4. Les inventaires externes, dont la profondeur de lecture varie (lignes 7–16 des fiches citées ci-dessus), et la recherche sémantique périmée bornent toute conclusion exhaustive.

## Étapes nécessaires avant de déclarer les lacunes

- Compléter au besoin les segments explicitement non lus dans chaque fiche, en priorisant ceux qui pourraient changer une conclusion de couverture.
- Comparer des exercices et livrables concrets, pas seulement les noms de sujets, aux éléments CoursIA lus.
- Pour une absence globale, vérifier les carnets voisins et leur contenu, pas seulement `ls-tree` ou la recherche sémantique.
- Avant toute autre modification de #18220, relire à la source son body complet, tous les commentaires et reviews actuels, puis confronter chaque proposition au diff/aux livrables en cours.

**Bilan mesuré mis à jour :** plusieurs catégories sont étayées par lecture directe (RAG/retrieval, Transformers, agents/évaluation, sécurité LLM, prompting/sorties structurées, quantification, observabilité applicative et exploitation locale, séries temporelles, démonstration apparentée à JEPA, sim-to-real en simulation et causalité); l’abstention hors corpus reste partielle. L’orchestration d’agents et BigQuery/BQML ont des éléments partiels; la présence effective de MLflow/Optuna, registry, Vertex AI et CI/CD n’est pas établie. La segmentation sémantique est confirmée comme pli circonscrit à 04-Vision; son absence globale n’est pas démontrée. Robotique physique/VLA et MLOps complet restent non établis. Aucun catalogue externe n’a encore été comparé intégralement notion par notion.

## Périmètre antérieur et limites documentées

L’analyse sémantique du corpus CoursIA est partielle et périmée (mesure 2 222/7 510 documents éligibles, 29,6 %, liveness 48 %); elle sert à trouver des candidats, jamais à prouver une absence. Les inventaires externes sont décrits aux lignes 7–16 ci-dessus.

### Vérification ciblée de segmentation — 06/12/2026

Une recherche sémantique supplémentaire a renvoyé des résultats non concluants et a confirmé que la collection est writer-less, avec une liveness mesurée à 48 %; ces résultats ne sont pas une preuve d’absence. Les résultats pertinents étaient des faux amis (UNETLoader, segmentation audio). Indépendamment de cette recherche, la lecture de l’index de série et le contrôle ciblé des 14 fichiers retournés dans 04-Vision établissent que son parcours documenté porte sur la détection et non la segmentation : le pli est donc confirmé pour cette série. Une recherche exhaustive de tout le dépôt n’a pas été faite; aucune absence globale n’est affirmée.
