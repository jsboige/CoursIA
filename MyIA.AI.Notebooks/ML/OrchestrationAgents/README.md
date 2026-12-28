# OrchestrationAgents (07) — Agents IA pour la data science avec Google ADK

[← ML (famille parente)](../README.md) | [AgentsDonnees (06, prérequis)](../AgentsDonnees/README.md) | [ML.NET (C#) →](../ML.Net/README.md)

Le projet final livre un rapport. Quelques lignes plus haut, le planificateur annonce zéro étape, l’exécuteur répond `OK` et le vérificateur demande une révision. Si vous deviez transmettre ce rapport, quelle partie signeriez-vous ?

Des cadres comme AutoGPT, CrewAI ou Google ADK proposent d’orchestrer des agents ; cette série utilise ADK pour étudier leur application à la science des données. Les premiers ateliers apprennent à poser une question à un agent qui sait consulter une table. Ici, le travail se répartit. Un agent propose une marche à suivre, un autre écrit un programme, un exécuteur en recueille la sortie et un vérificateur juge la réponse. Cette division rend visible le chemin d’un chiffre. Elle crée aussi plusieurs occasions de perdre en route la question initiale. **Gardez à côté de la conversation un calcul que vous savez refaire.** C’est lui qui permettra de départager deux réponses plausibles.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour une première lecture, suivez une vente de [l’outil à la réponse](#du-fichier-à-la-question), puis ouvrez [le rapport final](#le-succès-du-projet-final). Pour construire votre propre chaîne, reprenez l’atelier 12 et changez une seule chose à la fois, l’ordre des rôles, la durée de la mémoire ou le budget. Pour évaluer une amélioration de modèle, allez directement à [l’expérience d’ablation](#mesurer-le-poids-dune-colonne).

## Parcours principal — Licence avancée

Les jours reprennent la numérotation des [ateliers de données](../AgentsDonnees/README.md). La série s’adresse aux personnes pratiquant la science des données en Python, aux ingénieurs ML et aux étudiants ayant suivi les jours 1 à 3 ou acquis des bases équivalentes. Il est utile de savoir écrire un regroupement avec pandas, connaître les tableaux NumPy et les notions de machine learning, lire une fonction Python et suivre un appel asynchrone. Les sorties enregistrées permettent de commencer sans service de modèle. Avant de relancer des cellules qui exécutent du code généré, lisez les [précautions d’exécution](#installation-et-exécution--pratique).

### Du fichier à la question

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 08 | [Découvrir ADK](Day4-Foundations/OA-08-ADK-Introduction-Python.ipynb) | Repérer l’agent, le modèle, la session et les événements qui composent un tour. | Jour 4, Python | [Mémoire](#la-mémoire-du-fichier) |
| 09 | [Construire un agent outillé](Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb) | Suivre une question sur les ventes jusqu’au calcul demandé à l’outil. | Jour 4, fonctions pandas | [Ordre des appels](#choisir-le-prochain-intervenant) |
| 10 | [Examiner un fichier](Day5-DS-Star/OA-10-File-Analyzer-Python.ipynb) | Contrôler le profil d’un CSV avant de lui demander un classement. | Jour 5, données manquantes | [Budget](#le-coût-dune-question) |

Dans l’atelier 09, la région Est arrive en tête avec un revenu de 44 451,45. Relevez le nom de la colonne, l’opération d’agrégation et la trace d’appel. Pouvez-vous retrouver le chiffre si vous masquez la réponse rédigée par le modèle ?

L’atelier 10 permet de poser la question un peu plus tôt. Le fichier contient 100 enregistrements et cinq colonnes, avec 6 % de valeurs absentes dans `price`. Six produits sont donc privés de prix. Pour les classer selon le produit du prix par la quantité, faudrait-il les exclure, rechercher les prix ou les estimer ? Le profil indique combien de produits dépendent de ce choix. La formule laisse la décision ouverte.

### Du plan au contrôle indépendant

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 11 | [Boucler entre plan et code](Day5-DS-Star/OA-11-Planner-Coder-Loop-Python.ipynb) | Suivre le passage d’un plan à un programme et comparer le verdict à une agrégation déterministe. | Jour 5, Python asynchrone | [Choix du rôle suivant](#choisir-le-prochain-intervenant) |
| 12 | [Atelier DS-STAR](Day5-DS-Star/OA-12-DS-Star-Workshop-Python.ipynb) | Faire travailler ensemble l’analyseur, le planificateur, le programmeur, l’exécuteur et le vérificateur. | Jour 5, atelier 11 | [Portée du verdict](#le-succès-du-projet-final) |

Cette fois c’est l’Ouest qui arrive en tête, avec environ 2 800,62. Avant d’accuser l’agent de se contredire, comparez les énoncés. L’atelier 11 demande le revenu **moyen** sur un nouvel échantillon de 200 ventes. L’atelier 09 portait sur un total régional. Le changement de grandeur suffirait à rendre les classements incomparables.

Dans l’atelier 12, sur 150 ventes synthétiques, le calcul indépendant avec pandas attribue un revenu total de 59 242,44 à Gadget X. Reprenez ensuite la question mensuelle. Comparez les périodes retenues et les montants mois par mois. Deux séries qui donnent le même total sur la période peuvent répartir les ventes différemment.

## Approfondissements — Master

### Choisir le prochain intervenant

Dans [12b · Orchestration séquentielle](Day5-DS-Star/OA-12b-Sequential-Orchestration-Python.ipynb), l’appelant décide de l’ordre avant de lancer la chaîne. Le passage de quatre rôles à deux modifie le plan déclaré à [l’orchestrateur](utils/adk_orchestrator.py). On peut vérifier la suite des intervenants sans comparer un mot des réponses. Le dernier intervenant reste un modèle. Son approbation a donc besoin du contrôle numérique de l’atelier 12.

Dans [12c · Transfert en cours de tour](Day5-DS-Star/OA-12c-Agent-Handoff-Python.ipynb), un agent peut céder la main avec `transfer_to_agent`. La trace conserve des allers-retours entre programmeur et vérificateur. Essayez de déduire du seul dernier message le nombre de passages nécessaires. Les événements donnent une réponse bien plus précise. Le [pilote de comparaison](eval-pilots/adk_handoff_pilot.py) rejoue des entrées pour examiner la stabilité du destinataire final et l’ordre imposé dans la variante séquentielle. Il sollicite un service réel.

### La mémoire du fichier

Dans [12e · Persistance des sessions](Day5-DS-Star/OA-12e-Session-Persistence-Python.ipynb), confiez le nom et les dimensions d’un jeu de données à une première conversation. La trace contient 14 événements après trois tours. Dans la seconde conversation, le marqueur de la première est absent. Le [gestionnaire de conversation](utils/adk_conversation.py) conserve l’historique en mémoire pendant la session. Pour reprendre après l’arrêt du processus, il faudrait organiser un stockage durable et en vérifier la restauration.

### Le coût d’une question

[12d · Suivi des jetons](Day5-DS-Star/OA-12d-Token-Usage-Python.ipynb) compte trois appels au modèle au cours d’un même tour. Les entrées consomment 154, 234 et 295 jetons, les réponses 22, 52 et 63. On retrouve les 683 jetons d’entrée et les 137 de sortie, soit 820 pour ce tour. Pour passer à un prix, il faut appliquer le tarif propre à chaque catégorie.

Dans une autre expérience, on fixe après le premier tour un plafond de 448 jetons, avec une marge de 30. Au deuxième tour, le cumul atteint 710. Comment est-ce possible ? Avant un tour, `ConversationRunner` refuse de démarrer si le budget est déjà atteint. Pendant le tour, il additionne la consommation signalée par chaque appel. Dès que la somme dépasse le plafond, il interrompt la suite et lève `AdkBudgetExceeded`. Les jetons de l’appel qui vient de franchir la limite sont déjà consommés. Si la somme tombe exactement sur le plafond, le tour peut se terminer et le suivant sera refusé.

### Mesurer le poids d’une colonne

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 13 | [Rechercher une méthode](Day6-MLE-Star/OA-13-Web-Search-SOTA-Python.ipynb) | Remonter d’un programme proposé à la source qui justifie son choix. | Jour 6, lecture d’articles | [Ablation](Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb) |
| 14 | [Proposer un raffinement](Day6-MLE-Star/OA-14-Ablation-Refinement-Python.ipynb) | Distinguer une importance estimée par le modèle d’une variation de score mesurée. | Jour 6, étapes d’entraînement | [Mise à l’épreuve](Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb) |
| 15 | [Simuler une compétition](Day6-MLE-Star/OA-15-Kaggle-Challenge-Python.ipynb) | Retirer une variable et réévaluer le classifieur selon le même protocole. | Jour 6, classification et courbe ROC | [Projet final](#le-succès-du-projet-final) |

La démarche MLE-STAR donne au modèle l’initiative de la recherche et du raffinement ciblé d’un pipeline d’apprentissage automatique. Dans l’atelier 13, dix résultats conduisent à trois modèles proposés puis à une ébauche de programme pour ImageNet. La recherche interroge arXiv et Hugging Face Papers : même avec un modèle local, elle nécessite l’accès à ces services pour obtenir des résultats en direct. Retrouvez dans une source le jeu de données et la métrique qui permettraient de comparer ces candidats. Dans l’atelier 14, le modèle attribue la note maximale de 1,00 au bloc d’entraînement et d’évaluation. Cette estimation donne une piste pour choisir une expérience.

L’atelier 15 la réalise à l’échelle d’une variable. La démonstration déterministe entraîne XGBoost sur des données synthétiques dont la table affichée a 300 observations et huit colonnes. L’aire sous la courbe ROC descend de 0,9624 à 0,7989 quand on retire `contract_type`. L’écart de 0,1635 décrit ce découpage précis. En cherchant la ligne `eval_set`, vous verrez que le jeu de test a aussi servi à choisir quand arrêter l’entraînement. Réservez une validation à l’arrêt anticipé, puis mesurez les deux modèles sur un jeu de test resté à l’écart. Quelle part de l’écart subsiste ?

### Le succès du projet final

| # | Notebook | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 16 | [Diriger une question vers SQL ou Python](Day7-Production/OA-16-Data-Science-Agent-Python.ipynb) | Distinguer la traduction d’une question, le choix du moteur et l’exécution de la requête. | Jour 7, schémas relationnels | [Transferts](#choisir-le-prochain-intervenant) |
| 17 | [Examiner le rapport final](Day7-Production/OA-17-Final-Project-Python.ipynb) | Confronter les étapes du plan, le programme, son résultat et l’avis du vérificateur. | Jour 7, atelier DS-STAR | [Refaire le calcul](#du-plan-au-contrôle-indépendant) |

L’atelier 16 s’appuie sur un schéma fictif. On voit une traduction et un transfert vers l’agent Python. Il comporte aussi une cellule destinée à créer un modèle BQML de régression logistique et à interroger `ML.PREDICT` sur BigQuery réel. Dans la sortie enregistrée, cette cellule s’arrête faute de configuration du projet distant ; l’évaluation de la requête sur les données réelles reste donc à faire. La relancer nécessite notamment un projet GCP, l’API BigQuery activée et les autorisations adaptées.

Dans l’atelier 17, la trace sur 200 observations synthétiques donne enfin la clé du paradoxe initial. Le champ `success` indique qu’au moins une exécution s’est achevée sans exception. L’unique itération enregistrée produit un rapport alors que le plan lu par le programme reste vide et que le vérificateur répond `needs_refinement`. Comparez le format demandé au planificateur et celui que son analyseur sait lire. Il faudrait la réponse brute pour attribuer avec certitude la perte des étapes à cette conversion.

Avant de diffuser le rapport, reprenez chaque affirmation chiffrée, retrouvez les lignes qui la fondent et refaites l’agrégation. Si la limite d’itérations arrive avant cette vérification, indiquez ce qui reste à établir. La limite garantit que la boucle s’arrête. La décision de publier dépend de ce qui a été vérifié.

### Contrats d’orchestration et provenance

Le registre EPITA #14058 distingue les contrats illustrés autour de l’atelier 12 : la [désignation et le transfert](#choisir-le-prochain-intervenant), puis la [persistance](#la-mémoire-du-fichier) et le [suivi de l’usage](#le-coût-dune-question).

| Carnet | Contrat | Ce qui est observable |
|---|---|---|
| 12b | C4 | L’orchestrateur désigne la séquence des rôles avant exécution. |
| 12c | C5 | Un transfert `transfer_to_agent` est visible pendant le tour ; il se compare à la désignation C4. |
| 12e | C1b et C1 | L’historique suit les tours d’une conversation, tandis que deux conversations restent isolées. Les tests `test_c1b_history_reaches_next_turn` et `test_c1b_conversations_still_isolate` contrôlent ces propriétés. |
| 12d | C6 | La consommation LLM est comptabilisée par appel et cumulée ; le budget peut interrompre la suite du tour. Ce travail est également référencé par #14687. |

Le service de session de `run_agent_turn` est créé à chaque appel : le [runtime](utils/adk_runtime.py#L345-L351) instancie `InMemorySessionService()`, appelle `create_session`, puis parcourt les événements `event` de `runner.run_async`. Le maintien de l’historique sur plusieurs tours relève de `ConversationRunner`. Le premier comportement ne suffit donc pas à lui seul à établir C1b.

### Parcours et sources des méthodes

Le guide précédent estimait le parcours complet à environ quatre jours : environ deux jours pour 08–12 et leurs approfondissements, deux jours pour 13–17, ou une demi-journée pour le parcours rapide 08, 11 et 15. Ce sont des estimations pédagogiques dépendantes de l’expérience et du service utilisé. Le [catalogue du dépôt](../../../COURSE_CATALOG.generated.md) fait foi pour les décomptes de carnets.

Les publications DS-STAR et MLE-STAR consultées associent leurs auteurs à Google Cloud et KAIST. La première étudie les tâches de science des données sur des formats hétérogènes ; la seconde traite de recherche et de raffinement ciblé en ingénierie ML. Copies consultées dans `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Agents and ML Engineering\2025 - Nam et al - DS-STAR - Data Science Agent for Solving Diverse Tasks across Heterogeneous Formats and Open-Ended Queries (arXiv 2509.21825).pdf` et `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Agents and ML Engineering\2025 - Jaehyun Nam et al - MLE-STAR - Machine Learning Engineering Agent via Search and Targeted Refinement (arXiv 2506.15692).pdf`.

### Passer de LangChain à ADK

Les [ateliers de données](../AgentsDonnees/README.md) utilisent notamment `ChatOpenAI` et le décorateur `@tool`. Dans cette série, le modèle passe par `LiteLlm` et la configuration du fournisseur ; les fonctions d’outil sont associées aux agents ADK, qui proposent notamment `FunctionTool` pour les envelopper. Les traces d’un `AgentExecutor` se rapprochent du rôle du `Runner` et de la session, sans être une équivalence d’API. Les anciens exemples `LLMChain` sont remplacés par des compositions LCEL dans les ateliers de données ; ici, une instruction est attachée à l’agent. La gestion de l’historique correspond à un besoin voisin de `ConversationMemory`, mais ses garanties dépendent du gestionnaire de conversation choisi.

## Installation et exécution — Pratique

**Les ateliers 11, 12, 15 et 17 utilisent `exec`.** Dans le 15, le programme exécuté est un modèle prédéfini rempli avec les noms de colonnes, y compris hors du mode déterministe. Dans les autres ateliers, le programme peut être écrit par un modèle. Inspectez le programme avant exécution. Utilisez un environnement isolé et jetable, avec des données d’essai, sans secrets ni accès aux fichiers personnels et avec des permissions limitées. Séparez l’appel au modèle de l’exécution du code proposé. Un environnement virtuel Python isole les bibliothèques. La capture de la sortie standard et la restriction du dictionnaire de variables laissent au programme des possibilités d’action sur la machine.

Le [contrat d’environnement](pyproject.toml) demande Python 3.13 ou supérieur via `requires-python`. Les métadonnées des quatorze carnets indiquent Python 3.13 et le noyau `python3` ; elles ne garantissent pas la version associée à ce nom sur un autre poste. Le contrôle de dérive des noyaux, ou `Kernel drift guard`, tient compte de cette exigence lors de sa comparaison des environnements. Depuis ce dossier, sous Linux ou macOS, préparez un noyau dédié.

```bash
python3.13 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt pytest
python -m pytest -q config utils
python -m jupyter lab
```

Depuis la racine du dépôt, la commande équivalente pour les dépendances est `python -m pip install -r MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt`.

Pour solliciter un modèle, copiez le [modèle de configuration](.env.example) dans un fichier local `.env` à côté du dossier `config/` si vous n’en avez pas encore : `cp .env.example .env` sous Linux ou macOS, ou `copy .env.example .env` dans l’invite de commandes Windows. Le [module de configuration](config/providers.py) le cherche à la racine de cette série. Choisissez `ACTIVE_PROVIDER`, puis réglez le modèle et l’adresse du service correspondant. Le choix initial `vllm` suppose un serveur déjà accessible. Pour un service distant, renseignez uniquement les variables nécessaires et gardez les clés hors des sorties et du dépôt.

### Windows, noyau et configuration des fournisseurs

Sous Windows, depuis ce dossier, l’équivalent de l’activation du venv est `.venv\Scripts\Activate.ps1` dans PowerShell ou `.venv\Scripts\activate.bat` dans l’invite de commandes. Dans le venv Python 3.13 choisi, `python -m ipykernel install --user --name python3` réenregistre le nom local `python3` vers cet interpréteur ; il peut remplacer un kernelspec utilisateur existant portant ce nom. Vérifiez d’abord `jupyter kernelspec list`, puis vérifiez `sys.executable` et `sys.version` dans le noyau redémarré. Le nom committé reste `python3` ; sa correspondance avec un interpréteur dépend du poste. Un nom de noyau propre à un environnement comme `ml313-cuda` ne remplace pas ce nom dans les carnets de la série. L’[inventaire des noyaux](../../../docs/reference/kernels-runtime.md) donne les références d’environnement.

Le guide précédent signalait un échec `Failed to detach context` / `GeneratorExit` dans la cellule de budget de 12d sous Python 3.11. Cette observation historique n’établit pas à elle seule la cause ; le contrat du projet exige Python 3.13 ou supérieur.

| Valeur `ACTIVE_PROVIDER` | Configuration à examiner |
|---|---|
| `gemini` | `GEMINI_API_KEY` |
| `openai` | `OPENAI_API_KEY` |
| `openrouter` | `OPENROUTER_API_KEY` |
| `qwen` | `QWEN_API_KEY`, `QWEN_OPENAI_BASE_URL` |
| `vllm` | `VLLM_BASE_URL`, éventuellement `VLLM_API_KEY` selon le service |
| `lmstudio` | `LMSTUDIO_BASE_URL` |

Par exemple, `ACTIVE_PROVIDER=gemini` sélectionne Gemini ; la configuration prévoit par défaut le modèle `gemini-3.1-pro`. Les adresses locales par défaut sont `http://localhost:8000/v1` pour vLLM et `http://localhost:1234/v1` pour LM Studio ; elles supposent que le service correspondant soit lancé et accessible. La clé Gemini se crée sur `aistudio.google.com` ; le niveau gratuit de cette API a un quota limité.

Les dépendances réunissent LiteLLM et Google ADK, pandas, NumPy et scikit-learn pour les données, MLflow et Optuna pour l’ingénierie ML. Les bibliothèques BigQuery et Vertex AI sont déclarées pour les ateliers cloud. La couche fournisseur permet de changer de service sans réécrire les appels de l’application ; chaque service conserve ses propres contraintes de configuration. La configuration prévoit notamment les API Google, `https://api.openai.com/v1` et `https://openrouter.ai/api/v1`, ainsi que vLLM local ou accessible par proxy.

Le [client LLM partagé](utils/llm_client.py) complète la configuration des fournisseurs. Ces noms de variables ne sont pas des valeurs de secrets. Pour vérifier l’import de LiteLLM et l’interpréteur sans afficher de clé :

```bash
python -c "import sys, litellm; print(sys.executable); print(sys.version); print('LiteLLM OK')"
python -c "from dotenv import load_dotenv; import os; load_dotenv(); print(os.getenv('ACTIVE_PROVIDER'))"
```

### Diagnostiquer une exécution

- **Import impossible ou erreur de contexte dans 12d.** Vérifiez `sys.executable` et `sys.version` dans le noyau. Les [dépendances](requirements.txt) fixent ensemble `google-adk==2.17.1`, `litellm==1.109.0`, `openai==2.54.0` et `pydantic==2.12.5`. L’atelier 09 utilise aussi `nest-asyncio`.

  Le fichier de dépendances documente le passage de `google-adk` 2.8.0 à 2.17.1 le 25 décembre 2026, tranche 6 de #34061 : il rapporte 25 tests des contrats du runtime et le rejeu des quatorze carnets avec `openai/gpt-5.6-sol`. Il indique aussi que les extras d’ADK 2.17.1 déclarent `openai>=2.20,<4` ; le pin `openai==2.54.0` est dans cette borne. La série installe ADK sans ces extras.
- **Service indisponible ou réponse 429.** Vérifiez l’adresse, le modèle et les quotas du service choisi sans afficher les clés. Respectez le délai indiqué avant une nouvelle tentative ; un délai entre appels tel que `time.sleep(2)` n’est qu’un exemple et peut être insuffisant pour le quota du service. Si le quota reste épuisé, un autre fournisseur configuré ou un serveur vLLM accessible peut servir de solution. Un service local peut lui aussi imposer ses propres limites.
- **Verdict absent.** Quand [le moteur de tour](utils/adk_runtime.py) détecte un préambule de raisonnement dans la réponse finale, `run_agent_turn` écarte la réponse et peut rejouer le tour deux fois par défaut. Si le défaut persiste, il lève `AdkReasoningLeak` avec le verdict `RECOVERABLE-LOCAL`. Vérifiez les appels déjà effectués avant de relancer une action qui modifie des données.
- **Scores vides dans 15.** Vérifiez que le noyau importe `xgboost` et consultez les erreurs de l’évaluateur avant de comparer les scores.
- **`ModuleNotFoundError: No module named 'google.adk'`.** Vérifiez l’interpréteur du noyau et installez les dépendances épinglées de la série dans cet environnement avec `python -m pip install -r requirements.txt`, depuis le dossier de la série. Installer seulement `google-generativeai` et `litellm` ne remplace pas l’installation de `google-adk`.
- **Réponse OpenRouter contaminée par un préambule de raisonnement.** Le raisonnement peut arriver dans `content` à la place de la réponse finale, par exemple sous le titre `**Clarifying dataset execution**` ; un verdict attendu sous la forme `VERDICT : ...` peut alors manquer ou être tronqué. `build_adk_model` demande notamment `reasoning.enabled=false` et `include_reasoning=false` ; cette prévention n’est pas une garantie. Les rejeux et l’échec explicite décrits ci-dessus évitent d’accepter silencieusement une réponse détectée comme contaminée.
- **Boucle planificateur–programmeur.** Examinez le critère d’arrêt du vérificateur, la limite d’itérations `max_iterations` et les résultats effectivement transmis au planificateur. Une limite borne la boucle sans garantir la justesse du rapport. Dans l’atelier 11, la valeur par défaut de `DSStarAgent` est 3 ; les démonstrations utilisent aussi d’autres limites selon le coût et le nombre de tentatives souhaités. Une limite de 5, par exemple `max_iterations = 5`, autorise davantage de tentatives sans garantir la convergence.

## Ressources — Recherche

Pour prolonger le parcours, explorez [SymbolicAI](../../SymbolicAI/), [GameTheory](../../GameTheory/), [GenAI](../../GenAI/) et [PyMC](../../Probas/PyMC/). La série [AgentSystems](../../cross-series/AgentSystems/README.md) propose un autre regard sur les systèmes d’agents. Le [bilan de migration ADK](../../../docs/transients/2026-09-13-adk-migration-2-eval.md) documente l’audit #14498 de la lignée 2.0.0 à 2.9.0, daté du 10 septembre 2026 ; sa recommandation historique de ne pas migrer immédiatement ne décrit pas le pin actuel.

Cet audit identifie `adk.dev/2.0` comme la documentation de la version inaugurale `2.0.0` de la lignée Python 2.x, publiée le 19 mai 2026. Il indique que le runtime n’utilise pas `before_tool_callback` ni Workflow Graph. Ses imports ADK portent sur les agents, modèles, runners et sessions ; il n’importe pas directement les modules `a2a`, `apps`, `artifacts`, `auth`, `cli`, `memory`, `planners`, `plugins` ou `skills`. Une vérification locale sous ADK 2.8.0 trouve déjà ces neuf modules : on ne peut donc pas attribuer leur apparition au passage à 2.17.1. Il relève aussi qu’à partir de 2.9.0, `InMemorySessionService` lève `SessionNotFoundError` pour une session inconnue. Le runtime de cette série crée son service et sa session à chaque appel ; une éventuelle introduction d’un service partagé entre appels demanderait de réexaminer ce point.

Les présentations de [DS-STAR](https://research.google/blog/ds-star-a-state-of-the-art-versatile-data-science-agent/) et de [MLE-STAR](https://research.google/blog/mle-star-a-state-of-the-art-machine-learning-engineering-agents/) situent les deux démarches. Pour étudier les mécanismes des ateliers, rapprochez les [exemples ADK](https://github.com/google/adk-samples) de la [documentation LiteLLM](https://docs.litellm.ai/) et des [tests de session, d’outils et de budget](utils/test_adk_runtime_contracts.py).

### Licence

Voir la [licence du dépôt principal](../../../LICENSE).
