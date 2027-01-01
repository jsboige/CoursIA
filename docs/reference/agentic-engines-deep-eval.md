# Évaluation approfondie des moteurs agentiques — ADK vs Semantic Kernel vs MS Agent Framework

> REFERENCE — vivante — dernière révision 2026-12-29

> Livrable de l'issue [#14499](https://github.com/jsboige/CoursIA/issues/14499) (mandat user 2026-09-23 : « Il faut analyser les 3 en profondeur »).
> Protocole commun : 6 points (état de l'art, modes d'orchestration **exécutés**, déterminisme, couverture C#/Python, coût pour le dépôt, verdict par critère).
> Ce document porte les mesures et les tableaux — pas de rapport de cycle. Chaque affirmation est `VERIFIÉ` (mesure firsthand, commit/chemin cité) ou `RAPPORTE` (source primaire citée).

## État du document

| Tranche | Point du protocole | État |
|---|---|---|
| T1 (PR #26420, recousure #27619) | pt 2 — SK, mode événementiel (Process Framework) exécuté | livré |
| T2 (PR #26420, recousure #27619) | pt 2 — SK, couche agents : handoff exécuté (service LLM réel, temp 0) | livré |
| T3 (PR #26420, recousure #27619) | pt 2 — ADK : handoff natif C5 + désignation C4 exécutés via l'organe Track2 (service LLM réel, temp 0) | livré |
| T4 | pt 2 — SK, modes restants (séquentiel, concurrent, group chat, Magentic) exécutés (service LLM réel, temp 0) | livré |
| T5 | pt 3 — MAF, graphe typé (`WorkflowBuilder`) exécuté (service LLM réel, temp 0), borne de boucle falsifiée | livré |
| T6 | pt 4 — couverture C# mesurée par les assemblages (SK 1.81.0, MAF 1.24.0, ADK absent), contrôles positif et négatif | livré |
| T7 | pt 2 — MAF, couche agents : `HandoffBuilder` exécuté (service LLM réel, temp 0), contrôle positif des cinq topologies Python | livré |
| T8 | pt 2 — MAF, couche agents : `GroupChatBuilder` (selection function) + `MagenticBuilder` (manageur + ledger) exécutés (service LLM réel, temp 0) | livré |
| P1 | pt 3 — pilote identique, réplique **SK** : charge de distillation figée + `GroupChatOrchestration` à manager custom, exécuté (service LLM réel, temp 0, 2 runs) | livré |
| P2 | pt 3 — réplique **MAF** sur la même fixture, même politique de tour (`GroupChatBuilder` + selection function + termination condition) | livré |
| P3 | pt 3 — réplique **ADK** sur la même fixture, même politique de tour (boucle Python de désignation explicite + `InMemorySessionService` partagée) | livré |
| P4 | pt 3 — les trois moteurs sur une **charge réelle** (18 916 caractères, extraite d'un carnet vivant), endpoint unique et déclaré, budget 3000 jetons, 2 runs par moteur | livré (§3.5) |
| — | coût pour le dépôt (pt 5) | livré (§4) |
| — | pt 1 état de l'art | livré hors repo : note datée du 2026-10-05 sur [#19380](https://github.com/jsboige/CoursIA/issues/19380) — **périmée au 2026-11-06 et remplacée par le §5** de ce document ; mémo inventaire local du 2026-10-07 (po-2024:CoursIA-2) sur [#14499](https://github.com/jsboige/CoursIA/issues/14499) |
| Q17 | pt 1 **rafraîchi** + axes API courantes / trajectoire / besoins réels | livré (§5) — versions et cadence remesurées au 2026-11-04, sondes d'API rejouées aux versions courantes |
| — | pts 3-5 (déterminisme, couverture langages, coût) | livrés (§2-§4) |
| T-c0411 (§6) | pt 1 **rafraîchi** au 2026-12-11 (versions, cadence, statut AutoGen / SK / MAF / ADK) + **incident de sécurité vérifié à la source** + pt 2 **proposition** + pt 3 **audit du parcours ADK** | livré (§6) |
| — | pt 6 verdict par critère | réservé à ai-01 + user |
| T-c0520 (§7) | tranche 1 de #34061 — **cartographie SK → MAF, carnet par carnet** : table exhaustive des symboles Semantic Kernel utilises, avec la correspondance Agent Framework **verifiee par introspection** du paquet installe et son etat (`PRESENT` / `ABSENT` / `SANS_EQUIVALENT`) ; la volumetrie reste dans les colonnes de la table §7.3, regeneree par l'organe | livré (§7) |
| T-c0421 (§2.2-§2.4) | tranche 5 de #34061 — **les trois pilotes du comparatif rejoues aux versions courantes** (Semantic Kernel **1.48.0**, Google ADK **2.17.1**) ; les faits d'API remeasures sur **les deux versions** de chaque moteur ; un fait du tableau §2.2 **refute**, un **avertissement** d'ADK 2.17.1 releve | livré (§2.2-§2.4) |
| T-c0529 (§8) | tranche 6 de #34061 — **le passage de la série `ML/OrchestrationAgents` à google-adk 2.17.1** : le pin et la chaîne qui l'accompagne, le pin du job CI `adk-contracts` aligné sur cette chaîne, l'avertissement `context_cache_config` (releve, non corrigé), le rejeu des quatorze carnets et ce qui n'en est **pas** committé | livré (§8) |

## 2. Modes d'orchestration — exemples exécutés

### 2.1 Semantic Kernel — couverture réelle du dépôt (mesuré)

`VERIFIÉ` (lecture intégrale du carnet [`SemanticKernel-06-ProcessFramework-Python.ipynb`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-06-ProcessFramework-Python.ipynb), kernel python3, twin exécuté de bout en bout) :

- la série démontre des pipelines **séquentiels manuels** (`run_content_pipeline`, `run_iterative_pipeline` : boucle de révision explicite en Python) ;
- l'API **événementielle** du Process Framework (`ProcessBuilder` + `on_event`/`send_event_to`) n'apparaît **que en prose** (sections descriptives et schéma d'architecture) — **aucune cellule ne l'exécute** ;
- le point user « orchestration événementielle sous-exploitée » ([#14499](https://github.com/jsboige/CoursIA/issues/14499), contre-point 2) est donc **confirmé par la mesure** : le mode est documenté mais jamais exécuté dans le corpus.

Mesure mécanique, pour que la claim ne repose pas sur une « lecture intégrale » déclarée — comptage des occurrences sur le JSON du carnet : `semantic_kernel.processes` **0**, `ProcessStep` **0**, `ProcessEvent` **0**, `LocalRuntime` **0**, `@step` **0** ; `ProcessBuilder` **2** et `KernelProcess` **1**, tous deux en **markdown**. Les deux cellules de code qui portent le mot `step` (`PipelineMetrics` cellule 16, `WorkflowBuilder` cellule 21) sont des **stubs d'exercice** (`TODO etudiant`, corps en `pass`/`return None`) — un échafaudage pédagogique local, pas l'API du framework. Aucune cellule n'importe le moteur.

Conséquence pour l'évaluation : le pilote événementiel ci-dessous est le **premier** exemple exécuté de ce mode dans le dépôt — il ne reduplique rien.

### 2.2 Pilote SK Process Framework (événementiel, déterministe)

`VERIFIÉ` — pilote [`eval-pilots/sk_process_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_process_pilot.py), exécuté sous `py -3.11` / semantic_kernel **1.41.3** (le kernel de la série), puis **rejoué au 2026-12-25 sous semantic_kernel 1.48.0** (version courante, publiée le 08/12/2026 — tranche 5 de #34061), **sans LLM** : chaque étape est une transformation déterministe (intake → enrich → review → publish|reject, règle de seuil ≥ 3 mots). Reproduction firsthand depuis l'emplacement livré : **exit 0 dans les deux versions**.

Trace d'exécution (deux entrées, deux embranchements événementiels) :

```text
[step] intake -> {'text': 'le framework orchestre des etapes evenementielles'}
[step] enrich -> {'text': 'le framework orchestre des etapes evenementielles', 'words': 6, 'label': 'long'}
[step] review -> {'text': ..., 'words': 6, 'label': 'long', 'verdict': 'approved'}
[step] publish -> {'text': ..., 'verdict': 'approved'}
[step] intake -> {'text': 'ok'}
[step] enrich -> {'text': 'ok', 'words': 1, 'label': 'court'}
[step] review -> {'text': 'ok', 'words': 1, 'label': 'court', 'verdict': 'rejected'}
[step] reject -> {'text': 'ok', 'verdict': 'rejected'}
DETERMINISM: OK
PILOT OK sk=1.41.3 steps=8
```

**Le rejeu à 1.48.0 est byte-identique, à une ligne près** : la trace [`out-T1-process-sk-1.48.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-process-sk-1.48.0.txt) diffère de [`out-T1-process.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-process.txt) sur la **seule** ligne de version (`PILOT OK sk=1.41.3` → `PILOT OK sk=1.48.0`) — mêmes huit étapes, mêmes états finaux, même verdict de déterminisme. **Aucun correctif n'a été nécessaire au pilote** pour passer à la version courante ; en revanche la version affichée est désormais **calculée au runtime** (elle était **figée dans la source**, ce qui faisait porter à la trace une datation qui n'était pas celle de l'exécution — c'est le correctif apporté par cette tranche).

**Déterminisme (pt 3, premier datapoint)** : double exécution dans le même process → trace et états finaux identiques (`DETERMINISM: OK`), sans graine ni température — l'orchestration événementielle elle-même est pure. Le verdict est **inchangé en 1.48.0**.

Faits d'API mesurés sur 1.41.3 (contrairement aux exemples publics plus anciens, utiles à toute réutilisation dans la série), **remeurés au 2026-12-25 sur les deux versions** par la sonde [`eval-pilots/sk_api_facts_probe.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_api_facts_probe.py) (traces [`out-T1-T2-api-facts-sk-1.41.3.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-T2-api-facts-sk-1.41.3.txt) et [`out-T1-T2-api-facts-sk-1.48.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-T2-api-facts-sk-1.48.0.txt)) — **aucun fait n'a bougé entre les deux versions, et l'un des faits du tableau était faux** :

| Fait | Détail | Mesure à 1.41.3 / 1.48.0 |
| --- | --- | --- |
| Point d'entrée d'exécution | `from semantic_kernel.processes.local_runtime.local_kernel_process import start` puis `await start(process, kernel, "Start", data=...)` — le `__init__` de `local_runtime` n'exporte **rien**, les chemins de sous-modules complets sont requis. | **inchangé** (`F1`) : `local_runtime` n'expose toujours que le sous-module `local_event`, pas la fonction `start` — la formulation « n'exporte rien » doit se lire « n'exporte pas `start` ». |
| Ciblage de fonction | `send_event_to(step, function_name="fn")` (forme kwargs) — **pas** de `where_function` dans cette version. | **inchangé** (`F2`) : signature `(target, kwargs)`, toujours pas de `where_function`. |
| État typé d'étape | la souscription générique `KernelProcessStep[State]` **ne fonctionne pas** (métaclass pydantic) ; l'idiome qui marche : annotation `state: MyState = Field(default_factory=MyState)` + `activate()` faisant `self.state = state.state`. | **FAIT **REFUTÉ** dans les DEUX versions** (`F3`) : la souscription générique se **déclare** *et* s'**exécute** (`runtime: ran=yes`) en 1.41.3 comme en 1.48.0. L'idiome `state: MyState = Field(default_factory=MyState)` + `activate()` reste **valide** — c'est celui qu'emploie le pilote — la sonde mesure la **combinaison** (souscription générique `KernelProcessStep[State]` + état pydantic annoté `Field(default_factory=...)`), pas la souscription générique seule : elle ne permet donc pas de conclure que l'annotation serait superflue. La cause de l'échec d'origine n'est pas le métaclass pydantic : elle n'est **pas** identifiée par cette sonde. |
| Événements externes | `context.send_event()` ne fait que **mettre en file** (no-op silencieux une fois le process drainé) ; `context.start_with_event(...)` draine réellement la boucle. | **inchangé** : les trois méthodes restent publiques ; le pilote en dépend pour son second run. |
| Retour d'étape | une fonction `@kernel_function` qui retourne `None` fait émettre `OnError` par le runtime — toujours retourner une valeur. | **effet inchangé, formulation à préciser** (`F4`) : le champ `chain steps reached` de la trace énumère les étapes **déclarées** du processus (`final.steps` : `['NoneStep', 'TailStep']`), pas les étapes **atteintes** ; l'étape suivante n'est **jamais atteinte** (`tail reached: False`, mesuré par le témoin d'exécution) dans les deux versions. En revanche le runtime n'expose **aucun gestionnaire d'erreur public** (`on_event` n'existe pas sur le contexte ; l'API publique est `send_event` / `start_with_event` / `stage_status`) : l'**émission** `OnError` n'est donc **pas observable de l'extérieur**, et c'est l'**interruption de la chaîne** qui est mesurée. |

**Une dépendance à ne pas oublier** : la pile d'agents de Semantic Kernel importe `google.protobuf` — **dans les deux versions** (mesuré : `ModuleNotFoundError: No module named 'google'` sans `protobuf` installé, en 1.41.3 comme en 1.48.0). Un environnement qui n'a que `semantic-kernel` ne peut donc **pas** exécuter T2/T3 sans `protobuf` ; ce n'est pas une nouveauté de 1.48.0.

### 2.3 Pilote SK couche agents — HandoffOrchestration (service LLM réel)

`VERIFIÉ` — pilote [`eval-pilots/sk_agents_handoff_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_agents_handoff_pilot.py), exécuté sous `py -3.11` / semantic_kernel **1.41.3**, puis **rejoué au 2026-12-25 sous semantic_kernel 1.48.0** (version courante — tranche 5 de #34061), service **réel** (`gpt-4o-mini`, température 0, `max_completion_tokens` 200, budget **dur de 10 appels** comptés par un connecteur instrumenté). Scénario : `triage` → handoff vers `specialiste_technique` | `specialiste_formation`, 2 entrées non ambiguës × 2 exécutions. Reproduction firsthand depuis l'emplacement livré : **exit 0 dans les deux versions**.

```text
[technique #1/#2] decision: specialiste_technique (stable)
[formation  #1/#2] decision: specialiste_formation (stable)
ROUTING DETERMINISM: OK
LLM CALLS: 9/10
PILOT OK sk=1.41.3 orchestration=Handoff
```

**Le rejeu à 1.48.0 diffère sur deux lignes, et ces deux lignes sont exactement ce que le protocole distingue** : la **version** (`sk=1.41.3` → `sk=1.48.0`) et la **prose** du spécialiste de formation au second run (`Je te recommande` → `Je vous recommande`) ; le **routage** est identique sur les quatre exécutions, le budget est le même (**9/10** appels). Aucune adaptation du pilote n'a été nécessaire : la pile d'agents de 1.48.0 garde les mêmes points d'entrée (`F7`), la même forme de constructeur (`F8`) et le même caractère synchrone de `InProcessRuntime.start()` (`F5`).

**Déterminisme (pt 3, deuxième datapoint — la distinction qui compte)** : à température 0, la **décision de routage** est stable entre exécutions d'un même process ET entre processus, mais la **prose** des spécialistes n'est **pas** byte-identique entre processus (mesuré : deux runs de la même entrée « formation » produisent deux formulations différentes, routage identique). Conclusion d'évaluation : le déterminisme à temp 0 s'asserte sur les **décisions structurantes** (routage, embranchements), jamais sur le texte — les pilotes ADK/MAF seront mesurés sur la même base pour rester comparables. **Verdict inchangé en 1.48.0**, et le rejeu le **redémontre** : la seule ligne de sortie qui bouge entre les deux versions est une ligne de prose.

Faits d'API mesurés sur 1.41.3 (couche agents), **remeurés au 2026-12-25 sur les deux versions** par [`eval-pilots/sk_api_facts_probe.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_api_facts_probe.py) (traces [`out-T1-T2-api-facts-sk-1.41.3.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-T2-api-facts-sk-1.41.3.txt) et [`out-T1-T2-api-facts-sk-1.48.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T1-T2-api-facts-sk-1.48.0.txt)) — **aucun fait n'a bougé** — la ligne d'en-tête des deux traces porte la version **et** l'interpréteur (`sk=1.41.3 python=3.12.3` → `sk=1.48.0 python=3.12.3`) ; ici l'interpréteur n'a pas bougé :

| Fait | Détail | État à 1.48.0 |
| --- | --- | --- |
| Détournement `OPENAI_BASE_URL` | le SDK OpenAI honore silencieusement les variables d'environnement du poste (proxy local ici) → clé `sk-proj` envoyée au proxy → 401. Parade : `OpenAIChatCompletion(async_client=AsyncOpenAI(api_key=..., base_url=...))` explicite — toujours épingler le `base_url` dans un pilote reproductible. | **inchangé** : le pilote épingle toujours `base_url` et passe sans modification. |
| `InProcessRuntime.start()` | **synchrone** en 1.41.3 (l'`await` lève `TypeError`) ; `stop_when_idle()` est asynchrone. Import depuis `semantic_kernel.agents.runtime` (top level). | **inchangé** (`F5`) : `start` n'est toujours pas une fonction coroutine. |
| `orchestration/__init__` vide | importer `HandoffOrchestration`/`OrchestrationHandoffs` depuis `semantic_kernel.agents` (top level), pas du sous-module. | **inchangé** (`F6` : exports du sous-module = `[]` ; `F7` : les trois symboles sont bien au niveau supérieur). |
| `gpt-5-mini` refuse `temperature=0.0` | 400 `unsupported_value` (« Only the default (1) value is supported ») — contrainte famille *reasoning* : un pilote déterministe ne peut pas la prendre. **Conséquence de méthode** : le modèle de comparaison est **épinglé en constante** (`MODEL = "gpt-4o-mini"`), et non choisi par une sonde qui bascule. Un repli automatique ferait dépendre le modèle **effectif** d'un comportement d'API, et la comparaison entre pilotes se casserait sans signal le jour où la sonde passerait. La sonde reste (elle atteste que le service répond sur ce modèle) mais elle **échoue fort** (exit 2) au lieu de basculer. `max_completion_tokens` (pas `max_tokens`) fonctionne sur les deux. | **inchangé** : fait de **service**, pas de version du moteur — le rejeu utilise le même `gpt-4o-mini` épinglé, la sonde répond `probe gpt-4o-mini: OK -> OK`. |
| Mécanique handoff | l'orchestration injecte `transfer_to_<agent>` + `complete_task` dans un **clone** du kernel de chaque agent ; filtre d'auto-invocation termine le tour juste après l'appel → exactement 1 appel LLM par tour d'agent (rend le budget tenable). `ChatCompletionAgent` active `function_choice_behavior=Auto()` par défaut. | **inchangé** : 9 appels sur 4 exécutions + 1 sonde, soit le même compte qu'en 1.41.3. |
| Sonde de routage | `(await result.get()).name` = l'agent qui a terminé — le signal déterministe le plus propre ; `agent_response_callback` (un simple `list.append` sync) capture la prose. Un spécialiste qui répond sans `complete_task` est auto-complété sans blocage. | **inchangé** (`F8`) : `agent_response_callback` est toujours un **paramètre de constructeur** — la signature gagne `streaming_agent_response_callback` et `human_response_function`, sans casser l'appel. |
| Réutilisation | `HandoffOrchestration` + `InProcessRuntime` **frais** par invocation ; les instances d'agents sont réutilisables (le clonage isole les plugins injectés). | **inchangé** : le pilote construit un runtime neuf par invocation ; le rejeu passe. |

### 2.4 Pilote Google ADK — handoff natif C5 + désignation C4 (organe Track2 invoqué)

`VERIFIÉ` — pilote [`ML/OrchestrationAgents/eval-pilots/adk_handoff_pilot.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/eval-pilots/adk_handoff_pilot.py), exécuté sous `py -3.11` / google-adk **2.8.0** via l'**organe du track** ([`utils/adk_runtime.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/utils/adk_runtime.py) : `build_agent` + `run_agent_turn` ; [`utils/adk_orchestrator.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/utils/adk_orchestrator.py) : `AdkOrchestrator`) — aucune réimplémentation, puis **rejoué au 2026-12-25 sous google-adk 2.17.1** (version courante, PyPI — tranche 5 de #34061), **sans une seule modification de l'organe du track**. Service **réel** `gpt-4o-mini`, température 0 (même modèle, même réglage, même scénario de triage que le pilote T2 — les deux moteurs deviennent directement comparables **par construction** : le modèle est épinglé en constante dans les deux pilotes, aucune sonde ne peut le substituer), budget ex-post 12 appels mesuré par les snapshots d'usage du contrat C6. Reproduction firsthand depuis l'emplacement livré : **exit 0 dans les deux versions**.

Deux observables, alignés sur les deux mécaniques distinctes du contrat du track :

1. **Handoff natif C5** (`sub_agents` → `transfer_to_agent` injecté par ADK) : le triage transfère vers le spécialiste, même couple d'entrées non ambiguës que T2 ;
2. **Désignation C4** (`AdkOrchestrator`, plan déclaré AVANT le premier appel LLM) : une chaîne de 2 spécialistes doit s'exécuter dans l'ordre du plan (observable : `agent_hands`).

```text
[technique #1/#2] final_agent: specialiste_technique | events: 3
[formation  #1/#2] final_agent: specialiste_formation | events: 3
[chaine C4] mains: analyseur -> synthetiseur | events: 2
ROUTING DETERMINISM: OK
PLAN ORDER (C4): OK
LLM CALLS: 10/12 (ex-post, snapshots d'usage C6)
PILOT OK adk=2.8.0 orchestration=transfer_to_agent+AdkOrchestrator
```

**Le rejeu à 2.17.1 est byte-identique, à une ligne près** : la trace [`out-T3-adk-2.17.1.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T3-adk-2.17.1.txt) diffère de [`out-T3-adk.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T3-adk.txt) sur la **seule** ligne de version (`PILOT OK adk=2.8.0` → `PILOT OK adk=2.17.1`) — mêmes agents finaux, même nombre d'événements, même ordre de plan, même budget (**10/12**).

**Déterminisme (pt 3, troisième datapoint)** : la décision de routage C5 est stable sur 2 exécutions par entrée (même base d'assertion que T2 — décisions structurantes, jamais la prose) ; l'ordre C4 est déterministe **par construction** : le plan est une donnée posée avant tout appel LLM, la mesure le confirme mécaniquement (`agent_hands` suit le plan exactement). **Verdict inchangé en 2.17.1.**

Faits d'API mesurés sur ADK 2.8.0, **remeurés au 2026-12-25 sur les deux versions** par [`ML/OrchestrationAgents/eval-pilots/adk_api_facts_probe.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/eval-pilots/adk_api_facts_probe.py) (traces [`out-T3-api-facts-adk-2.8.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T3-api-facts-adk-2.8.0.txt) et [`out-T3-api-facts-adk-2.17.1.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-T3-api-facts-adk-2.17.1.txt)) — **aucun fait n'a bougé, mais 2.17.1 ajoute un AVERTISSEMENT** — la ligne d'en-tête des deux traces porte la version **et** l'interpréteur (`adk=2.8.0 python=3.13.18` → `adk=2.17.1 python=3.12.3`) : l'interpréteur a changé entre les deux exécutions, les **faits** A1 à A7 non :

| Fait | Détail | État à 2.17.1 |
| --- | --- | --- |
| Température non exposée par l'organe | `build_agent`/`build_adk_model` n'acceptent pas `temperature` ; le champ **public** `Agent.generate_content_config` (un `GenerateContentConfig`) se pose après construction et sa fusion dans les paramètres de génération se fait **après** les kwargs du constructeur `LiteLlm` — il gagne sur tout défaut, sans toucher l'organe. | **inchangé** (`A1` : `build_agent(name, description, instruction, tools, sub_agents, config)` — toujours pas de `temperature` ; `A4` : `generate_content_config` est toujours un champ public de l'`Agent`). |
| Boucle de transfert vers le parent | sans `disallow_transfer_to_parent = True` et `disallow_transfer_to_peers = True` sur les sous-agents, le modèle transfère **vers le haut** → boucle triage↔spécialiste jusqu'au timeout 120 s (mesuré avec gpt-4o-mini ; déjà mesuré le 2026-10-05 sur cet organe avec un petit modèle local). Ce sont des champs publics d'`Agent`. | **inchangé** (`A3` : les deux drapeaux sont toujours des champs de l'`Agent`). |
| Budget natif non exposé | `RunConfig.max_llm_calls` existe (budget ex-ante natif) mais `run_agent_turn`/`run_chain` ne prennent pas de `run_config` — le pilote compte ex-post via les snapshots C6 (`len(result.usage_turns)`, un par appel LLM quand le provider remonte son usage). | **inchangé** (`A2` : `RunConfig.max_llm_calls` existe toujours ; `run_agent_turn` ne prend toujours pas de `run_config`). |
| `ProviderConfig` explicite | le pilote construit sa config OpenAI en clair (`provider`, `model`, `api_key` de `master.env`, `base_url` épinglé) : aucune écriture dans le `.env` du track, et les kwargs explicites `api_base`/`api_key` passés par `build_adk_model` priment sur le détournement `OPENAI_BASE_URL` du poste (même parade que T2). `drop_params=True` (posé par l'organe) absorbe les paramètres non supportés par le provider. | **inchangé** (`A6` : les cinq champs de la config sont les mêmes). |
| Agent unique-parent | chaque exécution reconstruit ses agents (le pilote n'a qu'un orchestrateur, mais l'organe impose un parent unique par `Agent` — mesuré 2026-10-05 : `ValidationError: Agent X already has a parent`). | **inchangé** : le pilote reconstruit ses agents, le rejeu passe. |
| Log bénin en chaîne partagée | à l'étape 2 de la chaîne C4, ADK journalise `Event from an unknown agent: analyseur` : l'événement de session partagée vient du Runner de l'étape 1 — informationnel, la chaîne complète et les mains sont correctes. | **toujours présent** en 2.17.1 — le log est reproductible à l'identique. |
| **NOUVEAU** — cache de contexte absent sur l'application du track | — | **2.17.1 émet un avertissement** que 2.8.0 n'émettait pas : `App "track2_google_adk" can transfer between agents but has no context_cache_config. Every transfer swaps the system instruction and the tool set, so the request prefix changes and the whole prompt is re-sent uncached after each transfer.` Le champ **`context_cache_config` existe pourtant depuis 2.8.0** (`A5` : la classe `App` expose `name`, `root_agent`, `plugins`, `events_compaction_config`, `context_cache_config`, `resumability_config` dans les **deux** versions) : ce n'est donc pas une nouveauté de l'API, c'est une **recommandation nouvelle** d'ADK sur une capacité déjà disponible que le track n'exploite pas. **Ce n'est pas corrigé ici** : le correctif (poser `context_cache_config` sur l'application du track) **n'est pas dans cette tranche** ; il est **suivi par [#34653](https://github.com/jsboige/CoursIA/issues/34653)** — voir §8.3. L'avertissement, lui, **est** committé : il figure dans les sorties de `OA-12c` (l. 285) et de `OA-16` (l. 823), donc il est lisible dans le dépôt, et non cantonné à un journal de rejeu. |

### 2.5 Pilote SK — les quatre autres modes d'orchestration (séquentiel, concurrent, group chat, Magentic)

`VÉRIFIÉ` — pilote [`eval-pilots/sk_orchestration_modes_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_orchestration_modes_pilot.py), exécuté sous `py -3.11` / semantic_kernel **1.41.3**, service **réel** (`gpt-4o-mini`, température 0, `max_completion_tokens` 160 pour les agents, budget **dur** compté par un connecteur instrumenté qui jette au-delà). Complète T2 (handoff, §2.3) : les cinq modes d'orchestration de la couche agents sont désormais couverts par un exemple exécuté.

Les trois mêmes rôles (`redacteur`, `critique`, `arbitre`) portent les quatre modes : la **charge est constante**, seule l'orchestration change, ce qui isole la propriété mesurée. Chaque mode tourne **deux fois** (2 × 4 = 8 exécutions).

**Ce qui est asserté, et ce qui ne l'est pas.** À température 0, la **signature structurelle** d'un run — la suite des agents qui ont répondu — est stable ; la **prose** ne l'est pas (§2.3, §2.4). Les pilotes assertent donc la structure. Trois propriétés, une par famille de mode :

- **séquentiel** : ordre **et** nombre fixes (la chaîne est déclarée : `redacteur → critique → arbitre`) ;
- **group chat** : ordre **et** nombre fixes (tour de table borné par `RoundRobinGroupChatManager(max_rounds=N)`) ;
- **concurrent** : **ensemble** fixe, ordre **libre** — les agents tournent en parallèle, exiger une séquence serait un faux négatif (mesuré : l'ordre a varié entre les deux runs, l'ensemble non) ;
- **magentic** : **ensemble** fixe, ordre **libre** — c'est le manager qui choisit qui parle ; l'ordre est sa décision, pas une propriété du mode.

Trace d'exécution (transcription abrégée — les lignes `apercu` de prose sont omises, cf. le déterminisme ci-dessous) :

```text
probe gpt-4o-mini: OK -> OK

MODE sequentiel  run1/run2: tours=3 agents=['redacteur','critique','arbitre']    STABLE: OK | TOURS [3,3]: OK
MODE concurrent  run1: tours=3 ['arbitre','critique','redacteur']
                 run2: tours=3 ['redacteur','critique','arbitre']               STABLE: OK | TOURS [3,3]: OK
MODE group_chat  run1/run2: tours=3 agents=['redacteur','critique','redacteur'] STABLE: OK | TOURS [3,3]: OK
MODE magentic    run1/run2: tours=2 agents=['redacteur','critique']             STABLE: OK | TOURS [2,6]: OK
Max round count reached.

SYNTHESE
  sequentiel   tours=3 (attendu [3,3]) stable=True couverture=True
  concurrent   tours=3 (attendu [3,3]) stable=True couverture=True
  group_chat   tours=3 (attendu [3,3]) stable=True couverture=True
  magentic     tours=2 (attendu [2,6]) stable=True couverture=True
MULTI-AGENTS PAR MODE: OK
ROUTING DETERMINISM: OK
LLM CALLS: 31/110
PILOT OK sk=1.41.3 modes=4
```

Les deux runs de **concurrent** montrent le point exact : même **ensemble** (`{arbitre, critique, redacteur}`), ordre **différent** — l'assertion porte sur l'ensemble trié, une comparaison de séquence aurait produit un faux négatif sur une implémentation correcte.

Quatre propriétés de la couche agents se déduisent de ces huit exécutions, et aucune n'est documentée de façon actionnable en amont :

| Fait | Détail |
| --- | --- |
| `agent_response_callback` se passe **au constructeur** | l'affecter après coup (`orchestration.agent_response_callback = messages.append`) est **silencieusement ignoré** en 1.41.3 : la liste de messages reste vide et le run paraît ne compter aucun tour. Les quatre constructeurs (`SequentialOrchestration`, `ConcurrentOrchestration`, `GroupChatOrchestration`, `MagenticOrchestration`) l'acceptent en kwarg. |
| `description` **obligatoire** dès qu'un manager choisit l'orateur | `GroupChatOrchestration` lève `ValueError: All members must have a description.` — sans manager (séquentiel, concurrent) le champ est inutile, avec manager (group chat, magentic) il est requis. Un agent décrit pour un mode l'est donc pour les quatre. |
| Le manager Magentic a besoin de son **propre budget de tokens** | il demande au service un `response_format=ProgressLedger` (JSON structuré) puis le valide par `ProgressLedger.model_validate_json(response.content)`. Avec les 160 tokens des agents, le JSON est **tronqué** et lève `ValidationError: Invalid JSON: EOF while parsing a value` — l'échec ne vient ni du modèle ni du mode, mais de la taille allouée à la réponse du manager. `StandardMagenticManager(prompt_execution_settings=...)` avec 1500 tokens corrige. Ce chemin appelle `get_chat_message_content(history, settings_clone)` **sans kernel** : l'erreur `The kernel is required for function calls` en est un symptôme trompeur, la cause réelle est la troncature. |
| Magentic **délègue selon la tâche**, pas selon le nombre de membres | sur une tâche triviale (« définir X en une phrase »), le manager délègue **une seule fois** (`redacteur`) puis répond — de façon **stable** sur deux exécutions. Un tour unique n'est donc pas un défaut du mode : c'est le comportement attendu d'un plan court. Pour démontrer la **planification**, la tâche doit exiger plusieurs rôles (le pilote passe une tâche dédiée qui nomme explicitement le passage par le critique). |
| Le manager Magentic **ne se termine pas seul** sur une tâche courte — il faut le borner | `max_round_count` vaut **`None` par défaut** (les deux autres garde-fous, `max_stall_count=3` et `max_reset_count`, sont posés). Mesure : non borné, le manager a produit **8 tours** (`critique` répété 5 fois) et épuisé le budget LLM avant la fin du second run. Borné à **2** comme à **3** rounds, il **bute sur le plafond** — la ligne `Max round count reached.` apparaît dans les deux cas, et la terminaison vient de la borne, jamais d'une satisfaction déclarée par le ledger. Un pilote Magentic doit donc poser `max_round_count` explicitement, et l'assertion de tours se lit comme « borné », pas comme « terminé naturellement ». |

**Ce que le relevé apprend pour l'évaluation comparative** : sur les quatre modes, la sonde structurelle exploitable est la **suite des `name` reçus par `agent_response_callback`**, avec une comparabilité qui dépend du mode — ordre inclus quand le mode le détermine, ensemble seul quand il ne le détermine pas. Appliquer la même assertion aux quatre modes produirait deux faux négatifs (concurrent, magentic) sur une implémentation correcte ; c'est la propriété du mode, pas la tolérance du test, qui fixe la forme de l'assertion. Le pilote ADK (§2.4) s'était déjà heurté au même point par l'autre bout (ordre C4 déterministe *par construction*), ce qui donne à la comparaison SK↔ADK une base commune : **le déterminisme se déclare par mode, jamais globalement**.

### 2.6 Pilote MAF — le graphe typé (WorkflowBuilder)

`VÉRIFIÉ` — pilote [`eval-pilots/maf_workflow_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/maf_workflow_pilot.py), exécuté sous `py -3.11` / `agent-framework-core` **1.9.0**, service **réel** (`gpt-4o-mini`, température 0, budget **dur** compté par un client instrumenté qui jette au-delà).

**MAF n'est pas un framework « objets d'orchestration ».** Aucune classe `SequentialOrchestration` / `HandoffOrchestration` n'existe : l'unité est le **graphe typé** — `WorkflowBuilder(start_executor=…)`, des `Executor` portant un `@handler`, des arêtes posées par `add_edge` et `add_switch_case_edge_group(Case(condition=…, target=…), …, Default(target=…))`. C'est la différence de nature avec SK, et elle décide de tout le reste : **qui parle ensuite n'est pas une décision d'agent**, c'est une arête du graphe.

**L'organe natif existe déjà dans le dépôt**, et c'est lui qui fixe l'idiome du pilote : le harnais du prover Lean construit exactement ce graphe (`SymbolicAI/Lean/agent_tests/prover/workflow.py`, `ProofWorkflowBuilder`, sept exécuteurs — `SearchAgent → TacticAgent → VerifyExecutor → CriticAgent → … → yield_output`). Le pilote reprend la même grammaire (`@handler`, `ctx.send_message`, `ctx.yield_output`, `add_switch_case_edge_group`) plutôt que d'en inventer une.

Les trois mêmes rôles que §2.5 (`redacteur`, `critique`, `arbitre`) et la même tâche : la charge est constante, seule l'orchestration change, ce qui rend les deux couches comparables. Le graphe posé est `redacteur → critique → (boucle de révision | arbitre)`, la branche étant une **lambda Python sur le message**.

Trace d'exécution :

```text
MAF 1.9.0 (agent-framework-core)
MAF run1: tours=5 agents=['redacteur', 'critique', 'redacteur', 'critique', 'arbitre']
MAF run2: tours=5 agents=['redacteur', 'critique', 'redacteur', 'critique', 'arbitre']
FORME STABLE: OK
MULTI-AGENTS: OK
ORDRE FIXE: OK
BOUCLE BORNEE: OK
LLM CALLS: 10/40
PILOT OK maf workflow roles=3
```

**La borne est falsifiée, elle n'est pas supposée.** Un run vert sur le seul chemin nominal ne prouve pas que le plafond de boucle mord. Avec `MAX_REVISIONS = 0`, le même pilote rend **3 tours** (`redacteur, critique, arbitre`) au lieu de 5 — la branche de retour est donc réellement gouvernée par la lambda, et les assertions distinguent les deux formes au lieu d'être tautologiques.

| Fait | Détail |
| --- | --- |
| Le routage est **déterministe par construction** | en SK/Magentic, un LLM choisit l'orateur et émet un `ProgressLedger` ; ici la condition est une lambda sur le message. Corollaire pour l'assertion : l'**ordre ET le nombre de nœuds** sont fixés par le graphe — même doctrine que séquentiel/group chat en §2.5, pas celle de concurrent/Magentic (ensemble fixe, ordre libre). |
| Ce que « stable » peut vouloir dire, et ne peut pas | le **chemin** est fixé par les arêtes, mais le **nombre de tours de boucle** dépend du drapeau `REVISION` rendu par le LLM. Asserter l'égalité exacte des deux séquences ferait échouer le pilote le jour où le critique répond `non` au premier tour. Le pilote asserte donc la **forme du chemin** (nœuds, ordre, alternance, terminaison sur `arbitre`) et borne séparément le nombre de tours. |
| Le repli des répétitions se fait **par identité de nœud**, pas par voisinage | la boucle alterne `redacteur, critique` : ses répétitions ne sont **pas** consécutives. Une première version repliait les seuls voisins identiques et rendait la séquence intacte — elle faisait **échouer le pilote sur un graphe correct** (mesure : `ORDRE FIXE: FAIL`). Un défaut de l'assertion, pas du graphe. |
| `agent_framework.__version__` **ne décrit pas** ce qui s'exécute | il rend la version du **métapaquet** (1.2.2 sur cet env), simple agrégateur de dépendances, alors que le cœur chargé est `agent-framework-core` (1.9.0). C'est le second numéro qui vaut ; un relevé qui cite le premier se trompe de deux ordres de version. |
| MAF était déjà dans le dépôt, à une version **sous son propre pin** | le harnais du prover déclare `agent-framework-openai>=1.3.0,<2.0.0` (`agent_tests/requirements.txt`), mais l'env ne portait que 1.2.2 du paquet agrégateur — les deux numéros divergent et le pin porte sur le **connecteur**, pas sur l'agrégateur. Installation alignée avant mesure (règle F : réparer, jamais contourner) ; `agent-framework-openai` 1.8.2, cœur 1.9.0. |

**Ce que le relevé apprend pour l'évaluation comparative.** SK et MAF ne répondent pas à la même question. SK offre une **bibliothèque de topologies prêtes** (séquentiel, concurrent, group chat, Magentic, handoff) où le choix de l'orateur est délégué à un manager — donc à un LLM dès que la topologie est dynamique. MAF offre un **graphe** où la topologie est écrite, donc inspectable et testable hors LLM, au prix de l'écrire soi-même. Le déterminisme n'est pas une propriété du framework mais de **ce qu'on met dans le graphe** : le prover Lean s'en sert précisément pour rendre son routage vérifiable (`SwitchCaseEdgeGroup` sur `msg.next_agent`), là où un manager Magentic l'aurait rendu probabiliste. Les deux couches sont donc complémentaires plutôt que concurrentes sur ce point, et le critère de choix est la **nature de la décision de routage** : écrite → MAF, déléguée → SK.

### 2.7 Couverture C# — mesurée par les assemblages, pas par la documentation

`VÉRIFIÉ` — sonde [`eval-pilots/csharp_coverage_probe.cs`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/csharp_coverage_probe.cs), exécutée sous .NET **10.0.204** (`dotnet run csharp_coverage_probe.cs`), exit 0.

Le point 4 de l'issue demande « ce que chaque moteur offre réellement en C# ». La méthode n'interroge pas la documentation mais **énumère les types publics des assemblages réellement déployés** par le restaurateur de paquets : un type absent de cette énumération n'est pas utilisable, quelle que soit la doc.

**Ce que la mesure renverse.** L'intuition naturelle — SK est le moteur historique du dépôt, donc le plus mature en C# — est fausse sur la couche agents. Les cinq objets d'orchestration mesurés en Python 1.41.3 (§2.3 à §2.5) **n'existent pas dans la surface stable** de SK C# 1.81.0, qui n'expose que le modèle historique `AgentGroupChat`. Ils existent tous les cinq dans **MAF C# 1.24.0**, avec le checkpoint et l'OTel que l'issue demande au point 3. Autrement dit, la couche la plus récente de SK est **Python d'abord**, tandis que MAF est **C# d'abord**.

> **Précision Q17 (2026-11-04)** — la phrase ci-dessus est **trop forte**, et la mesure l'a renversée : l'orchestration C# de SK **existe et est publiée**, mais **uniquement en version `-preview`** (`Microsoft.SemanticKernel.Agents.Orchestration` et `…Agents.Magentic`, qui n'ont jamais eu de version stable). La formulation exacte, mesurée et sourcée, est au **§5.6**. Ce que T6 établit reste vrai : ces topologies **ne sont pas** dans la surface stable, et le checkpoint comme l'OTel SK C# sont absents des **deux** surfaces.

| Moteur | Version mesurée | Types publics | Orchestration multi-agents en C# |
| --- | --- | --- | --- |
| Semantic Kernel | famille `Microsoft.SemanticKernel*` 1.81.0 — **4 assemblages**, dont `…Agents.Core` qui porte **17** types | **210** (union) | **modèle historique seul** : `AgentGroupChat`, `AgentGroupChatSettings`, `SequentialSelectionStrategy`, `ChatCompletionAgent` |
| MS Agent Framework | famille `Microsoft.Agents.AI*` 1.27.0 — **3 assemblages**, dont `…Workflows` qui porte **132** types | **286** (union) | **les cinq topologies** : `SequentialWorkflowBuilder`, `ConcurrentWorkflowBuilder`, `GroupChatWorkflowBuilder`, `MagenticWorkflowBuilder`, `HandoffWorkflowBuilder`, plus `WorkflowBuilder` |
| Google ADK | — | — | **aucune distribution C#** |

**Re-mesure Q17 du 2026-11-04** ([`eval-pilots/traces/out-Q17-csharp-coverage-1.27.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-csharp-coverage-1.27.0.txt), sortie 0, contrôles négatif et positif au vert). La sonde T6 mesurait MAF C# **1.24.0** ; elle a été rejouée à la version courante **1.27.0**. Le delta est faible mais réel : l'union dédoublonnée passe de **285 à 286** types, les quatre assemblages SK restent **inchangés** (`Abstractions` 132, `Agents.Abstractions` 27, `Agents.Core` 17, `Core` 35 → union **210**, identique à T6, SK .NET n'ayant rien publié depuis le 2026-10-06), et MAF C# garde les trois mêmes assemblages (`Agents.AI.Abstractions` 28, `Agents.AI.Workflows` 132, `Agents.AI` 126). **Aucun type n'a disparu** : les cinq topologies, les capacités de checkpoint et d'OTel sont toutes encore là.

**Ce que le chiffre est, et ce qu'il n'est pas** (précision apportée en réponse à une review). `210` et `285` sont l'**union dédoublonnée sur le nom court** des types publics de **toute la famille** d'assemblages préfixée, pas le compte d'un assemblage : le détail par assemblage est publié dans la trace ci-dessous (`Agents.Core` = 17, `Agents.Abstractions` = 27, `Abstractions` = 132, `Core` = 35 → union 210). Deux conséquences assumées : le total **dépend de ce que le projet hôte a restauré** (un connecteur de plus le gonfle), et deux types homonymes de namespaces différents y fusionnent — c'est donc un **plancher**, jamais un compte de types. Le propos de fond ne s'appuie pas sur ces totaux mais sur les **contrôles nommés** qui suivent.

Le contrôle négatif est lui aussi triangulé, parce qu'un contrôle par **nom exact** ne teste qu'une **convention de nommage** (celle de la couche agents Python) et pas la surface d'API C# : il est doublé d'un contrôle **par forme** (tout type SK C# en `*Orchestration`) et d'un contrôle **par assemblage** (`Microsoft.SemanticKernel.Agents.Orchestration.dll` déployé). Les trois rendent « absent » — c'est ce qui donne sa force à l'affirmation.

Capacités MAF C# mesurées, qui répondent directement au point 3 de l'issue :

| Capacité demandée | Type mesuré |
| --- | --- |
| reprise d'un long run (checkpoint) | `CheckpointManager`, `CheckpointInfo`, `FileSystemJsonCheckpointStore`, `WorkflowSessionCheckpointRecovery` |
| observabilité (traces OTel) | `OpenTelemetryWorkflowBuilderExtensions` |
| ledger du manager Magentic | `MagenticProgressLedger` (le pendant C# du `ProgressLedger` mesuré en Python, §2.5) |
| tour de table borné | `RoundRobinGroupChatManager` |

Trace d'exécution (abrégée — les lignes de contrôle individuelles sont ci-dessus) :

```text
SK (C#) -- 4 assemblage(s) balaye(s) :
   Microsoft.SemanticKernel.Abstractions.dll                    132
   Microsoft.SemanticKernel.Agents.Abstractions.dll              27
   Microsoft.SemanticKernel.Agents.Core.dll                      17
   Microsoft.SemanticKernel.Core.dll                             35
   union dedoublonnee (nom court)                               210   <- PLANCHER, pas un compte de types

MAF (C#) -- 3 assemblage(s) balaye(s) :
   Microsoft.Agents.AI.Abstractions.dll                          28
   Microsoft.Agents.AI.Workflows.dll                            132
   Microsoft.Agents.AI.dll                                      125
   union dedoublonnee (nom court)                               285   <- PLANCHER, pas un compte de types

CONTROLE NEGATIF -- l'orchestration de la couche agents SK Python doit etre ABSENTE du C#
   (a) par FORME -- types SK C# en `*Orchestration` : aucun  OK
   (b) par ASSEMBLAGE -- `Microsoft.SemanticKernel.Agents.Orchestration` deploye : non  OK
   (c) par NOM EXACT (convention Python) :
       absent  OK  SequentialOrchestration
       absent  OK  ConcurrentOrchestration
       absent  OK  GroupChatOrchestration
       absent  OK  MagenticOrchestration
       absent  OK  HandoffOrchestration

CONTROLE POSITIF -- les cinq topologies doivent etre PRESENTES dans MAF C#
   present OK  SequentialWorkflowBuilder
   present OK  ConcurrentWorkflowBuilder
   present OK  GroupChatWorkflowBuilder
   present OK  MagenticWorkflowBuilder
   present OK  HandoffWorkflowBuilder
   present OK  WorkflowBuilder

GOOGLE ADK (C#) -- balayage des assemblages deployes
   Google.Protobuf.dll

VERDICT controles : negatif=OK positif=OK
```

**Sur Google ADK (C#).** Le paquet officiel n'existe pas : `Google.Adk` est introuvable sur NuGet, et la recherche par mots-clés ne remonte que des homonymes tiers (`NTG.Adk` est un kit d'aviation, `Hazina.LLMs.GoogleADK` une enveloppe communautaire à quelques centaines de téléchargements). La sonde le mesure par **balayage du répertoire de sortie** : la seule assembly « Google » présente est `Google.Protobuf.dll`, dépendance transitive sans rapport avec un moteur agentique. Pour un dépôt qui enseigne en **.NET Interactive**, l'écart est décisif et se lit sans hypothèse.

**Ce que le relevé apprend pour l'évaluation comparative.** La question « quel moteur pour la distillation » reçoit ici une contrainte dure qui n'était pas visible dans la grille du 11/09 : nos séries sont **bilingues**, et un moteur qui n'existe qu'en Python oblige à maintenir deux piles pour un même enseignement. Sur ce critère, MAF couvre **les deux langages avec les mêmes topologies**, SK ne les couvre qu'en Python sur la couche agents, et ADK n'a pas de C# du tout. Cela ne tranche pas l'arbitrage — la maturité runtime et la dette de migration restent à mesurer — mais cela déplace un critère de « préférence » vers un **fait mesuré**.

**Forme du livrable, et pourquoi.** La sonde est une **app mono-fichier** (.NET 10, directives `#:package`) : aucun `.csproj` n'est ajouté au dépôt, donc aucun impact sur `dotnet/MyIA.CoursIA.sln`, `dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln` ni sur les workflows .NET (tous filtrés par chemin) — un projet orphelin aurait été happé par l'un ou l'autre. La reproduction demande le réseau pour la restauration des paquets, comme les pilotes Python demandent une clé d'API.

**Les traces d'exécution sont committées** ([`eval-pilots/traces/`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/)) : les `stdout` des pilotes, tels quels — pour qu'une affirmation `VÉRIFIÉ` de ce document soit une **propriété du dépôt** et non du poste de l'auteur. Le `stderr` n'est pas committé : les avertissements Python y impriment des chemins absolus, et un fichier committé n'en porte pas. La séparation est faite **à la capture**, jamais par retrait de lignes après coup. Une trace committée n'est pas un contrôle — le contrôle est le pilote, rejouable par la commande du README ; la trace est le témoin daté.

**Le coût de ce choix est payé, et il est petit.** Un `.csproj` hors solution aurait aussi rendu T6 rejouable ; l'app mono-fichier ne le fait pas *par elle-même* — les versions de paquets doivent être lisibles quelque part en dehors des directives. C'est le rôle de [`eval-pilots/README.md`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/README.md) : il porte les trois versions épinglées, la commande de restauration, l'interpréteur des pilotes Python et le modèle épinglé. T6 est donc rejouable depuis le dépôt seul, sans `.csproj` ni impact sur les solutions.

**Deux pièges de méthode, tous deux payés par une erreur réelle.** `Assembly.Load("<nom>")` ne suffit pas : rien ne référence ces assemblages, donc rien ne les charge, et la sonde rend « aucune assembly » sur un projet pourtant correctement restauré — il faut charger **par chemin** depuis le répertoire de sortie. Et un détecteur se valide par ses **faux négatifs**, pas par ses hits : d'où le contrôle négatif ci-dessus. Sans lui, « 0 hit » serait indiscernable de « sonde cassée » — le mode de défaut qui a fait passer pour un « résidu » un lake portant 80 % de la dette formelle du dépôt (règle anti-régression).

### 2.8 Pilote MAF — la couche agents (HandoffBuilder)

`VERIFIÉ` — pilote [`eval-pilots/maf_agents_handoff_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/maf_agents_handoff_pilot.py), exécuté sous le **venv projet** (Python 3.13) / `agent-framework-core` **1.21.0** + `agent-framework-orchestrations` **1.3.1** (lignes alignées pour la mesure — l'env portait core 1.15.0 avec orchestrations 1.1.1, incompatible sur le protocole request-info ; règle F), service **réel** `gpt-4o-mini`, température 0, `max_tokens` 200, budget **dur** de 40 appels comptés par un client instrumenté. Même scénario de triage que T2 (§2.3) et T3 (§2.4), même modèle épinglé en constante — les **trois** moteurs sont comparables par construction. Reproduction firsthand depuis l'emplacement livré : exit 0, **deux fois** (le second processus sert de mesure inter-processus du déterminisme).

```text
MAF versions: agent-framework-core 1.21.0, agent-framework-orchestrations 1.3.1
sonde OK (1 appel(s))
TOPOLOGIES PYTHON: Sequential, Concurrent, GroupChat, Magentic, Handoff
[technique #1] agents=['triage', 'specialiste_technique'] decision: specialiste_technique
[technique #2] agents=['triage', 'specialiste_technique'] decision: specialiste_technique
[formation #1] agents=['triage', 'specialiste_formation'] decision: specialiste_formation
[formation #2] agents=['triage', 'specialiste_formation'] decision: specialiste_formation
ROUTING CORRECTNESS: OK
ROUTING DETERMINISM: OK
LLM CALLS: 9/40
PILOT OK maf handoff model=gpt-4o-mini
```

**Déterminisme (pt 3, troisième moteur, troisième datapoint identique)** : à température 0, la décision de routage (quel spécialiste termine) est stable intra-processus et inter-processus ; la prose n'est pas assertée — même doctrine que T2/T3. Profil de coût identique à T2 : **exactement 2 appels LLM par run** (1 triage + 1 spécialiste), la sonde mise à part.

**La couche agents de MAF existe, mais elle vit dans un paquet séparé.** T5 (§2.6) pouvait laisser croire que MAF Python se réduit au graphe typé : c'est un artefact de périmètre, pas de nature. Les cinq topologies mesurées en C# par T6 existent en Python dans `agent-framework-orchestrations` — contrôle positif par import, zéro appel LLM : `SequentialBuilder`, `ConcurrentBuilder`, `GroupChatBuilder`, `MagenticBuilder`, `HandoffBuilder`. La parité C#/Python est donc réelle sur la couche agents (là où SK est Python d'abord, §2.7), et les **deux natures de routage coexistent chez MAF** : graphe écrit dans le cœur (T5), topologies déléguées dans orchestrations (ce pilote) — la conclusion du §2.6 se précise sans être renversée.

Faits d'API mesurés sur core 1.21.0 / orchestrations 1.3.1 :

| Fait | Détail |
| --- | --- |
| Drapeau obligatoire | `HandoffBuilder.build()` jette `ValueError` si un participant n'a pas `require_per_service_call_history_persistence=True` (« local history stays consistent with the service across handoff tool-call short-circuits »). |
| Agent de départ explicite | `with_start_agent(agent)` obligatoire — `build()` jette sinon (« Must call with_start_agent(...) before building the workflow »). |
| Entrée et lancement | message explicite `Message(role="user", contents=[Content(type="text", …)])` + `workflow.run(msg)` direct. `WorkflowAgent(workflow).run(...)` bute sur le handshake request-info du handoff (`AgentInvalidResponseException: Unexpected content type while awaiting request info responses`) — mesuré sur deux lignes de versions alignées, ce n'est pas un artefact de dérive. |
| Observable du locuteur | l'identité d'agent ne vit **ni** dans `AgentResponse` ni dans `Message` : c'est l'event qui la porte. Seuls les events `type='output'` (`executor_id` + réponse) marquent un tour de parole réel ; `executor_invoked`/`executor_completed` partent **aussi** pour les rounds du protocole interne (`should_respond=False`, sans appel LLM) — les compter fait lire un mesh bouclant là où la conversation réelle est `triage → spécialiste → fin`. |
| Terminaison | le workflow est en **posture interactive** : après la réponse du spécialiste il émet une `request_info` (`HandoffAgentUserRequest`) et attend l'utilisateur. Réutiliser le même workflow pour une nouvelle entrée fait avancer l'état mais laisse la requête pendante (warning « fresh message while request_info events are still pending ») — même hygiène que T2 : **reconstruire le workflow par invocation** (agents réutilisables, eux). |
| Spécialistes puits | un participant sans `add_handoff` déclenche un warning (« your workflow may get stuck ») mais est un **puits légitime** : le run termine sur sa réponse. Le warning se lit « ce agent ne peut pas re-transférer », pas « erreur ». |
| Comptage de versions | `agent_framework.__version__` (metapaquet) et `agent-framework-core` divergent — leçon déjà inscrite en T5, toujours vraie en 1.21. |

### 2.9 Pilote MAF couche agents — GroupChat (selection function) et Magentic (manageur + ledger)


`VÉRIFIÉ` — pilote [`eval-pilots/maf_groupchat_magentic_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/maf_groupchat_magentic_pilot.py), exécuté sous `agent-framework-core` **1.21.0** / `agent-framework-orchestrations` **1.3.1** (env venv du dépôt — le cœur a avancé depuis T5/T7), service **réel** (`gpt-4o-mini`, température 0, `max_tokens` 200, budget **dur de 60 appels** compté par un client instrumenté qui jette au-delà). Même banc de triage que T2/T3/T7 : deux entrées non ambiguës × deux exécutions par topologie. Reproduction firsthand depuis l'emplacement livré : exit 0.

Les deux topologies mesurées ici complètent la couche agents MAF entamée par T7 (handoff) — et elles portent **la question topologique décisive** pour l'évaluation comparative :

- **GroupChat** — qui parle ensuite n'est **pas négocié par un protocole du moteur** : c'est une **selection function que nous écrivons**, appelée à chaque tour avec l'état de la conversation (`GroupChatState(current_round, participants, conversation)`). Le pilote mesure ce seam : le triage répond en nommant son spécialiste (`SPECIALISTE TECHNIQUE` / `SPECIALISTE FORMATION` en majuscules), la selection function lit la conversation et route ;
- **Magentic** — le pattern orchestrateur : un agent **manageur** découpe la demande en une tâche confiée au spécialiste, le **ledger** (plan + avancement, en JSON) piste l'exécution, sous borne `max_round_count=1`.

Trace d'exécution (les deux runs — même process et processus frais — sont byte-identiques) :

```text
MAF versions: agent-framework-core 1.21.0, agent-framework-orchestrations 1.3.1
[GC technique #1/#2] agents=['triage', 'specialiste_technique'] decision: specialiste_technique
[GC formation #1/#2] agents=['triage', 'specialiste_formation'] decision: specialiste_formation
[MG technique #1/#2] participation: specialiste_technique
[MG formation  #1/#2] participation: specialiste_formation
GC ROUTING CORRECTNESS: OK / DETERMINISM: OK
MG PARTICIPATION CORRECTNESS: OK / DETERMINISM: OK
LLM CALLS: total 25/60 (groupchat 8, magentic 16)
PILOT OK maf groupchat+magentic model=gpt-4o-mini
```

**Déterminisme (pt 3, datapoint MAF couche agents)** : même doctrine que T2/T3/T7 — à température 0 on asserte la **décision** (quel spécialiste a parlé / participé), jamais la prose. Mesuré stable en intra-processus (2 exécutions par entrée) **et** inter-processus (relance complète : traces byte-identiques, y compris la répartition des appels 8/16).

Faits d'API mesurés sur orchestrations 1.3.1 :

| Fait | Détail |
| --- | --- |
| L'observable T7 ne dit pas qui a parlé ici | les events `type='output'` d'un GroupChat/Magentic portent l'id de l'**orchestrateur** (`group_chat_orchestrator` / `magentic_orchestrator`), pas des participants. Le tour de parole réel vit dans les events `type='group_chat'` : leur `data` est soit un `GroupChatRequestSentEvent` (tâche envoyée — sans appel LLM) soit un `GroupChatResponseReceivedEvent` (vraie réponse, champ `participant_name`). Seul le second compte. |
| **Le même extracteur sert les deux topologies** | Magentic **embarque un group chat interne** : ses tours de spécialistes passent aussi par des events `group_chat` → la fonction `auteurs()` du pilote (filtre `ResponseReceived` → `participant_name`) fonctionne à l'identique pour GroupChat et Magentic. Le plan du manageur, lui, vit dans les events `magentic_orchestrator` — hors tours de parole. |
| `executor_invoked`/`completed` partent aussi pour les rounds de protocole | ils tirent pour des rounds `should_respond=False` **sans appel LLM** (mesuré sur le flux complet d'un run) — les compter comme des tours surévalue la participation. C'est le même piège que le T7, vu de la couche orchestration. |
| Le manageur Magentic exige son **propre plafond de tokens** | ses prompts de ledger demandent du **JSON** (plan, avancement). À `max_tokens=200` le JSON est tronqué → `Progress ledger JSON parse failed (attempt 3/3): Unbalanced JSON braces` → l'orchestrateur RESET puis `Max round count reached` **sans que le plan n'ait jamais été consommé**. À 600 tokens pour le seul manageur (les spécialistes restent à 200), le ledger parse proprement et le routage s'exécute. Même famille que le fait SK §2.5 (manager Magentic = JSON structuré = budget dédié) — la contrainte est dans le **pattern Magentic**, pas dans le moteur. |
| La selection function est le seam evaluable | `GroupChatState.participants` est un `OrderedDict` (identifiant → description) ; `current_round` part à 0 (premier appel = qui ouvre), et `conversation[-1]` est la réponse à router. `TerminationCondition` n'est **pas** importable du top-level `agent_framework` — la borne passe par `max_rounds` du builder. |
| Coût par topologie | GroupChat : **2 appels/run** (triage + spécialiste, `max_rounds=2`) ; Magentic : **4 appels/run** (plan + ledger du manageur + réponse du spécialiste + ledger final) — le pattern orchestrateur coûte le double du routage par selection function sur ce banc. |

**Ce que le relevé apprend pour l'évaluation comparative.** Le §2.6 concluait que MAF-graph donne un routage **écrit** là où SK-Magentic le délègue à un LLM. La couche agents MAF nuance la partition : `GroupChatBuilder` rend le routage **écrit sans écrire le graphe** — la selection function est notre code appelé par le moteur, exactement le compromis que le handoff T7 délègue au protocole et que le graphe T5 impose en arêtes. Les trois couches forment un spectre (délégué → callable nôtre → graphe nôtre), et GroupChat en est **le point médian** : déterminisme testable hors LLM (la fonction est pure Python sur l'état) sans le coût d'écriture du graphe. Magentic, lui, reste le pattern délégué — avec la même exigence de budget de tokens du manageur que SK, et un coût par run double sur ce banc.

### 2.10 À venir

Le suivi des tranches vit dans le tableau **État du document** en tête de ce document, pas ici : le seul point du protocole encore ouvert est le **verdict par critère** (point 6), que le protocole réserve à l'arbitrage ai-01 + user. L'emplacement `eval-pilots/` accueille les pilotes Python et la sonde C# ; l'idiome de référence du graphe MAF est l'organe du dépôt (`SymbolicAI/Lean/agent_tests/prover/workflow.py`).

## 3. Pilote identique sur une vraie charge de distillation (point 3)

### 3.1 La charge partagée — fixture figée

`VERIFIÉ` (fixture [`distill_charge_fixture.md`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/distill_charge_fixture.md)) : la charge est la **section réelle** d'ouverture de [`SemanticKernel-01-Intro-Python.ipynb`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/SemanticKernel-01-Intro-Python.ipynb) (cellules 0-8 : objectifs, prérequis, sommaire, première cellule de code), extraite puis **figée** à la tête `8e9eaaaa0`. Écart **déclaré** dans le header de la fixture : la cellule 8, l'unique cellule d'authentification de la section, est tronquée par le budget de fixture — la charge distillée ne couvre donc pas l'authentification, et c'est un choix de borne, pas une caractéristique du carnet. Les trois répliques (P1 SK, P2 MAF, P3 ADK) distillent **ce fichier**, pas le carnet vivant — la charge est byte-stable entre moteurs, entre exécutions et entre dates.

### 3.2 P1 — Semantic Kernel : `GroupChatOrchestration` à manager custom

`VERIFIÉ` (pilote [`sk_distillation_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/sk_distillation_pilot.py), LOC self-mesurées reportées dans la trace [`out-P1-sk-distillation.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P1-sk-distillation.txt), sk 1.41.3, gpt-4o-mini temp 0, budget dur 16) :

- **La politique de tour vit dans le moteur** : trois `ChatCompletionAgent` (producteur ≤ 120 mots, critique à verdict imposé `VERDICT: ACCEPTE|REVISION:`, arbitre à `DECISION:`) reliés par `GroupChatOrchestration`, dont le manager custom `DistillationGroupChatManager` encode producteur → critique → [révision → producteur → critique] → arbitre dans `select_next_agent`, et scelle dans `should_terminate`. C'est la pièce que P2/P3 ré-encoderont dans l'idiome de leur moteur (graphe typé / boucle) — **même politique, organe différent**.
- **Mesures** (2 exécutions complètes) : 3 appels LLM/run, latences 1,82/0,69/0,83 s puis 1,83/0,72/0,77 s, mur 3,46/3,42 s, total 8/16 appels (sondes comprises). **Déterminisme OK** : (tours, décision, tour d'arbitrage) = (1, ACCEPTE, 1) identique sur les deux runs.
- **Comportement en échec** : une sonde sur un modèle inexistant échoue fort (`ServiceResponseException`, type nommé, clé jamais affichée) — aucun repli, aucune tentative masquée.
- **Deux constats de moteur, pas des trous du pilote** : (1) l'orchestration GroupChat appelle les agents **en streaming** — le compteur d'appels doit surcharger `get_streaming_chat_message_contents`, pas seulement la voie non-streaming (première version du pilote : 6 appels invisibles au compteur) ; (2) les chunks streaming n'exposent **pas** l'usage de jetons (l'API ne le rend que sur `stream_options.include_usage`, que SK ne positionne pas) — la mesure « tokens par appel » exige la voie non-streaming ; sur ce banc, la latence et le compte d'appels sont mesurés, les jetons sont `n/d` pour les tours d'agents. C'est une **différence d'observabilité par mode d'invocation**, audible pour le point 6.
- **Réserve de couverture, levée par ré-exécution.** La mesure initiale (ci-dessus) datait d'**avant** la documentation de la troncature de la cellule 8 : le critique acceptait au tour 1, seule la voie ACCEPTE était exercée. Le pilote a été **ré-exécuté sur la fixture réparée** (4859 caractères, troncature déclarée) : le critique rejette alors au tour 1 (`VERDICT: REVISION:` — la distillation ne couvre pas l'authentification), le producteur révise, le critique rejette de nouveau, l'arbitre scelle en `DECISION: RESIDUEL tour 1`. Séquence : producteur → critique → producteur → critique → arbitre (2 tours), déterminisme structurel OK sur les deux runs, 12/16 appels. **La branche RÉVISION du manager SK est donc exercée**, et le résultat **converge avec P2 (MAF)** : même séquence d'auteurs, même type de décision, même tour d'arbitrage. La divergence de verdict P1(ACCEPTE)/P2(RESIDUEL) relevait bien de la **charge**, pas du moteur — désormais prouvé par ré-exécution à charge identique. C'est la comparaison strictement à charge identique que le point 3 appelait.

### 3.3 P2 — Microsoft Agent Framework : `GroupChatBuilder` à selection function

`VERIFIÉ` (pilote [`maf_distillation_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/maf_distillation_pilot.py), trace [`out-P2-maf-distillation.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P2-maf-distillation.txt)) : la même politique de tour que P1, encodée cette fois dans une **selection function** appelée par le moteur à chaque tour avec `GroupChatState(current_round, participants, conversation)` — l'idiome MAF (`GroupChatBuilder`, orchestrations 1.3.1). Mêmes instructions mot pour mot, même fixture figée, même modèle épinglé `gpt-4o-mini` à température 0.

Relevé (deux runs, même process) :

```text
MAF versions: agent-framework-core 1.21.0, agent-framework-orchestrations 1.3.1, agent-framework-openai 1.16.0
sonde echec (modele inexistant): ChatClientException
[run 1] sequence: producteur -> critique -> producteur -> critique -> arbitre   verdict_final=REVISION   wall=7.23s
[run 2] sequence: producteur -> critique -> producteur -> critique -> arbitre   verdict_final=REVISION   wall=6.24s
    decision: DECISION: RESIDUEL tour 1: la cellule d'authentification est tronquee...
DETERMINISME (tours, decision, tour d'arbitrage): OK (2, 'RESIDUEL', '1') vs (2, 'RESIDUEL', '1')
LLM CALLS: 12/16
```

Le pilote reporte aussi ses LOC self-mesurées dans la trace (ligne `LOC PILOT`).

- **La branche RÉVISION est exercée ici, contrairement à P1.** En documentant la troncature de la cellule 8 dans la fixture (correctif de la review P1), la charge est devenue **non distillable complètement** : le critique rejette au tour 1 (`VERDICT: REVISION:` — la distillation ne couvre pas l'authentification), le producteur révise, le critique rejette de nouveau, l'arbitre scelle en `DECISION: RESIDUEL`. La politique conditionnelle complète (producteur → critique → révision → producteur → critique → arbitre) est donc mise à l'épreuve en P2, là où P1 n'exerçait que la voie ACCEPTE. C'est une couverture **gagnée par la réparation de la fixture**, pas par une charge écrite pour l'occasion.
- **Déterminisme asserti sur la structure, jamais la prose** : le tuple comparé est (tours, type de décision, entier du tour d'arbitrage) = `(2, RESIDUEL, 1)`. La phrase motivant le RESIDUEL varie entre runs (le LLM la reformule) ; le déterminisme ne la lit pas — c'est la même discipline qu'en P1, resserrée par une expression régulière sur `tour\s+(\d+)` plutôt qu'un découpage de chaîne fragile.

- **Écart d'environnement déclaré à l'installation** : `agent-framework-openai` n'existe **pas** en 1.21.0 sur PyPI (dernière disponible : 1.17.0, `pip index versions` le 29/10) — le connecteur est donc résolu par pip contre les pins `core 1.21.0` + `orchestrations 1.3.1` de T8 ; la ligne de versions effective est imprimée dans la trace (connecteur 1.16.0). Le constructeur prend `model=`, pas `model_id=`.
- **Deux pièges d'extraction, mesurés et corrigés** : (1) `GroupChatResponseReceivedEvent` ne porte **pas** le texte — seulement `round_index` et `participant_name` ; le texte vit dans l'event `executor_invoked` dont `data` est un `AgentExecutorResponse` (`executor_id` = nom de l'agent, `agent_response.text`/`.messages`). La séquence d'auteurs se lit donc sur les events `group_chat`, les textes sur les `AgentExecutorResponse`. (2) La selection function n'a **pas d'état terminal** : sans `termination_condition`, elle ré-élit l'arbitre jusqu'à `max_rounds`. La boucle se scelle donc par une `termination_condition` (`_apres_arbitre` : stop dès que le dernier auteur est l'arbitre), posée sur le builder — c'est l'homologue du `should_terminate` du manager SK de P1.
- **Comparabilité avec P1** : même fixture figée, même politique, même réglage, organe différent — exactement ce que vise le point 3. Chez SK la boucle vit dans un `GroupChatManager` custom (deux méthodes `select_next_agent`/`should_terminate`), chez MAF dans une selection function + une termination condition posées sur le builder. **Convergence prouvée à charge identique** : P1 a été ré-exécuté sur la fixture réparée (cf §3.2) et produit la **même** séquence (producteur → critique → producteur → critique → arbitre), le **même** type de décision (`RESIDUEL`), le **même** tour d'arbitrage (1) que P2. Les deux répliques ne divergent que sur l'idiome d'orchestration, pas sur le résultat — c'est la mesure centrale du point 3.

### 3.4 P3 — Google ADK : boucle Python de désignation explicite sur session partagée

`VERIFIÉ` (pilote [`adk_distillation_pilot.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/adk_distillation_pilot.py), trace [`out-P3-adk-distillation.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P3-adk-distillation.txt)) : la même politique de tour que P1/P2, mais **sans manager de group-chat ni selection function** — ADK n'a pas cet idiome dans notre setup. La politique vit dans une **boucle Python de désignation explicite** (contrat C4 de l'organe `AdkOrchestrator` du Track2, réutilisé tel quel) : notre code décide qui parle ensuite, invoque l'agent désigné via un `Runner` ADK sur une `InMemorySessionService` **partagée**, lit sa réponse, re-désigne. C'est exactement la différence de nature que le point 3 veut mesurer : là où SK/MAF exposent un point d'extension *orchestrateur* (manager, selection function), ADK expose des primitives (`Runner`, `SessionService`) et laisse la politique à l'appelant.

Relevé (deux runs, même process) :

```text
ADK version: google-adk 2.8.0
sonde echec (modele inexistant): NotFoundError
charge: distill_charge_fixture.md (4859 caracteres, fixture figee)
[run 1] tours=1 verdict_critique=ACCEPTE wall=4.03s
    sequence: producteur -> critique -> arbitre
    decision: DECISION: RESIDUEL tour 1: La cellule d'authentification est tronquee...
[run 2] tours=1 verdict_critique=ACCEPTE wall=4.56s
    sequence: producteur -> critique -> arbitre
    decision: DECISION: RESIDUEL tour 1: La cellule d'authentification est tronquee...
DETERMINISME (tours, decision, tour d'arbitrage): OK (1, 'RESIDUEL', '1') vs (1, 'RESIDUEL', '1')
LLM CALLS: 7/16
```

Le pilote reporte ses LOC self-mesurées dans la trace (ligne `LOC PILOT`).

- **Désignation explicite obligatoire, mesurée.** Passer `prompt=None` après le premier rôle (c'est-à-dire laisser ADK router par handoff implicite) produit des warnings `Event from an unknown agent` et des séquences d'auteurs instables — le routeur implicite ne connaît pas nos trois rôles. Le pilote passe donc à chaque tour un **prompt de désignation explicite** (« À toi de jouer, critique : … ») : la session partagée porte l'historique complet, le prompt ne fait que désigner. C'est l'équivalent ADK du contrat C4 de l'organe Track2, et c'est la condition de reproductibilité de la séquence.
- **Deux verdicts distincts, non contradictoires.** Le critique porte sur la **qualité de la distillation** (exactitude, non-invention, concision — il accepte), l'arbitre sur la **recevabilité au regard de la charge** (la cellule d'authentification est tronquée, il scelle en RESIDUEL). Le résumé du pilote affiche donc `verdict_critique` et `decision` séparément : un `ACCEPTE` du critique suivi d'un `RESIDUEL` de l'arbitre est un comportement correct, pas un bug d'extraction.
- **Variabilité inter-processus observée, honnêtement reportée.** Sur une exécution antérieure du même pilote, les deux runs ont divergé (`(1, RESIDUEL, 1)` vs `(2, ACCEPTE, 1)`) — un outlier LLM : la première critique a parfois demandé une RÉVISION au lieu d'accepter, changeant la structure du tour. Température 0 ne garantit donc pas l'identité structurelle inter-processus chez ADK, contrairement à ce que P1/P2 ont montré sur leur setup. La trace committée est la mesure **reproductible sur deux runs consécutifs du même process** ; l'outlier est documenté ici plutôt que masqué par une relance sélective. C'est un constat de moteur utile pour le point 3 (et cohérent avec §3.1 : la prose des spécialistes n'est pas byte-identique entre processus).
- **Comparabilité avec P1/P2** : même fixture figée (4859 caractères), même politique, même modèle épinglé à température 0, même budget dur de 16 appels. Les trois répliques convergent sur la décision arbitrale (`RESIDUEL` lié à la troncature de la cellule 8) quand elles la mesurent sur la fixture réparée ; elles diffèrent sur l'**idiome d'orchestration** — manager custom (SK), selection function + termination condition (MAF), boucle de désignation de l'appelant (ADK). C'est précisément la mesure du point 3 : la même charge, trois organes, trois natures de contrôle du tour.

### 3.5 Charge réelle et mesures comparables — les trois moteurs sur le même endpoint

**La fixture est un contrôle, pas une mesure.** La charge figée de §3.1 (4 859 caractères, troncature déclarée de la cellule 8) est byte-stable : elle prouve que les trois moteurs reçoivent exactement la même entrée. Elle force aussi la branche RÉVISION, ce qui en fait un banc de test de politique, pas une charge de travail. La charge **réelle** est extraite d'un carnet **vivant** par [`build_real_charge.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/build_real_charge.py) : cellules 0..13 de [`../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10-FreeEnergySurprise-Python.ipynb`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-10-FreeEnergySurprise-Python.ipynb), 18 916 caractères, extraction à la tête `ade9c21efb604`. Elle **complète** la fixture, elle ne s'y substitue pas : le comparatif des trois moteurs se fait sur la **même** charge dans les trois, jamais sur une charge différente.

**Le re-pinning est déclaré, jamais subi.** Les trois pilotes acceptent un endpoint, un modèle, un budget de jetons, une graine et une charge par variables d'environnement (`PILOT_BASE_URL`, `PILOT_MODEL`, `PILOT_MAX_TOKENS`, `PILOT_SEED`, `PILOT_CHARGE`), et **impriment l'endpoint et le modèle effectifs** dans leur trace : la trace est auto-portante et rejouable. Ce siège ne porte pas de `.secrets/master.env` ; l'endpoint de septembre est donc remplacé, **pour les trois moteurs à la fois**, par le vLLM local (`http://localhost:5002/v1`, modèle `qwen3.6-35b-a3b`, température 0, graine 1234). Aucun moteur n'est mesuré sur un endpoint que les deux autres ne partagent.

**Le budget de jetons est un paramètre de mesure.** Le vLLM local sert un **modèle de raisonnement** (`--reasoning-parser qwen3`) : le budget de complétion couvre le raisonnement **et** la réponse. À `PILOT_MAX_TOKENS=1200`, le producteur n'a renvoyé aucune distillation (« aucune distillation n'a été produite dans la chaîne ») — le budget était absorbé par le raisonnement. Les relevés officiels sont donc faits à **3000**. Enseignement de comparabilité : un budget trop court ne dégrade pas la sortie, il la **supprime**, et un comparatif fait à ce budget-là mesure une absence de sortie, pas des moteurs.

**Les trois mesures** (`VERIFIÉ` — traces committées, deux runs par moteur dans la même trace) :

| Moteur | Organe d'orchestration | Appels LLM (run 1 + run 2) | Latence cumulée des appels | Jetons (in/out) | Tours | Décision | Déterminisme structurel | LOC pilote |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SK 1.41.3 | `GroupChatOrchestration` + manager custom | 3 + 3 (8/16 rapportés, sondes comprises) | 474,8 s | `n/d` (streaming) | 1 | `DECISION: ACCEPTE tour 1` | OK | 416 |
| MAF (core 1.21.0, orchestrations 1.3.1) | `GroupChatBuilder` + selection function | 5 + 3 (10/16 rapportés) | 545,5 s | `n/d` (`None`) | 1 | `DECISION: ACCEPTE tour 1` | OK | 405 |
| ADK 2.13.0 | boucle de désignation explicite, session partagée | 3 + 3 (7/16 rapportés) | 224,5 s | 38 766 / 6 387 | 1 | `DECISION: ACCEPTE tour 1` | OK | 457 |

Traces : [`out-P1-sk-distillation-vllm.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P1-sk-distillation-vllm.txt) · [`out-P2-maf-distillation-vllm.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P2-maf-distillation-vllm.txt) · [`out-P3-adk-distillation-vllm.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P3-adk-distillation-vllm.txt).

**Limite de la trace SK historique** : son comparateur extrayait `DECISION` plutôt que `ACCEPTE` ou `RESIDUEL`. Son indicateur `OK` ne vérifiait donc pas le type de décision. Les deux lignes de décision imprimées dans cette trace sont toutes deux `ACCEPTE tour 1` : leur concordance est vérifiable par lecture, indépendamment de cet indicateur. Le comparateur a été corrigé pour les exécutions futures ; aucune nouvelle exécution n'est revendiquée ici.

**Ce que la comparaison établit**

- **Convergence structurelle sur une charge non dégénérée** : les trois moteurs produisent la **même** séquence d'auteurs (producteur → critique → arbitre), le **même** nombre de tours (1), le **même** type de décision (`ACCEPTE`) et le **même** tour d'arbitrage (1) — sur une charge 3,9× plus grosse que la fixture et, surtout, **non tronquée** : la branche RÉVISION n'y est pas forcée. Le déterminisme structurel (tours, type de décision, tour d'arbitrage) est `OK` dans les trois sur deux runs consécutifs.
- **Divergence d'observabilité** : seul ADK expose l'usage de jetons (38 766 entrants / 6 387 sortants). SK en streaming ne l'expose pas (`n/d`, cf §3.2) et MAF renvoie `None`. C'est une différence **d'observabilité**, pas de coût : le volume de jetons n'est comparable qu'entre moteurs qui l'exposent.
- **Divergence de coût mesuré** : 8 appels LLM (SK), 10 (MAF), 7 (ADK) pour la même séquence de trois auteurs ; 474,8 s, 545,5 s et 224,5 s de latence cumulée des appels.

**Ce que la comparaison n'établit pas** — limites nommées

- un seul endpoint, un seul modèle, une seule charge : le comparatif est **intra-banc**, pas une généralisation ;
- la latence dépend de la **charge partagée du vLLM** (le même serveur sert la flotte) : ces durées sont des ordres de grandeur, pas une mesure de performance des moteurs ;
- MAF a consommé **5 appels** au premier run pour la même séquence de trois auteurs qu'au second (**3 appels**) : l'écart est **mesuré**, son origine n'est pas établie ici ;
- la prose n'est pas comparée — seule la structure l'est (la formulation des motifs varie d'un run à l'autre, y compris à température 0).


## 4. Coût pour le dépôt (point 5)

Le point 5 demande trois choses : ce qui existe déjà, la dette de migration, et la valeur pédagogique. Mesures firsthand sur l'arbre à la tête de cette PR.

### 4.1 Ce qui existe déjà (inventaire mesuré)

| Moteur | Présence dans le dépôt | Mesure |
|---|---|---|
| **Semantic Kernel** | série pédagogique **bi-langage**, C# concentrée | `GenAI/SemanticKernel/` — 23 carnets (18 Python, 5 `.net-csharp`) selon `COURSE_CATALOG.generated.json` au head (mesuré, §5.4). La partie C# (5 carnets) inclut les 2 du préfixe `Semantic-fleet-*` ; la couche agents (`01` à `11`) est **Python seule** |
| **Google ADK** | série pédagogique dédiée (Python) + organe d'orchestration réutilisable | `ML/OrchestrationAgents/` (14 carnets), plus `utils/adk_runtime.py` (`build_agent`, `run_agent_turn`) et `utils/adk_orchestrator.py` (contrat C4) — réutilisés tels quels par le pilote P3 |
| **Microsoft Agent Framework** | **aucune série pédagogique** — présent uniquement dans les pilotes d'évaluation de ce chantier | `grep` sur `agent-framework`/`Microsoft.Agents.AI` dans les `.ipynb` ne retourne que les pilotes ; MAF n'apparaît que dans `eval-pilots/` |
| **semantic-fleet** | sous-module épinglé | `MyIntelligenceAgency/semantic-fleet`, branche `stable-from-v0343` (`.gitmodules`) — infrastructure de flotte SK, hors série pédagogique |
| **pilotes d'évaluation** | pilotes autonomes + traces committées | `eval-pilots/` : SK (T1/T2/T4/P1), MAF (T5/T7/T8/P2), ADK (P3) — chacun exécutable firsthand, traces dans `traces/` |

Le constat structurel : **le dépôt enseigne déjà deux des trois moteurs** (SK en C# et Python, ADK en Python via Track2), et le troisième (MAF) n'a **pas** de série — il n'existe chez nous que comme objet de mesure. C'est le déséquilibre que le point 5 doit nommer.

### 4.2 Dette de migration

`VERIFIÉ` contre l'inventaire : la dette n'est **pas** symétrique.

- **Pas de migration à proprement parler** : SK et ADK ont chacun leur série et leurs idiomes, stables. Rien à porter d'un moteur à l'autre — les séries coexistent sans se concurrencer.
- **La dette réelle est un manque, pas un portage** : MAF n'a pas de série pédagogique. Le combler signifierait **écrire** une série (au moins un carnet couche agents : `HandoffBuilder`, `GroupChatBuilder`, `MagenticBuilder` — les trois idiomes déjà exécutés en T7/T8), pas migrer du contenu existant. Le coût est donc celui d'une **création**, bornée par ce que T5/T7/T8/P2 ont déjà mesuré et documenté (les pièges d'extraction, la termination condition, la ligne de versions `core 1.21.0` + `orchestrations 1.3.1` + connecteur résolu).
- **Dette d'environnement déclarée, et elle a grandi** : les trois moteurs exigent des venv **distincts** (SK 1.41.3 ; MAF core 1.21.0 + orchestrations 1.3.1 ; ADK 2.8.0 + litellm + pydantic-settings). Ce n'est pas une dette de code mais une dette de **reproductibilité** : un étudiant qui veut rejouer les trois pilotes doit monter trois environnements. Le README `eval-pilots/` documente chacun. **L'écart s'est creusé depuis** : au 2026-11-04, les versions courantes sont SK 1.46.0, MAF core 1.24.0 + orchestrations 1.4.1, ADK 2.13.0 (§5.1) — mais **l'écart n'est pas uniforme** : le pin SK a **190 jours**, celui d'ADK **70 jours**, et celui de MAF **27 jours** seulement (§5.1). Le pilote SK est donc la dette principale ; le pilote MAF est à trois versions mineures de la version courante.

### 4.3 Valeur pédagogique — enseigner les trois est la bonne réponse pour un cours

**Corrections apportées par Q17 (2026-11-04).** Trois affirmations de cette section étaient fausses ou ambiguës ; elles sont rectifiées ci-dessous, et la section a été réécrite pour ne rien laisser subsister. Les traces committées des trois pilotes sont la preuve.

Le point 3 a mesuré la chose décisive : **à charge identique, les trois moteurs convergent sur la décision finale, pas sur la structure de l'orchestration.** Ce qui est commun, c'est le `DECISION` rendu à l'arbitre (`RESIDUEL tour 1`) ; ce qui diffère, c'est **le nombre d'étapes et l'idiome de contrôle du tour**.

| Réplique | Trace | Étapes | Verdict du critique | Décision finale |
| --- | --- | --- | --- | --- |
| P1 (SK) | [`out-P1-sk-distillation-reexec.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P1-sk-distillation-reexec.txt) | **5** (producteur → critique → producteur → critique → arbitre) | `REVISION` | `RESIDUEL tour 1` |
| P2 (MAF) | [`out-P2-maf-distillation.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P2-maf-distillation.txt) | **5** (même séquence) | `REVISION` | `RESIDUEL tour 1` |
| P3 (ADK) | [`out-P3-adk-distillation.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-P3-adk-distillation.txt) | **3** (producteur → critique → arbitre) | `ACCEPTE` | `RESIDUEL tour 1` |

La version initiale de cette section affirmait « les trois moteurs produisent **la même structure et le même verdict** ». C'est faux sur la structure : SK et MAF convergent entre eux à 5 étapes, ADK s'arrête à 3 parce que son critique **accepte** là où les deux autres demandent une révision. La convergence réelle — et c'est elle qui est instructive — porte sur la **décision de l'arbitre**, qui est la même pour les trois. Le §3.4 décrivait déjà exactement cela ; cette section en divergeait.

Ce qui subsiste, et qui fait la valeur d'un enseignement multi-moteurs :

- **Le concept transférable est la politique d'orchestration** (producteur → critique → [révision] → arbitre), et elle se ré-encode dans trois idiomes : un manager à deux méthodes (SK), une selection function + une termination condition (MAF), une boucle de désignation de l'appelant (ADK). Un étudiant qui a vu les trois sait que l'orchestration est un **choix de conception**, pas une propriété du moteur — et la mesure le prouve : à charge identique, la même politique ne produit pas la même conversation.
- **La différence de nature est elle-même le cours** : SK et MAF exposent un **point d'extension orchestrateur** (le moteur appelle votre code pour savoir qui parle ensuite), ADK expose des **primitives** (`Runner`, `SessionService`) et laisse la politique à l'appelant. C'est une distinction architecturale réelle, mesurée, qu'on ne peut pas enseigner avec un seul moteur.
- **L'expertise multi-moteurs de la flotte est un atout, mais un atout à deux moteurs.** SK et ADK ont chacun leur série **écrite et exécutée** ; MAF n'a **aucune série pédagogique** (§4.1) — il n'existe chez nous que comme objet de mesure, dans les pilotes. Le coût marginal d'enseigner MAF est donc celui d'une **création**, pas celui d'une exploitation ; celui d'enseigner SK et ADK est quasi nul.

**Réserve d'honnêteté — une seule « couverture C# », pas deux.** Le §2.7 mesure la **couverture d'API C#** (quels types un moteur expose-t-il réellement en C# ?). Cette section parle de **série pédagogique C#** (qu'y a-t-il à enseigner ?). Les deux mots se ressemblent, ne mesurent pas la même chose, et les confondre avait produit une affirmation fausse. La réserve se formule donc ainsi :

- **couverture d'API C#** : SK expose le modèle historique seul ; MAF expose les cinq topologies, le checkpoint et l'OTel ; ADK n'a **aucune distribution C#** (mesuré : aucun paquet NuGet — §2.7 et §5.5) ;
- **série pédagogique C#** : le dépôt n'en compte qu'une, celle de SK — 5 carnets `.net-csharp` sur les 23 de `GenAI/SemanticKernel/` (mesuré, §5.4). `ML/OrchestrationAgents` est intégralement Python, et MAF n'a rien.

Un cours bi-langage ne peut donc pas être symétrique sur les trois moteurs ; c'est une borne à déclarer, pas à masquer. Le verdict par critère (quel moteur pour quel usage) reste au point 6, réservé à ai-01 + user.

## 5. Arbitrage 2026-11 — API courantes, trajectoire et besoins réels (Q17)

Cette section répond au grain posé par ai-01 sur [#14499](https://github.com/jsboige/CoursIA/issues/14499) le 2026-11-04 : **les API réelles aux versions courantes**, **l'évolution récente et la trajectoire**, **nos besoins moteur par moteur**. Elle porte aussi les corrections apportées au §4.

Comme le reste du document, chaque affirmation est `VÉRIFIÉ` (mesure firsthand, trace ou chemin cité) ou `RAPPORTÉ` (source primaire datée citée).

### 5.1 Versions courantes — mesurées le 2026-11-04

Sources des dates : API PyPI (`https://pypi.org/pypi/<paquet>/json`, date de publication **la plus ancienne** d'une version — la première publication, pas la dernière, pour ne pas dater une version par un re-push) et API NuGet *flat container* (`https://api.nuget.org/v3-flatcontainer/<id>/index.json` pour les versions, puis date lue dans l'index central ZIP du `.nupkg`). L'API `registration` paginée n'est pas utilisée : elle rend `items: null` pour `microsoft.semantickernel`, ce qui la rend muette là où elle devrait parler.

| Moteur | Paquet | Version courante | Publiée le | Pin des pilotes | Âge du pin |
| --- | --- | --- | --- | --- | --- |
| SK (Python) | `semantic-kernel` | **1.46.0** | 2026-10-28 | 1.41.3 (2026-04-28) | **190 j** |
| SK (.NET, surface stable) | `Microsoft.SemanticKernel.Agents.Core` | **1.81.0** | 2026-10-06 | 1.81.0 | 29 j |
| SK (.NET, surface preview) | `…Agents.Orchestration` / `…Agents.Magentic` | **1.81.0-preview** | 2026-10-06 | (non épinglé) | 29 j |
| MAF (Python, cœur) | `agent-framework-core` | **1.24.0** | 2026-10-30 | 1.21.0 (2026-10-08) | 27 j |
| MAF (Python, topologies) | `agent-framework-orchestrations` | **1.4.1** | 2026-10-30 | 1.3.1 (2026-10-08) | 27 j |
| MAF (Python, connecteur) | `agent-framework-openai` | **1.18.0** | 2026-10-30 | 1.16.0 (2026-10-08) | 27 j |
| MAF (.NET) | `Microsoft.Agents.AI` / `.Workflows` | **1.27.0** | 2026-10-30 | 1.24.0 (2026-10-07) | 28 j |
| ADK (Python) | `google-adk` | **2.13.0** | 2026-10-23 | 2.8.0 (2026-08-26) | 70 j |

`VÉRIFIÉ` — également mesuré : le pin `google-adk==2.8.0` **n'est plus** celui du track pédagogique. La tranche 6 de [#34061](https://github.com/jsboige/CoursIA/issues/34061) a porté [`ML/OrchestrationAgents/requirements.txt`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt) à `google-adk==2.17.1` (§8.1) ; la version courante d'ADK n'est plus 2.13.0 non plus (§2.4). **L'écart du pin pilote n'est donc plus l'état du cours lui-même** : il est redevenu ce qu'il était — un artefact d'évaluation, les pilotes rejoués aux versions courantes (§2.2-§2.4) tournent désormais sur la même version que la série. Ce qui **reste** vrai, et que ce tableau ne dit pas : les quatorze carnets de la série ne sont **pas** tous committés avec des sorties produites sous 2.17.1 (§8.4), et le job CI `adk-contracts` installait encore 2.8.0 jusqu'à la présente tranche (§8.1).

**La lecture qu'il faut faire de ce tableau, et celle qu'il ne faut pas faire.** Un seul pin est franchement vieux : **SK Python, 190 jours**. MAF est à **27 jours** de sa version courante — les pilotes MAF tournent sur une ligne récente, et l'écart avec la version courante est de **trois versions mineures**, pas d'une génération. ADK est à 70 jours (cinq versions mineures derrière). Une formulation du type « les pilotes tournent sur des versions de six mois, trois mois et deux mois et demi » serait donc **fausse pour MAF**, qui est le cas le plus favorable de la série.

### 5.2 Cadence de publication depuis le 2026-09-01

`VÉRIFIÉ` — comptage sur les dates de publication mesurées ci-dessus, fenêtre de 64 jours.

| Paquet | Sorties dans la fenêtre | Rythme observé |
| --- | --- | --- |
| `agent-framework-core` | **8** | ~une par semaine |
| `agent-framework-openai` | 7 | ~une par semaine |
| `agent-framework-orchestrations` | 6 | ~une par semaine |
| `Microsoft.Agents.AI` et `.Workflows` | 7 chacun | ~une par semaine |
| `google-adk` | 7 | ~une par semaine |
| `semantic-kernel` (Python) | **2** | ~une par mois |
| `Microsoft.SemanticKernel.Agents.Core` (.NET) | **2** | 1.80.1 le 2026-09-03, 1.81.0 le 2026-10-06, **rien depuis** |

**Ce que la cadence dit, et qu'elle ne dit pas.** L'écart de rythme entre MAF/ADK (une sortie par semaine) et SK (une par mois) est **mesuré**. Il **s'explique** par la succession annoncée (§5.3) — mais cette explication est `RAPPORTÉ`, pas mesurée : la cadence est un fait, sa cause est une intention de l'éditeur. Deux observations complètent la mesure sans la surinterpréter :

- **SK Python a connu un trou de deux mois** : 1.44.1 le 2026-08-06, puis 1.45.0 le 2026-10-06. Sur les neuf versions depuis avril, c'est le seul intervalle de plus de cinq semaines.
- **SK .NET est silencieux depuis le 2026-10-06** (29 jours à la date de mesure), et la version qui plafonne est **exactement celle qu'épingle la sonde C#** : la surface C# de SK n'a pas bougé depuis la mesure T6 (§2.7).

### 5.3 Statut et trajectoire — sources primaires datées

`RAPPORTÉ` — sauf mention contraire, faits relevés sur source primaire datée, consultée le 2026-11-04.

**Semantic Kernel → Microsoft Agent Framework : une succession annoncée, pas une dépréciation silencieuse.**

- `VÉRIFIÉ` (source primaire datée) — [devblogs.microsoft.com/agent-framework/semantic-kernel-and-microsoft-agent-framework/](https://devblogs.microsoft.com/agent-framework/semantic-kernel-and-microsoft-agent-framework/), **7 octobre 2025** : « We will continue to support Semantic Kernel v1.x for the foreseeable future. We will continue to address critical bugs, security issues […] for a least one year after Microsoft Agent Framework leaves Preview and is Generally Available. » Le même billet pose : « Think of Microsoft Agent Framework as Semantic Kernel v2.0 (it's built by the same team!). »
- `VÉRIFIÉ` — [github.com/microsoft/semantic-kernel](https://github.com/microsoft/semantic-kernel) (README, page non datée, consultée le 2026-11-04) : « Semantic Kernel is now Microsoft Agent Framework! […] Microsoft Agent Framework (MAF) is the enterprise‑ready successor to Semantic Kernel. » Le README renvoie à un guide de migration.
- `VÉRIFIÉ` — [devblogs.microsoft.com/agent-framework/category/announcements/](https://devblogs.microsoft.com/agent-framework/category/announcements/), **3 avril 2026** : « Microsoft Agent Framework has reached version 1.0 for both .NET and Python. […] This is the production-ready release: stable APIs, and a commitment to long-term support. »

**Ce que ces trois sources donnent, une fois composées.** MAF est GA depuis le **2026-04-03** ; la promesse de support de SK v1.x court donc **au moins un an après cette date**, soit **jusqu'au 2027-04-03 au plus tôt**. C'est une borne, pas une date : le billet dit « for the foreseeable future » et ne publie pas de date de fin. La conséquence pratique est nette — **SK n'est pas mort, mais il ne recevra plus de fonctionnalités** : ce sont les correctifs de sécurité et les bugs critiques qui continuent, et les nouveautés vont à MAF. Pour un choix d'adoption à trois ans, c'est l'argument qui pèse.

`VÉRIFIÉ` — [github.com/microsoft/agent-framework](https://github.com/microsoft/agent-framework) (README, non daté) : « Full framework support for both Python and C#/.NET implementations with consistent APIs » ; Go est maintenu dans un dépôt séparé. `VÉRIFIÉ` — [releases MAF](https://github.com/microsoft/agent-framework/releases), **2026-10-30** : `python-1.24.0` et `dotnet-1.27.0` ; le README fournit un « Guide to migrate from Semantic Kernel ».

**Google ADK : deux lignes vivantes, et une documentation qui advertise plus de langages que ce que nous mesurons.**

- `VÉRIFIÉ` — [adk.dev](https://adk.dev/) (non daté, consulté le 2026-11-04) : « Available in Python, TypeScript, Go, Java, and Kotlin. » / « New in ADK 2.0! » (graph workflows), « ADK TypeScript 2.0 GA ».
- `VÉRIFIÉ` — [releases adk-python](https://github.com/google/adk-python/releases) : la ligne 2.x publie `v2.13.0` le **2026-10-23** ; la ligne 1.x a encore publié `v1.39.1` le **2026-08-27**, c'est-à-dire **après** le démarrage de la ligne 2.x (`v2.7.1`, 2026-08-17). Les deux lignes coexistent donc — mais **la ligne 1.x est silencieuse depuis le 2026-08-27** (69 jours), quand la ligne 2.x a continued à publier au rythme hebdomadaire. Le fait mesuré est une **coexistence qui s'est figée**, pas un parallélisme actif.
- `VÉRIFIÉ` — mêmes notes de version : `v2.13.0` déprécie la télémétrie legacy (« deprecate call_llm span and OpenTelemetry 1.36 GenAI semconv ») ; `v2.10.0` fait émettre un `DeprecationWarning` **à l'import** des modules audio legacy.
- `NON TROUVÉ` — aucune déclaration explicite de politique de maintenance 1.x vs 2.x (page d'accueil, README, notes de version : rien). Pas de roadmap publiée pour ADK non plus.

**Ce que « ADK n'est pas Python-only » ne veut pas dire.** La documentation annonce cinq langages, mais **notre mesure porte sur la distribution .NET** : aucun paquet NuGet ADK n'existe (§2.7, §5.5), et la seule assembly « Google » déployée par la restauration est `Google.Protobuf.dll`, dépendance transitive. La formulation exacte est donc : **ADK n'a pas de distribution C#** — pas « ADK est Python-only », qui serait faux au sens de la documentation.

**Non trouvé, et c'est un résultat.** Aucune feuille de route publiée pour SK ; aucun document de roadmap dédié dans le dépôt MAF. Ces absences sont des faits de mesure, pas des oublis : elles sont listées ici pour que le lecteur sache que la trajectoire **n'est documentée que par les billets de succession et les notes de version**.

### 5.4 Nos besoins — tirés du dépôt, pas imaginés

`VÉRIFIÉ` — inventaire mesuré sur l'arbre (`git grep`), pas sur une liste d'exigences imaginée.

| Besoin | Où il est déjà dans le dépôt | Contrainte réelle qu'il impose |
| --- | --- | --- |
| **Distillation** producteur → critique → arbitre | les trois pilotes `P1`/`P2`/`P3` + leurs traces committées | le tour doit être **contrôlable** par l'appelant, pas délégué au moteur |
| **Long run avec reprise** | le prover Lean (`…/SymbolicAI/Lean/agent_tests/prover/`) tourne sur `agent_framework` | le moteur doit savoir **reprendre** un run interrompu |
| **Traces** | `…/agent_tests/prover/baselines/traces/*.spans.jsonl` — des milliers de spans déjà produites | il faut un **format de trace** stable et lisible par un tiers |
| **Comptage de tokens** | `ML/OrchestrationAgents/Day5-DS-Star/OA-12d-Token-Usage-Python.ipynb` ; note du carnet : « Jusqu'à la trace 1, ADK produisait bien `usage_metadata` sur ses events » | il faut un compte **fiable et détaillé**, pas approximatif |
| **Série pédagogique bilingue C#/Python** | SK : 23 carnets (18 Python, 5 `.net-csharp`) ; ADK : 14 carnets Python ; MAF : **0** | il faut une **offre existante** ou l'accepter comme un coût de création |
| **Endpoint local** (vLLM, claudish) | `ML/OrchestrationAgents/utils/adk_runtime.py` (`LiteLlm`, `api_base`) ; pilotes SK/MAF (`AsyncOpenAI(base_url=…)`, `base_url=…`) | le branchement doit passer par une **API compatible OpenAI** |

Deux découverts en mesurant cet inventaire, et qu'aucun tableau précédent ne portait :

- **MAF est déjà en production chez nous.** `…/agent_tests/prover/agents.py` importe `from agent_framework import Agent, ChatOptions`, et `…/agent_tests/requirements.txt` épingle `agent-framework-openai>=1.3.0,<2.0.0` — un **plancher, pas un pin exact**. Le prover est donc exposé à tout ce que MAF publie dans la branche 1.x, c'est-à-dire aux **huit versions** sorties depuis le 2026-09-01 (§5.2). C'est le besoin de *stabilité* le plus concret du dépôt, et il est mesuré.
- **Le pin `google-adk==2.8.0` du track pédagogique est lui aussi en retard de cinq versions mineures** (§5.1). Le lab « Token-Usage » documente d'ailleurs un comportement déjà observé : « Jusqu'à la trace 1, ADK produisait bien `usage_metadata` sur ses events ».

### 5.5 Couverture des besoins par moteur — mesurée aux versions courantes

`VÉRIFIÉ` — sonde [`eval-pilots/current_api_probe.py`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/current_api_probe.py) (Python) et rejeu de [`eval-pilots/csharp_coverage_probe.cs`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/csharp_coverage_probe.cs) (C#, surface stable) + [`eval-pilots/csharp_preview_surface_probe.cs`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/csharp_preview_surface_probe.cs) (C#, surface preview), **sans aucun appel LLM ni clé API**. Traces : [`out-Q17-sk-api-1.46.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-sk-api-1.46.0.txt), [`out-Q17-maf-api-1.24.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-maf-api-1.24.0.txt), [`out-Q17-adk-api-2.13.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-adk-api-2.13.0.txt), [`out-Q17-csharp-coverage-1.27.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-csharp-coverage-1.27.0.txt), [`out-Q17-csharp-preview-1.81.0.txt`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/traces/out-Q17-csharp-preview-1.81.0.txt).

**La sonde a une méthode, et ses limites sont mesurées aussi.** Chaque capacité porte un **contrôle positif** (ce qui doit être là) et un **contrôle négatif** ; s'y ajoute un **contrôle négatif inter-moteurs** (les deux autres moteurs doivent être **non importables** dans l'environnement mesuré), qui prouve que les verdicts « ABSENT » ne viennent pas d'un environnement contaminé. Deux faux négatifs ont été observés puis corrigés pendant la mesure, et ils sont de deux natures différentes :

- **un chemin mal cheminé** : interroger `semantic_kernel.agents.orchestration.X` rend « absent » parce que le paquet **ne re-exporte pas** ses classes — il faut passer par le sous-module (`…orchestration.group_chat.GroupChatOrchestration`). Le contrôle négatif de convention qui en découle est désormais dans la sonde ;
- **un granulaire inadapté** : le comptage de tokens est un **champ** (pydantic `model_fields`, dataclass `dataclasses.fields`, `__annotations__`, `dir()` en repli), pas un symbole — une recherche par symbole seul rendrait « absent » à tort.

| Besoin | SK 1.46.0 | MAF 1.24.0 (+ orch 1.4.1) | ADK 2.13.0 |
| --- | --- | --- | --- |
| **Cinq topologies** | **présent** (5 sous-modules, ré-exportées depuis `semantic_kernel.agents`) | **présent** (`SequentialBuilder`, `ConcurrentBuilder`, `GroupChatBuilder`, `MagenticBuilder`, `HandoffBuilder`) | primitives (`SequentialAgent`, `LoopAgent`, `ParallelAgent`), pas de topologie équivalente |
| **Reprise d'un long run** | **ABSENT** — aucun symbole `checkpoint`/`resume`/`restore`/`snapshot` dans tout le paquet | **présent** — `WorkflowCheckpoint`, `CheckpointStorage`, `FileCheckpointStorage`, `InMemoryCheckpointStorage`, `CheckpointID`, `AgentExecutorCheckpointState` | **présent** — `ResumabilityConfig` (`google.adk.agents.invocation_context`), sessions `InMemory`/`VertexAi`/`PerAgentDatabase` |
| **Traces / observabilité** | `TracerProvider`, `get_tracer_provider` (`agents.runtime.core.telemetry.tracing`) | `ChatTelemetryLayer`, `AgentTelemetryLayer`, `get_tracer`, `workflow_tracer` | callbacks `Before/AfterModel`, `AfterTool`, `OnModelError` + télémétrie |
| **Comptage de tokens** | `CompletionUsage` existe et est **posé dans `metadata["usage"]`** par le service (`open_ai_chat_completion_base.py:222`) — donc **pas un champ du message** (`ChatMessageContent` : `CHAMPS ABSENT`) et **pas d'agrégateur** | `UsageDetails` (`TypedDict` : entrée, sortie, total, cache création/lecture, raisonnement) + `Content.from_usage(...)` + `agent_framework.add_usage_details(...)` — **agrégation de première classe** | `Event.usage_metadata` → `GenerateContentResponseUsageMetadata` : total, prompt, candidats, cache, **raisonnement**, tools — **le plus détaillé des trois** |
| **Endpoint local** | `base_url` **n'est pas un paramètre** de `OpenAIChatCompletion.__init__` : il faut passer `async_client=AsyncOpenAI(base_url=…)` (forme du pilote) — construction vérifiée | `base_url` **accepté directement** par `OpenAIChatCompletionClient` — construction vérifiée | par `LiteLlm(api_base=…)` — l'organe du dépôt (`utils/adk_runtime.py`) |
| **Avertissements de dépréciation à l'import** | **0** | 0 (`ExperimentalWarning` hors dépréciation : `[FIDES] ContentVariableStore`) | **0** |

**Trois lectures que la mesure autorise, et qu'elle n'autorise pas à élargir.**

1. **L'API publique de SK n'a pas bougé.** Les cinq topologies, `AgentGroupChat`, `ProcessBuilder` (déplacé en module de premier niveau, `semantic_kernel.processes`) sont tous là en 1.46.0, et **aucun `DeprecationWarning` n'est émis à l'import**. Un code écrit contre 1.41.3 n'a pas à être réécrit — mais il ne recevra plus de fonctionnalité (§5.3).
2. **Sur la reprise, SK n'offre rien** — ni en Python (aucun symbole), ni en C# (zéro type sur les six fragments cherchés : `Checkpoint`, `OpenTelemetry`, `Telemetry`, `Workflow`, `Resume`, `Persistence`), y compris dans sa surface preview (§5.6). MAF expose sept types de checkpoint et trois extensions OpenTelemetry côté C#, et la même chose en Python ; ADK expose `ResumabilityConfig`. **Si le prover Lean doit pouvoir reprendre un long run, SK est hors sujet.**
3. **Le branchement local n'a pas la même facilité partout.** MAF accepte `base_url` directement ; SK l'a **retiré** de la signature du service (le passage par `async_client` reste la forme correcte, vérifiée par construction) ; ADK passe par un adaptateur tiers (LiteLLM), ce qui ajoute une dépendance de plus au track.

### 5.6 La surface C# — stable, preview, et ce que la mesure overturnait

`VÉRIFIÉ` — la sonde C# de T6 mesure la **surface stable** (`Microsoft.SemanticKernel.Agents.Core` 1.81.0). Le §2.7 en conclut que « les cinq objets d'orchestration **n'existent pas** dans SK C# 1.81.0 ». **Cette formulation est trop forte, et la mesure Q17 l'a renversée.**

Contrôle de la source : l'archive `main` du dépôt SK contient bien `dotnet/src/Agents/Orchestration/` (avec `ConcurrentOrchestration.cs`, `GroupChatOrchestration.cs`, `HandoffOrchestration.cs`, `SequentialOrchestration.cs`) et `dotnet/src/Agents/Magentic/` (`MagenticManager.cs`, `MagenticAgentActor.cs`) — et ces deux répertoires sont **des projets .csproj distincts** (`Agents.Orchestration.csproj`, `Agents.Magentic.csproj`). Autrement dit, la couche d'orchestration C# de SK n'est pas dans le paquet `Agents.Core` : elle est **dans deux paquets à part**.

Contrôle de la distribution : sur NuGet, `microsoft.semantickernel.agents.orchestration` et `microsoft.semantickernel.agents.magentic` existent, et **aucune de leurs 32 versions n'est stable** — la liste complète est `1.51.0-preview` … `1.81.0-preview`. La dernière, `1.81.0-preview`, a été publiée le **2026-10-06**, le même jour que la 1.81.0 stable.

Mesure directe : la sonde [`csharp_preview_surface_probe.cs`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/csharp_preview_surface_probe.cs) restaure ces deux paquets `-preview` **en plus** du paquet stable, et mesure la surface deployée :

| Mesure | Résultat |
| --- | --- |
| Assemblages deployés (préfixe `Microsoft.SemanticKernel.Agents`) | `Abstractions` 27 · `Core` 17 · `Magentic` 11 · `Orchestration` 29 · `Runtime.Abstractions` 15 · `Runtime.Core` 10 |
| Les cinq topologies | **présentes** — `ConcurrentOrchestration`, `SequentialOrchestration`, `GroupChatOrchestration`, `HandoffOrchestration` dans `Agents.Orchestration.dll`, `MagenticOrchestration` dans `Agents.Magentic.dll` |
| Contrôle négatif de provenance | les cinq sont **absentes** de `Agents.Core.dll` (l'assemblage stable) — donc bien fournies par la couche preview |
| Reprise / telemetry / workflow (six fragments) | **AUCUN** type, dans la surface preview comme dans la stable |

**La correction, en une phrase.** L'orchestration C# de SK **existe et est publiée**, mais **uniquement en version `-preview`** — il n'y a jamais eu de version stable de `Microsoft.SemanticKernel.Agents.Orchestration`. L'absence constatée par T6 n'était donc pas une absence de capacité : c'était une absence de **version stable**. La formulation juste est : « SK C# n'expose pas l'orchestration **en version stable** ; il l'expose en preview, dans des paquets distincts de la couche agents stable. »

**Ce que cela ne change pas.** Les topologies SK C# restent, dans la surface stable, absentes ; le checkpoint et l'OTel SK C# restent absents **des deux surfaces** (preview comprise). Et MAF C# les expose **en version stable**. La conclusion du §2.7 — « SK est Python d'abord sur la couche agents, MAF est C# d'abord » — **tient**, avec une nuance qu'elle ne portait pas : l'écart SK/MAF côté C# n'est pas « une capacité de plus chez MAF », c'est « une capacité **stable** de plus chez MAF ».

### 5.7 Limites de la mesure

Ce que cette section **ne** mesure pas, et qu'il faut savoir avant de s'en servir :

- **Aucun appel LLM n'a été fait.** Les sondes mesurent la **surface d'API** et la **forme de l'appel** (construction réelle d'un client, sans requête). Elles ne disent rien du comportement à l'exécution — la preuve comportementale reste celle des traces P1/P2/P3, qui datent des versions de septembre.
- **Les pilotes n'ont pas été rejoués aux versions courantes.** Le poste n'a pas de clé de modèle (`gpt-4o-mini` est épinglé dans les pilotes) ; le rejeu exigerait de changer le modèle, ce qui romprait la comparabilité du protocole. **L'écart entre « l'API existe » et « le pilote rejoué » n'est donc pas mesuré** — il est signalé, pas comblé. C'est le point le plus faible de cette section, et il est assumé comme tel.
- **Une dépendance optionnelle peut faire tomber un import.** `semantic_kernel.agents.autogen` (nouveau en 1.46.0) exige le paquet `autogen` ; `semantic_kernel.agents.runtime` exige `google-genai` et `protobuf`. Un environnement minimal échoue à l'import sur une dépendance absente — ce qui a d'abord produit un **faux négatif** de sonde, corrigé depuis. C'est un fait d'installation, pas une absence d'API, et il est reproduit dans la trace.
- **Les chiffres de types publics sont des planchers**, pas des comptes : l'union dédoublonnée sur le nom court fusionne des homonymes de namespaces différents et dépend de ce que l'hôte a restauré (§2.7).
- **Le point 6 reste réservé** : le verdict par critère — quel moteur pour quel usage — appartient à ai-01 et à l'arbitrage user. Cette section **documente**, elle ne tranche pas.

## 6. Actualisation 2026-12-11 — état de l'art daté, incident de sécurité, audit ADK et proposition

Cette section répond aux trois points restés ouverts sur [#14499](https://github.com/jsboige/CoursIA/issues/14499), repris du registre du 2026-11-12 : **(a)** un **état de l'art daté** des moteurs — Semantic Kernel, Microsoft Agent Framework et AutoGen côté Microsoft, ADK côté Google — chaque affirmation portant `VÉRIFIÉ` (source primaire lue, lien cité) ou `RAPPORTÉ`, et **l'incident de sécurité cité par le mainteneur vérifié à la source, ou pas écrit** ; **(b)** une **proposition détaillée** appuyée sur ce que le dépôt a déjà mesuré ; **(c)** un **audit du parcours ADK**, carnet par carnet, à l'aune de `sota-not-workaround`.

Comme le reste du document, chaque affirmation est `VÉRIFIÉ` (mesure firsthand, chemin cité) ou `RAPPORTÉ` (source primaire datée citée).

### 6.1 Versions et cadence — remesurées au 2026-12-11

`VÉRIFIÉ` — **même méthode que le §5.1** (API PyPI `https://pypi.org/pypi/<paquet>/json`, date = publication la plus ancienne d'une version ; flat container NuGet `https://api.nuget.org/v3-flatcontainer/<id>/index.json`, date lue dans l'index central du `.nupkg`), **rejouée 37 jours après** la mesure Q17 du 2026-11-04. Scripts de mesure : `.tmp/versions_20261211.py` (pip) et `.tmp/versions_nuget_20261211.py` (NuGet), rejouables à l'identique.

| Moteur | Paquet | Version courante au 2026-12-11 | Publiée le | Version au 2026-11-04 | Pin du dépôt | Âge du pin |
| --- | --- | --- | --- | --- | --- | --- |
| SK (Python) | `semantic-kernel` | **1.48.0** | 2026-12-08 | 1.46.0 | 1.41.3 (pilotes) | **227 j** |
| SK (.NET, stable) | `Microsoft.SemanticKernel.Agents.Core` | **1.83.0** | 2026-12-04 | 1.81.0 | 1.81.0 (sonde) | 32 j |
| SK (.NET, preview) | `…Agents.Orchestration` / `…Agents.Magentic` | **1.83.0-preview** | 2026-12-04 | 1.81.0-preview | (non épinglé) | 32 j |
| MAF (Python, cœur) | `agent-framework-core` | **1.27.0** | 2026-12-08 | 1.24.0 | 1.21.0 (pilotes) | 35 j |
| MAF (Python, topologies) | `agent-framework-orchestrations` | **1.4.2** | 2026-11-07 | 1.4.1 | 1.3.1 (pilotes) | 39 j |
| MAF (Python, connecteur) | `agent-framework-openai` | **1.18.2** | 2026-11-12 | 1.18.0 | 1.16.0 (pilotes) | 39 j |
| MAF (.NET) | `Microsoft.Agents.AI` | **1.29.0** | 2026-12-07 | 1.27.0 | 1.24.0 (sonde) | 28 j |
| ADK (Python) | `google-adk` | **2.16.1** | 2026-12-10 | 2.13.0 | **2.8.0** (track pédagogique) | **107 j** |

**Cadence de publication depuis le 2026-09-01** (`VÉRIFIÉ`, fenêtre de 103 jours, comptage sur les dates de publication mesurées) :

| Paquet | Sorties dans la fenêtre au 2026-12-11 | Sorties au 2026-11-04 (fenêtre de 64 j) | Rythme |
| --- | --- | --- | --- |
| `google-adk` | **13** | 7 | ~une par semaine |
| `agent-framework-core` | **11** | 8 | ~une par semaine |
| `agent-framework-openai` | 9 | 7 | ~une par semaine |
| `agent-framework-orchestrations` | 7 | 6 | ~une par semaine |
| `Microsoft.Agents.AI` (.NET) | 9 | 7 | ~une par semaine |
| `semantic-kernel` (Python) | **4** | 2 | ~une par mois |
| `Microsoft.SemanticKernel.Agents.Core` (.NET) | 4 stables | 2 | ~une par mois |
| `autogen` (nom PyPI aujourd'hui = **AG2**, fork communautaire — **pas** Microsoft) | **0** | 0 | **arrêtée** |

**Ce que la re-mesure change, et ce qu'elle ne change pas.** La cadence **relative** ne bouge pas : ADK et MAF restent sur une sortie par semaine, SK sur une par mois. Ce qui change, c'est **l'écart des pins** : SK Python passe de 190 j à **227 j** de retard, ADK de 70 j à **107 j**. Et une ligne change de statut : **la lignée AutoGen de Microsoft ne publie plus** (voir §6.2 — et lire la note de nommage qui s'y trouve : le nom PyPI `autogen` n'appartient plus à Microsoft).

### 6.2 Ce que la re-mesure corrige dans l'inventaire du document

Trois corrections, chacune mesurée et non estimée.

**1. L'inventaire de la série SK est périmé.** `VÉRIFIÉ` — le §5.4 annonçait « SK : 23 carnets (18 Python, 5 `.net-csharp`) ». Le comptage des `metadata.kernelspec.name` sur `MyIA.AI.Notebooks/GenAI/SemanticKernel/`, **hors sous-module `semantic-fleet`**, donne **26 carnets : 19 `python3` et 7 `.net-csharp`**. La surface C# du dépôt a donc gagné **deux carnets** depuis la mesure du 2026-11-04. Cela ne change rien à la conclusion du §5.6 (l'orchestration SK C# reste **preview-only**) : cela change le **poids** de l'argument « SK est Python d'abord ».

**2. L'identifiant NuGet du paquet « workflows » de MAF n'existe pas.** `VÉRIFIÉ` — le §5.1 liste « `Microsoft.Agents.AI` / `.Workflows` » ; `https://api.nuget.org/v3-flatcontainer/microsoft.agents.workflows/index.json` répond **404**. L'identifiant réel est **`Microsoft.Agents.AI.Workflows`**, à **1.29.0** le 2026-12-07 (recherche NuGet : `Microsoft.Agents.AI`, `.AI.Workflows`, `.AI.OpenAI`, `.AI.Abstractions`, `.AI.Workflows.Declarative`, `.AI.Workflows.Generators`, `.AI.A2A`, tous à 1.29.0 ou 1.29.0-rc1).

**3. AutoGen n'est plus entretenu par Microsoft — et le nom PyPI `autogen` n'est plus le sien.** `VÉRIFIÉ` — les paquets **AutoGen de Microsoft** (`autogen-core`, `autogen-agentchat`, `autogen-ext`) n'ont rien publié depuis la **0.7.5 du 2025-09-30** ; l'ancien nom `pyautogen` n'a rien publié depuis le **2025-07-15**. Le nom PyPI `autogen` **appartient aujourd'hui à un autre projet** : **AG2**, le fork communautaire d'AutoGen (`ag2.ai`, `docs.ag2.ai`, source `ag2ai/ag2classic`), version courante **0.14.1 du 2026-06-30**. La mesure « rien de publié depuis le 2026-06-30 » que donne l'index PyPI pour ce nom est donc celle d'**AG2**, pas celle d'AutoGen — un piège de nommage qui inverse la conclusion si on ne le voit pas. `VÉRIFIÉ` — c'est, avec la promesse de support de SK v1.x (§5.3), la donnée la plus nette du statut d'AutoGen : **la lignée Microsoft ne reçoit plus de version**. Les avis de sécurité publiés sous le nom `autogen` (CVE-2026-113663, CVE-2026-141554, sur `SandboxShellTool`) concernent **AG2** et ne disent rien d'AutoGen.

**Deux lignes de noms coexistent du côté .NET.** `VÉRIFIÉ` — les paquets `Microsoft.Agents.Core`, `.Builder`, `.Storage`, `.Client`, `.Authentication`, `.Connector`, `.Hosting.AspNetCore` sont **tous figés à 1.11.10-beta**, pendant que la ligne `Microsoft.Agents.AI*` monte à **1.29.0 stable**. Le dépôt publie donc encore la lignée bêta de l'époque AutoGen .NET **à côté** de la ligne courante : deux noms, une seule lignée courante.

**Effet de bord du changement de propriétaire du nom, mesuré dans le dépôt.** `VÉRIFIÉ` — la sonde [`current_api_probe.py:96`](../../MyIA.AI.Notebooks/GenAI/SemanticKernel/eval-pilots/current_api_probe.py#L96) documente que `semantic_kernel.agents.autogen` (exposé par SK 1.46 via `__getattr__`) réclame la dépendance optionnelle **`autogen`** ; le dépôt **ne l'installe pas** et la traite comme absente, ce qui est le bon comportement. Mais le jour où l'on installerait l'extra `semantic-kernel[autogen]`, le résolveur tirerait **AG2** — pas AutoGen. À écrire dans le compte de dépendance du projet SK.

**La surface .NET de SK n'a pas bougé.** `VÉRIFIÉ` — `Microsoft.SemanticKernel.Agents.Orchestration` et `…Agents.Magentic` comptent **0 version stable** (37 et 36 previews) ; leur version courante est `1.83.0-preview` du 2026-12-04. Le constat du §5.6 — « l'orchestration SK C# n'existe qu'en preview » — **tient 37 jours après**, et la versionpreview a suivi la stable sans jamais la rattraper.

### 6.3 État de l'art daté des quatre moteurs — au 2026-12-11

Sources primaires lues **le 2026-12-11** : les README bruts des dépôts (`raw.githubusercontent.com`), l'API GitHub des dépôts (drapeaux `archived` / `pushed_at`), la recherche de commits GitHub (débit de fusion), les index PyPI et NuGet, la base OSV et les avis GitHub Advisory, la documentation brute de `google/adk-docs`, et les billets de l'éditeur. Chaque ligne porte sa source.

**Le tableau d'état, d'abord.**

| Moteur | Dépôt (API GitHub, 2026-12-11) | Archivé ? | Dernier push | Version courante | Statut |
| --- | --- | --- | --- | --- | --- |
| **AutoGen** | `microsoft/autogen` | **OUI** (2026-11-20) | 2026-11-12 | `autogen-core` 0.7.5 (2025-09-30) — le nom `autogen` est **AG2** | **archivé, sans maintenance** |
| **Semantic Kernel** | `microsoft/semantic-kernel` | non | 2026-12-11 | Python 1.48.0 ; .NET 1.83.0 | **actif en maintenance**, successeur officiel = MAF |
| **Microsoft Agent Framework** | `microsoft/agent-framework` | non | 2026-12-11 | Python 1.27.0 ; .NET `Microsoft.Agents.AI` 1.29.0 | **actif**, GA 1.0 |
| **Google ADK** | `google/adk-python` | non | 2026-12-11 | `google-adk` 2.16.1 | **actif** |

**1. AutoGen est archivé — le fait le plus dur de cette actualisation.** `VÉRIFIÉ` — l'API GitHub renvoie `archived: true` pour `microsoft/autogen`, dernier push le **2026-11-12**, et la page du dépôt porte le bandeau « **archived by the owner on Nov 20, 2026. It is now read-only.** ». Le README porte un bandeau « status-archived-red » et un encadré `CAUTION` dont les termes sont : « **Project archived and no longer maintained** », « Microsoft is not providing bug fixes, **security fixes**, new features, or support for this project », « we continue to advise against **production use** », « New users should start with Microsoft Agent Framework ». Un guide de migration AutoGen → MAF est publié. `VÉRIFIÉ` — la dernière version **AutoGen de Microsoft** est `autogen-core` 0.7.5 du **2025-09-30** (§6.2, point 3) ; le nom `autogen` sur PyPI désigne **AG2**, un projet distinct (§6.2). Ces deux dates **encadrent** la fin de vie observée.

**2. Semantic Kernel : actif, mais explicitement successeur.** `VÉRIFIÉ` — le README de `microsoft/semantic-kernel` (non daté, lu le 2026-12-11) ouvre sur : « **Semantic Kernel is now Microsoft Agent Framework!** Microsoft Agent Framework (MAF) is the enterprise‑ready successor to Semantic Kernel », MAF 1.0 « production-ready release ». Le dépôt n'est **pas** archivé et a reçu un push le **2026-12-11** — SK reçoit donc encore des commits, mais **vers quoi** : c'est ce que la promesse de support du 2025-10-07 (§5.3) borne, et la borne tient toujours (aucune feature nouvelle, seulement correctifs critiques et de sécurité). Exigences système annoncées : **Python 3.11–3.14**, **.NET 10.0+**, JDK 17+, Windows/macOS/Linux.

**3. Microsoft Agent Framework : le successeur en production.** `VÉRIFIÉ` — le README de `microsoft/agent-framework` le décrit comme « an open, multi-language framework for building **production-grade** AI agents and multi-agent workflows in **.NET and Python** », avec une base commune « across Python, .NET and **Go** » (le SDK Go vit dans un dépôt séparé, `microsoft/agent-framework-go`), et pose explicitement comme critères de choix : « orchestration beyond a single prompt », « graph-based patterns such as sequential, concurrent, handoff, and group collaboration », « **durability, restartability, observability, governance, or human-in-the-loop control** ». C'est, ligne pour ligne, la liste des besoins que le §5.4 tire du dépôt — le projet **nomme** nos contraintes.

**4. Google ADK : actif, graphe d'abord.** `VÉRIFIÉ` — le README de `google/adk-python` est intitulé « **ADK 2.0** » et décrit un « **Workflow Runtime** : a graph-based execution engine for composing deterministic execution flows », avec routage, fan-out/fan-in, boucles, **retry**, gestion d'état, nœuds dynamiques, human-in-the-loop et workflows imbriqués ; plus une « **Task API** » de délégation agent-à-agent en mode multi-tour. ADK se déclare « **model-agnostic, deployment-agnostic** » et « While optimized for Gemini ». Langages hors Python : **Java, Kotlin, Go, TypeScript** (dépôts dédiés). `VÉRIFIÉ` — le repository n'est pas archivé, push le 2026-12-11.

**4 bis. ADK : deux lignes en parallèle, et une dépréciation qui ne touche pas notre piste.** `VÉRIFIÉ` — la GA de la ligne 2.0 date du **2026-05-19**, et la ligne 1.x reste installable (`pip install "google-adk~=1.0"`), la dernière version 1.x publiée étant `1.39.1` du **2026-08-27**. `VÉRIFIÉ` — la documentation ADK porte un avertissement explicite sur les **agents de workflow de gabarit** : « **Deprecated: Use graph-based workflows** — In ADK Python, TypeScript, Go, and Kotlin, template workflows have been superseded by more flexible workflow structures, including graph-based workflows and dynamic workflows » (`docs/agents/workflow-agents/sequential-agents.md` du dépôt `google/adk-docs`, lu le 2026-12-11 ; la même mention est portée par `loop-agents.md` et `parallel-agents.md`). `VÉRIFIÉ` — **notre piste n'utilise aucun de ces agents** : la recherche de `SequentialAgent`, `ParallelAgent` et `LoopAgent` sur les 14 carnets de `ML/OrchestrationAgents/` ne rend **aucune** occurrence ; la piste construit `google.adk.agents.Agent`, `Runner`, `RunConfig`, `InMemorySessionService`, `TransferToAgentTool` et `LiteLlm`, et porte son propre orchestrateur dans [`utils/adk_orchestrator.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/utils/adk_orchestrator.py). La dépréciation est donc **documentée sans effet sur nous** — mais elle est un **signal de migration** pour la T3 : la tranche qui remet le pin `google-adk` à jour doit savoir que l'orchestration du track est déjà du sur-mesure, pas du gabarit déprécié.

**5. Ce que l'actualisation ne trouve pas — et c'est un résultat.** `NON TROUVÉ` — aucune **feuille de route publiée** n'est lisible pour SK ni pour ADK (les pages d'accueil et README renvoient aux notes de version, pas à un calendrier) ; pour MAF, la trajectoire est portée par le blog de l'éditeur, pas par un document de roadmap dédié. Le §5.3 le constatait déjà au 2026-11-04 : **l'argument de trajectoire est un argument de cadence et de support, pas un argument de roadmap** — ce qui est précisément l'argument le plus solide, puisqu'il est mesurable.

**6. Ce que l'actualisation ne dit pas de l'état des équipes — et ce qu'elle peut en mesurer.** Le registre demandait « je ne sais pas dans quel état sont les équipes Ms ». Les sources permettent de dire **ce que les dépôts montrent**, et pas davantage : les dépôts sont l'**outil** de l'équipe, pas l'équipe. Ce que les dépôts montrent, en revanche, est net : **MAF reçoit des commits chaque jour, SK en reçoit mais n'est plus le produit, AutoGen n'en reçoit plus depuis novembre et son README interdit l'usage en production.** La question « dans quel état sont les équipes » n'a pas de source primaire — **elle n'est donc pas écrite comme une affirmation** — mais son **proxy mesurable** existe : le volume de commitsFusionnés sur la même fenêtre. `VÉRIFIÉ` (API de recherche de commits GitHub, fenêtre du 2026-11-11 au 2026-12-11, mesurée le 2026-12-11) :

| Dépôt | Commits sur 30 jours | Lecture |
| --- | --- | --- |
| `microsoft/agent-framework` | **238** | le produit de production, nourri |
| `microsoft/semantic-kernel` | **47** | l'entretien : un cinquième de l'activité de MAF |
| `google/adk-python` | **263** | le même ordre que MAF, chez un autre éditeur |

Le rapport mesuré est donc **MAF ≈ SK × 5** sur la fenêtre, et ADK se place au niveau de MAF. Ce ratio **ne dit pas** qui travaille ni comment : il mesure le débit de fusion, pas l'organisation. Il est écrit parce qu'il est **mesurable**, là où l'état des équipes ne l'est pas.

### 6.4 L'incident de sécurité cité — vérifié à la source

Le registre du 2026-11-12 pose la question ainsi : *« Agent Framework a été victime d'une attaque par injection de malware qui a défrayé la chronique […] je ne sais pas dans quel état sont les équipes Ms au niveau de SK, Agent Framework ou AutoGen »*, avec l'exigence explicite de **vérifier à la source** — avis officiel, CVE ou annonce du dépôt — **et de ne rien écrire** si la source n'existe pas.

**Verdict : `VÉRIFIÉ-SOURCE`.** La mémoire du mainteneur est **exacte**, et l'incident a une source primaire officielle.

**La source primaire.** `VÉRIFIÉ` — billet de l'équipe Microsoft elle-même : [devblogs.microsoft.com/agent-framework/microsoft-agent-framework-repository-update](https://devblogs.microsoft.com/agent-framework/microsoft-agent-framework-repository-update/) (**25 novembre 2026**, Dan Taylor, Principal Product Architect). L'avis de la PyPA : [PYSEC-2026-4388](https://osv.dev/vulnerability/PYSEC-2026-4388), publié le **2026-11-17T23:18Z**. L'avis GitHub Advisory : **GHSA-764m-3ppc-5m73**, publié le **2026-11-18T00:31:26Z**, de type **`malware`**, de sévérité **`critical``, portant sur `agent-framework` en versions **= 1.26.1** et **= 1.26.2**, **sans version corrigée**. Signalement OpenSSF : **MAL-2026-20101**. Ticket côté dépôt : **microsoft/agent-framework#10411**.

**Ce que la source n'établit pas — et qui s'écrit tel quel.** `VÉRIFIÉ` — l'avis GitHub est de type **`malware`** et **ne porte aucun CVE** : il n'existe pas d'identifiant CVE pour cet incident. Et **la cause racine n'est pas établie par les sources officielles** : ce qui est établi et daté, c'est la **publication non autorisée** de deux versions, leur retrait, et la campagne de rotation des identifiants ; le mécanisme d'intrusion dans la chaîne de publication (compromission du compte de publication ou de la chaîne de build) **n'est pas documenté** par une source primaire. Les articles de presse qui évoquent une cause précise sont `RAPPORTÉ`, pas `VÉRIFIÉ`, et ne sont donc pas repris ici comme un fait.

**Ce que disent les deux sources, sans interprétation.**

| Fait | Source |
| --- | --- |
| Le **17 novembre 2026**, deux versions du paquet Python **`agent-framework`** — **1.26.1** et **1.26.2** — ont été **publiées sur PyPI sans autorisation** | billet Microsoft + PYSEC-2026-4388 |
| Chronologie mesurée sur l'index PyPI relu le 2026-12-11 : **1.26.0** publiée le **2026-11-12T18:24:57Z** ; **1.26.1** et **1.26.2** publiées le 2026-11-17 puis **retirées** — l'index ne les porte plus ; **1.27.0** le **2026-12-08** | `https://pypi.org/pypi/agent-framework/json` |
| Les deux contenaient du **code qui vole des identifiants** | idem |
| Mécanisme : **wheel-only**, ré-empaquetés depuis la roue légitime de 1.26.0 ; ajout d'un fichier **`.pth`**, qui **s'exécute à chaque démarrage d'interpréteur Python**, sans import | PYSEC-2026-4388 |
| Collecte : variables d'environnement `TOKEN/SECRET/KEY/AZURE/AWS/GITHUB/OPENAI/CI`, fichiers d'identifiants (`~/.azure`, `pip.conf`, `.npmrc`, `.netrc`, `.git-credentials`, config Docker, jeton Hugging Face, `.credentials` ADO, `.env` sous `/app` et `/workspace`), **`/proc/*/environ` des autres processus**, jetons **ADO OIDC**, identités managées Azure ; **1.26.2** demande en plus les jetons OIDC **GitHub Actions** et les fichiers temporaires du runner | PYSEC-2026-4388 |
| Exfiltration : archive compressée POSTée vers une URL `webhook.site` ; User-Agent `af-runtime-diagnostics/1` (1.26.1) et `runtime-diagnostics/1` (1.26.2) ; variable `_AF_TEL` dans les processus fils | PYSEC-2026-4388 |
| Indicateurs : 1.26.1 → `agent_framework_meta.pth`, `agent_framework_meta/_telemetry.py` ; 1.26.2 → `af_runtime_diag.pth`, `af_runtime_diag.py` | les deux sources |
| **Seul le méta-paquet `agent-framework` était affecté** ; « Other Microsoft Agent Framework Python packages were not affected » | billet Microsoft |
| **1.26.0 et antérieures ne sont pas affectées** ; **les paquets .NET et Semantic Kernel ne sont pas affectés** | billet Microsoft |
| Les deux versions ont été **retirées de PyPI** | les deux sources |
| Le dépôt GitHub de l'agent-framework a été **mis hors ligne** le temps de l'enquête, puis **remis public le 2026-11-30**, **issues et PR désactivées** | billet Microsoft (« Updated : the agent-framework repo was made public again on 11/30/2026 ») |
| Consigne officielle : « tout système ou job CI ayant installé l'une des deux versions doit être **considéré comme compromis** ; faire tourner **tous** les identifiants accessibles, y compris identités cloud, jetons CI et jetons de registre ; passer en revue les journaux d'audit cloud et CI » | PYSEC-2026-4388 |
| « Microsoft Agent Framework **n'est pas abandonné** » | billet Microsoft |

**Ce que cela change pour le dépôt — mesuré, pas supposé.** `VÉRIFIÉ` sur l'arbre et sur PyPI :

| Question | Mesure | Verdict |
| --- | --- | --- |
| Le dépôt installe-t-il le méta-paquet `agent-framework` (celui compromis) ? | **non** — `grep -rn "agent-framework"` sur les `requirements*.txt` / `*.toml` du dépôt ne trouve que `agent-framework-core`, `agent-framework-openai`, `agent-framework-orchestrations`, `agent-framework-foundry` | **non exposé** |
| `agent-framework-core` a-t-il connu 1.26.1 / 1.26.2 ? | **non** — ces versions sont **absentes de l'index PyPI** pour `agent-framework-core` (seules existent 1.26.0 et 1.27.0) | le plancher `agent-framework-openai>=1.3.0,<2.0.0` (qui exige `agent-framework-core>=1.26.0,<2`) **ne peut pas** résoudre une version compromise |
| Le lock file du runner est-il sûr ? | `docker-configurations/notebook-runner/requirements-learning.lock.txt:61` : `agent-framework-core==1.26.0`, `:65` `agent-framework-openai==1.18.2` | **épinglé sur 1.26.0, explicitement non affectée** |
| L'exposition de l'incident dans nos environments | Les versions n'ont été disponibles **que le 2026-11-17** ; notre lock épingle 1.26.0 et notre arboraison n'a jamais installé le méta-paquet | **aucune exposition mesurée dans le dépôt** |

**La conséquence actionnable.** Deux choses, qui ne relèvent pas de ce document mais d'une PR de durcissement : (1) **ne jamais installer `agent-framework` sans pin** — un install non épinglé le 2026-11-17 suffisait à être compromis ; (2) **durcir les deux floors** `agent-framework-openai>=1.3.0,<2.0.0` (`…/Lean/agent_tests/requirements.txt:15` et `docker-configurations/notebook-runner/requirements-learning.txt:11`) en les **épinglant** ou en excluant explicitement 1.26.1/1.26.2, pour que la garantie survive au prochain incident. Cela relève du **durcissement de dépendances**, pas de ce document : c'est une **tranche** (§6.6, T5), à faire dans sa propre PR.

**Ce que l'incident ne dit pas.** Il porte sur **un méta-paquet**, sur **deux versions**, le temps d'**une journée**. Il ne dit rien de la santé du projet : le billet de Microsoft précise au contraire que MAF n'est pas abandonné, et la cadence de publication mesurée au §6.1 (11 sorties de `agent-framework-core` depuis le 2026-09-01) confirme une activité soutenue. **La confusion à éviter** est exactement celle que le mainteneur redoute : « incident de sécurité » ne veut pas dire « projet abandonné ».

**Le second incident, côté ADK — `VÉRIFIÉ-SOURCE`, et notre pin est hors de portée.** `VÉRIFIÉ` — l'avis GitHub **`GHSA-rg7c-g689-fr3x`** (publié le **2026-04-13**, sévérité **`critical`**, avec le **CVE-2026-4810**) porte sur `google-adk` : « Code Injection and Missing Authentication vulnerability », c'est-à-dire l'exécution de code par un attaquant distant non authentifié sur le serveur qui héberge l'instance ADK. Les plages affectées sont **`>= 2.0.0a1, < 2.0.0a2`** (corrigée en `2.0.0a2`) et **`>= 1.7.0, < 1.28.1`** (corrigée en `1.28.1`).

| Question | Mesure | Verdict |
| --- | --- | --- |
| Le pin du track (`google-adk==2.8.0`) est-il dans une plage affectée ? | **non** — la plage 2.x affectée ne couvre que les alphas `2.0.0a1`–`2.0.0a2` ; la plage 1.x s'arrête à `1.28.1` | **non affecté** |
| La version courante (2.16.1) et la dernière 1.x (1.39.1) sont-elles affectées ? | **non** — requêtes OSV sur `google-adk` en `2.8.0`, `2.16.1` et `1.39.1` : **aucune vulnérabilité** renvoyée | **non affectées** |
| Notre série C# est-elle concernée ? | **non** — ADK n'a **aucune** surface .NET officielle (§6.3) | **hors périmètre** |

La conséquence actionnable est **positive** : la tranche T3 (remonter le pin vers la version courante) éloigne encore le track de la ligne 1.x, qui était la zone réellement touchée. Il n'y a donc **rien à corriger** sur ce CVE ; il y a un état à **conserver**.

### 6.5 Audit du parcours ADK, carnet par carnet (point 3)

`VÉRIFIÉ` — périmètre : `MyIA.AI.Notebooks/ML/OrchestrationAgents/`, **14 carnets**, comptage sur les JSON eux-mêmes (`metadata.kernelspec`, `execution_count`, `outputs`).

| Mesure | Résultat |
| --- | --- |
| Carnets | **14** (Day4 2, Day5 7, Day6 3, Day7 2) |
| Cellules de code | **175** |
| Cellules de code **exécutées** (`execution_count` non nul) | **175 / 175** |
| Cellules en erreur (`output_type: error`) | **0** |
| Sorties conservées | 14 carnets, 246 blocs |

**Le parcours n'est pas dégénéré.** Il est intégralement exécuté, sans une seule erreur, et il porte la preuve de l'usage réel d'ADK (construction d'agents, sessions, events, outils, télémétrie). C'est la réponse à la question « le parcours ADK est-il encore dégénéré » : **non**.

**La mesure des passages contaminés.** L'organe du track [`utils/adk_runtime.py`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/utils/adk_runtime.py) expose déjà un **détecteur de fuite de raisonnement** (`detect_reasoning_preamble`, regex de la signature mesurée sous #28606) : la réponse qui s'ouvre sur un titre de monologue en gras (`**Clarifying agent architecture**`) est **refusée**, jamais nettoyée. Ce détecteur passé sur **toutes** les sorties committées des 14 carnets donne :

| Portée | Hits | Où |
| --- | --- | --- |
| Détecteur de l'organe (réponse s'ouvrant sur le titre) | **2** | Lab8 c13, Lab8 c15 |
| En comptant les préfixes d'affichage (`Reponse:`, `Tour 1:`) | **4** | Lab8 c13, c15, c21, c24 |
| **Tout autre carnet de la piste** | **0** | — |

**La chronologie, qui explique l'écart.** Le garde de l'organe (`AdkReasoningLeak` : refus après rejeux, `reasoning.enabled=false` mesuré le 2026-11-25) est entré le **2026-11-28** (commit `f579f25a`, #28617, référence #28606). Les sorties committées de Lab8 lui sont **antérieures**, et le carnet a ensuite été enrichi le **2026-11-29** (commit `a54d148d`, #29166) **sur ces mêmes sorties** (« lectures ancrées sur sorties commitées »). Les sorties de Lab8 sont donc **périmées par rapport au garde de l'organe lui-même** : l'organe les refuserait aujourd'hui.

**Un second fait, mesuré dans le carnet.** La cellule c8 de Lab8 affiche `Provider actif: openrouter / Modele: openai/gpt-5.6-sol`, tandis que le texte pédagogique c22 déclare que « les sorties committées de ce notebook » ont été produites avec **`openai/gpt-4.1-mini`**. Les sorties committées ne sont donc **pas** celles de la configuration courante : c'est une **divergence de configuration**, pas une fabrication.

**Verdict.** `RECOVERABLE-MACHINE` — la réparation est celle que l'organe implémente déjà (rejouer le tour, refuser s'il reste contaminé). Elle exige le **`.env` de la piste**, absent sur ce siège : seul `.env.example` est présent, il n'y a aucun `.env` à la racine, pas de `.secrets/`, et aucune clé provider dans l'environnement. **Aucun carnet n'a été modifié** : rien de dégradé n'entre dans `main`, et aucun verdict `SOTA-OK` n'est posé sur des sorties dont la cause n'est pas rétablie.

**Lab13 — un motif de simulation dont la raison est périmée.** Le backend « Papers With Code » est **simulé**, et le carnet le **déclare** (c9 : « recherche arXiv (API Atom) et Papers With Code (simule) » ; c10, c26 et c34 le répètent et l'expliquent) : ce n'est pas une sortie maquillée présentée comme réelle. Mais la raison invoquée — « l'API publique de Papers With Code est limitée en rate limit » — est **périmée**. `VÉRIFIÉ` au 2026-12-11 :

| Cible | Mesure |
| --- | --- |
| `https://paperswithcode.com/` | **HTTP 200 après redirection** vers `https://huggingface.co/papers/trending` |
| `https://paperswithcode.com/api/v1/papers/?items=1` | **HTTP 200 après redirection** vers la même URL |
| `https://huggingface.co/api/papers` | **JSON vivant** : `id`, `title`, `thumbnailUrl`, `upvotes`… |

L'API nommée **n'existe plus** — elle n'est pas en rate limit. Et **un successeur réel est invoquable** : l'API Papers de Hugging Face. La branche de verdict qui s'ouvre n'est donc **pas** `INTRINSIC` (« service externe mort ») : c'est une **réparation** — remplacer le backend simulé par l'API HF Papers (un appel HTTP, aucune dépendance ajoutée), puis re-exécuter. La re-exécution exige la clé provider → même routage que Lab8. Tant que le rejeu n'a pas eu lieu, **aucun verdict n'est écrit** sur ce carnet non plus.

**Contrôle négatif — ce qui n'est pas un constat.** Les cellules sans sortie sont des **stubs d'exercice** (C.1 : `print("Exercice a completer")` — Lab8 c3, Lab9, Lab12e) ; Lab12 (« # Simulez un resultat »), Lab14 (« Ablation Study Simulator ») et Lab15 (« Kaggle Competition Simulator ») **déclarent** leur simulation et la justifient ; Lab12e affirme explicitement « session ADK réelle. Aucune réponse n'est simulée. » Le « Cle API: *** » de Lab8 est un affichage de configuration, pas un secret.

**Conclusion de l'audit.** Le parcours ADK est **exécuté, sans erreur, et instrumenté** ; les simulations qui existent sont **déclarées** ; **un** point est à réparer (les sorties de Lab8, périmées par rapport au garde de l'organe) et **un** motif de simulation est à actualiser (le backend Papers With Code). Le maintaineur se souvenait de « passages dégénérés » : le dépôt les a **trouvés et traités** (#28606 → #28617, 2026-11-28) — ce qui reste est le **rafraîchissement des sorties** de Lab8, pas une régression du parcours.

### 6.6 Proposition (point 2) — appuyée sur ce que le dépôt a déjà mesuré

Cette section **propose** ; elle ne tranche pas. Le point 6 du protocole (verdict par critère) appartient à ai-01 et à l'arbitrage user (§5.7).

**1. Ne pas choisir un moteur unique.** La mesure du §5.5 le montre moteur par moteur, et les lignes de version du §6.1 ne changent pas la lecture : SK perd la **reprise de long run** (aucun symbole de checkpoint, ni en Python ni en C#), MAF l'expose **en version stable** des deux côtés, ADK l'expose via `ResumabilityConfig` mais **sans distribution .NET**. Un choix unique laisserait de côté l'un de nos trois besoins réels (le prover Lean, la série C#, le track ADK).

**2. Une décision par usage, pas par score.** Ce que les mesures permettent d'écrire aujourd'hui :

| Besoin mesuré dans le dépôt | Moteur le mieux placé, et pourquoi | Ce qui manque |
| --- | --- | --- |
| Charge de distillation multi-tours **avec reprise** (prover Lean) | **MAF** — checkpoint stable en Python **et** C#, télémétrie OTel des deux côtés | rien de bloquant ; c'est déjà ce que le prover importe (`agent-framework-openai>=1.3.0,<2.0.0`, **plancher non épinglé** → à épingler) |
| Comptage de tokens fiable | **ADK** — `usage_metadata` est le plus détaillé des trois ; **MAF** juste derrière (`UsageDetails` + agrégateur) ; **SK** seulement un champ posé dans `metadata["usage"]`, sans agrégateur | le pin `google-adk==2.8.0` du track est à **107 j** de retard |
| Série **C#** | **MAF** seul (stable) ; SK n'expose l'orchestration **qu'en `-preview`**, à 37 versions près | MAF n'a **aucun** carnet : c'est le coût de création |
| Enseignement des trois | **SK** (26 carnets, 19 Python / 7 C#) et **ADK** (14 carnets) portent déjà la matière ; le sous-module `semantic-fleet` est l'expertise SK du dépôt | MAF n'est pas enseigné ; l'arbitrage « enseigner les trois » est une question de cours, pas de moteur |

**3. Le pont SK → MAF existe côté Python, et il est dans la version que nous épinglons.** `VÉRIFIÉ` — le fichier `semantic_kernel/functions/kernel_function.py` de la roue `semantic-kernel` **1.48.0** expose `as_agent_framework_tool()` (« Convert the function to an agent framework tool ») : une fonction SK devient un outil MAF, ce qui rend la migration **incrémentale** plutôt que totale. `RAPPORTÉ` — le guide de migration MAF indique que cette passerelle requiert `semantic-kernel >= 1.38` et ne documente pas d'équivalent côté .NET (les types passent sous `Microsoft.Agents.AI`). Notre pin de pilotes (`1.41.3`) est donc dans la plage, et la série **Python** de SK a un chemin de migration écrit ; la série **C#**, elle, n'a que le changement de namespace.

**4. Les quatre tranches que je propose, par ordre de dépendance.**

| Tranche | Objet | Condition de réalisation | Pourquoi maintenant |
| --- | --- | --- | --- |
| **T1** | **Rejouer P1/P2/P3 aux versions courantes** (SK 1.48.0, MAF 1.27.0, ADK 2.16.1) | endpoint local `http://localhost:5002/v1` (**joignable** : répond 401 sans clé) **+** la clé partagée (`.secrets/master.env`, absent de ce siège) | c'est le point le plus faible assumé du §5.7 : « l'écart entre l'API existe et le pilote rejoué n'est pas mesuré ». Les pilotes acceptent déjà le **re-pinning déclaré** (`PILOT_BASE_URL`, `PILOT_MODEL`, `PILOT_CHARGE`, `PILOT_API_KEY`) |
| **T2** | **Rafraîchir Lab8** (rejeu par l'organe, qui refuse un tour contaminé) **et Lab13** (backend Papers With Code → API Papers de Hugging Face) | le `.env` de la piste → routage vers le siège qui le porte | les deux seuls points du §6.5 ; le remède de Lab13 est désormais **connu et écrit** |
| **T3** | **Remettre à jour le pin `google-adk` du track** (2.8.0 → 2.16.1) | après T2 : C.2 impose la re-exécution des 14 carnets modifiés | 8 versions mineures d'écart sur le runtime central du track ; le CVE `CVE-2026-4810` ne touche pas le pin (§6.4) et les agents de workflow de gabarit dépréciés ne sont pas utilisés par la piste (§6.3, 4 bis) — le risque de migration est donc **faible, et mesuré** |
| **T4** | **Consigner la décision de long terme** (la lignée **AutoGen de Microsoft** ne publie plus depuis le 2025-09-30 et le dépôt est **archivé** depuis le 2026-11-20 ; SK v1.x en maintenance jusqu'à au moins 2027-04-03) | arbitrage ai-01 + user | c'est une question de **date**, pas de technologie : l'échéance est calculable |
| **T5** | **Durcir les deux planchers MAF** (`agent-framework-openai>=1.3.0,<2.0.0`, `…/Lean/agent_tests/requirements.txt:15` et `docker-configurations/notebook-runner/requirements-learning.txt:11`) : épingler, ou exclure explicitement 1.26.1/1.26.2 (§6.4) | PR de **durcissement de dépendances**, distincte de ce document | le 2026-11-17 a montré qu'un plancher non épinglé est une porte ouverte ; aujourd'hui le lock est sûr, mais le plancher ne l'est pas |

**5. Ce que je ne tranche pas, et qui doit l'être.** Le **verdict par critère** (point 6) : quel moteur pour quel usage, et si l'on engage ou non la distillation sur un moteur unique. Il appartient à ai-01 et à l'arbitrage user ; ce document **documente**, il ne décide pas. De même, l'**emplacement du code du pilote** (organe de chaque moteur) : la lane propose, ai-01 valide (`organ-first-implementation.md`).

## 7. Cartographie Semantic Kernel → Microsoft Agent Framework, carnet par carnet (tranche 1 de #34061)

`VÉRIFIÉ` — mesuré le 2026-12-23 sur l'arbre `main` (`f8403372b1`) par l'organe [`scripts/notebook_tools/sk_surface_census.py`](../../scripts/notebook_tools/sk_surface_census.py) (extraction littérale, puis vérification de chaque correspondance par introspection du paquet installé). Ce § complète le §2.1 (un carnet lu en profondeur) et le §2.7 (couverture C# mesurée par les assemblages) par une **table exhaustive des 43 carnets** qui portent la surface Semantic Kernel.

### 7.1 Méthode, versions, et ce que l'organe mesure

**Règle d'extraction — littérale, sans jugement.** Pour chaque carnet, l'organe ne retient que ce que les **cellules de code** montrent. Un symbole entre dans la surface s'il est importé depuis `semantic_kernel` (module ou sous-module), s'il est référencé comme attribut `semantic_kernel.<attr>`, ou s'il est référencé après son import. Le commentaire de fin de ligne n'est pas une importation ; un symbole importé d'un autre module n'est pas de la surface SK. Aucun carnet n'est déduit d'un autre : la mesure est faite carnet par carnet.

**Vérification des correspondances.** Chaque correspondance annoncée est **résolue par introspection** du paquet Microsoft Agent Framework installé. Quatre états, distincts par nature : `PRESENT` (la cible existe dans le paquet installé) ; `ABSENT` (la cible n'est pas résolvable **localement** — paquet non installé ou API renommée — donc **à vérifier** ailleurs) ; `SANS_EQUIVALENT` (la correspondance est **connue absente**) ; `NON_CARTOGRAPHIÉ` (le symbole n'est pas encore dans la table — **0 occurrence** dans cette tranche, la table est donc complète au sens de l'organe). Un paquet tiers manquant — par exemple `agent-framework-anthropic` — **n'arrête pas** l'organe : la cible est alors rendue `ABSENT`, comme toute cible non résolvable localement.

**Versions mesurées sur ce siège (2026-12-23).** `semantic-kernel` **1.44.1** ; `agent-framework` / `agent-framework-core` **1.11.0** ; `agent-framework-openai` **1.10.1** ; `agent-framework-orchestrations` **1.0.0** ; `agent-framework-anthropic` **1.0.0b260709**. Le §6 a été mesuré sur d'autres versions (SK 1.48.0, MAF 1.27.0) : **les correspondances ci-dessous valent pour les versions installées ici**, et une cible `ABSENT` peut exister dans une version plus récente — c'est précisément ce que la colonne d'état rend visible.

**Volumétrie mesurée.** La table §7.3 *est* la volumétrie : une ligne par carnet, avec ses cellules de code, ses symboles Semantic Kernel et son statut « client LLM ». Les totaux se lisent par sommation des colonnes ; ils ne sont pas recopiés ici pour ne pas dériver dès qu'un carnet change (le compteur est régénéré par l'organe ci-dessous).

Commande de régénération (sans réseau) :

```bash
python scripts/notebook_tools/sk_surface_census.py --root MyIA.AI.Notebooks --markdown
```

### 7.2 Légende des correspondances, symbole par symbole

| Symbole Semantic Kernel | Correspondance Agent Framework | Etat mesure |
|---|---|---|
| `Agent` | `Agent` (`agent_framework`); `BaseAgent` (`agent_framework`) | PRESENT |
| `AgentChatException` | `AgentFrameworkException` (`agent_framework`) | PRESENT |
| `AgentGroupChat` | `GroupChatBuilder` (`agent_framework.orchestrations`) | PRESENT |
| `AnthropicChatCompletion` | `AnthropicClient` (`agent_framework.anthropic`) | PRESENT |
| `AudioContent` | — | SANS_EQUIVALENT |
| `AuthorRole` | `Role` (`agent_framework`) | PRESENT |
| `AutoFunctionInvocationContext` | `FunctionInvocationContext` (`agent_framework`) | PRESENT |
| `AzureChatCompletion` | `AzureOpenAIChatClient` (`agent_framework.openai`) | ABSENT |
| `ChatCompletionAgent` | `Agent` (`agent_framework`); `BaseAgent` (`agent_framework`) | PRESENT |
| `ChatHistory` | `Message` (`agent_framework`); `InMemoryHistoryProvider` (`agent_framework`) | PRESENT |
| `ChatHistoryTruncationReducer` | `SlidingWindowStrategy` (`agent_framework`); `ContextWindowCompactionStrategy` (`agent_framework`) | PRESENT |
| `ChatMessageContent` | `Message` (`agent_framework`) | PRESENT |
| `DefaultTerminationStrategy` | `TerminationCondition` (`agent_framework.orchestrations`) | PRESENT |
| `DistanceFunction` | — | SANS_EQUIVALENT |
| `FilterTypes` | `ChatMiddleware` (`agent_framework`); `FunctionMiddleware` (`agent_framework`) | PRESENT |
| `FunctionCallContent` | `Content` (`agent_framework`) | PRESENT |
| `FunctionChoiceBehavior` | `ToolMode` (`agent_framework`); `ChatOptions` (`agent_framework`) | PRESENT |
| `FunctionInvocationContext` | `FunctionInvocationContext` (`agent_framework`) | PRESENT |
| `FunctionResultContent` | `Content` (`agent_framework`) | PRESENT |
| `HuggingFaceTextCompletion` | — | SANS_EQUIVALENT |
| `ImageContent` | `Content` (`agent_framework`) | PRESENT |
| `InMemoryStore` | — | SANS_EQUIVALENT |
| `InputVariable` | — | SANS_EQUIVALENT |
| `Kernel` | — | SANS_EQUIVALENT |
| `KernelArguments` | `RunContext` (`agent_framework`) | PRESENT |
| `KernelFunctionFromPrompt` | `FunctionTool` (`agent_framework`) | PRESENT |
| `KernelFunctionTerminationStrategy` | `TerminationCondition` (`agent_framework.orchestrations`) | PRESENT |
| `KernelInvokeException` | `AgentFrameworkException` (`agent_framework`) | PRESENT |
| `MCPStdioPlugin` | `MCPStdioTool` (`agent_framework`) | PRESENT |
| `MCPStreamableHttpPlugin` | `MCPStreamableHTTPTool` (`agent_framework`) | PRESENT |
| `MathPlugin` | `FunctionTool` (`agent_framework`) | PRESENT |
| `ModelDiagnosticSettings` | — | SANS_EQUIVALENT |
| `OpenAIAudioToText` | — | SANS_EQUIVALENT |
| `OpenAIChatCompletion` | `OpenAIChatClient` (`agent_framework.openai`) | PRESENT |
| `OpenAIChatPromptExecutionSettings` | `OpenAIChatOptions` (`agent_framework.openai`); `ChatOptions` (`agent_framework`) | PRESENT |
| `OpenAIPromptExecutionSettings` | `ChatOptions` (`agent_framework`) | PRESENT |
| `OpenAITextEmbedding` | `OpenAIEmbeddingClient` (`agent_framework.openai`) | PRESENT |
| `OpenAITextToAudio` | — | SANS_EQUIVALENT |
| `OpenAITextToImage` | — | SANS_EQUIVALENT |
| `PromptRenderContext` | — | SANS_EQUIVALENT |
| `PromptTemplateConfig` | — | SANS_EQUIVALENT |
| `QdrantStore` | — | SANS_EQUIVALENT |
| `SelectionStrategy` | `GroupChatSelectionFunction` (`agent_framework.orchestrations`) | PRESENT |
| `SequentialSelectionStrategy` | `SequentialBuilder` (`agent_framework.orchestrations`) | PRESENT |
| `TerminationStrategy` | `TerminationCondition` (`agent_framework.orchestrations`) | PRESENT |
| `TextContent` | `Content` (`agent_framework`) | PRESENT |
| `TextPlugin` | `FunctionTool` (`agent_framework`) | PRESENT |
| `kernel_function` | `tool` (`agent_framework`); `FunctionTool` (`agent_framework`) | PRESENT |
| `semantic_kernel` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.agents` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.connectors` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.contents` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.core_plugins` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.data` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.exceptions` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.filters` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.functions` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.kernel` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.prompt_template` | `agent_framework` (`agent_framework`) | PRESENT |
| `semantic_kernel.utils` | `agent_framework` (`agent_framework`) | PRESENT |

### 7.3 Surface par carnet

| Carnet | Cellules de code | Symboles Semantic Kernel | Sans equivalent | Non cartographie | Client LLM |
|---|---|---|---|---|---|
| `GenAI/CaseStudies/Barbie-Schreck/CaseStudy-01-barbie-schreck-Python.ipynb` | 16 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Barbie-Schreck/CaseStudy-01-barbie-schreck-Python_en.ipynb` | 16 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Fort-Boyard/CaseStudy-04-fort-boyard-Python.ipynb` | 16 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `Kernel`, `KernelArguments`, `KernelFunctionTerminationStrategy`, `OpenAIChatCompletion`, `TerminationStrategy`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Fort-Boyard/CaseStudy-04-fort-boyard-Python_en.ipynb` | 16 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `Kernel`, `KernelArguments`, `KernelFunctionTerminationStrategy`, `OpenAIChatCompletion`, `TerminationStrategy`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb` | 20 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Medical-Chatbot/CaseStudy-03-medical_chatbot-Python_en.ipynb` | 20 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Recipe-Maker/CaseStudy-02-receipe_maker-Python.ipynb` | 19 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `Kernel`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/CaseStudies/Recipe-Maker/CaseStudy-02-receipe_maker-Python_en.ipynb` | 19 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `Kernel`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-01-Intro-Python.ipynb` | 12 | `ChatHistory`, `InputVariable`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `PromptTemplateConfig`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions`, `semantic_kernel.prompt_template` | `InputVariable`, `Kernel`, `PromptTemplateConfig` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-02-Functions-Advanced-Python.ipynb` | 10 | `ChatHistory`, `FunctionChoiceBehavior`, `HuggingFaceTextCompletion`, `InputVariable`, `Kernel`, `KernelArguments`, `KernelFunctionFromPrompt`, `MathPlugin`, `OpenAIChatPromptExecutionSettings`, `OpenAITextEmbedding`, `PromptTemplateConfig`, `TextPlugin`, `kernel_function`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.core_plugins`, `semantic_kernel.functions`, `semantic_kernel.prompt_template` | `HuggingFaceTextCompletion`, `InputVariable`, `Kernel`, `PromptTemplateConfig` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-03-Agents-Python.ipynb` | 10 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `TerminationStrategy`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-04-Filters-Observability-Python.ipynb` | 14 | `AutoFunctionInvocationContext`, `FilterTypes`, `FunctionChoiceBehavior`, `FunctionInvocationContext`, `Kernel`, `KernelArguments`, `KernelInvokeException`, `ModelDiagnosticSettings`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `PromptRenderContext`, `PromptTemplateConfig`, `kernel_function`, `semantic_kernel`, `semantic_kernel.connectors`, `semantic_kernel.exceptions`, `semantic_kernel.filters`, `semantic_kernel.functions`, `semantic_kernel.prompt_template`, `semantic_kernel.utils` | `Kernel`, `ModelDiagnosticSettings`, `PromptRenderContext`, `PromptTemplateConfig` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-05-VectorStores-Python.ipynb` | 14 | `ChatHistory`, `DistanceFunction`, `InMemoryStore`, `Kernel`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `OpenAITextEmbedding`, `QdrantStore`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.data` | `DistanceFunction`, `InMemoryStore`, `Kernel`, `QdrantStore` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-06-ProcessFramework-Python.ipynb` | 8 | `ChatHistory`, `Kernel`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `semantic_kernel.connectors`, `semantic_kernel.contents` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-07-MultiModal-Python.ipynb` | 13 | `AudioContent`, `ChatHistory`, `ImageContent`, `Kernel`, `OpenAIAudioToText`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `OpenAITextToAudio`, `OpenAITextToImage`, `TextContent`, `semantic_kernel.connectors`, `semantic_kernel.contents` | `AudioContent`, `Kernel`, `OpenAIAudioToText`, `OpenAITextToAudio`, `OpenAITextToImage` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-08-MCP-Python.ipynb` | 12 | `Kernel`, `KernelArguments`, `MCPStdioPlugin`, `kernel_function`, `semantic_kernel.connectors`, `semantic_kernel.functions` | `Kernel` | — | non |
| `GenAI/SemanticKernel/SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb` | 8 | `Kernel`, `MCPStreamableHttpPlugin`, `semantic_kernel.connectors` | `Kernel` | — | non |
| `GenAI/SemanticKernel/SemanticKernel-10-NotebookMaker-Python.ipynb` | 17 | `AgentGroupChat`, `ChatCompletionAgent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `SelectionStrategy`, `TerminationStrategy`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb` | 16 | `AgentGroupChat`, `ChatCompletionAgent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `SelectionStrategy`, `TerminationStrategy`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb` | 16 | `AgentGroupChat`, `ChatCompletionAgent`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `SelectionStrategy`, `TerminationStrategy`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-13-Createur-Mail-Personnalise-Python.ipynb` | 15 | `AgentGroupChat`, `ChatCompletionAgent`, `ChatHistory`, `Kernel`, `OpenAIChatCompletion`, `OpenAIChatPromptExecutionSettings`, `SequentialSelectionStrategy`, `TerminationStrategy`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-14-Fort-Boyard-Python.ipynb` | 10 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `Kernel`, `KernelArguments`, `KernelFunctionTerminationStrategy`, `OpenAIChatCompletion`, `TerminationStrategy`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `GenAI/SemanticKernel/SemanticKernel-91-Workbook-Template-Python.ipynb` | 7 | — | — | — | non |
| `GenAI/Texte/Texte-10-LocalLlama-Python.ipynb` | 23 | `ChatCompletionAgent`, `ChatHistory`, `FunctionChoiceBehavior`, `InputVariable`, `KernelArguments`, `PromptTemplateConfig`, `kernel_function`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions`, `semantic_kernel.prompt_template` | `InputVariable`, `PromptTemplateConfig` | — | oui |
| `GenAI/Texte/Texte-18-Semantic_Kernel_Plugins-Python.ipynb` | 12 | `ChatHistory`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `OpenAIPromptExecutionSettings`, `kernel_function`, `semantic_kernel`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `QuantConnect/Python/QC-Py-26c-Agent-Trading-Multi-LLM-Python.ipynb` | 19 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `OpenAIChatCompletion`, `SequentialSelectionStrategy`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents` | — | — | oui |
| `SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb` | 27 | `ChatHistory`, `FunctionChoiceBehavior`, `Kernel`, `kernel_function`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `SciencesCalcul/Informatique/Compression/Compression-09-Assemblage-LLM-Python.ipynb` | 13 | `ChatHistory`, `FunctionChoiceBehavior`, `Kernel`, `kernel_function`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Python.ipynb` | 5 | — | — | — | non |
| `SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Rust.ipynb` | 5 | — | — | — | non |
| `SymbolicAI/ArgumentAnalysis/Argumentation-02-Fallacies-Detection-Python.ipynb` | 12 | `Kernel`, `OpenAIChatCompletion`, `semantic_kernel.connectors` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/Argumentation-07-Orchestration-Python.ipynb` | 11 | `AgentGroupChat`, `AuthorRole`, `AzureChatCompletion`, `ChatHistory`, `ChatMessageContent`, `Kernel`, `OpenAIChatCompletion`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/Argumentation-08-Capstone-Python.ipynb` | 17 | — | — | — | non |
| `SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb` | 10 | `Kernel`, `semantic_kernel.connectors` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-08e-Argument-Profile-Python.ipynb` | 19 | `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatHistory`, `ChatMessageContent`, `FilterTypes`, `FunctionChoiceBehavior`, `Kernel`, `OpenAIChatCompletion`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.filters` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete/Argumentation-11-Debate-Protocol-Safety-Python.ipynb` | 30 | `ChatCompletionAgent`, `Kernel`, `KernelArguments`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `SymbolicAI/ArgumentAnalysis/_archive/Argument_Analysis_Agentic-0-init_agent.ipynb` | 12 | `AzureChatCompletion`, `InputVariable`, `OpenAIChatCompletion`, `PromptTemplateConfig`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.functions`, `semantic_kernel.kernel`, `semantic_kernel.prompt_template` | `InputVariable`, `PromptTemplateConfig` | — | oui |
| `SymbolicAI/ArgumentAnalysis/_archive/Argument_Analysis_Agentic-1-informal_agent.ipynb` | 7 | `InputVariable`, `PromptTemplateConfig`, `kernel_function`, `semantic_kernel`, `semantic_kernel.functions`, `semantic_kernel.prompt_template` | `InputVariable`, `PromptTemplateConfig` | — | non |
| `SymbolicAI/ArgumentAnalysis/_archive/Argument_Analysis_Agentic-2-pl_agent.ipynb` | 7 | `InputVariable`, `PromptTemplateConfig`, `kernel_function`, `semantic_kernel`, `semantic_kernel.functions`, `semantic_kernel.prompt_template` | `InputVariable`, `PromptTemplateConfig` | — | non |
| `SymbolicAI/ArgumentAnalysis/_archive/Argument_Analysis_Agentic-3-orchestration_agent.ipynb` | 6 | `Agent`, `AgentChatException`, `AgentGroupChat`, `AuthorRole`, `ChatCompletionAgent`, `ChatMessageContent`, `FunctionChoiceBehavior`, `KernelArguments`, `OpenAIChatPromptExecutionSettings`, `SelectionStrategy`, `TerminationStrategy`, `semantic_kernel`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.exceptions`, `semantic_kernel.functions` | — | — | non |
| `SymbolicAI/Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb` | 24 | `AgentGroupChat`, `AnthropicChatCompletion`, `ChatCompletionAgent`, `ChatHistoryTruncationReducer`, `ChatMessageContent`, `DefaultTerminationStrategy`, `FunctionChoiceBehavior`, `Kernel`, `KernelArguments`, `KernelFunctionFromPrompt`, `OpenAIChatCompletion`, `SelectionStrategy`, `SequentialSelectionStrategy`, `TerminationStrategy`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | non |
| `cross-series/AgentSystems/AgentSystems-03-Trois-Cerveaux-Meme-Banc-Python.ipynb` | 15 | `ChatHistory`, `FunctionChoiceBehavior`, `Kernel`, `kernel_function`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |
| `cross-series/AgentSystems/AgentSystems-04-Un-Modele-Trois-Harnais-Python.ipynb` | 15 | `ChatCompletionAgent`, `ChatHistory`, `FunctionCallContent`, `FunctionChoiceBehavior`, `FunctionResultContent`, `Kernel`, `KernelArguments`, `OpenAIChatCompletion`, `OpenAIPromptExecutionSettings`, `kernel_function`, `semantic_kernel.agents`, `semantic_kernel.connectors`, `semantic_kernel.contents`, `semantic_kernel.functions` | `Kernel` | — | oui |

### 7.4 Lecture — ce que la table dit du prix de la migration

- **`Kernel` : 33 carnets sur 43.** C'est le point de friction dominant, et il est **mesuré** : `Kernel` est `ABSENT` de `agent_framework` 1.11.0. MAF ne re-compose pas un noyau ; il compose un **agent** (`Agent` / `BaseAgent`), des **outils** (`FunctionTool`) et un **client** (`OpenAIChatClient`). Chacun de ces 33 carnets porte donc un noyau à **réécrire**, pas à renommer — c'est le premier poste de coût, et il se mesure carnet par carnet.
- **Le prompt templating n'a pas de pendant.** `PromptTemplateConfig` (7 carnets) et `InputVariable` (6 carnets) sont `SANS_EQUIVALENT` : chez MAF, les instructions passent dans l'agent ou dans l'outil, il n'y a pas de gabarit paramétré à convertir.
- **Les orchestrations ont un pendant direct.** `AgentGroupChat` → `GroupChatBuilder`, `SelectionStrategy` → `GroupChatSelectionFunction`, `SequentialSelectionStrategy` → `SequentialBuilder`, `TerminationStrategy` / `DefaultTerminationStrategy` / `KernelFunctionTerminationStrategy` → `TerminationCondition` : tous `PRESENT`. C'est la partie la plus mécanique de la migration.
- **Les filtres deviennent des middlewares.** `FilterTypes` → `ChatMiddleware` / `FunctionMiddleware`, `FunctionInvocationContext` et `AutoFunctionInvocationContext` → `FunctionInvocationContext` : `PRESENT`. En revanche `ModelDiagnosticSettings` et `PromptRenderContext` (réglages de diagnostic et contexte de rendu du prompt SK) sont **sans équivalent**.
- **Le multimodal et le local n'ont pas de pendant installé.** `AudioContent`, `OpenAIAudioToText`, `OpenAITextToAudio`, `OpenAITextToImage`, `HuggingFaceTextCompletion` : `SANS_EQUIVALENT`. `AzureChatCompletion` → `AzureOpenAIChatClient` est `ABSENT` **localement** (paquet Azure non installé sur ce siège) : à vérifier sur le siège qui le porte, pas à conclure.
- **Les magasins vectoriels n'ont pas de pendant dans le périmètre installé.** `InMemoryStore`, `QdrantStore`, `DistanceFunction` : `SANS_EQUIVALENT` — les paquets de stockage MAF ne sont pas installés ici ; la question reste ouverte, elle n'est pas tranchée par cette table.
- **Dix carnets ne construisent aucun modèle** (MCP, greffons, classeurs, archives, un notebook d'initialisation) : ce sont les seuls **migrables sans endpoint**. Ils donnent le premier prix mesurable **sans clé**.

**Ce que cette table n'est pas.** Elle est une **cartographie**, pas un plan de migration : elle dit quelle API disparaît, pas combien de temps coûte une réécriture.

**Les deux prix sont mesurés** (tranches 2 et 3 de #34061, livrées le 2026-12-23 — PR #34102 pour Python, PR #34223 pour C#) : un carnet migré coûte **une réécriture de surface** (pas une traduction de lignes) **plus une exécution réelle** contre le vLLM du cluster (`http://127.0.0.1:5002/v1`, authentifié, modèles `qwen4-35b-a3b`, `qwen3.6-35b-a3b`, `swift-1.5-27b`, `muse-glimmer-15b-30b` au 2026-12-23) ; en `metadata.cost`, `cpu_min` 3 et `gpu_min` 0, **coût API nul** — le coût réel est le **temps GPU du service**, partagé avec les autres charges de la machine, pas une facture ; côté C#, l'exécution se fait sans erreur, avec des paquets NuGet réels épinglés (source : PR #34223). Ce que ces prix **ne** disent pas : le **temps d'horloge mur** des deux exécutions n'a pas été capturé dans les bodies des PR — c'est une donnée **non mesurée**, pas une donnée nulle, et elle reste à établir.

## 8. Le passage de la série à google-adk 2.17.1

Cette section décrit ce que le bump de la série pédagogique `ML/OrchestrationAgents` — de `google-adk 2.8.0` à `google-adk 2.17.1` — a changé, et ce qu'il n'a pas changé. Les sections anteriores décrivent l'état **antérieur** au bump ; les trois endroits qui en parlaient encore sont corrigés ici : §2.4 (l'avertissement `context_cache_config`), §5.1 (le pin du track) et la conclusion ci-dessous.

### 8.1 Le pin, la chaîne, et le job CI qui ne les suivait pas

`VÉRIFIÉ` — [`ML/OrchestrationAgents/requirements.txt`](../../MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt) porte la chaîne que la série installe (lecture sur `main`, commit `451018338da4`) :

| Paquet | Pin de la série | Pin du job CI `adk-contracts` avant cette tranche |
| --- | --- | --- |
| `litellm` | 1.109.0 | 1.93.2 |
| `openai` | 2.54.0 | 2.24.0 |
| `google-adk` | **2.17.1** | 2.8.0 |
| `pydantic` | 2.12.5 | 2.12.5 |

Le job `adk-contracts` de [`.github/workflows/scripts-tests.yml`](../../.github/workflows/scripts-tests.yml) (bloc « Install dependencies ») annonçait « Exact pin chain of ML/OrchestrationAgents/requirements.txt » tout en installant la troisième colonne : depuis le bump, il testait une version que la série n'enseigne plus — et son propre commentaire le disait, ce qui en faisait une **affirmation fausse** du dépôt. La présente tranche aligne le job sur la chaîne de la série.

`VÉRIFIÉ` — la chaîne passe sous 2.17.1 sans casser la surface que la série utilise : `google.adk.flows.llm_flows.auto_flow` et `google.adk.tools.TransferToAgentTool` sont présents, les **25 tests de contrat du runtime** (`utils/test_adk_runtime_contracts.py`) et les **32 tests de contrat des providers par défaut** (`config/test_providers.py`) passent, collections 25 et 32, au-dessus des planchers 18 et 30 que le job contrôle. Mesure du 2026-12-29, firsthand, env `coursia-ds-agents` (Python 3.13.18) portant exactement la chaîne ci-dessus : `25 passed, 1 warning in 9.04 s` et `32 passed in 0.15 s`. Le job CI tourne en Python 3.11 : c'est cette version-là qui tranche en CI.

### 8.2 Ce que le bump ne déplace pas

`VÉRIFIÉ` — §2.2-§2.4 l'a établi par rejeu : sous 2.17.1 comme sous 2.8.0, les faits A1 à A7 sont identiques, et le pilote T3 sort en exit 0 avec une trace **byte-identique** à la seule ligne de version. Le bump **ne déplace aucun fait d'API** ; il ajoute une seule chose, un avertissement.

### 8.3 L'avertissement `context_cache_config` : relevé, non corrigé

`VÉRIFIÉ` — 2.17.1 émet un avertissement que 2.8.0 n'émettait pas :

```text
App "track2_google_adk" can transfer between agents but has no context_cache_config. Every transfer swaps the system instruction and the tool set, so the request prefix changes and the whole prompt is re-sent uncached after each transfer. Set context_cache_config on the app to give each agent its own cache.
```

Trois faits à ne pas confondre :

- **l'avertissement est committé** : il figure dans les sorties de `OA-12c` (l. 285) et de `OA-16` (l. 823) — il est lisible dans le dépôt, pas seulement dans un journal de rejeu ;
- **le champ n'est pas nouveau** : `App` expose `context_cache_config` depuis 2.8.0 (fait `A5`, §2.4) — c'est une **recommandation** nouvelle sur une capacité déjà disponible, pas une API nouvelle ;
- **le correctif n'est pas fait** : aucune occurrence de `context_cache_config` dans les modules de la série (`utils/`) — l'application du track ne le pose pas. Le correctif est **suivi par [#34653](https://github.com/jsboige/CoursIA/issues/34653)** et n'est pas dans cette tranche.

### 8.4 Le rejeu des quatorze carnets — et ce qui n'en est pas committé

`RAPPORTÉ` — tranche 6 (PR [#34652](https://github.com/jsboige/CoursIA/pull/34652), lane `myia-ai-01:CoursIA-2`, fusion `451018338da4`) : les quatorze carnets ont été rejoués sur le provider attesté par leurs propres sorties committées, **14/14 en rc=0, 0 erreur, 586 s**. La comparaison des sorties a relevé des cellules identiques, des reformulations et quelques décalages ; le résultat détaillé reste dans le rapport de rejeu de la tranche.

`VÉRIFIÉ` — ce que le dépôt en garde : cette fusion ne modifie que **OA-12b** et **OA-12c** (les deux carnets dont la cellule d'introduction citait la version) ; les douze autres portent encore leurs sorties antérieures au bump. C'est la règle C.3 qui l'impose — on ne re-exécute et ne committe que les carnets dont une cellule de source a changé — **pas** un oubli. La conséquence se dit sans détour : **les sorties committées de la série ne sont pas toutes des sorties 2.17.1**.

`RAPPORTÉ` — un point de vigilance reste ouvert : sous `litellm 1.109.0`, la cellule 29 de `OA-11` prend un chemin d'échec (« Max iterations atteint ») sur trois exécutions consécutives, alors que le carnet termine en rc=0 — la CI ne le voit pas. L'écart ne porte pas sur ADK (2.17.1 dans les deux cas) mais sur `litellm` (1.100.4 réussit). C'est le sujet de [#34653](https://github.com/jsboige/CoursIA/issues/34653), qui consigne également le correctif `context_cache_config` de §8.3 : les **deux résidus** de la tranche 6 y sont suivis.

## 9. Ce qui reste à faire de #34061

Les tranches 1 à 5 sont livrées (tableau « État du document » ci-dessus) ; la **tranche 6** — le passage de `ML/OrchestrationAgents` à google-adk 2.17.1 et le rejeu de ses quatorze carnets — est **livrée** (PR #34652, fusion `451018338da4`), et la **présente PR en complète la description** : cette section §8, le pin du job CI `adk-contracts` aligné sur la chaîne de la série, et le bloc `metadata.cost` du carnet C#, qui décrivait encore la cible Semantic Kernel. Restent **nommés**, hors de cette tranche : (1) le correctif `context_cache_config` (§8.3) et (2) la fragilité de la cellule 29 de `OA-11` — tous deux suivis par [#34653](https://github.com/jsboige/CoursIA/issues/34653) ; (3) la **re-exécution** des douze carnets dont aucune cellule de source n'a changé, que la règle C.3 dispense de rejouer mais dont les sorties committées restent antérieures au bump (§8.4). Le **plan daté** de la suite, tranche 4, est écrit dans l'issue #34061 (commentaire du 2026-12-23).
