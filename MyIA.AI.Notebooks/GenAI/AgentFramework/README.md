# AgentFramework - Microsoft Agent Framework

[← Documentation GenAI](../README.md) | [Série Semantic Kernel](../SemanticKernel/README.md) | [→ Génération de texte](../Texte/README.md)

Ce dossier accueille les carnets migrés de **Semantic Kernel** vers **Microsoft Agent Framework**, le successeur du moteur : Semantic Kernel reste un moteur supporté à part entière (maintenance garantie jusqu'à début avril 2027), mais l'orchestration agentique se fait désormais sur `Agent` / `GroupChatBuilder`. La migration est pilotée par [#34061](https://github.com/jsboige/CoursIA/issues/34061).

> **Pourquoi un dossier distinct.** Un carnet migré n'est plus un carnet Semantic Kernel : il s'exécute sur un autre SDK, avec un autre environnement et une autre API, et ce qui a été établi pour l'un ne vaut pas d'office pour l'autre. Les deux moteurs gardent chacun leur intérêt. Les deux dossiers se lisent donc côte à côte, et chaque carnet Semantic Kernel reste **lu et exécutable** dans son dossier d'origine.

## Règle de correspondance

Le **numéro** d'un carnet ne change pas lors d'une migration : `AgentFramework-<N>-<Nom>-<Lang>.ipynb` correspond à `SemanticKernel-<N>-<Nom>-<Lang>.ipynb`. Le contenu migré garde la mécanique pédagogique d'origine ; ce qui change, c'est l'orchestrateur.

## Correspondance (carnets migrés)

| Carnet Agent Framework | Origine Semantic Kernel | Lang | Ce qui change |
|---|---|---|---|
| [AgentFramework-14-Fort-Boyard-Python](AgentFramework-14-Fort-Boyard-Python.ipynb) | [SemanticKernel-14-Fort-Boyard-Python](../SemanticKernel/SemanticKernel-14-Fort-Boyard-Python.ipynb) | Python | `Kernel` + `OpenAIChatCompletion` → `OpenAIChatCompletionClient` ; `ChatCompletionAgent` → `Agent` ; `AgentGroupChat` → `GroupChatBuilder` + `selection_func` ; `TerminationStrategy` (une classe) → `termination(messages) -> bool` ; la portée du critère (`agents=[laurent_jalabert]`) devient un test sur `author_name` |
| [AgentFramework-14-Fort-Boyard-CSharp](AgentFramework-14-Fort-Boyard-CSharp.ipynb) | [SemanticKernel-14-Fort-Boyard-CSharp](../SemanticKernel/SemanticKernel-14-Fort-Boyard-CSharp.ipynb) | C# | `Kernel` + `AddOpenAIChatCompletion` → `OpenAIClient` + `OpenAIClientOptions.Endpoint` (vLLM local) ; `ChatCompletionAgent` → `ChatClientAgent` (`chatClient.AsAIAgent(instructions:, name:)`) ; `AgentGroupChat` → `AgentWorkflowBuilder.CreateGroupChatBuilderWith` + `RoundRobinGroupChatManager` — l'alternance est **native** ; `TerminationStrategy` (une classe) → un **délégué** de terminaison passé au manager, qui porte aussi le garde-fou `maxTours` ; exécution `RunAsync` → `InProcessExecution.RunStreamingAsync` + `TurnToken(emitEvents: true)` + `WatchStreamAsync()` |
| [AgentFramework-08-MCP-Python](AgentFramework-08-MCP-Python.ipynb) | [SemanticKernel-08-MCP-Python](../SemanticKernel/SemanticKernel-08-MCP-Python.ipynb) | Python | `semantic_kernel.connectors.mcp.MCPStdioPlugin` → `agent_framework.MCPStdioTool` sur le SDK `mcp` 2.2.0 ; `kernel.invoke` → `await outil.call_tool` ; `FunctionChoiceBehavior.Auto()` → `tool_choice={"mode": "auto"}` (`ToolMode` est un `TypedDict`, pas un enum) ; `KernelArguments` → **pas d'équivalent** : les arguments voyagent dans le dictionnaire `arguments` de `call_tool` (`RunContext` est le contexte d'exécution d'un *workflow*, pas le porteur d'arguments) ; `kernel.as_mcp_server()` → `Agent.as_mcp_server()`, qui existe mais expose l'agent comme **un seul outil** (`agent_framework/_agents.py:2016`) |

## Carnets sans équivalent Agent Framework

Certains carnets de la série Semantic Kernel n'ont **pas d'équivalent Agent Framework dans le cadre de la migration des carnets** : l'objet du carnet n'est pas une utilisation du moteur, c'est le moteur lui-même ou l'un de ses artefacts. Ils restent dans [SemanticKernel](../SemanticKernel/README.md).

| Carnet Semantic Kernel | Pourquoi pas d'équivalent (mécanisme) |
|---|---|
| [SemanticKernel-10-NotebookMaker-Python](../SemanticKernel/SemanticKernel-10-NotebookMaker-Python.ipynb) | le démonstrateur NotebookMaker est écrit sur le `Kernel` et les agents SK ; le migrer serait réécrire le démonstrateur, pas porter un carnet |
| [SemanticKernel-10a-NotebookMaker-Batch-Python](../SemanticKernel/SemanticKernel-10a-NotebookMaker-Batch-Python.ipynb) | idem — exécution par lot du même démonstrateur |
| [SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python](../SemanticKernel/SemanticKernel-10b-NotebookMaker-Batch-Parameterized-Python.ipynb) | idem — exécution paramétrée du même démonstrateur |
| [SemanticKernel-16-Fleet-Radix-PromptMatcher-CSharp](../SemanticKernel/SemanticKernel-16-Fleet-Radix-PromptMatcher-CSharp.ipynb) | l'objet est le sous-module `semantic-fleet`, écrit sur SK .NET ; il porte l'orchestration multi-modèles du hub |
| [SemanticKernel-17-Fleet-MultiConnector-Routing-CSharp](../SemanticKernel/SemanticKernel-17-Fleet-MultiConnector-Routing-CSharp.ipynb) | idem — routage multi-connecteurs du sous-module `semantic-fleet` |
| [SemanticKernel-18-Fleet-Claudish-Routing-CSharp](../SemanticKernel/SemanticKernel-18-Fleet-Claudish-Routing-CSharp.ipynb) | idem — routage multi-modèles via la passerelle `claudish` du sous-module |

Pour les autres carnets de la série (01 à 09, 11, 12 et 13), l'équivalence **n'est pas encore tranchée** : la table de correspondance ne porte que les migrations livrées et vérifiées.

## Environnement

Les carnets Agent Framework s'exécutent dans l'environnement conda dédié `coursia-maf` :

| Paquet | Version | Rôle |
|---|---|---|
| `agent-framework-core` | 1.26.0 | SDK d'orchestration (agents, groupes de discussion, terminaison) |
| `agent-framework-openai` | 1.18.2 | Connecteur OpenAI-compatible (service vLLM du cluster) |
| `mcp` | >= 2.2.0 | SDK MCP (connexion aux serveurs d'outils) |

**Pourquoi un environnement dédié et pas un environnement commun.** Semantic Kernel exige `mcp<2`, Agent Framework exige `mcp>=2.2` : les deux SDK ne tiennent pas dans le même environnement conda sans que l'un des deux carnets s'exécute avec un SDK MCP incompatible. D'où l'environnement séparé, plutôt qu'une version ancienne de l'un des deux SDK.

```bash
conda activate coursia-maf
python -c "import agent_framework; print(agent_framework.__version__)"
```

**Côté C# (.NET Interactive)**, l'environnement conda n'intervient pas : le carnet charge ses paquets **NuGet** dans la cellule (`#r "nuget: Microsoft.Agents.AI, 1.26.0"`, `Microsoft.Agents.AI.OpenAI`, `Microsoft.Agents.AI.Workflows` en 1.26.0, `Microsoft.Extensions.AI` en 10.10.0, `OpenAI` en 2.14.0) ; il lui faut le kernel `.net-csharp`, et les mêmes variables que le jumeau Python (`VLLM_API_KEY`, `COURSIA_VLLM_URL`, `COURSIA_VLLM_MODEL`) lues dans le `.env` de `GenAI/`.

La cible de chat est le service **vLLM** du cluster, lu dans l'environnement depuis `COURSIA_VLLM_URL` (ou `VLLM_URL`) et exposé en API compatible OpenAI ; le carnet [AgentFramework-08-MCP-Python](AgentFramework-08-MCP-Python.ipynb) documente le branchement MCP côté serveur (serveur local en sous-processus `stdio`, échange réel `initialize` / `tools/list` / `tools/call`). Les carnets [SemanticKernel-08-MCP-Python](../SemanticKernel/SemanticKernel-08-MCP-Python.ipynb) et [SemanticKernel-08a-MCP-Remote-HTTP-Python](../SemanticKernel/SemanticKernel-08a-MCP-Remote-HTTP-Python.ipynb) restent sur Semantic Kernel.

Le kernel Jupyter de l'environnement est `coursia-maf` (nom d'affichage **CoursIA MAF**) ; l'inventaire des environnements du dépôt est dans [kernels-runtime.md](../../../docs/reference/kernels-runtime.md).
