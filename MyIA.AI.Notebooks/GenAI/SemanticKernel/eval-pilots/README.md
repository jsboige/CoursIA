# eval-pilots — pilotes d'évaluation des moteurs agentiques

Pilotes du chantier #14499 (« ce que chaque moteur offre *réellement* »). Chaque
pilote est un fichier autonome, exécuté firsthand ; la mesure et son analyse sont
publiées dans
[`docs/reference/agentic-engines-deep-eval.md`](../../../../docs/reference/agentic-engines-deep-eval.md).

## Modèle épinglé, et pourquoi il ne se choisit pas à l'exécution

Les pilotes qui appellent un LLM utilisent **`gpt-4o-mini`, température 0**, déclaré
en **constante** (`MODEL`, `MODEL_ID`) — jamais choisi par une sonde qui bascule.

Raison : le protocole déterministe exige `temperature=0`, que la famille *reasoning*
(`gpt-5-mini`) refuse par un `400 unsupported_value`. Un repli automatique ferait
donc dépendre le **modèle effectif** d'un comportement d'API, et la comparaison
entre pilotes (« même modèle, même réglage, même scénario ») se casserait **sans
aucun signal** le jour où la sonde passerait. La sonde reste présente — elle atteste
que le service répond sur ce modèle — mais elle **échoue fort (exit 2)** au lieu de
basculer.

## Exécution des pilotes Python

Interpréteur `py -3.11` (semantic_kernel 1.41.3). La clé OpenAI est lue dans
`.secrets/master.env` — jamais affichée. Quand `master.env` est **absent** du poste,
les pilotes T2 et T3 **replient sur la variable d'environnement `OPENAI_API_KEY`**
(mesuré : `MASTER_ENV` introuvable → repli sur `os.getenv`), sans jamais l'afficher.

Les commandes de cette page sont écrites pour Windows. Sous Linux et macOS :

| Windows | Linux et macOS |
| --- | --- |
| `py -3.11`, `python` | `python3.11` |
| `<venv>/Scripts/python` (de même `<venv-maf>`, `<venv-adk>`) | `<venv>/bin/python` |

Si `python3.11` refuse `pip install` (Python géré par le système), passer par un
venv hors du dépôt, puis remplacer `py -3.11` par son interpréteur :

```bash
python3.11 -m venv ~/venvs/pilotes-sk
~/venvs/pilotes-sk/bin/python -m pip install semantic-kernel==1.41.3
```

```bash
py -3.11 sk_process_pilot.py               # T1 — sans LLM, re-dérivable depuis sa source
py -3.11 sk_agents_handoff_pilot.py        # T2 — handoff, budget dur 10 appels
py -3.11 sk_orchestration_modes_pilot.py   # T4 — les 5 modes d'orchestration
py -3.11 maf_workflow_pilot.py             # T5 — graphe typé MAF
```

Le pilote T7 (MAF couche agents) est mesuré sur une **ligne de versions alignée**
différente de T5 : `agent-framework-core` 1.21.0 + `agent-framework-orchestrations`
1.3.1, sous le venv projet (core 1.15.0 + orchestrations 1.1.1, l'état antérieur
de l'env, est incompatible sur le protocole request-info du handoff) :

```bash
<venv>/Scripts/python maf_agents_handoff_pilot.py   # T7 — handoff, budget dur 40 appels
```

Le pilote T8 (MAF couche agents — GroupChat et Magentic) est mesuré sur une
**ligne de versions alignée** différente de T5 : `agent-framework-core` 1.21.0 +
`agent-framework-orchestrations` 1.3.1, sous le venv projet :

```bash
<venv>/Scripts/python maf_groupchat_magentic_pilot.py   # T8 — GroupChat + Magentic, budget dur 60 appels
```

Le pilote P1 (issue #14499, point 3 — réplique SK du **pilote identique** sur une
vraie charge) utilise la même ligne SK que T2/T4. La charge n'est pas un scénario
écrit pour l'occasion mais la **fixture figée** `distill_charge_fixture.md` :
cellules 0..8 du carnet `SemanticKernel-01-Intro-Python.ipynb`, figées à une tête — les
répliques P2 (MAF) et P3 (ADK) distilleront ce même fichier, byte-stable :

```bash
py -3.11 sk_distillation_pilot.py   # P1 — GroupChat à manager custom, budget dur 16 appels
```

Le pilote P2 (réplique **MAF** du même pilote identique) utilise le venv MAF de
T7/T8 (`agent-framework-core 1.21.0` + `orchestrations 1.3.1` ; connecteur
`agent-framework-openai` résolu par pip, 1.16.0 mesuré — la 1.21.0 n'existe pas
sur PyPI). Même fixture figée, mêmes instructions, même modèle épinglé, même
budget dur de 16 appels ; la boucle est scellée par une `termination_condition`
posée sur le builder :

```bash
<venv-maf>/Scripts/python maf_distillation_pilot.py   # P2 — GroupChatBuilder + selection function, budget dur 16 appels
```

Le pilote P3 (réplique **ADK** du même pilote identique) utilise un venv dédié
portant `google-adk 2.8.0` + `openai` + `litellm` + `pydantic-settings` (le pilote
réutilise l'organe du Track2 — `utils/adk_runtime.build_agent`, `config/providers`
— qui importe ces dépendances). Même fixture figée, mêmes instructions, même
modèle épinglé, même budget dur de 16 appels. Il n'y a **pas** de manager de
group-chat en ADK : la politique de tour vit dans une boucle Python de
**désignation explicite** sur une `InMemorySessionService` partagée ; chaque rôle
est invoqué avec un prompt de désignation (passer `prompt=None` laisserait ADK
router par handoff implicite et produirait des `Event from an unknown agent`) :

```bash
<venv-adk>/Scripts/python adk_distillation_pilot.py   # P3 — boucle de désignation explicite, budget dur 16 appels
```

### Re-pinning déclaré : endpoint, modèle et charge (tranche « charge réelle »)

Les trois pilotes P1/P2/P3 acceptent un re-pinning **déclaré** par variables
d'environnement. Ce n'est **pas** un repli automatique : la sonde échoue toujours
**fort** (exit 2) si le modèle ne répond pas, et le pilote **imprime l'endpoint et
le modèle effectifs** — la trace est auto-portante, donc rejouable.

| Variable | Rôle | Défaut |
| --- | --- | --- |
| `PILOT_BASE_URL` | endpoint OpenAI-compatible | `https://api.openai.com/v1` |
| `PILOT_MODEL` | modèle épinglé | `gpt-4o-mini` |
| `PILOT_API_KEY` | clé d'accès (endpoint local) | `OPENAI_API_KEY` (env) puis `.secrets/master.env` |
| `PILOT_CHARGE` | charge distillée | `distill_charge_fixture.md` |
| `PILOT_MAX_TOKENS` | jetons max par appel | `400` |
| `PILOT_PROBE_TOKENS` | jetons max des sondes | `16` |
| `PILOT_SEED` | graine (fixée pour la mesure) | aucune |

La **charge réelle** se fabrique avec `build_real_charge.py`, qui extrait une
section du carnet **vivant** (markdown + code + sorties) et écrit sa provenance
(chemin, plage de cellules, tête du dépôt) :

```bash
python build_real_charge.py --notebook <chemin .ipynb> --list        # inventaire
python build_real_charge.py --notebook <chemin .ipynb> --from-cell 0 --to-cell 13
```

La fixture **reste le contrôle** (charge byte-stable entre moteurs et entre
dates) ; la charge réelle est la **mesure**. Les deux ne sont pas
interchangeables : le comparatif des trois moteurs se fait sur la *même* charge
dans les trois.

Les trois pilotes emettent en fin d'exécution un bloc **`MESURES:`** de mêmes
clés et de mêmes unités (moteur, modèle, endpoint, charge, caractères, appels,
jetons entrés/sortis, latence des appels, tours, décision, déterminisme). Une
colonne `n/d` est une **mesure** — un moteur qui n'expose pas les jetons le dit
ainsi, et cette différence entre moteurs fait partie du comparatif.

Le budget de complétion est un **paramètre de mesure** : sur un modèle de
raisonnement, un budget trop court ne dégrade pas la sortie, il la supprime (le
budget absorbe le raisonnement). Les relevés comparatifs de la tranche « charge
réelle » sont donc faits à `PILOT_MAX_TOKENS=3000`.

Le pilote T3 (Google ADK) vit dans la série Track2 :

```bash
py -3.11 ../../../ML/OrchestrationAgents/eval-pilots/adk_handoff_pilot.py
```

## Sonde C# (T6)

**App mono-fichier .NET 10** : aucun `.csproj` n'est livré, donc aucun impact sur
`dotnet/MyIA.CoursIA.sln`, `dotnet/MyIA.AI.Shared/MyIA.AI.Shared.sln` ni sur les workflows .NET (tous filtrés par
chemin). Les versions des paquets sont épinglées par les directives `#:package` en
tête du fichier :

```text
#:package Microsoft.SemanticKernel.Agents.Core@1.81.0
#:package Microsoft.Agents.AI@1.27.0
#:package Microsoft.Agents.AI.Workflows@1.27.0
```

```bash
dotnet run csharp_coverage_probe.cs   # .NET 10 ; réseau requis pour la restauration
```

Les sondes C# (T6 ci-dessus, T9 plus bas) exigent un **SDK** .NET (l'app mono-fichier compile avant de
tourner). Si le `dotnet` du `PATH` ne résout qu'un **runtime** — le cas d'un
`PATH` qui pointe vers une installation runtime-only —, `dotnet run` échoue sur
« No .NET SDKs were found » : il faut alors appeler l'exécutable d'un SDK
installé par l'utilisateur (par exemple `~/.dotnet/dotnet.exe` sous Windows,
`~/.dotnet/dotnet` sous Linux et macOS, avec un SDK 10.0.x), qui résout les deux.

Exit 0 = contrôles négatif et positif passés. La sonde publie le détail **par
assemblage** en plus de l'union dédoublonnée — l'union sur nom court est un
**plancher** de types, pas un compte (deux types homonymes de namespaces distincts y
fusionnent), et elle dépend de ce que le projet hôte a restauré.

> **Versions mises à jour au 2026-11-04 (Q17).** Les pins MAF passent de 1.24.0 à
> **1.27.0** (version courante, publiée le 2026-10-30) : le delta de surface est donc
> mesuré, et non supposé. Le pin SK reste **1.81.0** — rien de neuf n'a été publié
> côté .NET SK depuis le 2026-10-06.

## Sonde C# — surface preview (T9)

`Microsoft.SemanticKernel.Agents.Orchestration` et `…Agents.Magentic` **n'ont jamais
eu de version stable** : sur NuGet, leurs 32 versions sont toutes `-preview`, la
dernière étant `1.81.0-preview` (2026-10-06). La sonde T6 mesure la surface
**stable** et rend donc « absent » pour les cinq topologies C# de SK.

La sonde T9 mesure cette surface **preview**, dans un processus **distinct** — la
restauration de paquets supplémentaires changerait les assemblages déployés, donc
l'union que T6 publie et que le §2.7 du document compare.

```text
#:package Microsoft.SemanticKernel.Agents.Core@1.81.0
#:package Microsoft.SemanticKernel.Agents.Orchestration@1.81.0-preview
#:package Microsoft.SemanticKernel.Agents.Magentic@1.81.0-preview
```

```bash
dotnet run csharp_preview_surface_probe.cs   # .NET 10 ; réseau requis
```

Elle porte un **contrôle négatif de provenance** : les cinq topologies doivent
être présentes, et **absentes** de l'assemblage stable — sans quoi un « présent »
ne dirait pas d'où il vient, et la distinction stable/preview est justement le
point mesuré. Résultat (2026-11-04) : les cinq topologies **sont** présentes
(`…Agents.Orchestration.dll` pour quatre, `…Agents.Magentic.dll` pour
`MagenticOrchestration`), et la reprise (`Checkpoint`), l'OTel (`OpenTelemetry`,
`Telemetry`) et la surface `Workflow` restent **AUCUN** type — en preview comme en
stable.

## Sonde d'API courante (Q17)

Sonde **sans appel LLM ni clé API** : elle mesure la **surface d'API** de chaque
moteur aux versions courantes, et la **forme de l'appel** (construction réelle d'un
client, sans requête). Chaque capacité porte un contrôle positif et un contrôle
négatif ; s'y ajoute un **contrôle négatif inter-moteurs** (les deux autres moteurs
doivent être non importables dans l'environnement mesuré), qui prouve qu'un
verdict « ABSENT » ne vient pas d'un environnement contaminé.

```bash
python current_api_probe.py --engine sk    # semantic-kernel 1.46.0
python current_api_probe.py --engine maf   # agent-framework-core 1.24.0 + orchestrations 1.4.1
python current_api_probe.py --engine adk   # google-adk 2.13.0
```

Le comptage de tokens y est mesuré au niveau du **champ** (pydantic
`model_fields`, dataclass `dataclasses.fields`, `__annotations__`, `dir()` en repli),
pas du symbole : une recherche par symbole seul rendrait « absent » à tort.

Ce que la sonde **ne** mesure pas : le comportement à l'exécution. Les pilotes
P1/P2/P3 restent la preuve comportementale, et ils datent de leurs versions de
septembre.

## Rejou aux versions courantes (tranche 5 de #34061, 2026-12-25)

Les versions ci-dessus sont celles de la série (Semantic Kernel 1.41.3, Google ADK
2.8.0). La tranche 5 de #34061 rejoue **les trois pilotes du comparatif** aux
**versions courantes** — Semantic Kernel **1.48.0** (publiée le 08/12/2026) et Google
ADK **2.17.1** — et **remeasure les faits d'API** sur **les deux versions** de chaque
moteur, pour distinguer une dérive d'API d'un fait qui était déjà faux.

Les environnements sont **dédiés** — et la borne `mcp` ne vient pas de Google ADK, qui ne demande `mcp` qu'**en option** (`mcp>=1.24,<3` dans ses extras `all`/`mcp`/`test`, mesuré sur `google-adk` 2.17.1 ; 2.8.0 portait `mcp>=1.24,<2`), mais de `litellm` (`mcp>=2.3.0,<3` dans ses extras `mcp`/`proxy`, mesuré sur `litellm` 1.109.0) et de `semantic-kernel` 1.48.0 (`mcp>=1.26.0,<2`) : ces deux bornes sont incompatibles, les deux moteurs **ne coexistent pas** dans un même env — et les environnements sont **hors du dépôt** :

```bash
python -m venv ~/venvs/pilotes-sk148
~/venvs/pilotes-sk148/Scripts/python.exe -m pip install "semantic-kernel==1.48.0" openai protobuf
python -m venv ~/venvs/pilotes-adk217
~/venvs/pilotes-adk217/Scripts/python.exe -m pip install "google-adk==2.17.1" openai litellm pydantic-settings
```

`protobuf` n'est pas optionnel : la pile d'agents de Semantic Kernel importe
`google.protobuf`, **dans les deux versions** — sans lui, T2 échoue sur
`ModuleNotFoundError: No module named 'google'`.

```bash
~/venvs/pilotes-sk148/Scripts/python.exe sk_process_pilot.py          # T1 — sans LLM
~/venvs/pilotes-sk148/Scripts/python.exe sk_agents_handoff_pilot.py   # T2 — service LLM réel
~/venvs/pilotes-adk217/Scripts/python.exe ../../../ML/OrchestrationAgents/eval-pilots/adk_handoff_pilot.py   # T3 — service LLM réel
```

### Sondes de faits d'API (sans appel LLM)

Deux sondes mesurent la **forme de l'API** — pas le comportement — et produisent un
stdout **rejouable** ; la version effective du moteur est **calculée au runtime**.

```bash
python sk_api_facts_probe.py                                            # F1..F8 — Semantic Kernel
python ../../../ML/OrchestrationAgents/eval-pilots/adk_api_facts_probe.py   # A1..A7 — Google ADK
```

## Traces committées

`traces/out-*.txt` sont les **stdout** des pilotes, telles quelles. Elles sont
committées pour qu'une affirmation `VÉRIFIÉ` du doc soit une propriété du dépôt et
non du poste de l'auteur.

Le **stderr n'est pas committé** : les avertissements Python y impriment des chemins
absolus (`C:\Users\…`, `…\site-packages\…`), et un fichier committé ne porte pas de
chemin machine. Cette séparation est faite **à la capture** (`> out-….txt 2> /dev/null`),
jamais par retrait de lignes après coup : une trace retouchée n'est plus une trace.
Le code de sortie de chaque pilote est reporté dans le doc ; un échec reste donc
visible sans le stderr.

Corollaire de cette règle : **l'en-tête d'une trace est écrit par la sonde
elle-même**, jamais ajouté à la main après la capture. Les quatre sondes Q17
(`current_api_probe.py`, `csharp_coverage_probe.cs`, `csharp_preview_surface_probe.cs`
et les pilotes antérieurs) impriment donc leur propre en-tête — moteur, date
**calculée au runtime**, versions épinglées — sur leur stdout. Une date figée
dans la source mentirait sur la datation d'une re-exécution ; un en-tête collé à
la main rendrait la trace « retouchée », donc invérifiable.

Les sondes C# neutralisent en outre l'avertissement d'analyseur **IL2026**
(`Assembly.LoadFrom` / `GetExportedTypes` marqués `RequiresUnreferencedCode`) :
il est sans objet — la sonde n'est ni trimée ni publiée, elle énumère les
assemblages déployés — et il porterait le **chemin local du fichier source**
dans la trace.

Une trace committée **n'est pas** un contrôle : le contrôle est le pilote, rejouable
par la commande ci-dessus. La trace est le témoin daté de ce qu'il a produit.

Deuxième piège de capture, mesuré sur P3 : le bandeau d'échec de `litellm` part sur
**stdout**, et il est **coloré**. Une trace qui le porte laisse des séquences ANSI dans
le fichier committé, et `gh pr diff` refuse alors de rendre le diff de la PR — le garde
de périmètre n'a plus rien à mesurer (`rc=2`, verdict `UNKNOWN`), donc un rouge qui
n'accuse aucun défaut de périmètre. Le pilote neutralise ces séquences **dans son
propre stdout** (`_StdoutSansAnsi`), la trace restant son stdout et non une version
filtrée à la capture ; et la capture force l'UTF-8, sans quoi les accents sortent dans
la page de code de la console :

```bash
PYTHONIOENCODING=utf-8 <venv-adk>/Scripts/python adk_distillation_pilot.py \
    > traces/out-P3-adk-distillation.txt 2> /dev/null
```
