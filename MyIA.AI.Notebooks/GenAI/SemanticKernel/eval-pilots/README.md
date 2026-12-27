# Évaluer une orchestration — Du choix du spécialiste à la décision finale

[← Semantic Kernel](../README.md) · [Étude comparative](../../../../docs/reference/agentic-engines-deep-eval.md) · [Traces des expériences](traces/)

Deux fois, un rédacteur passe la main à un critique, puis le critique à un arbitre. Le premier essai consomme cinq appels au modèle, le second trois. Dans les deux cas, l’arbitre accepte le texte. Qu’a-t-on reproduit ?

Vous pouvez retrouver cet écart dans [la trace du pilote P2](traces/out-P2-maf-distillation-vllm.txt). La liste des intervenants décrit le déroulement du travail. Le compteur d’appels renseigne sur les moyens engagés. Pour juger la fidélité du texte, il reste à relire le document de départ. C’est autour de ces trois observations que nous allons comparer Semantic Kernel (SK), Agent Framework (MAF) et Agent Development Kit (ADK).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première enquête**, suivez le [parcours](#parcours-principal--découverte) dans les sorties déjà enregistrées. Commencez par un cas dont vous pouvez prédire l’issue à la main.
- **Pour comparer les moteurs**, retrouvez [la même tâche de synthèse](#approfondissements--une-synthèse-à-trois-voix) et examinez ce qui change entre les essais.
- **Pour refaire les mesures**, choisissez [un environnement](#installation--séparer-les-expériences) et distinguez les appels réels de [l’inspection des interfaces](#pour-aller-plus-loin--recherche).
- **Pour rejouer une commande exacte**, la [référence](#référence--conditions-de-mesure-et-commandes) conserve les commandes, les variables et les règles de capture des traces.

## Parcours principal — Découverte

Le premier pilote reçoit deux textes. La règle de publication exige au moins trois mots. L’un des textes en compte six, l’autre se résume à « ok ». Ouvrez la trace T1 et repérez la première étape où leurs chemins divergent. Vous disposez maintenant d’un cas témoin pour étudier une décision confiée à un modèle.

| Question | Programme et sortie à rapprocher | Ce qu'on y apprend |
|---|---|---|
| Où se prend la décision ? | [T1 · Processus SK](sk_process_pilot.py) · [trace](traces/out-T1-process.txt) | Après le comptage, la revue déclenche la publication ou le rejet. Le pilote compare les traces et les états finaux de deux exécutions locales. |
| Qui reçoit la demande ? | [T2 · Transfert SK](sk_agents_handoff_pilot.py) · [trace](traces/out-T2-handoff.txt) | Une question technique et une demande de formation vont chacune deux fois au spécialiste attendu. La sonde de disponibilité entre dans les neuf appels comptabilisés. |
| Quel travail compte-t-on ? | [T3 · Transfert ADK](../../../ML/OrchestrationAgents/eval-pilots/adk_handoff_pilot.py) · [trace](traces/out-T3-adk.txt) | Au transfert s’ajoute une chaîne d’analyse et de synthèse. Les dix appels sont comptés après coup. Comparer directement ce total aux neuf appels de T2 serait trompeur. |
| Que signifie « stable » ? | [T4 · Modes SK](sk_orchestration_modes_pilot.py) · [trace](traces/out-T4-orchestration.txt) | Les modes séquentiel, concurrent, discussion de groupe et Magentic donnent respectivement 3, 3, 3 et 2 tours. Le transfert étudié dans T2 complète ces quatre modes. L’ordre concurrent ou les formulations peuvent varier. |
| Quand faut-il réviser ? | [T5 · Graphe MAF](maf_workflow_pilot.py) · [trace](traces/out-T5-maf.txt) | Les deux essais du graphe typé suivent le même circuit de cinq interventions. Le rédacteur et le critique échangent deux fois avant l’arbitrage. |
| Le spécialiste est-il choisi ou simplement présent ? | [T7 · Transfert MAF](maf_agents_handoff_pilot.py) · [trace](traces/out-T7-maf-agents.txt) et [T8 · Discussions MAF](maf_groupchat_magentic_pilot.py) · [trace](traces/out-T8-maf-groupchat-magentic.txt) | T7 vérifie la destination. T8 mesure le choix du prochain interlocuteur dans GroupChat et la participation du spécialiste dans Magentic. |

Dans T8, retrouvez les huit appels de GroupChat et les seize de Magentic. La sonde initiale porte le total à 25. Ce petit écart explique pourquoi il faut lire le compteur avec le code qui l’incrémente.

## Approfondissements — Une synthèse à trois voix

### Garder le texte de départ sous les yeux

Dans cette expérience, « distiller » consiste à condenser une section de cours en préservant les informations utiles. Un producteur rédige, un critique demande au besoin une révision, un arbitre signale ce qui reste à résoudre. Chaque pilote dispose de seize appels pour l’ensemble de la mesure. Chacun met en œuvre la parole à tour de rôle d’une façon différente.

| Pilote | Qui choisit la suite ? | Trace du texte court | Trace du texte long |
|---|---|---|---|
| [P1 · SK](sk_distillation_pilot.py) | Un gestionnaire de discussion personnalisé | [Premier passage](traces/out-P1-sk-distillation.txt) et [reprise](traces/out-P1-sk-distillation-reexec.txt) | [P1 sur ICT](traces/out-P1-sk-distillation-vllm.txt) |
| [P2 · MAF](maf_distillation_pilot.py) | Une fonction de sélection, avec une condition d’arrêt sur le groupe | [P2 sur SK](traces/out-P2-maf-distillation.txt) | [P2 sur ICT](traces/out-P2-maf-distillation-vllm.txt) |
| [P3 · ADK](adk_distillation_pilot.py) | Une boucle Python désigne chaque rôle dans une session partagée | [P3 sur SK](traces/out-P3-adk-distillation.txt) | [P3 sur ICT](traces/out-P3-adk-distillation-vllm.txt) |

L’[extrait témoin](distill_charge_fixture.md) reprend les cellules 0 à 8 de l’[introduction à Semantic Kernel](../SemanticKernel-01-Intro-Python.ipynb). La dernière est volontairement tronquée. Dans P3, le critique accepte la synthèse dès le premier tour. L’arbitre signale pourtant que le passage sur l’authentification est incomplet. Les deux avis portent sur des questions différentes. Peut-on encore améliorer le résumé ? Peut-on retrouver dans la source tout ce qu’il faudrait expliquer ?

### Reconnaître deux entrées différentes

La première trace P1 annonce 4 487 caractères et trois appels par essai. La reprise en annonce 4 859 et cinq appels. P2 et P3 indiquent aussi 4 859 caractères. Le nom du fichier est resté le même. Avant d’attribuer l’écart à une modification du moteur, vérifiez l’entrée exacte.

La [seconde charge](distill_charge_vraie.md) vient du [carnet ICT-14](../../../IIT/ICT-Series/ICT-14-FreeEnergySurprise-Python.ipynb). Les trois traces longues indiquent 18 916 caractères. Les essais utilisent un autre modèle, `qwen3.6-35b-a3b`, et un budget de génération porté à 3 000 jetons par appel. Les trois arbitres acceptent les textes dans les deux essais de chaque pilote. Avec aussi peu de répétitions, une différence de durée donne une piste à explorer.

Depuis ce dossier, mesurez la taille des textes tels que les lisent les pilotes.

```bash
python -c "from pathlib import Path; print([(p.name, len(p.read_text(encoding='utf-8'))) for p in sorted(Path('.').glob('distill_charge_*.md'))])"
```

Les fichiers fournis ici donnent **4 886 et 18 991 caractères**. Le résultat diffère des tailles enregistrées. Pour une nouvelle comparaison, conservez exactement les mêmes fichiers pendant les trois passages et notez leur révision. Une longueur identique ne garantit d’ailleurs pas une identité de contenu.

### Préparer une nouvelle charge

Le [constructeur](build_real_charge.py) reprend le texte et le code des cellules choisies. Il inclut au plus 2 000 caractères de sorties textuelles par cellule. Une figure ou la fin d’un long résultat peut donc manquer au lecteur chargé de résumer le cours.

```bash
carnet=../../../IIT/ICT-Series/ICT-14-FreeEnergySurprise-Python.ipynb
python build_real_charge.py --notebook "$carnet" --list
essai=$(mktemp -d)
python build_real_charge.py --notebook "$carnet" --from-cell 0 --to-cell 13 --out "$essai/charge.md"
```

L’option `--out` préserve le fichier de référence que la commande remplacerait par défaut. Relisez le nouvel extrait avant de le transmettre à un service. Vérifiez la plage inclusive, la révision indiquée et les sorties qui ont survécu à l’extraction.

## Installation — Séparer les expériences

### Commencer sans modèle

Depuis `eval-pilots/`, utilisez Python 3.11 dans un environnement virtuel dédié. Pour T1, installez `semantic-kernel==1.41.3` puis lancez `python sk_process_pilot.py`. Cherchez les huit étapes, les deux états terminaux et la comparaison des exécutions. Les autres pilotes comportementaux font des appels à un service et peuvent entraîner des frais.

### Choisir une ligne de versions

Les versions du tableau sont celles des essais conservés. Une exception : la trace longue de P3 annonce `google-adk` 2.13.0. Une ligne correspond à un environnement à préparer séparément. Lancez le script voulu avec son interpréteur, par exemple `python sk_agents_handoff_pilot.py` pour T2.

| Expériences | Dépendances à repérer |
|---|---|
| T1, T2, T4 et P1 | `semantic-kernel` 1.41.3 |
| T5 | `agent-framework-core` 1.9.0 |
| T7, T8 et P2 | `agent-framework-core` 1.21.0 et `agent-framework-orchestrations` 1.3.1. Pour P2, `agent-framework-openai` 1.16.0. |
| T3 et P3 | `google-adk` 2.8.0, `openai`, `litellm` et `pydantic-settings`. Gardez les modules du parcours d’orchestration présents dans le dépôt. |

T1, T2 et T3 ont aussi été rejoués avec Semantic Kernel 1.48.0 et Google ADK 2.17.1. Leurs sorties sont conservées à part ([T1](traces/out-T1-process-sk-1.48.0.txt), [T2](traces/out-T2-handoff-sk-1.48.0.txt), [T3](traces/out-T3-adk-2.17.1.txt)) et la [référence](#référence--conditions-de-mesure-et-commandes) en donne les commandes.

Les pilotes à modèle utilisent par défaut `gpt-4o-mini`. Avant tout appel, vérifiez le service destinataire et la source de la clé. Pour T2, T4, T5, T7 et T8, les scripts consultent `.secrets/master.env` à la racine du dépôt. En son absence, ils cherchent `OPENAI_API_KEY` dans l’environnement. T3 suit la même règle, mais depuis son dossier actuel il cherche le fichier un niveau au-dessus du dépôt (#34800) : donnez-lui la clé par la variable d’environnement. Gardez ces valeurs hors des commandes partagées.

T2 et T4 fixent explicitement la température à zéro. Dans T5, le commentaire annonce cette condition, mais le script ne passe pas explicitement ce réglage au client. Distinguez les paramètres vérifiables des intentions du protocole. Même à température nulle, des tours et des décisions identiques peuvent s’accompagner de textes différents.

### Régler la comparaison P1, P2, P3

- **Destination et accès.** Vérifiez ensemble `PILOT_BASE_URL`, `PILOT_MODEL` et `PILOT_API_KEY`. Les trois scripts prennent d’abord la clé dédiée. À défaut, ils cherchent `OPENAI_API_KEY` dans `.secrets/master.env` à la racine du dépôt. Ils consultent la variable d’environnement générale si le fichier manque. Pour un autre service, fournissez toujours une clé dédiée à cette destination.
- **Entrée.** `PILOT_CHARGE` désigne le fichier à lire. Par défaut, les pilotes prennent l’extrait témoin. Après l’extraction ci-dessus, `export PILOT_CHARGE="$essai/charge.md"` sélectionne la copie dans ce terminal.
- **Génération.** `PILOT_MAX_TOKENS` vaut 400 par défaut et `PILOT_PROBE_TOKENS` vaut 16 pour les sondes. Déclarez une éventuelle graine avec `PILOT_SEED`. Seul P1 transmet aujourd’hui `PILOT_PROBE_TOKENS` et `PILOT_SEED` à ses appels ; P2 et P3 les lisent sans s’en servir (#34800). Un budget trop bas peut laisser un modèle de raisonnement sans texte final.

Exécutez `python sk_distillation_pilot.py`, `python maf_distillation_pilot.py` et `python adk_distillation_pilot.py`, chacun dans son environnement. Les scripts actuels impriment une ligne `MESURES:` à la fin d’une mesure réussie, juste avant la ligne `PILOT OK`. Les trois traces du texte long la portent, les quatre traces du texte court non. Comparez les appels, les tours, la décision et la latence. Pour les jetons, `n/d` signifie que la valeur manque. Ne lui attribuez pas la valeur zéro.

## Pour aller plus loin — Recherche

### Une interface disponible suffit-elle ?

Les expériences Q17 examinent les interfaces sans clé ni requête au modèle. La [sonde Python](current_api_probe.py) inspecte les noms, les champs de classes et la construction de certains objets. Pour refaire ces observations, isolez chaque moteur des deux autres. Leur importabilité fait partie des contrôles.

| Commande | Environnement et résultat conservé |
|---|---|
| `python current_api_probe.py --engine sk` | [SK 1.46.0](traces/out-Q17-sk-api-1.46.0.txt) |
| `python current_api_probe.py --engine maf` | [MAF core 1.24.0, orchestrations 1.4.1 et connecteur 1.18.0](traces/out-Q17-maf-api-1.24.0.txt) |
| `python current_api_probe.py --engine adk` | [ADK 2.13.0 et genai 2.34.0](traces/out-Q17-adk-api-2.13.0.txt) |

Dans la trace SK, retrouvez `prompt_tokens` sur `CompletionUsage`, puis cherchez une mesure des jetons d’entrée dans une trace de distillation. Le type autorise le renseignement du champ. Seul un appel permet de voir ce que renvoie le service. Les versions ont aussi changé entre les deux expériences.

### Distinguer les assemblages C# chargés

Avec le SDK .NET 10 et NuGet pour la restauration, lancez les deux programmes mono-fichier dans des processus distincts. Un environnement limité au runtime ne peut pas les compiler.

```bash
dotnet run csharp_coverage_probe.cs
dotnet run csharp_preview_surface_probe.cs
```

La [sonde stable T6](csharp_coverage_probe.cs) inspecte SK Agents.Core 1.81.0 et MAF 1.27.0. Sa [trace](traces/out-Q17-csharp-coverage-1.27.0.txt) retrouve les cinq constructeurs MAF et ne trouve pas les cinq topologies SK recherchées dans les assemblages stables inspectés. La [sonde T9](csharp_preview_surface_probe.cs) ajoute Orchestration et Magentic 1.81.0-preview. Sa [trace](traces/out-Q17-csharp-preview-1.81.0.txt) situe quatre topologies dans le premier assemblage et la cinquième dans le second. Le contrôle négatif vérifie leur absence du socle stable.

Cette distinction permet de choisir les dépendances d’un futur essai. Pour comparer le comportement des orchestrations, il faudra encore les exécuter. Compter les noms courts de types fusionne même certains homonymes.

### Conserver un résultat interprétable

Les [traces](traces/) conservent la sortie standard des programmes. Gardez séparément les diagnostics et le code de sortie. Les erreurs peuvent contenir des chemins privés et les pilotes affichent leur destination. Préférez un nouveau fichier local en UTF-8. Le pilote P3 traite lui-même les séquences de couleur. Si une sortie contient des informations privées, écartez-la de la publication et corrigez la source de ces informations avant de refaire la capture.

## Référence — Conditions de mesure et commandes

Cette partie conserve les conditions exactes des mesures : commandes, versions,
variables et règles de capture. Les pilotes viennent du chantier #14499 (« ce que
chaque moteur offre *réellement* »). Chaque pilote est un fichier autonome, exécuté
firsthand ; la mesure et son analyse sont publiées dans
[`docs/reference/agentic-engines-deep-eval.md`](../../../../docs/reference/agentic-engines-deep-eval.md).

### Modèle épinglé, et pourquoi il ne se choisit pas à l'exécution

Les pilotes qui appellent un LLM utilisent **`gpt-4o-mini`, température 0**, déclaré
en **constante** (`MODEL`, `MODEL_ID`) — jamais choisi par une sonde qui bascule.

Raison : le protocole déterministe exige `temperature=0`, que la famille *reasoning*
(`gpt-5-mini`) refuse par un `400 unsupported_value`. Un repli automatique ferait
donc dépendre le **modèle effectif** d'un comportement d'API, et la comparaison
entre pilotes (« même modèle, même réglage, même scénario ») se casserait **sans
aucun signal** le jour où la sonde passerait. La sonde reste présente — elle atteste
que le service répond sur ce modèle — mais elle **échoue fort (exit 2)** au lieu de
basculer.

### Exécution des pilotes Python

Interpréteur `py -3.11` (semantic_kernel 1.41.3). La clé OpenAI est lue dans
`.secrets/master.env` — jamais affichée. Quand `master.env` est **absent** du poste,
les pilotes T2 et T3 **replient sur la variable d'environnement `OPENAI_API_KEY`**
(mesuré : `MASTER_ENV` introuvable → repli sur `os.getenv`), sans jamais l'afficher.
Depuis son déplacement dans `ML/OrchestrationAgents/eval-pilots/`, T3 cherche
`master.env` un niveau au-dessus du dépôt (#34800) : pour lui, la clé passe par la
variable d'environnement.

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

#### Re-pinning déclaré : endpoint, modèle et charge (tranche « charge réelle »)

Les trois pilotes P1/P2/P3 acceptent un re-pinning **déclaré** par variables
d'environnement. Ce n'est **pas** un repli automatique : la sonde échoue toujours
**fort** (exit 2) si le modèle ne répond pas, et le pilote **imprime l'endpoint et
le modèle effectifs** — la trace est auto-portante, donc rejouable.

| Variable | Rôle | Défaut |
| --- | --- | --- |
| `PILOT_BASE_URL` | endpoint OpenAI-compatible | `https://api.openai.com/v1` |
| `PILOT_MODEL` | modèle épinglé | `gpt-4o-mini` |
| `PILOT_API_KEY` | clé d'accès (endpoint local) | `.secrets/master.env` s'il existe, sinon `OPENAI_API_KEY` (env) |
| `PILOT_CHARGE` | charge distillée | `distill_charge_fixture.md` |
| `PILOT_MAX_TOKENS` | jetons max par appel | `400` |
| `PILOT_PROBE_TOKENS` | jetons max des sondes | `16` |
| `PILOT_SEED` | graine (fixée pour la mesure) | aucune |

Deux précisions lues dans le code (#34800). Sans `PILOT_API_KEY`, la variable
d'environnement `OPENAI_API_KEY` n'est consultée que si `.secrets/master.env` manque.
Et seul P1 transmet `PILOT_PROBE_TOKENS` et `PILOT_SEED` à ses appels : P2 et P3 les
lisent sans s'en servir.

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

Les trois pilotes émettent en fin d'exécution un bloc **`MESURES:`** de mêmes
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

### Sonde C# (T6)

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

### Sonde C# — surface preview (T9)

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

### Sonde d'API courante (Q17)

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

### Rejou aux versions courantes (tranche 5 de #34061, 2026-12-25)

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

#### Sondes de faits d'API (sans appel LLM)

Deux sondes mesurent la **forme de l'API** — pas le comportement — et produisent un
stdout **rejouable** ; la version effective du moteur est **calculée au runtime**.

```bash
python sk_api_facts_probe.py                                            # F1..F8 — Semantic Kernel
python ../../../ML/OrchestrationAgents/eval-pilots/adk_api_facts_probe.py   # A1..A7 — Google ADK
```

### Traces committées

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

## Ressources — Tous niveaux

- L’[étude comparative](../../../../docs/reference/agentic-engines-deep-eval.md) rapproche les pilotes, leurs conditions d’exécution et leurs codes de sortie.
- Le [parcours Semantic Kernel](../README.md) introduit les agents et les processus employés dans ces expériences.
