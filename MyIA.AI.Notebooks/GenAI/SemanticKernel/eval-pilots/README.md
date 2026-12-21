# Évaluer une orchestration — Du choix du spécialiste à la décision finale

[← Semantic Kernel](../README.md) · [Étude comparative](../../../../docs/reference/agentic-engines-deep-eval.md) · [Traces des expériences](traces/)

Deux fois, un rédacteur passe la main à un critique, puis le critique à un arbitre. Le premier essai consomme cinq appels au modèle, le second trois. Dans les deux cas, l’arbitre accepte le texte. Qu’a-t-on reproduit ?

Vous pouvez retrouver cet écart dans [la trace du pilote P2](traces/out-P2-maf-distillation-vllm.txt). La liste des intervenants décrit le déroulement du travail. Le compteur d’appels renseigne sur les moyens engagés. Pour juger la fidélité du texte, il reste à relire le document de départ. C’est autour de ces trois observations que nous allons comparer Semantic Kernel (SK), Agent Framework (MAF) et Agent Development Kit (ADK).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première enquête**, suivez le [parcours](#parcours-principal--découverte) dans les sorties déjà enregistrées. Commencez par un cas dont vous pouvez prédire l’issue à la main.
- **Pour comparer les moteurs**, retrouvez [la même tâche de synthèse](#approfondissements--une-synthèse-à-trois-voix) et examinez ce qui change entre les essais.
- **Pour refaire les mesures**, choisissez [un environnement](#installation--séparer-les-expériences) et distinguez les appels réels de [l’inspection des interfaces](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

Le premier pilote reçoit deux textes. La règle de publication exige au moins trois mots. L’un des textes en compte six, l’autre se résume à « ok ». Ouvrez la trace T1 et repérez la première étape où leurs chemins divergent. Vous disposez maintenant d’un cas témoin pour étudier une décision confiée à un modèle.

| Question | Programme et sortie à rapprocher | Ce qu'on y apprend |
|---|---|---|
| Où se prend la décision ? | [T1 · Processus SK](sk_process_pilot.py) · [trace](traces/out-T1-process.txt) | Après le comptage, la revue déclenche la publication ou le rejet. Le pilote compare les traces et les états finaux de deux exécutions locales. |
| Qui reçoit la demande ? | [T2 · Transfert SK](sk_agents_handoff_pilot.py) · [trace](traces/out-T2-handoff.txt) | Une question technique et une demande de formation vont chacune deux fois au spécialiste attendu. La sonde de disponibilité entre dans les neuf appels comptabilisés. |
| Quel travail compte-t-on ? | [T3 · Transfert ADK](../../../ML/DataScienceWithAgents/07-Orchestration-d-Agents/eval-pilots/adk_handoff_pilot.py) · [trace](traces/out-T3-adk.txt) | Au transfert s’ajoute une chaîne d’analyse et de synthèse. Les dix appels sont comptés après coup. Comparer directement ce total aux neuf appels de T2 serait trompeur. |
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

Les versions du tableau sont celles des essais conservés. Une ligne correspond à un environnement à préparer séparément. Lancez le script voulu avec son interpréteur, par exemple `python sk_agents_handoff_pilot.py` pour T2.

| Expériences | Dépendances à repérer |
|---|---|
| T1, T2, T4 et P1 | `semantic-kernel` 1.41.3 |
| T5 | `agent-framework-core` 1.9.0 |
| T7, T8 et P2 | `agent-framework-core` 1.21.0 et `agent-framework-orchestrations` 1.3.1. Pour P2, `agent-framework-openai` 1.16.0. |
| T3 et P3 | `google-adk` 2.8.0, `openai`, `litellm` et `pydantic-settings`. Gardez les modules du parcours d’orchestration présents dans le dépôt. |

Les pilotes à modèle utilisent par défaut `gpt-4o-mini`. Avant tout appel, vérifiez le service destinataire et la source de la clé. Pour T2 à T5, T7 et T8, les scripts consultent `.secrets/master.env` à la racine du dépôt. En son absence, ils cherchent `OPENAI_API_KEY` dans l’environnement. Gardez ces valeurs hors des commandes partagées.

T2 et T4 fixent explicitement la température à zéro. Dans T5, le commentaire annonce cette condition, mais le script ne passe pas explicitement ce réglage au client. Distinguez les paramètres vérifiables des intentions du protocole. Même à température nulle, des tours et des décisions identiques peuvent s’accompagner de textes différents.

### Régler la comparaison P1, P2, P3

- **Destination et accès.** Vérifiez ensemble `PILOT_BASE_URL`, `PILOT_MODEL` et `PILOT_API_KEY`. Les trois scripts prennent d’abord la clé dédiée. À défaut, ils cherchent `OPENAI_API_KEY` dans `.secrets/master.env` à la racine du dépôt. Ils consultent la variable d’environnement générale si le fichier manque. Pour un autre service, fournissez toujours une clé dédiée à cette destination.
- **Entrée.** `PILOT_CHARGE` désigne le fichier à lire. Par défaut, les pilotes prennent l’extrait témoin. Après l’extraction ci-dessus, `export PILOT_CHARGE="$essai/charge.md"` sélectionne la copie dans ce terminal.
- **Génération.** `PILOT_MAX_TOKENS` vaut 400 par défaut et `PILOT_PROBE_TOKENS` vaut 16 pour les sondes. Déclarez une éventuelle graine avec `PILOT_SEED`. Un budget trop bas peut laisser un modèle de raisonnement sans texte final.

Exécutez `python sk_distillation_pilot.py`, `python maf_distillation_pilot.py` et `python adk_distillation_pilot.py`, chacun dans son environnement. Les scripts actuels terminent une mesure réussie par une ligne `MESURES:`. Comparez les appels, les tours, la décision et la latence. Pour les jetons, `n/d` signifie que la valeur manque. Ne lui attribuez pas la valeur zéro.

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

## Ressources — Tous niveaux

- L’[étude comparative](../../../../docs/reference/agentic-engines-deep-eval.md) rapproche les pilotes, leurs conditions d’exécution et leurs codes de sortie.
- Le [parcours Semantic Kernel](../README.md) introduit les agents et les processus employés dans ces expériences.
