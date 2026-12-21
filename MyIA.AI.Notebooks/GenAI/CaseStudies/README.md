# CaseStudies - Projets étudiants en IA Générative

<!-- CATALOG-STATUS
series: GenAI-CaseStudies
pedagogical_count: 8
breakdown: CaseStudies=8
maturity: BETA=5, ALPHA=3
-->

[← GenAI](../README.md)

> ### Clarification : cran `GenAI/CaseStudies/` vs `MyIA.AI.Notebooks/CaseStudies/`
>
> Le dépôt porte **deux** répertoires nommés `CaseStudies/` à deux crans :
>
> | Chemin | Périmètre | Owner | Lien |
> |---|---|---|---|
> | `MyIA.AI.Notebooks/GenAI/CaseStudies/` (le présent) | 4 cas GenAI **agentiques** : Barbie-Schreck, Fort-Boyard, Medical-Chatbot, Recipe-Maker | po-2023 | ce README |
> | `MyIA.AI.Notebooks/CaseStudies/` (top-level) | 3 cas **interdisciplinaires** fin de cycle M1/M2 : Diagnostic-Medical-Python (Z3), Planification-Oncologie-Python (recherche + génétique), Reseau-Electrique-Intelligent (OR-Tools + KG) | po-2025 | [CaseStudies/README.md](../../CaseStudies/README.md) |
>
> Les deux séries sont **complémentaires** : les cas GenAI montrent l'**orchestration d'un seul paradigme** (LLM + tools), les cas interdisciplinaires montrent la **composition de plusieurs paradigmes IA** (CSP + A* + génétique + OR-Tools + KG + bayésien). Voir [#13581](https://github.com/jsboige/CoursIA/issues/13581) pour le contexte de la clarification (issue #13581 AC7).

### Clarification du cran GenAI/CaseStudies vs MyIA.AI.Notebooks/CaseStudies
> **Heuristique de navigation** : si le notebook commence par `import openai` → `GenAI/CaseStudies/` ; si le notebook combine `z3-solver`, `ortools`, `rdflib`, `pyro-ppl` → top-level `CaseStudies/`.

Quatre projets complets, bout en bout, illustrent la diversité des applications de l'IA générative : un duel verbal multi-agent avec génération d'images, un générateur de recettes orchestré par agents, un chatbot médical multi-agent avec plugins, et une simulation multi-agents inspirée de Fort Boyard. Chaque projet combine appel à un LLM (OpenAI) avec une architecture agentique (Semantic Kernel ou API directe), et inclut des exercices pour étendre le système.

Ces notebooks sont le point d'entrée idéal pour découvrir les capacités de l'IA générative avant d'approfondir dans les séries thématiques ([Texte](../Texte/README.md), [SemanticKernel](../SemanticKernel/README.md), [Image](../Image/README.md)).

## Comment lire ce README — qu’est-ce qui permet d’arrêter le dialogue ?

Dans ces projets étudiants, plusieurs agents produisent ensemble un résultat. Le choix du projet dépend de ce que vous voulez observer quand l’échange s’achève. Conservez la dernière réponse et la trace des décisions qui l’ont rendue possible.

| Projet | Ce qu’on y apprend | Où regarder dans la sortie |
|---|---|---|
| [Dialogue entre personnages](Barbie-Schreck/CaseStudy-01-barbie-schreck-Python.ipynb) | Faire tenir un rôle sur plusieurs tours et définir une condition de capitulation. | Distinguez le critère annoncé de l’arrêt observé. La limite de tours est atteinte sans détection du mot de capitulation. |
| [Livre de recettes](Recipe-Maker/CaseStudy-02-receipe_maker-Python.ipynb) | Passer d’une conversation à un document que l’on peut relire hors du système. | Comparez le texte demandé à celui que l’on extrait du PDF enregistré. |
| [Consultation fictive](Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb) | Examiner la cohérence d’une décision déléguée à une fonction. | Comparez les réponses obtenues lorsque seule la graphie d’une même information varie. |
| [Fort Boyard](Fort-Boyard/CaseStudy-04-fort-boyard-Python.ipynb) | Définir les issues d’une partie et garder un état au fil des tentatives. | Reconstituez le score de 70 sur 100 à partir des trois essais de la partie conservée. |

## Généalogie et provenance

Les quatre cas de cette série sont **adaptés de productions étudiantes de l'EPF**
(École Polytechnique Féminine, session partenaire), universalisées en mai 2026 par le
refactor de migration [#890](https://github.com/jsboige/CoursIA/pull/890) (design
[#888](https://github.com/jsboige/CoursIA/pull/888)) — voir le design archivé
[`docs/archive/epf-universalisation-design.md`](../../../docs/archive/epf-universalisation-design.md).
L'intention du refactor était de **préserver l'attribution des auteurs** ; elle est
restituée ici, chaque groupe étant renseigné par ce design.

| Cas | Production EPF d'origine |
|---|---|
| [Barbie-Schreck](Barbie-Schreck/README.md) | **Carole & Cléo** |
| [Recipe-Maker](Recipe-Maker/README.md) | **Dorian & Bastien** (cuisine) |
| [Medical-Chatbot](Medical-Chatbot/README.md) | **Louise et Jeanne Céline** |
| [Fort-Boyard](Fort-Boyard/README.md) | production EPF — groupe non préservé par le refactor |

> **Garde-fou d'attribution** : seuls les groupes effectivement enregistrés par le refactor
> #890 sont nommés. Le groupe du cas Fort-Boyard n'apparaît dans aucun sous-répertoire
> auteur d'origine (`GenAI/EPF/fort-boyard-python.ipynb` était à la racine, sans
> sous-dossier de groupe) ; il n'est donc pas réattribué nominativement. Les sorties
> brutes étudiantes (`*_output.ipynb`) sont archivées hors-ligne par l'enseignant et ne
> font pas partie des livrables du dépôt.

## Pourquoi ces projets

Les séries thématiques de GenAI démontent chaque composant ; ces quatre projets montrent les composants remontés. Adaptés de réalisations étudiantes, ils ont la taille exacte d'un bon projet de fin de module : assez complets pour exiger une vraie architecture — des rôles, une orchestration, des conditions d'arrêt —, assez courts pour être lus en entier. Lire un système complet apprend ce qu'aucun tutoriel ne montre : où placer la logique métier, comment empêcher deux agents de tourner en rond, quand arrêter une conversation. C'est aussi ce qui en fait de bons sujets d'extension, chaque projet se concluant par trois exercices qui ajoutent une contrainte, un agent ou une stratégie.

## Les quatre projets

**[Fort-Boyard](Fort-Boyard/README.md)** est le meilleur point de départ : un Père Fouras qui fait deviner un mot secret à un personnage célèbre, orchestré par deux `ChatCompletionAgent` dans un `AgentGroupChat` de Semantic Kernel. C'est l'occasion de comprendre les stratégies de terminaison : comment décider qu'un dialogue entre deux agents est terminé (mot trouvé, ou borne d'itérations).

**[Barbie-Schreck](Barbie-Schreck/README.md)** est le plus visuel : deux personnages que tout oppose sont forcés de débattre sous contraintes, pendant que ComfyUI illustre la joute. Sous le jeu, la mécanique est sérieuse : c'est un vrai dialogue multi-agent Semantic Kernel, avec ses prompts système rivaux et l'intégration image-dans-conversation.

**[Recipe-Maker](Recipe-Maker/README.md)** fait collaborer plusieurs agents pour produire une recette personnalisée et l'exporter en PDF. Son intérêt est la chaîne complète : de la conversation entre agents jusqu'au livrable final, en passant par la division du travail entre rôles.

**[Medical-Chatbot](Medical-Chatbot/README.md)** est le plus proche d'un système de production : ses plugins de vérification, de journalisation et de terminaison par limite d'échanges montrent comment on encadre un LLM dans un domaine sensible. La leçon dépasse le cas médical — la valeur n'est pas dans la réponse du modèle, mais dans les garde-fous qui l'entourent.

## Objectifs d'apprentissage

À l'issue de ces projets, vous serez capable de :

1. **Orchestrer** des agents conversationnels multi-rôle avec Semantic Kernel ou l'API OpenAI
2. **Intégrer** la génération d’images (ComfyUI) dans un dialogue automatisé
3. **Concevoir** des stratégies de terminaison et des plugins spécialisés pour des agents
4. **Étendre** un projet existant en ajoutant des contraintes, des agents ou des fonctionnalités (exercices inclus)

## Projets

| # | Projet | Notebook | Technologies | Contenu |
|---|--------|----------|-------------|---------|
| 1 | [Barbie-Schreck](Barbie-Schreck/README.md) | [CaseStudy-01-barbie-schreck-Python.ipynb](Barbie-Schreck/CaseStudy-01-barbie-schreck-Python.ipynb) | Semantic Kernel, OpenAI pour le dialogue, ComfyUI (Qwen-Image 2.1) pour les illustrations | Duel verbal contraint entre Barbie et l'Âne de Shrek avec génération d'images |
| 2 | [Recipe-Maker](Recipe-Maker/README.md) | [CaseStudy-02-receipe_maker-Python.ipynb](Recipe-Maker/CaseStudy-02-receipe_maker-Python.ipynb) | Semantic Kernel, OpenAI, PDF | Collaboration multi-agents pour générer une recette personnalisée avec export PDF |
| 3 | [Medical-Chatbot](Medical-Chatbot/README.md) | [CaseStudy-03-medical_chatbot-Python.ipynb](Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb) | Semantic Kernel, OpenAI, plugins | Chatbot médical avec plugins de vérification, logging et terminaison par limite d'échanges |
| 4 | [Fort-Boyard](Fort-Boyard/README.md) | [CaseStudy-04-fort-boyard-Python.ipynb](Fort-Boyard/CaseStudy-04-fort-boyard-Python.ipynb) | Semantic Kernel, OpenAI | Jeu de devinettes entre le Père Fouras et un candidat, avec stratégies de terminaison |

Chaque projet contient 3 exercices permettant d'étendre le système (ajout de contraintes, nouveaux agents, stratégies de terminaison personnalisées).

## Approfondissements — quelle partie du projet faut-il tester séparément ?

Le PDF de recettes peut s’ouvrir et contenir le texte prévu sans que la composition du repas ait été validée. Dans la consultation fictive, deux graphies d’une même allergie conduisent à des décisions contradictoires. C’est précisément le genre de divergence qu’un échange fluide peut masquer. Cet exemple sert à étudier les limites de la validation des entrées, sans usage clinique.

Pour votre projet, isolez une fonction qui peut être appelée avec des données fictives et une sortie attendue. Testez-la seule. Dans la trace de l’agent, recherchez ensuite si elle a été appelée avec les bons arguments et si son résultat est restitué fidèlement. Le [cours Semantic Kernel](../SemanticKernel/README.md) permet d’instrumenter ces trois étapes.

## Prérequis & environnement

| Besoin | Détail |
|--------|--------|
| Python | 3.10+ |
| `openai` | Requis pour les 4 projets |
| `semantic-kernel` | Requis pour les 4 projets |
| Clé API | `OPENAI_API_KEY` dans `GenAI/.env` (voir [00-GenAI-Environment](../00-GenAI-Environment/README.md)) |
| `reportlab`, `pypdf` | Recipe-Maker uniquement (génération et relecture du PDF) |

## FAQ

### Quelle clé API est requise ?

Les 4 projets nécessitent `OPENAI_API_KEY` et utilisent Semantic Kernel pour l'orchestration agentique. Configurer les clés dans `GenAI/.env` (voir [00-GenAI-Environment](../00-GenAI-Environment/README.md)).

### Peut-on exécuter Medical-Chatbot sans Semantic Kernel ?

Medical-Chatbot utilise Semantic Kernel pour faire dialoguer trois `ChatCompletionAgent` dans un `AgentGroupChat`, et expose les fonctions médicales par des plugins `@kernel_function`. Pour le faire sans SK, remplacer la boucle `chat.invoke()` de l'`AgentGroupChat` par des appels directs `openai.chat.completions.create()` qui font alterner les trois rôles, et appeler directement les fonctions des plugins -- la logique métier reste la même, seule la couche d'orchestration change.

### Quelle différence avec les autres séries GenAI ?

CaseStudies rassemble des projets complets et autonomes, adaptés de réalisations étudiantes. Les séries thématiques approfondissent chaque composant : [Texte](../Texte/README.md) pour les techniques NLP avancées, [SemanticKernel](../SemanticKernel/README.md) pour le SDK d'orchestration, [Image](../Image/README.md) pour la génération et l'édition d'images.
