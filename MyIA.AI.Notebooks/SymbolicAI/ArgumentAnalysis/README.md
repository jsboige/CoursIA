# Argumentation — de l'analyse du texte à la vérification formelle

<!-- CATALOG-STATUS
series: SymbolicAI-ArgumentAnalysis
pedagogical_count: 58
breakdown: ArgumentAnalysis=58
maturity: BETA=58
-->

[← SmartContracts](../SmartContracts/README.md) | [↑ SymbolicAI](../README.md) | [SymbolicLearning →](../SymbolicLearning/README.md)

Cette série apprend à lire un texte argumentatif avec des outils : décomposer un argument, repérer des sophismes, représenter les attaques entre arguments, et assembler une analyse où un modèle de langage propose ce que des outils symboliques peuvent ensuite vérifier. Le dossier s'appelle `ArgumentAnalysis/` ; les carnets, eux, s'appellent Argumentation.

La série pose une question concrète : peut-on construire un pipeline qui prend un texte argumentatif et en restitue une carte logique formelle, validée par un solveur, avec détection systématique des sophismes connus ? La réponse assemble trois compétences distinctes — un modèle de langage pour extraire le tissu argumentatif informel (prémisses, conclusions, transitions), un solveur logique (TweetyProject, Java via JPype) pour vérifier la cohérence des formalisations obtenues, et une couche d'orchestration (Semantic Kernel) qui en fait un pipeline reproductible. Le travail pédagogique consiste à maîtriser chacune de ces briques et leur composition : où s'arrête le modèle, où commence le vérificateur formel, comment une boucle informel/formel converge vers un verdict. En chemin, la série pose aussi les fondations classiques de l'argumentation computationnelle : modèle de Toulmin, schémas de Walton, argumentation abstraite de Dung et ses extensions, dialogues protocolisés, raisonnement non monotone.

**À qui elle s'adresse.** Enseignants en pensée critique, équipes éditoriales construisant des outils de fact-checking, étudiants en philosophie computationnelle ou en linguistique formelle, ingénieurs explorant les architectures hybrides modèle + solveur. La maîtrise préalable supposée est modérée : Python intermédiaire, intuition de la logique propositionnelle, familiarité minimale avec les modèles de langage. Les jumeaux demandent la pratique de C# ou de Rust ; les appels à un modèle et la vérification Java ont des prérequis précisés dans [Installation](#installation--pratique-tous-niveaux).

**Ce que la série fait acquérir.** À l'issue du parcours, on sait :

1. **extraire le tissu argumentatif** d'un texte (prémisses, conclusions, transitions) avec un agent fondé sur un modèle de langage ;
2. **formaliser des arguments** en logique propositionnelle et vérifier leur cohérence avec un solveur SAT (TweetyProject) ;
3. **détecter de façon systématique les sophismes courants** : homme de paille, faux dilemme, attaque *ad hominem*, appel à l'autorité ;
4. **orchestrer un pipeline multi-agents** qui enchaîne extraction informelle, formalisation et validation formelle ;
5. **comparer l'approche « modèle seul » à l'approche hybride** modèle + solveur, et situer les limites de chaque couche.

**Domaines d'application.**

- **Modération de discussions en ligne** : repérer les sophismes récurrents (homme de paille, faux dilemmes, glissement, attaque *ad hominem*) dans de longs fils de commentaires, avec un rapport agrégé.
- **Fact-checking et journalisme assisté** : décomposer un éditorial en prémisses et conclusions, marquer les transitions logiquement faibles, produire une formalisation inspectable plutôt qu'un jugement opaque.
- **Éducation à la pensée critique** : fabriquer des exercices à partir de textes réels, l'enseignant validant la décomposition.
- **Audit de contenus générés** : vérifier la cohérence interne de réponses longues sur des sujets sensibles ; un texte peut être plausible et contradictoire.
- **Recherche en argumentation structurée** : terrain d'exploration des cadres de Dung, des valeurs, du classement et des frameworks structurés, accessibles via Tweety.

Deux limites doivent être sues d'entrée : un détecteur signale des passages à examiner, il ne remplace ni la vérification des faits ni le jugement d'un lecteur ; un solveur établit des propriétés des formules qu'on lui donne, pas la fidélité de leur traduction depuis le texte.

## Comment lire ce README — découverte

Ce README suit le principe des parcours à plusieurs vitesses du dépôt : [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture).

- **Vous découvrez le sujet** : lisez le [parcours principal](#parcours-principal--découverte-puis-licence), dans l'ordre des numéros nus.
- **Vous voulez creuser un palier** : ouvrez sa section dans [Approfondissements](#approfondissements--approfondissement) ; les lettres prolongent un numéro, elles ne sont ni des jumeaux ni une autre version du carnet principal.
- **Vous cherchez la recherche en cours** : voyez les [parcours spécialisés](#sous-séries--approfondissement-puis-recherche) et [Pour aller plus loin](#pour-aller-plus-loin--recherche).

## Parcours principal — découverte, puis licence

Une ligne par numéro nu. Les jumeaux Python, C# et Rust d'un même numéro partagent la ligne et se lisent indépendamment ; les lettres du palier n'apparaissent que comme liens courts dans la dernière colonne. L'ordre des numéros est un ordre de lecture, pas une chaîne d'exécution obligatoire : 01, 03 et 04 sont des fondations autonomes, le fil du pipeline passe par 00, 02, 05, 07 et 08, et 06 suppose 05 pour la logique et 08 pour l'état partagé.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 00 | [Configuration de Tweety](Argumentation-00-Setup-Tweety-Python.ipynb) | Vérifier Python, la passerelle JPype, la JVM et les JAR de Tweety, puis résoudre un modus ponens avec le vrai solveur ; si la JVM manque, le carnet échoue bruyamment plutôt que de simuler un verdict | Découverte | — |
| 01 | Modèle de Toulmin : [Python](Argumentation-01-Toulmin-Model-Python.ipynb) · [C#](Argumentation-01-Toulmin-Model-CSharp.ipynb) · [Rust](Argumentation-01-Toulmin-Model-Rust.ipynb) | Déployer un argument en six pièces (prétention, données, garantie, appui, modalisateur, réfutation), auditer sa complétude, traduire les réfutations en attaques de Dung et trouver l'arbitre qui fait basculer le verdict | Découverte | [01b](Argumentation-01b-Schemes-Walton-Python.ipynb) |
| 02 | [Détection des sophismes](Argumentation-02-Fallacies-Detection-Python.ipynb) | Charger la taxonomie Argumentum et sa sœur des vertus, descendre dans l'arbre des familles, détecter les passages fallacieux par mots-clés de façon déterministe, puis comparer à l'entonnoir agentique où un modèle navigue dans la taxonomie et laisse une trace ; après 00 pour l'environnement | Découverte | [02b](Argumentation-02b-Argumentum-Cards-Python.ipynb) |
| 03 | Sémantiques de Dung : [Python](Argumentation-03-Dung-AF-Semantics-Python.ipynb) · [C#](Argumentation-03-Dung-AF-Semantics-CSharp.ipynb) · [Rust](Argumentation-03-Dung-AF-Semantics-Rust.ipynb) | Reconstruire en Python pur le cadre d'argumentation abstrait et ses sémantiques grounded, preferred et stable sur un cas où elles divergent, réparer l'absence d'extension stable par les semi-stables et l'idéale, et relire l'appel au solveur de Tweety fait en 05 | Découverte | [03b](Argumentation-03b-Value-Based-AF-Python.ipynb) · [03c](Argumentation-03c-Ranking-Semantics-Python.ipynb) · [03d](Argumentation-03d-ADF-Semantiques-Python.ipynb) |
| 04 | Dialogues protocolisés : [Python](Argumentation-04-Dialogues-Protocolises-Python.ipynb) · [C#](Argumentation-04-Dialogues-Protocolises-CSharp.ipynb) | Lire les protocoles inquiry et persuasion de Walton et Krabbe comme des machines à états sur neuf actes de parole ; confronter les verdicts du moteur à une fixture partagée et mesurer ses propriétés (traces, terminaison, légalité) | Licence | [04b](Argumentation-04b-Knowledge-Base-Python.ipynb) |
| 05 | [Vérification formelle](Argumentation-05-Formal-Verification-Python.ipynb) | Démarrer la JVM Tweety et interroger le vrai raisonneur en logique propositionnelle, du premier ordre (signature déclarée) et modale ; faire proposer les formules par un modèle et laisser le seul solveur décider ; calculer l'extension grounded d'un cadre de Dung | Licence | [05b](Argumentation-05b-Multi-Backend-Routing-Python.ipynb) · [05c](Argumentation-05c-Formal-Richness-Matrix-Python.ipynb) |
| 06 | JTMS : [Python](Argumentation-06-JTMS-Python.ipynb) · [C#](Argumentation-06-JTMS-CSharp.ipynb) | Construire un moteur de maintien de vérité : justifications, étiquettes IN et OUT, rétractation en cascade et détection des boucles impaires ; appliquer la trace à un appel à l'autorité et propager la rétractation d'un sophisme | Licence | [06b](Argumentation-06b-ATMS-Conflits-Python.ipynb) · [06c](Argumentation-06c-Revision-Croyances-Python.ipynb) · [06d](Argumentation-06d-Complaisance-Auditee-Python.ipynb) |
| 07 | [Orchestration](Argumentation-07-Orchestration-Python.ipynb) | Composer les briques précédentes en pipeline déterministe (tri topologique) et en orchestrateur conversationnel dirigé par l'état, puis comparer les deux paradigmes ; après 02 | Licence | [07b](Argumentation-07b-Communication-Channels-Python.ipynb) · [07c](Argumentation-07c-Orchestration-Modes-Python.ipynb) |
| 08 | [Capstone d'intégration](Argumentation-08-Capstone-Python.ipynb) | Comparer une baseline où le modèle répond seul au pipeline complet sur un même texte : lectures à déclencheurs disjoints, verdicts convergents et value-gates qui vérifient que la synthèse cite les artefacts sur lesquels elle s'appuie ; après 02 et 07 | Licence | [08b](Argumentation-08b-Executor-Python.ipynb) · [08c](Argumentation-08c-UI-Configuration-Python.ipynb) · [08d](Argumentation-08d-Restitution-3-Actes-Python.ipynb) · [08e](Argumentation-08e-Argument-Profile-Python.ipynb) · [08f](Argumentation-08f-Synthese-Multidimensionnelle-Python.ipynb) |
| 09 | [Garde-fous AI Shield](Argumentation-09-Guardrails-AI-Shield-Python.ipynb) | Distinguer les couches d'un garde-fou (heuristique, filtre de sortie, validation par modèle) ; choisir explicitement entre fail-open et fail-closed quand la validation échoue, et ne jamais confondre « aucune menace » avec « pas analysé » | Licence | — |
| 10 | [Export privé](Argumentation-10-Privacy-Export-Python.ipynb) | Opacifier les identifiants, assainir un état avant export et ne conserver que des motifs agrégés ; mesurer ce que la protection garantit et ce qu'elle ne garantit pas | Recherche | — |
| 11 | [Débat et sécurité](Argumentation-11-Debate-Protocol-Safety-Python.ipynb) | Rejouer le protocole de débat (juge faible, deux agents) en révélation par pixels avec un juge neuronal sur MNIST ; mesurer les modes de défaillance (collusion, *mind-hack*) et lire le taux obtenu pour ce qu'il vaut | Recherche | — |

Les carnets 09, 10 et 11 n'ont aucun prérequis de contenu et s'exécutent hors ligne ; les détails d'exécution de chaque carnet sont dans [Installation](#installation--pratique-tous-niveaux).

```text
00 ──→ 02 ──→ 05 ──→ 07 ──→ 08
                 │            │
                 └────→ 06 ←──┘

03 : racine indépendante, qui éclaire 05 ; ses prolongements lettrés et le travail ASPIC+ s'y rattachent
01, 04 : racines autonomes, complétées par leurs approfondissements
09, 10, 11 : aucun prérequis de contenu
```

## Approfondissements — approfondissement

Chaque lettre ajoute une dimension à son numéro porteur et suppose en plus ce que le parcours principal suppose déjà. Les jumeaux C# et Rust d'une lettre figurent sur sa ligne : ils réécrivent le même moteur dans un autre langage et ne sont pas un approfondissement supplémentaire.

### Autour de 01 — argumentation informelle

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 01b | Schémas de Walton : [Python](Argumentation-01b-Schemes-Walton-Python.ipynb) · [C#](Argumentation-01b-Schemes-Walton-CSharp.ipynb) | Reconnaître les formes stéréotypées d'argument (autorité, analogie, cause à effet) par un classifieur lexical déterministe, les départager dans un ordre canonique et utiliser leurs questions critiques ; une absence de correspondance reste un résultat honnête, jamais une étiquette fabriquée. Le jumeau C# réimplante le moteur et atteste les mêmes valeurs par des assertions exécutables | Modèle de Toulmin du 01 ; le module `argumentation_schemes.py` côté Python | Approfondissement |

### Autour de 02 — taxonomie et cartes

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 02b | Cartes Argumentum : [Python](Argumentation-02b-Argumentum-Cards-Python.ipynb) · [C#](Argumentation-02b-Argumentum-Cards-CSharp.ipynb) | Produire le deck imprimable du jeu Argumentum : chaque carte dérive mécaniquement d'une ligne de la taxonomie (nom, famille, description, exemple, liens transverses) et sert d'unité pédagogique et de référence pour entraîner un détecteur | Taxonomie chargée en 02 ; Matplotlib pour le rendu Python | Approfondissement |

### Autour de 03 — argumentation abstraite

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 03b | Argumentation fondée sur les valeurs : [Python](Argumentation-03b-Value-Based-AF-Python.ipynb) · [C#](Argumentation-03b-Value-Based-AF-CSharp.ipynb) · [Rust](Argumentation-03b-Value-Based-AF-Rust.ipynb) | Enrichir Dung avec les valeurs de Bench-Capon et des audiences qui les ordonnent : une attaque réussit selon les valeurs en jeu, et un même graphe conduit à des conclusions différentes selon l'audience ; balayer les audiences et cartographier les conclusions | Cadre de Dung du 03 ; notions de préférence pour le lien avec le choix social | Approfondissement |
| 03c | Sémantiques de classement : [Python](Argumentation-03c-Ranking-Semantics-Python.ipynb) · [C#](Argumentation-03c-Ranking-Semantics-CSharp.ipynb) · [Rust](Argumentation-03c-Ranking-Semantics-Rust.ipynb) | Remplacer le verdict tout-ou-rien par une force numérique : h-Categoriser comme point fixe d'acceptabilité, sémantique du fardeau, convergence sur les cas cycliques, et départage des arguments que Dung laisse au même statut | Cadre de Dung du 03 ; bibliothèque standard uniquement | Approfondissement |
| 03d | [Conditions d'acceptation (ADF)](Argumentation-03d-ADF-Semantiques-Python.ipynb) | Remplacer l'attaque binaire par une condition d'acceptation booléenne par argument et obtenir des interprétations à trois valeurs (accepté, refusé, indécis), en interrogeant le solveur de Tweety via `argumentation_lib` plutôt qu'en réimplémentant la sémantique | Cadre de Dung du 03 ; runtime Tweety (JVM, JPype, module ADF) vérifié en 00 | Approfondissement |

### Autour de 04 — dialogue et mémoire

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 04b | Base de connaissances : [Python](Argumentation-04b-Knowledge-Base-Python.ipynb) · [C#](Argumentation-04b-Knowledge-Base-CSharp.ipynb) | Conserver la mémoire d'un débat (propositions, arguments, conflits), peupler transitivement les propositions et requêter support et attaque ; mesurer aussi ce que cette mémoire ne fait pas — elle ne transforme pas une contradiction en inférence arbitraire | Actes et dialogues du 04 ; le module `knowledge_base.py` | Approfondissement |

### Autour de 05 — choisir et évaluer un solveur

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 05b | [Routage multi-backend](Argumentation-05b-Multi-Backend-Routing-Python.ipynb) | Router logique propositionnelle, modale, Dung et premier ordre vers les bons solveurs avec une sentinelle « décider ou échouer bruyamment » ; réfutation et recherche de modèle comme capacités complémentaires, et une jambe SAT sans JVM | Vérification formelle du 05 ; runtime Tweety, PySAT ; prouveurs externes (EProver, Mace4) selon les cas, dont l'absence est signalée | Approfondissement |
| 05c | Matrice de richesse formelle : [Python](Argumentation-05c-Formal-Richness-Matrix-Python.ipynb) · [C#](Argumentation-05c-Formal-Richness-Matrix-CSharp.ipynb) · [Rust](Argumentation-05c-Formal-Richness-Matrix-Rust.ipynb) | Distinguer ce qu'un solveur décide réellement de ce que son simple branchement suggère : quatre classes de verdict (substantiel, honnêtement absent, indisponible, théâtre), sentinelle `fabricated_true`, matrice capacité × corpus et réparation | Notion de capacité d'un solveur, introduite en 05 ; aucune dépendance externe | Approfondissement |

### Autour de 06 — croyances et conflits

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 06b | ATMS et conflits : [Python](Argumentation-06b-ATMS-Conflits-Python.ipynb) · [C#](Argumentation-06b-ATMS-Conflits-CSharp.ipynb) | Représenter une croyance par les environnements d'hypothèses qui la dérivent, observer une invalidation qui retranche sans recalcul, bloquer une justification par sous-ensemble, puis comparer les stratégies de résolution de conflits entre agents | Justifications et cascade de rétractation du 06 ; bibliothèque standard, ni modèle ni JVM ; le jumeau C# appelle les modules Python via Python.NET | Approfondissement |
| 06c | [Révision de croyances AGM](Argumentation-06c-Revision-Croyances-Python.ipynb) | Passer du booléen du JTMS à l'ensemble de croyances : contraction de noyau (ce que « cesser de croire » emporte), expansion et révision de Levi ; lire la frontière syntaxique réelle du parseur propositionnel et les écarts du portage | 05 pour Tweety, 06 pour le raisonnement non monotone ; runtime Tweety et JPype, ni clé ni modèle | Approfondissement |
| 06d | [Complaisance auditée](Argumentation-06d-Complaisance-Auditee-Python.ipynb) | Encoder des cas de décision bornés dans un JTMS, qui donne la réponse attendue par construction, puis mesurer si un modèle servi change de réponse pour une bonne raison (fait nouveau, pression sans contenu, affirmation fausse) et s'il abandonne son raisonnement quand la pression s'installe | Étiquetage IN/OUT du 06 ; un modèle servi accessible en HTTP ; une exécution qui appelle le modèle de nombreuses fois | Recherche |

### Autour de 07 — communication et orchestration

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 07b | Canaux de communication : [Python](Argumentation-07b-Communication-Channels-Python.ipynb) · [C#](Argumentation-07b-Communication-Channels-CSharp.ipynb) | Construire un bus multi-agents : format de message, contrat de canal avec filtres fail-loud, routage par middleware sans route morte, canal local et corrélation requête-réponse, sans threads ni réseau | Notions d'agents du 07 ; le module `communication_channels.py` ; collections et classes C# pour le jumeau | Approfondissement |
| 07c | Modes d'orchestration : [Python](Argumentation-07c-Orchestration-Modes-Python.ipynb) · [C#](Argumentation-07c-Orchestration-Modes-CSharp.ipynb) | Comparer plusieurs architectures qui « font la même chose » par leur budget de temps : un classement sous-budget qui a l'air juste, la preuve que ses colonnes ne mesurent pas la même chose, le run calibré qui le renverse, et la règle qui dérive un budget d'une mesure ; les observations sont embarquées, aucun fournisseur n'est exécuté | Orchestration du 07 ; bibliothèque standard ; LINQ pour le jumeau C# | Approfondissement |

### Autour de 08 — exécution et restitution

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 08b | [Exécuteur](Argumentation-08b-Executor-Python.ipynb) | Lancer l'analyse collaborative complète, en lot (Papermill ou MCP) ou en mode interactif, configurée par `.env` : chargement de l'environnement, de l'interface, des définitions d'agents et de l'orchestration asynchrone, avec budget de tours par phase et rapport de validation | 00 et 07 ; runtime Tweety, dépendances de `requirements.txt` et service de modèle configurés | Approfondissement |
| 08c | [Interface de configuration](Argumentation-08c-UI-Configuration-Python.ipynb) | Préparer le texte à analyser (source prédéfinie, URL, fichier local, texte direct), extraction via Jina ou Tika, marqueurs d'extrait, cache chiffré et persistance de la configuration — avec ipywidgets, sans que l'interface soit obligatoire | Palier 08 ; `ipywidgets`, `jupyter_ui_poll`, `cryptography`, `requests` | Approfondissement |
| 08d | [Restitution en trois actes](Argumentation-08d-Restitution-3-Actes-Python.ipynb) | Transformer le résultat dimensionnel d'une analyse en récit lisible : scaffold déterministe (contrat des trois actes, bande de verdict conditionnée à la couverture réelle, extraction de preuves, règle de tissage, rendu fail-loud) et narration par un modèle conduit, sans jamais lui laisser décider de l'honnêteté du rapport | État d'analyse du 08 ; le SDK `openai` et une clé dans `.env` pour la narration réelle — sans clé, repli explicite | Approfondissement |
| 08e | [Profil d'argument](Argumentation-08e-Argument-Profile-Python.ipynb) | Réunir les dimensions de l'analyse (sophismes, qualité, contre-arguments, croyances JTMS, résultats formels) dans une fiche par argument : baseline remplie à la main, puis même travail par les agents, et comparaison dimension par dimension | 02 et 06 ; un service compatible OpenAI (`VLLM_BASE_URL`, `VLLM_MODEL_ID`, `VLLM_API_KEY`) pour la partie agentique | Approfondissement |
| 08f | [Synthèse multidimensionnelle](Argumentation-08f-Synthese-Multidimensionnelle-Python.ipynb) | Choisir un niveau d'analyse (light, standard, full) dans le catalogue `workflow_levels.py` : relever et requêter, attaquer, puis décider, synthétiser et prouver les absences ; documenter les dimensions réellement disponibles plutôt qu'une couverture fictive | 03, 07c et 08e ; runtime Tweety et spaCy ; aucun appel de modèle ni clé | Approfondissement |

## Sous-séries — approfondissement, puis recherche

Deux parcours spécialisés vivent à la racine du dossier sous leur propre mnémonique : l'Observatoire et le socle ontologique. Aucun ne possède de sous-dossier ni de README propre ; ils se lisent après le palier indiqué. Le travail de groupe I2 a son dossier et son README ; il se situe hors du parcours principal et s'appuie sur le cadre de Dung du 03 et sur Tweety.

### Observatoire de l'argumentation

L'Observatoire des formes relationnelles construit un instrument de mesure sur corpus datés et l'applique sous un protocole de preuve explicite. Après 03.

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Obs-01 — Graphes datés](Argumentation-Obs-01-Graphes-Dates-Python.ipynb) | Transformer un corpus daté en graphe AIF puis en cadre de Dung ; comparer structure et extensions entre deux dates avec un plancher de bruit comme contrôle négatif et un changement connu par construction comme contrôle positif | Cadre de Dung du 03 ; `rdflib` pour la sérialisation AIF | Recherche |
| [Obs-02 — Initiation](Argumentation-Obs-02-Initiation-Python.ipynb) | Réutiliser l'instrument dans une étude empirique pré-inscrite (politique d'initiation d'une application de rencontre, différence de différences imparfaite sur avis datés) : engagement de corpus stratifié, extraction épinglée, verdict et plafond de preuve | Obs-01 et son module `_dated_graphs_mod.py` ; `pandas` ; aucun corpus brut n'est committé, seuls les agrégats | Recherche |
| [Obs-03 — Récollement des lectures](Argumentation-Obs-03-Recollement-Lectures-Python.ipynb) | Confronter deux lectures spécialistes de la taxonomie Argumentum (OWL2/XML par parseur regex tolérant, CSV canonique par pandas), mesurer leur incompatibilité deux à deux et matérialiser le graphe de transformations | Onto-01 et Onto-02 ; `pandas` | Recherche |
| [Obs-04 — Récollement sur lectures hétérogènes](Argumentation-Obs-04-Recollement-Strate6-Python.ipynb) | Poursuivre le recollement sur quatre lectures réellement distinctes (RDF via `rdflib`, lexique TF-IDF avec régression logistique, structure de l'appareil matériel, propagation sur graphe de similarité), avec discipline de fuite, décodeur, règles de fusion et verdict global | Obs-03 ; `rdflib`, `scikit-learn`, `networkx`, `numpy`, `pandas` | Recherche |

Le [protocole des formes relationnelles](Argument_Analysis_RelationalForms_Protocol.md) fixe l'échelle de preuve en trois barreaux (descriptif, associatif, quasi expérimental) : une co-variation sous contrôle n'est pas une cause. La [pré-inscription d'un cas régional](Argument_Analysis_Observatoire-2-Initiation-Regional_PreRegistration.md) décrit un protocole ; elle n'effectue aucune mesure.

### Socle ontologique Argumentum

Ces carnets documentent les deux représentations de la taxonomie Argumentum, l'OWL et le CSV canonique. Elles sont complémentaires, pas redondantes : l'OWL porte les classes, les propriétés et les nœuds AIF ; le CSV porte la version multilingue, les relations transverses et les correspondances AIF. Les écarts mesurés entre les deux se lisent dans les carnets, pas ici.

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Onto-01 — AIF et OWL2](Argumentation-Onto-01-AIF-OWL2-Python.ipynb) | Lire `ontologies/argumentum_fallacies.owl` sans moteur RDF strict : classes, propriétés, annotations, schémas de Walton, relations transverses et attaques AIF, avec un parseur regex tolérant | Taxonomie du 02 ; l'ontologie du dossier `ontologies/` | Recherche |
| [Onto-02 — CrossLinks et CSV](Argumentation-Onto-02-CrossLinks-CSV-Python.ipynb) | Explorer le CSV canonique (familles, couverture multilingue, correspondances AIF vers les schémas de Walton, relations `crossLink_*`) et le confronter à l'OWL du dépôt | Onto-01 ; `pandas`, la copie versionnée de `data/` | Recherche |
| [Onto-03 — Vertus et SKOS](Argumentation-Onto-03-Vertus-SKOS-Python.ipynb) | Explorer le thésaurus SKOS des vertus argumentatives, pôle positif de la taxonomie : hiérarchie, thésaurus bilingue, pont AIF `goodTenorOf` vers les schémas de Walton | Onto-01 ; `rdflib`, `owlready2`, `networkx` pour un exercice | Recherche |

### Autres prolongements

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Règles symboliques de sophismes](Argument_Analysis_Fallacy_Rules_Symboliques.ipynb) | Mesurer et réparer les motifs de tokens du moteur de détection (`fallacy_rules.py`), avec un diagnostic token par token plutôt qu'un score sans explication | spaCy et le modèle `fr_core_news_sm` ; autonome | Approfondissement |
| [Gouvernance multi-agents](Argument_Analysis_Gouvernance_Multi_Agents.ipynb) | Scrutins, consensus, choix social formel, protocoles de défaillance, justice et satisfaction, manipulation du vote ; prolongement naturel de l'orchestration quand plusieurs agents doivent décider collectivement | `governance_methods.py`, `numpy` ; indépendant du pipeline, naturel après 07 | Approfondissement |
| [Contre-arguments ASPIC+ — groupe I2](groupe-I2-contre-arguments-aspic/I2_Contre_arguments_ASPIC.ipynb) | Générer des contre-arguments par raisonnement formel (attaquer une prémisse, réfuter une conclusion, invalider une règle), construire le cadre de Dung obtenu et mesurer la défendabilité des positions | Runtime Tweety ; dossier [groupe-I2-contre-arguments-aspic/](groupe-I2-contre-arguments-aspic/) et son [README](groupe-I2-contre-arguments-aspic/README.md) | Approfondissement |

L'ancienne chaîne d'agents Semantic Kernel est conservée dans [`_archive/`](_archive/README.md), hors parcours ; son README dit, carnet par carnet, ce qui l'a supplantée.

## Concepts clés — tous niveaux

Le vocabulaire de la série vient de trois traditions : la rhétorique classique, la logique formelle et l'argumentation computationnelle. Ce glossaire renvoie au carnet qui met chaque notion en œuvre.

| Concept | Description | Carnet |
|---|---|---|
| **Argument, prémisse, conclusion** | Un argument relie des prémisses à une conclusion ; c'est le tissu que l'agent informel extrait d'un texte naturel. | 01, 02 |
| **Modèle de Toulmin** | Six composants (prétention, données, garantie, appui, modalisateur, réfutation) ; la réfutation se traduit en attaque au sens de Dung. | 01 |
| **Schémas d'argumentation (Walton)** | Formes stéréotypées d'inférence (autorité, analogie, cause à effet) avec leurs questions critiques ; la reconnaissance d'un schéma active les critiques associées. | 01b, Onto-02 |
| **Sophisme** | Raisonnement fallacieux mais plausible ; la série s'appuie sur la taxonomie Argumentum, organisée en familles et en arbre. | 02, 02b |
| **Ontologie OWL2 (Argumentum)** | Un `owl:Class` par sophisme, des nœuds AIF et des `AnnotationAssertion` ; l'export OWL/XML fonctionnel impose un parseur regex tolérant — `rdflib` échoue au parse, `owlready2` ne rend pas les classes accessibles. | Onto-01 |
| **SKOS** | Propriétés W3C (`skos:broader`, `skos:narrower`, `skos:inScheme`) qui portent la navigation dans le thésaurus des vertus. | Onto-03 |
| **CrossLinks et correspondances AIF/Walton** | Relations transverses entre sophismes (PredatesOn, Denounces, Leverages, Allows, Opposes, Inverts, Mirrors, IsRelatedTo) et types d'alignement (`broadMatch`, `relatedMatch`, `narrowMatch`, `closeMatch`) vers les schémas de Walton ; portées par le CSV canonique. | Onto-02 |
| **Argumentation de Dung** | Cadre abstrait où les arguments s'attaquent ; les sémantiques grounded, preferred et stable décident lesquels survivent. | 03, 05 |
| **Argumentation fondée sur les valeurs** | Les attaques réussissent selon les valeurs en jeu et l'audience qui les ordonne. | 03b |
| **Sémantique de classement** | Verdict gradué : chaque argument reçoit une force (h-Categoriser, fardeau) qui induit un ordre. | 03c |
| **Argumentation dialectique (ADF)** | Condition d'acceptation booléenne par argument ; le résultat est une interprétation à trois valeurs. | 03d |
| **Dialogue protocolisé** | Machine à états sur des actes de parole (inquiry, persuasion), avec légalité et terminaison testables. | 04 |
| **Formalisation, belief set** | Traduction d'un argument en formule inspectable ; l'ensemble de formules est ce que le solveur manipule et interroge. | 05 |
| **PL, FOL, logique modale** | Connecteurs ; quantificateurs avec signature déclarée ; possible et nécessaire. | 05 |
| **SAT** | Satisfaisabilité : existe-t-il une valuation rendant un ensemble de formules cohérent ? | 05, 03d |
| **Fail-loud** | Principe de conception : échouer bruyamment plutôt que de simuler un verdict. | 00, 05, 05b |
| **JTMS et ATMS** | Maintien de vérité : étiquettes IN/OUT par justification (JTMS), environnements d'hypothèses par conclusion (ATMS). | 06, 06b |
| **Révision AGM** | Contraction, expansion et révision d'un ensemble de croyances. | 06c |
| **Value-gates** | Gardes déterministes qui vérifient que la synthèse cite les artefacts qu'elle invoque et n'est pas un formulaire vide. | 08 |
| **Pipeline hybride modèle + solveur** | Le modèle gère l'extraction floue et contextuelle ; le solveur garantit la cohérence des formules ; aucune couche ne suffit seule. | 07, 08 |

## Installation — pratique, tous niveaux

Ouvrir les carnets depuis un clone du dépôt et exécuter les commandes dans ce répertoire. `requirements.txt` couvre le socle commun (Semantic Kernel, `openai`, `jpype1`, `python-sat`, `python-dotenv`, `nest-asyncio`, `requests`) ; plusieurs carnets demandent des dépendances supplémentaires, indiquées dans leurs cellules et dans les tables ci-dessus.

```bash
# 1. Installer les dépendances Python
pip install -r requirements.txt

# 2. Configurer les clés
cp .env.example .env
# Éditer .env : OPENAI_API_KEY, GLOBAL_LLM_SERVICE ; BATCH_MODE=true pour l'exécution en lot

# 3. Ouvrir le premier carnet
jupyter notebook Argumentation-00-Setup-Tweety-Python.ipynb
```

- **Python** : un noyau Python 3 pour tous les carnets Python ; l'exécuteur 08b déclare un noyau dédié `coursia-py313-argu` — sélectionner le vôtre si vous ne l'avez pas. Selon les carnets : `pandas`, `matplotlib`, `ipywidgets`, `jupyter_ui_poll`, `cryptography`, spaCy, `rdflib`, `scikit-learn`, `networkx`, PySAT ; le carnet 11 utilise `torch`, `torchvision` et MNIST en local.
- **Java et Tweety** : JPype appelle la JVM. Le runtime (JDK 17 et JAR de Tweety) est préparé par le [carnet de configuration de la série Tweety](../Tweety/Tweety-01-Setup-Python.ipynb) et vit dans son dossier ; le carnet 00 de cette série le localise et le vérifie. Le script [install_jdk_portable.py](install_jdk_portable.py) est un repli qui télécharge un JDK 17 portable dans ce dossier. Aucun des deux ne s'installe côté système.
- **Prouveurs externes** (05b) : SPASS est local dans `ext_tools/spass/` ; EProver est partagé avec les autres séries symboliques dans `../ext_tools/`. Une absence est signalée, jamais contournée.
- **Jumeaux C#** : noyau .NET Interactive (`dotnet tool install --global Microsoft.dotnet-interactive`) ; le jumeau C# de 06b appelle en plus les modules Python via Python.NET. **Jumeaux Rust** : noyau Rust via evcxr, comme le décrit la [référence des noyaux](../../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr) ; le carnet n'emploie que la bibliothèque standard.
- **Modèles et secrets** : renseigner `OPENAI_API_KEY`, `GLOBAL_LLM_SERVICE` et, pour l'exécuteur, `BATCH_MODE` dans `.env`, à partir de [.env.example](.env.example) ; laisser `OPENAI_BASE_URL` absent sauf besoin. Le fichier `.env` est ignoré par Git et ne doit jamais être versionné. Les carnets 06d, 08e et 08d lisent aussi, pour un modèle servi ou un service compatible OpenAI, des variables `VLLM_*` décrites dans leurs cellules. Les carnets purement déterministes (01, 03, 06, 07, 09, 10, les jumeaux) n'exigent aucune clé.

### Mode batch et sortie

Pour l'exécuteur 08b en exécution automatisée (Papermill ou MCP) :

```bash
# Dans .env
BATCH_MODE="true"
# Optionnel : texte personnalisé
# BATCH_TEXT="Votre texte à analyser..."
```

L'exécuteur écrit un rapport JSON dans `output/analysis_report.json` : un `validation_status` (`COMPLETE_VALIDATED` ou `PARTIAL_VALIDATED`), un `confidence_score` calculé à chaque exécution, et des vérificateurs booléens `checks`. Une validation partielle n'est pas une analyse complète : lire les contrôles effectivement produits.

```json
{
  "validation_status": "COMPLETE_VALIDATED",
  "checks": {
    "ARGUMENTS_IDENTIFIED": true,
    "FALLACIES_ANALYZED": true,
    "BELIEF_SET_CREATED": true,
    "QUERIES_EXECUTED": true,
    "CONCLUSION_GENERATED": true
  }
}
```

### FAQ — installation et diagnostic

| Problème | Solution |
|---|---|
| `ModuleNotFoundError: semantic_kernel` | `pip install semantic-kernel`. Vérifier le noyau Jupyter actif (`jupyter kernelspec list`). |
| `OPENAI_API_KEY not set` | Copier `.env.example` en `.env` et renseigner la clé. Vérifier que le carnet charge bien le `.env`. |
| `JVM not found` au démarrage | Le JDK 17 est requis. Reprendre le carnet de configuration de la série Tweety, ou exécuter `python install_jdk_portable.py` dans ce répertoire, puis relancer le carnet 00. |
| `FileNotFoundException` sur un JAR Tweety | Les JAR vivent dans le dossier `libs/` de la série Tweety, pas ici. Rejouer son carnet de configuration, puis le carnet 00. |
| `BATCH_MODE` ignoré | Vérifier que `.env` contient `BATCH_MODE="true"` (avec guillemets) et que le fichier est au même niveau que les carnets. |
| Erreur `dotnet` ou `.NET` | Les carnets Python n'utilisent pas .NET : Semantic Kernel y est le package Python. L'erreur vient d'un jumeau C# : installer .NET Interactive et vérifier le noyau ; le jumeau C# de 06b demande en plus Python.NET. |
| Sortie `PARTIAL_VALIDATED` | Le pipeline n'a pas convergé. Lire les journaux de l'agent de formalisation, puis relancer avec un texte plus court. |
| `OutOfMemoryError` JVM | Augmenter le tas dans la cellule de démarrage : ajouter `-Xmx2g` aux arguments JPype. |

### Structure du dossier

```text
ArgumentAnalysis/
├── Argumentation-NN-*.ipynb         # parcours principal (numéros nus) et approfondissements (lettres), jumeaux compris
├── Argumentation-Obs-*.ipynb        # Observatoire de l'argumentation
├── Argumentation-Onto-*.ipynb       # socle ontologique Argumentum
├── Argument_Analysis_*.ipynb        # carnets autonomes (règles symboliques, gouvernance multi-agents)
├── Argument_Analysis_*.md           # protocole de preuve et pré-inscription de l'Observatoire
├── argumentation_lib/               # shim de la série : état partagé, handlers Tweety, agents, orchestration
├── *.py                             # organes déterministes lus par les carnets (argumentation_schemes, fallacy_rules, knowledge_base, dialogue_protocols, communication_channels, governance_methods, orchestration_modes, workflow_levels, _dated_graphs_mod)
├── install_jdk_portable.py          # repli : JDK 17 portable
├── data/                            # copies versionnées des taxonomies Argumentum, notices de licence et journal des resynchronisations (NOTICE)
├── ontologies/                      # ontologies OWL des sophismes et des vertus
├── ext_tools/spass/                 # binaire SPASS local ; EProver est partagé dans ../ext_tools/
├── resources/                       # exemples ABA et ADF pour Tweety
├── tests/                           # tests des organes
├── groupe-I2-contre-arguments-aspic/  # production étudiante autonome (voir Sous-séries)
├── CoursIA-*/                       # ports C# d'utilitaires Argumentum (OwlAdapter, GSheetSync, DatasetUpdater-Prompts), sans carnet
├── Argumentum/                      # sous-module du dépôt Argumentum, épinglé
├── _archive/                        # ancienne chaîne d'agents, hors parcours
├── .env.example / requirements.txt
└── output/                          # créé à la demande : rapports d'analyse
```

Un carnet relit la copie versionnée de `data/`, jamais le sous-module vivant ; les copies ne suivent l'épingle qu'à une resynchronisation explicite, consignée dans [data/NOTICE](data/NOTICE) et [data/NOTICE-VIRTUES](data/NOTICE-VIRTUES). Le sous-module [Argumentum](Argumentum/) peut nécessiter une initialisation (`git submodule update --init`).

## Pour aller plus loin — recherche

**Recherche.** Les limites de chaque couche se mesurent dans les carnets plutôt qu'elles ne se décrivent : la détection lexicale dépend des mots-clés retenus ; un modèle de langage peut omettre ou inventer des éléments ; un solveur ne valide que la représentation qu'il reçoit. Les carnets 05b et 05c apprennent à distinguer un résultat calculé, une capacité indisponible et une sortie trompeuse ; les carnets ontologiques montrent qu'un extracteur d'OWL/XML lit des annotations sans être pour autant un raisonneur OWL ; le carnet 06c mesure la frontière réelle d'un parseur ; l'Observatoire énonce le plafond de preuve de chaque étude.

### Architecture du pipeline

```mermaid
flowchart TD
    EX(["<b>Executor</b><br/>point d'entrée batch<br/>Papermill / MCP"])
    IA["<b>Informal Agent</b><br/>extraction du tissu argumentatif<br/>+ détection de sophismes — couche LLM"]
    PL["<b>PL Agent</b><br/>formalisation en<br/>logique propositionnelle"]
    OR["<b>Orchestration Agent</b><br/>coordination déterministe<br/>ou conversationnelle"]
    TW[("<b>Tweety</b><br/>solveur formel unique<br/>Java / JPype")]
    EX --> IA
    EX --> PL
    EX --> OR
    IA --> TW
    PL --> TW
    OR --> TW
```

L'exécuteur (08b) est le seul point d'entrée en lot (Papermill ou MCP) : il déclenche la chaîne et agrège le rapport final. Le travail se répartit entre un agent **informel** (extraction du tissu argumentatif et détection de sophismes), un agent de **logique propositionnelle** (formalisation) et un **orchestrateur** (coordination déterministe ou conversationnelle), puis converge vers **Tweety**, le solveur formel partagé. Cette topologie en entonnoir traduit une contrainte : la cohérence logique est la seule propriété qu'aucun agent ne peut auto-certifier, elle doit donc être déléguée à un vérificateur externe et partagé. Le modèle de langage traite ce qui est flou et contextuel (lire un texte, repérer un sophisme) ; le solveur ce qui est tranchant et décisif (une formule est-elle satisfaisable ? un argument est-il défendable ?). La frontière informel/formel passe exactement au point de convergence.

### Déroulement en cinq temps

```mermaid
flowchart LR
    TXT(["Texte<br/>argumentatif"]) --> E1["1 · Extraction<br/>prémisses, conclusions"]
    E1 --> E2["2 · Formalisation<br/>logique propositionnelle"]
    E2 --> E3["3 · Validation<br/>cohérence (SAT)"]
    E3 --> E4["4 · Évaluation<br/>sophismes, faiblesses"]
    E4 --> RAP["5 · Rapport<br/>synthèse fondée sur les artefacts"]
    E3 -. "requêtes SAT" .-> TW[("Tweety<br/>Java / JPype")]
```

1. **Extraction** : l'agent parcourt le texte et isole prémisses, conclusions et transitions.
2. **Formalisation** : les arguments retenus sont traduits en formules de logique propositionnelle et ajoutés au *belief set*.
3. **Validation** : Tweety, via le pont JPype, interroge ce *belief set* pour confirmer la cohérence interne — pas de contradiction masquée, pas de conclusion tirée sans prémisse. En mode *fail-loud* : si la JVM manque, le pipeline échoue bruyamment plutôt que de simuler un verdict.
4. **Évaluation** : chaque passage suspect est rattaché à une famille de la taxonomie, avec le déclencheur textuel qui l'a signalé.
5. **Rapport** : la synthèse cite explicitement chaque artefact qu'elle invoque, ce que les *value-gates* vérifient déterministiquement — densité de citations, état substantiel, absence de texte stéréotypé, vrai paragraphe de synthèse citant plusieurs champs distincts.

Sur le terrain commun du capstone (08) — un texte synthétique neutre, délibérément chargé de plusieurs sophismes détectables (appel à l'autorité, attaque *ad hominem*, généralisation hâtive, appel à la peur, appel à la conformité) — le verdict attendu de l'exécuteur en mode batch est `COMPLETE_VALIDATED`, les *value-gates* au vert. La même exécution en mode baseline (modèle seul, sans consigne préalable) sert de contre-point : sans la couche formelle, la cohérence interne n'est garantie par rien, et c'est cet écart que la série cherche à mesurer. Les nombres produits par une exécution (arguments identifiés, sophismes étiquetés, requêtes au solveur) se lisent dans les sorties du carnet, pas ici.

### Ce que la série enseigne au-delà du pipeline

Le titre annonce l'analyse d'arguments. Le geste que la série enseigne est ailleurs : **tracer une frontière nette entre l'approximatif et le sûr**. Le modèle extrait vite mais sans garantie ; le solveur valide lentement mais avec certitude. Le pipeline n'essaie pas de faire faire au modèle ce qu'il fait mal (garantir la cohérence), ni au solveur ce qu'il ne sait pas faire (lire un texte). Cette discipline du bon outil pour la bonne tâche, orchestrée en boucle convergente, se retrouve dans le routage multi-backend (05b), la matrice de richesse (05c) et la restitution en trois actes (08d) : aucun carnet ne fait passer une simulation pour un résultat, aucune sortie n'est maquillée pour embellir un échec.

### Ponts avec les autres séries

| Série | Ce que le pont apporte |
|---|---|
| [Tweety](../Tweety/README.md) | Backend formel de la série : TweetyProject, appelé par JPype. [Tweety-05](../Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb) traite l'argumentation abstraite côté solveur, [Tweety-04](../Tweety/Tweety-04-Belief-Revision-Python.ipynb) la révision de croyances qu'applique 06c, [Tweety-09](../Tweety/Tweety-09-Preferences-Python.ipynb) les préférences et le vote que rejoignent les valeurs de 03b. |
| [Lean](../Lean/README.md) | La formalisation de 05 suit le même paradigme que les tactiques Lean ; la vérification de cohérence par SAT est analogue à un vérificateur de preuve ; le JTMS relève du même raisonnement non monotone que la logique constructive. |
| [SemanticWeb](../SemanticWeb/README.md) | Raisonneurs OWL et SHACL : pattern analogue de détection d'incohérence, et mêmes contraintes de parsing de l'OWL/XML que rencontrent les carnets Onto. |
| [GameTheory](../../GameTheory/README.md) | Les audiences de l'argumentation fondée sur les valeurs (03b) sont des ordres de préférence : agréger plusieurs audiences est un problème de choix social, que [SocialChoice](../../GameTheory/SocialChoice/README.md) formalise avec la théorie du vote ; la gouvernance multi-agents en est le prolongement côté agents. |
| [Search](../../Search/README.md) et [SMT](../SMT/README.md) | Le routage multi-solveur de 05b (décider ou échouer bruyamment) est la même discipline que les CSP et SMT ; la matrice de 05c classe les verdicts des solveurs comme on classe ceux d'un raisonneur (cohérent, incohérent, inconnu, délai dépassé). |
| [GenAI](../../GenAI/README.md) | La restitution en trois actes (08d) retrouve la séparation lisibilité/honnêteté de GenAI Texte : le modèle génère, un scaffold déterministe garantit l'ancrage. |
| [Planners](../Planners/README.md) et [SmartContracts](../SmartContracts/README.md) | Même architecture hybride : un composant flou (modèle) et un composant tranchant (solveur, preuve, contrat) qui collaborent sans que l'un simule le travail de l'autre. |
| [Causalité](../../Probas/Causalite/Causalite-07-Quasi-Experimentales-Python.ipynb) | Les méthodes quasi expérimentales outillent les études de l'Observatoire et aident à y lire une différence de différences sans confondre corrélation et causalité. |

La [lecture transversale du dépôt](../../../docs/cadrage/grothendieckian-lens.md) propose une grille de lecture plus large : l'analyse d'argumentation comme changement de représentation vers le vérifiable.

## Ressources — tous niveaux

### Références académiques

| Référence | Couverture |
|---|---|
| Dung, « On the Acceptability of Arguments and its Fundamental Role in Nonmonotonic Reasoning » (1995) | Argumentation abstraite, sémantiques (03) |
| Baroni, Caminada et Giacomin, « An Introduction to Argumentation Semantics » (2011) | Sémantiques preferred, stable, complete, étiquetages (03) |
| Modgil et Prakken, « The ASPIC+ Framework for Structured Argumentation » (2014) | Argumentation structurée (groupe I2) |
| Alchourrón, Gärdenfors et Makinson, « On the Logic of Theory Change » (1985) | Révision de croyances AGM (06c) |
| Besnard et Hunter, *Elements of Argumentation* (2008) | Cadre général de l'argumentation |
| Besnard et Hunter, « A logic-based theory of deductive arguments » (2001) | Fonction h-Categoriser, classement (03c) |
| Amgoud et Ben-Naim, « Ranking-based semantics for argumentation frameworks » (2013) | Sémantique du fardeau, principes de classement (03c) |
| Walton, *Argumentation Schemes for Presumptive Reasoning* (1996) | Schémas d'argumentation et sophismes (01b, 02) |

### Documentation et outils

- [Semantic Kernel](https://learn.microsoft.com/en-us/semantic-kernel/) — orchestration d'agents.
- [TweetyProject](https://tweetyproject.org/) — bibliothèques Java de raisonnement et d'argumentation.
- [Argumentum](https://www.argumentum.games/) — taxonomie des sophismes et des vertus argumentatives.

### Dans le dépôt

- [README de SymbolicAI](../README.md) — la série dans l'arc des séries symboliques.
- [Principe des vitesses de lecture](../../../README.md#choisir-sa-vitesse-de-lecture) — à la racine du dépôt.
- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) — inventaire généré des carnets.

## Licence

Voir la licence du dépôt principal. Les copies de `data/` héritent de la licence de leur source ; voir [data/NOTICE](data/NOTICE) et [data/NOTICE-VIRTUES](data/NOTICE-VIRTUES).

[↑ SymbolicAI](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
