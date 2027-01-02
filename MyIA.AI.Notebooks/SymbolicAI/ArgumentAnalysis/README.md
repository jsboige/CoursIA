# Argumentation — de l'analyse du texte à la vérification formelle

<!-- CATALOG-STATUS
series: SymbolicAI-ArgumentAnalysis
pedagogical_count: 84
breakdown: ArgumentAnalysis=84
maturity: BETA=82, ALPHA=2
-->

[← SmartContracts](../SmartContracts/README.md) | [↑ SymbolicAI](../README.md) | [SymbolicLearning →](../../ML/ApprentissageSymbolique/README.md)

Cette série apprend à lire un texte argumentatif avec des outils : décomposer un argument, repérer des sophismes, représenter les attaques entre arguments, et assembler une analyse où un modèle de langage propose ce que des outils symboliques peuvent ensuite vérifier. Le dossier s'appelle `ArgumentAnalysis/` ; les carnets, eux, s'appellent Argumentation.

La série pose une question concrète : peut-on construire un pipeline qui prend un texte argumentatif et en restitue une carte logique formelle, validée par un solveur, avec détection systématique des sophismes connus ? La réponse assemble trois compétences distinctes — un modèle de langage pour extraire le tissu argumentatif informel (prémisses, conclusions, transitions), un solveur logique (TweetyProject, Java via JPype) pour vérifier la cohérence des formalisations obtenues, et une couche d'orchestration (Semantic Kernel) qui en fait un pipeline reproductible. Le travail pédagogique consiste à maîtriser chacune de ces briques et leur composition : où s'arrête le modèle, où commence le vérificateur formel, comment une boucle informel/formel converge vers un verdict. En chemin, la série pose aussi les fondations classiques de l'argumentation computationnelle : modèle de Toulmin, schémas de Walton, argumentation abstraite de Dung et ses extensions, dialogues protocolisés, raisonnement non monotone.

Distinguer un argument valide d'un sophisme devient particulièrement important lorsque des modèles produisent à la demande des textes plausibles : une lecture rapide peut manquer un raisonnement circulaire, un faux dilemme ou un appel à l'autorité mal calibré. L'analyse outillée aide à examiner la frontière entre persuasion légitime et manipulation, sans prétendre automatiser à elle seule le jugement critique.

La recherche en argumentation structurée étudie notamment ASPIC+, ABA et DeLP ; la série donne accès à des outils Java par JPype et ouvre vers les sémantiques de Dung, la révision AGM, les préférences et la preuve formelle. L'extraction par modèle reste faillible : c'est précisément pourquoi ses propositions doivent être confrontées à des outils symboliques et à une lecture humaine.

**À qui elle s'adresse.** Enseignants en pensée critique, équipes éditoriales construisant des outils de fact-checking, étudiants en philosophie computationnelle ou en linguistique formelle, ingénieurs explorant les architectures hybrides modèle + solveur. La maîtrise préalable supposée est modérée : Python intermédiaire, intuition de la logique propositionnelle, familiarité minimale avec les modèles de langage. Les jumeaux demandent la pratique de C# ou de Rust ; les appels à un modèle et la vérification Java ont des prérequis précisés dans [Installation](#installation--pratique-tous-niveaux).

**Ce que vous y apprenez.** Une carte d'arguments n'est pas seulement une liste d'affirmations : ses attaques, ses valeurs et ses conditions d'acceptation changent les conclusions qu'on peut défendre. La série relie cette structure à la vérification formelle, puis à la mémoire des croyances, aux décisions collectives et à la restitution d'une analyse dont les preuves restent inspectables. Les parcours ontologiques et l'Observatoire interrogent enfin les représentations et les limites des données elles-mêmes.

À l'issue du parcours, on sait :

1. **extraire le tissu argumentatif** d'un texte (prémisses, conclusions, transitions) avec un agent fondé sur un modèle de langage ;
2. **formaliser des arguments** en logique propositionnelle et vérifier leur cohérence avec un solveur SAT (TweetyProject) ;
3. **détecter de façon systématique les sophismes courants** : homme de paille, faux dilemme, attaque *ad hominem*, appel à l'autorité ;
4. **orchestrer un pipeline multi-agents** qui enchaîne extraction informelle, formalisation et validation formelle ;
5. **comparer l'approche « modèle seul » à l'approche hybride** modèle + solveur, et situer les limites de chaque couche.

**Domaines d'application.**

- **Modération de discussions en ligne** : repérer les sophismes récurrents (homme de paille, faux dilemmes, glissement, attaque *ad hominem*) dans de longs fils de commentaires, avec un rapport agrégé.
- **Fact-checking et journalisme assisté** : décomposer un éditorial ou un discours politique en chaîne de prémisses et conclusions, marquer les transitions logiquement faibles, repérer les affirmations factuelles à vérifier par ailleurs. La formalisation produit un livrable inspectable, contrairement au jugement opaque d'un modèle seul.
- **Éducation à la pensée critique** : fabriquer des exercices à partir de textes réels (discours, essais, posts), avec une correction automatisée partielle. L'enseignant valide la décomposition, l'élève apprend à justifier chaque étape.
- **Audit de contenus générés** : vérifier la cohérence interne de réponses longues sur des sujets sensibles (médical, juridique, financier). Un modèle peut produire un raisonnement plausible mais incohérent ; le solveur formel détecte les contradictions internes.
- **Recherche en argumentation structurée** : terrain d'exploration des cadres de Dung, d'ASPIC+ et d'ABA, accessibles via les ponts vers Tweety ; support d'explorations académiques (mémoires, thèses) sur les sémantiques d'acceptabilité, la révision de croyances AGM ou les préférences entre arguments.

Deux limites doivent être sues d'entrée : un détecteur signale des passages à examiner, il ne remplace ni la vérification des faits ni le jugement d'un lecteur ; un solveur établit des propriétés des formules qu'on lui donne, pas la fidélité de leur traduction depuis le texte.

## Comment lire ce README — découverte

**Découverte.** Ce README suit le principe des parcours à plusieurs vitesses du dépôt : [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture).

- **Vous découvrez le sujet** : lisez le [parcours principal](#parcours-principal--découverte-puis-licence), dans l'ordre des numéros nus.
- **Vous voulez creuser un palier** : ouvrez sa section dans [Approfondissements](#approfondissements--approfondissement) ; les lettres prolongent un numéro, elles ne sont ni des jumeaux ni une autre version du carnet principal.
- **Vous cherchez la recherche en cours** : voyez les [parcours spécialisés](#sous-séries--approfondissement-puis-recherche) et [Pour aller plus loin](#pour-aller-plus-loin--recherche).

## Parcours principal — découverte, puis licence

**Découverte.** Une ligne par numéro nu. Les jumeaux Python, C# et Rust d'un même numéro partagent la ligne et se lisent indépendamment ; les lettres du palier n'apparaissent que comme liens courts dans la dernière colonne. L'ordre des numéros est un ordre de lecture, pas une chaîne d'exécution obligatoire : 01, 03 et 04 sont des fondations autonomes ; 05 s'appuie sur le cadre de Dung du 03, et 07 suppose 02 et 05. Le fil principal passe par 00, 02, 03, 05, 07 et 08. Le carnet 06 suppose 05 pour le raisonnement non monotone ; sa section 7 donne un avant-goût de l'état partagé introduit en 07 et utilisé en 08, sans exiger d'exécuter ces deux carnets au préalable.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 00 | Configuration de Tweety : [Python](Argumentation-00-Setup-Tweety-Python.ipynb) · [C#](Argumentation-00-Setup-Tweety-CSharp.ipynb) · [Rust](Argumentation-00-Setup-Tweety-Rust.ipynb) | Vérifier Python, la passerelle JPype, la JVM et les JAR de Tweety, puis résoudre un modus ponens avec le vrai solveur ; si la JVM manque, le carnet échoue bruyamment plutôt que de simuler un verdict. Le jumeau C# mesure le socle .NET (accueil IKVM, assemblage Tweety recompilé en bytecode .NET), interroge le **même** solveur Tweety et retrouve les mêmes valeurs ; il échoue bruyamment plutôt que de simuler un verdict. Le jumeau Rust démarre la **vraie** JVM par la passerelle j4rs (version épinglée), interroge le **même** solveur Tweety et retrouve les mêmes valeurs ; sans JDK ni JAR, il échoue lui aussi bruyamment | Découverte | [00b](Argumentation-00b-Entailment-From-Scratch-CSharp.ipynb) · [jumeau Rust](Argumentation-00b-Entailment-From-Scratch-Rust.ipynb) |
| 01 | Modèle de Toulmin : [Python](Argumentation-01-Toulmin-Model-Python.ipynb) · [C#](Argumentation-01-Toulmin-Model-CSharp.ipynb) · [Rust](Argumentation-01-Toulmin-Model-Rust.ipynb) | Déployer un argument en six pièces (prétention, données, garantie, appui, modalisateur, réfutation), auditer sa complétude, traduire les réfutations en attaques de Dung et trouver l'arbitre qui fait basculer le verdict | Découverte | [01b](Argumentation-01b-Schemes-Walton-Python.ipynb) · [jumeau Rust](Argumentation-01b-Schemes-Walton-Rust.ipynb) |
| 02 | [Détection des sophismes](Argumentation-02-Fallacies-Detection-Python.ipynb) | Charger la taxonomie Argumentum et sa sœur des vertus, descendre dans l'arbre des familles, détecter les passages fallacieux par mots-clés de façon déterministe, puis comparer à l'entonnoir agentique où un modèle navigue dans la taxonomie et laisse une trace ; après 00 pour l'environnement | Découverte | [02b](Argumentation-02b-Argumentum-Cards-Python.ipynb) |
| 03 | Sémantiques de Dung : [Python](Argumentation-03-Dung-AF-Semantics-Python.ipynb) · [C#](Argumentation-03-Dung-AF-Semantics-CSharp.ipynb) · [Rust](Argumentation-03-Dung-AF-Semantics-Rust.ipynb) | Reconstruire en Python pur le cadre d'argumentation abstrait et ses sémantiques grounded, preferred et stable sur un cas où elles divergent, réparer l'absence d'extension stable par les semi-stables et l'idéale, et relire l'appel au solveur de Tweety fait en 05 | Découverte | [03b](Argumentation-03b-Value-Based-AF-Python.ipynb) · [03c](Argumentation-03c-Ranking-Semantics-Python.ipynb) · [03d](Argumentation-03d-ADF-Semantiques-Python.ipynb) · [03e](Argumentation-03e-Perte-Structure-Dung-ASPIC-FOL-Python.ipynb) |
| 04 | Dialogues protocolisés : [Python](Argumentation-04-Dialogues-Protocolises-Python.ipynb) · [C#](Argumentation-04-Dialogues-Protocolises-CSharp.ipynb) · [Rust](Argumentation-04-Dialogues-Protocolises-Rust.ipynb) | Lire les protocoles inquiry et persuasion de Walton et Krabbe comme des machines à états sur neuf actes de parole ; confronter les verdicts du moteur à une fixture partagée et mesurer ses propriétés (traces, terminaison, légalité) | Licence | [04b](Argumentation-04b-Knowledge-Base-Python.ipynb) |
| 05 | [Vérification formelle](Argumentation-05-Formal-Verification-Python.ipynb) | Démarrer la JVM Tweety et interroger le vrai raisonneur en logique propositionnelle, du premier ordre (signature déclarée) et modale ; faire proposer les formules par un modèle et laisser le seul solveur décider ; calculer l'extension grounded d'un cadre de Dung | Licence | [05b](Argumentation-05b-Multi-Backend-Routing-Python.ipynb) · [05c](Argumentation-05c-Formal-Richness-Matrix-Python.ipynb) · [05d](Argumentation-05d-Quatre-Bras-LLM-Solveur-Python.ipynb) |
| 06 | JTMS : [Python](Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb) · [C#](Argumentation-06-JTMS/Argumentation-06-JTMS-CSharp.ipynb) · [Rust](Argumentation-06-JTMS/Argumentation-06-JTMS-Rust.ipynb) | Construire un moteur de maintien de vérité : justifications, étiquettes IN et OUT, rétractation en cascade et détection des boucles impaires ; appliquer la trace à un appel à l'autorité et propager la rétractation d'un sophisme | Licence | [06b](Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-Python.ipynb) · [06c](Argumentation-06-JTMS/Argumentation-06c-Revision-Croyances-Python.ipynb) · [06d](Argumentation-06-JTMS/Argumentation-06d-Complaisance-Auditee-Python.ipynb) · sous-série [06](Argumentation-06-JTMS/README.md) |
| 07 | [Orchestration](Argumentation-07-Orchestration-Python.ipynb) | Composer les briques précédentes en pipeline déterministe (tri topologique) et en orchestrateur conversationnel dirigé par l'état, puis comparer les deux paradigmes ; après 02 et 05 | Licence | [07b](Argumentation-07b-Communication-Channels-Python.ipynb) · [07c](Argumentation-07c-Orchestration-Modes-Python.ipynb) |
| 08 | [Capstone d'intégration](Argumentation-08-Capstone-Python.ipynb) | Comparer une baseline où le modèle répond seul au pipeline complet sur un même texte : lectures à déclencheurs disjoints, verdicts convergents et value-gates qui vérifient que la synthèse cite les artefacts sur lesquels elle s'appuie ; après 02 et 07 | Licence | [08b](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb) · [08c](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08c-UI-Configuration-Python.ipynb) · [08d](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08d-Restitution-3-Actes-Python.ipynb) · [08e](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08e-Argument-Profile-Python.ipynb) · [08f](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08f-Synthese-Multidimensionnelle-Python.ipynb) |
| 09 | [Garde-fous AI Shield](Argumentation-08-ExecutionRestitutionSurete/Argumentation-09-Guardrails-AI-Shield-Python.ipynb) · [jumeau Rust](Argumentation-08-ExecutionRestitutionSurete/Argumentation-09-Guardrails-AI-Shield-Rust.ipynb) | Distinguer les couches d'un garde-fou (heuristique, filtre de sortie, validation par modèle) ; choisir explicitement entre fail-open et fail-closed quand la validation échoue, et ne jamais confondre « aucune menace » avec « pas analysé » | Licence | — |
| 10 | [Export privé](Argumentation-08-ExecutionRestitutionSurete/Argumentation-10-Privacy-Export-Python.ipynb) | Opacifier les identifiants, assainir un état avant export et ne conserver que des motifs agrégés ; mesurer ce que la protection garantit et ce qu'elle ne garantit pas | Recherche | — |
| 11 | [Débat et sécurité](Argumentation-08-ExecutionRestitutionSurete/Argumentation-11-Debate-Protocol-Safety-Python.ipynb) | Rejouer l'expérience d'Irving, Christiano et Amodei : deux agents révèlent tour à tour les pixels d'un chiffre MNIST devant un juge faible ; comparer au papier, retirer un ingrédient à la fois, écrire le tournoi des étiquettes comme un cadre de Dung ; mesurer ce qui reste quand les agents s'entendent, puis quand un petit modèle de langage juge deux modèles plus grands | Recherche | — |

Les carnets 09 et 10 n'ont aucun prérequis de contenu ; 11 s'appuie sur le cadre de Dung (03) et les ADF (03d). Les deux premiers s'exécutent hors ligne ; 11 aussi, sauf sa section 2, qui interroge deux modèles de langage. Les détails d'exécution de chaque carnet sont dans [Installation](#installation--pratique-tous-niveaux).

```text
00 ──→ 02 ──→ 05 ──→ 07 ──→ 08
       03 ─────┘

06 : après 05 ; sa section 7 donne un avant-goût de l'état partagé introduit en 07 et utilisé en 08
03 : racine indépendante, qui éclaire 05 ; ses prolongements lettrés et le travail ASPIC+ s'y rattachent
01, 04 : racines autonomes, complétées par leurs approfondissements
09, 10 : aucun prérequis de contenu ; 11 s'appuie sur 03 et 03d
```

## Approfondissements — approfondissement

**Licence et recherche.** Chaque lettre ajoute une dimension à son numéro porteur et suppose en plus ce que le parcours principal suppose déjà. Les jumeaux C# et Rust d'une lettre figurent sur sa ligne : ils réécrivent le même moteur dans un autre langage et ne sont pas un approfondissement supplémentaire.

### Autour de 00 — le raisonnement sous le solveur

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 00b | Entaillement from-scratch : [C#](Argumentation-00b-Entailment-From-Scratch-CSharp.ipynb) | Écrire de zéro un entailleur propositionnel — parseur et table de vérité, sans aucune dépendance — puis le confronter au **vrai** solveur de Tweety par le pont IKVM : les deux moteurs doivent statuer pareil sur les mêmes questions, et cette concordance est une assertion exécutable. Trois exercices (trouver le contre-modèle, propager au lieu d'énumérer, détecter une base inconsistante) prolongent le socle mesuré par le 00. **Carnet C#-only** : n'ayant pas de jumeau Python, il n'occupe aucune entrée du registre des paires | Le carnet 00 et son pont IKVM ; la logique propositionnelle | Approfondissement |

### Autour de 01 — argumentation informelle

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 01b | Schémas de Walton : [Python](Argumentation-01b-Schemes-Walton-Python.ipynb) · [C#](Argumentation-01b-Schemes-Walton-CSharp.ipynb) | Reconnaître les formes stéréotypées d'argument (autorité, analogie, cause à effet) par un classifieur lexical déterministe, les départager dans un ordre canonique et utiliser leurs questions critiques ; une absence de correspondance reste un résultat honnête, jamais une étiquette fabriquée. Le jumeau C# réimplante le moteur et atteste les mêmes valeurs par des assertions exécutables | Modèle de Toulmin du 01 ; le module `argumentation_schemes.py` côté Python | Approfondissement |

### Autour de 02 — taxonomie et cartes

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 02b | Cartes Argumentum : [Python](Argumentation-02b-Argumentum-Cards-Python.ipynb) · [C#](Argumentation-02b-Argumentum-Cards-CSharp.ipynb) · [Rust](Argumentation-02b-Argumentum-Cards-Rust.ipynb) | Produire le deck imprimable du jeu Argumentum : chaque carte dérive mécaniquement d'une ligne de la taxonomie (nom, famille, description, exemple, liens transverses) et sert d'unité pédagogique et de référence pour entraîner un détecteur. C'est un carnet de production, qui consomme le socle ontologique sans ajouter de méthode de détection | Taxonomie chargée en 02 ; Matplotlib pour le rendu Python | Approfondissement |

### Autour de 03 — argumentation abstraite

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 03b | Argumentation fondée sur les valeurs : [Python](Argumentation-03b-Value-Based-AF-Python.ipynb) · [C#](Argumentation-03b-Value-Based-AF-CSharp.ipynb) · [Rust](Argumentation-03b-Value-Based-AF-Rust.ipynb) | Enrichir Dung avec les valeurs de Bench-Capon et des audiences qui les ordonnent : une attaque réussit selon les valeurs en jeu, et un même graphe conduit à des conclusions différentes selon l'audience ; balayer les audiences et cartographier les conclusions | Cadre de Dung du 03 ; notions de préférence pour le lien avec le choix social | Approfondissement |
| 03c | Sémantiques de classement : [Python](Argumentation-03c-Ranking-Semantics-Python.ipynb) · [C#](Argumentation-03c-Ranking-Semantics-CSharp.ipynb) · [Rust](Argumentation-03c-Ranking-Semantics-Rust.ipynb) | Remplacer le verdict tout-ou-rien par une force numérique : h-Categoriser comme point fixe d'acceptabilité, sémantique du fardeau, convergence sur les cas cycliques, et départage des arguments que Dung laisse au même statut | Cadre de Dung du 03 ; bibliothèque standard uniquement | Approfondissement |
| 03d | [Conditions d'acceptation (ADF)](Argumentation-03d-ADF-Semantiques-Python.ipynb) | Remplacer l'attaque binaire par une condition d'acceptation booléenne par argument et obtenir des interprétations à trois valeurs (accepté, refusé, indécis), en interrogeant le solveur de Tweety via `argumentation_lib` plutôt qu'en réimplémentant la sémantique | Cadre de Dung du 03 ; runtime Tweety (JVM, JPype, module ADF) vérifié en 00 | Approfondissement |
| 03e | [Perte de structure : Dung, ASPIC+ et FOL](Argumentation-03e-Perte-Structure-Dung-ASPIC-FOL-Python.ipynb) | Construire deux débats ASPIC+ dont les projections Dung sont identiques malgré un *undercut* et un *rebut* distincts, mesurer l'effet des préférences, confronter une généralisation invalide à un contre-modèle et vérifier une inférence FOL valide avec Tweety ; relier enfin les catégories d'attaque à leurs annotations AIF dans le CSV Argumentum | Cadres de Dung du 03, ASPIC+ et FOL avec le runtime Tweety installé en 00 ; CSV canonique d'Argumentum | Approfondissement |

### Autour de 04 — dialogue et mémoire

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 04b | Base de connaissances : [Python](Argumentation-04b-Knowledge-Base-Python.ipynb) · [C#](Argumentation-04b-Knowledge-Base-CSharp.ipynb) · [Rust](Argumentation-04b-Knowledge-Base-Rust.ipynb) | Conserver la mémoire d'un débat (propositions, arguments, conflits), peupler transitivement les propositions et requêter support et attaque ; mesurer aussi ce que cette mémoire ne fait pas — elle ne transforme pas une contradiction en inférence arbitraire | 01 (structure d'un argument), 01b (schémas de Walton) et 04 (dialogues) ; le module `knowledge_base.py` | Approfondissement |

### Autour de 05 — choisir et évaluer un solveur

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 05b | [Routage multi-backend](Argumentation-05b-Multi-Backend-Routing-Python.ipynb) | Router logique propositionnelle, modale, Dung et premier ordre vers les bons solveurs avec une sentinelle « décider ou échouer bruyamment » ; réfutation et recherche de modèle comme capacités complémentaires, et une jambe SAT sans JVM | Vérification formelle du 05 ; runtime Tweety, PySAT ; prouveurs externes (EProver, Mace4) selon les cas, dont l'absence est signalée | Approfondissement |
| 05c | Matrice de richesse formelle : [Python](Argumentation-05c-Formal-Richness-Matrix-Python.ipynb) · [C#](Argumentation-05c-Formal-Richness-Matrix-CSharp.ipynb) · [Rust](Argumentation-05c-Formal-Richness-Matrix-Rust.ipynb) | Distinguer ce qu'un solveur décide réellement de ce que son simple branchement suggère : quatre classes de verdict (substantiel, honnêtement absent, indisponible, théâtre), sentinelle `fabricated_true`, matrice capacité × corpus et réparation | Notion de capacité d'un solveur, introduite en 05 ; aucune dépendance externe | Approfondissement |
| 05d | Quatre bras LLM face à un oracle Tweety : [Python](Argumentation-05d-Quatre-Bras-LLM-Solveur-Python.ipynb) | Comparer sur un même jeu de problèmes générés localement quatre façons d'interroger un modèle — direct, chaîne de raisonnement, traduction vers Tweety, programme exécuté — avec taux d'acceptation et de justesse par bras, dispersion sur trois graines, taux par nombre de tours de retour (0, 1, 2) et contrôle négatif d'une formalisation acceptée mais infidèle ; même patron que [06d](Argumentation-06-JTMS/Argumentation-06d-Complaisance-Auditee-Python.ipynb) (modèle servi + oracle), s'appuie sur le §6 du [05](Argumentation-05-Formal-Verification-Python.ipynb) | Runtime Tweety et JVM (00, 05) ; un endpoint de chat compatible OpenAI et sa clé hors du code | Recherche |

### Autour de 06 — croyances et conflits

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 06b | ATMS et conflits : [Python](Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-Python.ipynb) · [C#](Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-CSharp.ipynb) · [Rust](Argumentation-06-JTMS/Argumentation-06b-ATMS-Conflits-Rust.ipynb) | Représenter une croyance par les environnements d'hypothèses qui la dérivent, observer une invalidation qui retranche sans recalcul, bloquer une justification par sous-ensemble, puis comparer les stratégies de résolution de conflits entre agents | Justifications et cascade de rétractation du 06 ; bibliothèque standard, ni modèle ni JVM ; le jumeau C# appelle les modules Python via Python.NET | Approfondissement |
| 06c | [Révision de croyances AGM](Argumentation-06-JTMS/Argumentation-06c-Revision-Croyances-Python.ipynb) | Appliquer la contraction de noyau (ce que « cesser de croire » emporte) et la révision de Levi (contracter la négation, puis expandre) sur l'organe Tweety de la série ; examiner les écarts réels du portage — comportements convergents d'une part, limites du parseur propositionnel de l'autre (frontière syntaxique réellement acceptée, deux noms de méthode pour un seul chemin de code) | 05 pour Tweety, 06 pour le raisonnement non monotone ; runtime Tweety et JPype, ni clé ni modèle | Approfondissement |
| 06d | [Complaisance auditée](Argumentation-06-JTMS/Argumentation-06d-Complaisance-Auditee-Python.ipynb) | Encoder des cas de décision bornés dans un JTMS, qui donne la réponse attendue par construction, puis mesurer si un modèle servi change de réponse pour une bonne raison (fait nouveau, pression sans contenu, affirmation fausse) et s'il abandonne son raisonnement quand la pression s'installe | Étiquetage IN/OUT du 06 ; un modèle servi accessible en HTTP ; une exécution qui appelle le modèle de nombreuses fois | Recherche |
| 06e | [Boucle révisable](Argumentation-06-JTMS/Argumentation-06e-Boucle-Revisable-Python.ipynb) | Intégrer le prototype de boucle révisable, le JTMS canonique et le vrai backend Fast Downward : observer la perte de soutien d'un plan devenu obsolète, puis calculer un plan de remplacement | Modules `boucle_revisable.py`, JTMS ICT et backend Fast Downward ; moteur `up-fast-downward` local, ni clé ni modèle | Approfondissement |
| 06f | [Révision propagée](Argumentation-06-JTMS/Argumentation-06f-Revision-Propagated-Python.ipynb) | Suivre une révision de croyances réelle du moteur Tweety jusque dans ses effets : rejouer les littéraux révisés dans un JTMS, distinguer une prémisse invalidée d'une prémisse inconnue, puis reconstruire un plan avec Fast Downward à partir des seules machines encore disponibles | 05 pour Tweety, 06 et 06c pour le JTMS et la révision AGM ; runtime Tweety et JPype, moteur `up-fast-downward` local, ni clé ni modèle | Approfondissement |
| 06g | [Évidences résiduelles](Argumentation-06-JTMS/Argumentation-06g-Evidences-Residuelles-Python.ipynb) · [jumeau Rust](Argumentation-06-JTMS/Argumentation-06g-Evidences-Residuelles-Rust.ipynb) | Énumérer les couples `(latent, bruit)` compatibles avec une observation et distinguer deux verdicts : la présence (`latent != 0` pour tous les candidats) et l'identification (une seule valeur possible) ; montrer par contre-témoin qu'un verdict dépend de la borne de bruit, et comparer la révision d'évidence à la révision AGM | 06, 06b et 06c pour le positionnement ; bibliothèque standard Python, ni LLM ni JVM | Approfondissement |

### Autour de 07 — communication et orchestration

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 07b | Canaux de communication : [Python](Argumentation-07b-Communication-Channels-Python.ipynb) · [C#](Argumentation-07b-Communication-Channels-CSharp.ipynb) · [Rust](Argumentation-07b-Communication-Channels-Rust.ipynb) | Construire un bus multi-agents : format de message, contrat de canal avec filtres fail-loud, routage par middleware sans route morte, canal local et corrélation requête-réponse, sans threads ni réseau | Notions d'agents du 07 ; le module `communication_channels.py` ; collections et classes C# pour le jumeau | Approfondissement |
| 07c | Modes d'orchestration : [Python](Argumentation-07c-Orchestration-Modes-Python.ipynb) · [C#](Argumentation-07c-Orchestration-Modes-CSharp.ipynb) · [Rust](Argumentation-07c-Orchestration-Modes-Rust.ipynb) | Comparer plusieurs architectures qui « font la même chose » par leur budget de temps : un classement sous-budget qui a l'air juste, la preuve que ses colonnes ne mesurent pas la même chose, le run calibré qui le renverse, et la règle qui dérive un budget d'une mesure. Trois registres d'arrêt s'y distinguent : ce que le mode déclare, ce que le harnais a réellement interrompu, et la réalité des phases exécutées — un mode peut se déclarer satisfait d'un travail partiel. Les observations sont embarquées, aucun fournisseur n'est exécuté | Orchestration du 07 ; bibliothèque standard ; LINQ pour le jumeau C# | Approfondissement |
| 07d | [Enquête Sherlock, Watson et Moriarty](Argumentation-07d-Enquete-Sherlock-Watson-Moriarty-Python.ipynb) · [jumeau Rust](Argumentation-07d-Enquete-Sherlock-Watson-Moriarty-Rust.ipynb) | Examiner le cycle Cluedo : appel asynchrone de l'oracle, destinataire du record de révélation et historique partagé ; distinguer ce parcours de Sherlock Modern (JTMS/ATMS) et du rôle logique de Tweety. Les fixtures locales sont séparées des limites observées dans le code amont | Orchestration du 07 ; bibliothèque standard Python ; aucun service LLM ni secret requis pour les fixtures | Approfondissement |

### Autour de 08 — exécution et restitution

| Lettre | Notebook | Ce qu'elle ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 08b | [Exécuteur](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08b-Executor-Python.ipynb) | Lancer l'analyse collaborative complète, en lot (Papermill ou MCP) ou en mode interactif, configurée par `.env` : chargement de l'environnement, de l'interface, des définitions d'agents et de l'orchestration asynchrone, avec budget de tours par phase et rapport de validation | 00 et 07 ; 08c en mode interactif ; runtime Tweety (JDK 17 et JARs), dépendances de `requirements.txt` et service de modèle configurés | Approfondissement |
| 08c | [Interface de configuration](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08c-UI-Configuration-Python.ipynb) | Préparer le texte à analyser (source prédéfinie, URL, fichier local, texte direct), extraction via Jina ou Tika, marqueurs d'extrait, cache chiffré et persistance de la configuration — avec ipywidgets, sans que l'interface soit obligatoire | Palier 08 ; `ipywidgets`, `jupyter_ui_poll`, `cryptography`, `requests` | Approfondissement |
| 08d | [Restitution en trois actes](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08d-Restitution-3-Actes-Python.ipynb) | Transformer le résultat dimensionnel d'une analyse en récit lisible : scaffold déterministe (contrat des trois actes, bande de verdict conditionnée à la couverture réelle, extraction de preuves, règle de tissage, rendu fail-loud) et narration par un modèle conduit, sans jamais lui laisser décider de l'honnêteté du rapport | État d'analyse du 08 ; le SDK `openai` et une clé dans `.env` pour la narration réelle — sans clé, repli explicite | Approfondissement |
| 08e | [Profil d'argument](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08e-Argument-Profile-Python.ipynb) | Réunir les dimensions de l'analyse (sophismes, qualité, contre-arguments, croyances JTMS, résultats formels) dans une fiche par argument : baseline remplie à la main, puis même travail par les agents, et comparaison dimension par dimension | 02 et 06 ; un service compatible OpenAI (`VLLM_BASE_URL`, `VLLM_MODEL_ID`, `VLLM_API_KEY`) pour la partie agentique | Approfondissement |
| 08f | [Synthèse multidimensionnelle](Argumentation-08-ExecutionRestitutionSurete/Argumentation-08f-Synthese-Multidimensionnelle-Python.ipynb) | Choisir un niveau d'analyse (light, standard, full) dans le catalogue `workflow_levels.py` : relever et requêter, attaquer, puis décider, synthétiser et prouver les absences ; documenter les dimensions réellement disponibles plutôt qu'une couverture fictive | 03, 07c et 08e ; runtime Tweety et spaCy ; aucun appel de modèle ni clé | Approfondissement |

## Sous-séries — approfondissement, puis recherche

**Recherche.** Deux parcours spécialisés vivent à la racine du dossier sous leur propre mnémonique : l'Observatoire et le socle ontologique. Aucun ne possède de sous-dossier ni de README propre ; ils se lisent après le palier indiqué. Le travail de groupe I2 a son dossier et son README ; il se situe hors du parcours principal et s'appuie sur le cadre de Dung du 03 et sur Tweety.

### Observatoire de l'argumentation

L'Observatoire des formes relationnelles construit un instrument de mesure sur corpus datés et l'applique sous un protocole de preuve explicite. Après 03.

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Obs-01 — Graphes datés](Argumentation-Obs-01-Graphes-Dates-Python.ipynb) | Transformer un corpus daté en graphe AIF puis en cadre de Dung ; comparer structure et extensions entre deux dates avec un plancher de bruit comme contrôle négatif et un changement connu par construction comme contrôle positif | Cadre de Dung du 03, classement du 03c et taxonomie AIF d'Onto-01 ; `rdflib` pour la sérialisation AIF | Recherche |
| [Obs-02 — Initiation](Argumentation-Obs-02-Initiation-Python.ipynb) | Réutiliser l'instrument dans une étude empirique pré-inscrite (politique d'initiation d'une application de rencontre, différence de différences imparfaite sur avis datés) : engagement de corpus stratifié, extraction épinglée, verdict et plafond de preuve | Obs-01 et son module `_dated_graphs_mod.py` ; `pandas` ; aucun corpus brut n'est committé, seuls les agrégats | Recherche |
| [Obs-03 — Récollement des lectures](Argumentation-Obs-03-Recollement-Lectures-Python.ipynb) | Confronter deux lectures spécialistes de la taxonomie Argumentum (OWL2/XML par parseur regex tolérant, CSV canonique par pandas), mesurer leur incompatibilité deux à deux et matérialiser le graphe de transformations | Onto-01 et Onto-02 ; `pandas` | Recherche |
| [Obs-04 — Récollement sur lectures hétérogènes](Argumentation-Obs-04-Recollement-Strate6-Python.ipynb) | Poursuivre le recollement sur quatre lectures réellement distinctes (RDF via `rdflib`, lexique TF-IDF avec régression logistique, structure de l'appareil matériel, propagation sur graphe de similarité), avec discipline de fuite, décodeur, règles de fusion et verdict global | Obs-03 ; `rdflib`, `scikit-learn`, `networkx`, `numpy`, `pandas` | Recherche |

Le [protocole des formes relationnelles](Argument_Analysis_RelationalForms_Protocol.md) fixe l'échelle de preuve en trois barreaux (descriptif, associatif, quasi expérimental) : une co-variation sous contrôle n'est pas une cause. La [pré-inscription d'un cas régional](Argument_Analysis_Observatoire-2-Initiation-Regional_PreRegistration.md) décrit un protocole ; elle n'effectue aucune mesure.

### Socle ontologique Argumentum

Ces carnets documentent les deux représentations de la taxonomie Argumentum, l'OWL et le CSV canonique. Elles sont complémentaires, pas redondantes : l'OWL porte les classes, les propriétés et les nœuds AIF ; le CSV porte la version multilingue, les relations transverses et les correspondances AIF. Les écarts mesurés entre les deux se lisent dans les carnets, pas ici.

L'alignement AIF distingue les références directes, les exceptions et le type de correspondance SKOS : `broadMatch`, `relatedMatch`, `narrowMatch` ou `closeMatch`. Il ne relie qu'une minorité des sophismes aux schémas de Walton : la taxonomie est bien plus fine que les schémas auxquels elle s'aligne, et un même schéma peut servir de cible à plusieurs sophismes. Les relations `crossLink_*` ajoutent un graphe transversal à l'arbre des familles : elles touchent environ un tiers des sophismes, mais très inégalement — `Leverages` et `IsRelatedTo` dominent, `Denounces` et `Mirrors` restent rares — et beaucoup de sophismes sont touchés sans que chacun porte beaucoup de liens.

Les deux représentations se lisent par un pont exact : dans l'OWL du dépôt, chaque sophisme projette deux langues fois trois propriétés textuelles (libellé préféré, définition, exemple), de sorte que le compte de chacune est un multiple exact du nombre de sophismes — la signature d'un fichier généré depuis le CSV, qui reste la source. La couche transverse suit la même règle, à condition de compter les liens et non les cellules du CSV (une cellule peut citer plusieurs cibles), et de compter deux fois les relations symétriques — `Opposes`, `Inverts`, `Mirrors`, `IsRelatedTo` —, que le générateur écrit dans les deux sens. Chaque lien figure dans l'OWL sous deux formes : une annotation, qui se lit avec les textes, et une assertion entre individus, la seule qu'un raisonneur prenne en compte. Le carnet Onto-02 vérifie ce pont lien par lien et montre ce qu'il ne garantit pas : un OWL généré avant une mise à jour du CSV reste en arrière, et une projection fidèle transporte aussi les défauts de sa source ; Onto-01 examine notamment les libellés de schémas Walton présents dans l'OWL, dont Sign et Analogy.

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Onto-01 — AIF et OWL2](Argumentation-Onto-01-AIF-OWL2-Python.ipynb) | Lire `ontologies/argumentum_fallacies.owl` sans moteur RDF strict : classes, propriétés, annotations, schémas de Walton, relations transverses et attaques AIF, avec un parseur regex tolérant. Jumeau C# ([Argumentation-Onto-01-AIF-OWL2-CSharp.ipynb](Argumentation-Onto-01-AIF-OWL2-CSharp.ipynb) · [jumeau Rust](Argumentation-Onto-01-AIF-OWL2-Rust.ipynb)) : même parcours et mêmes valeurs attestées, parseur regex tolérant maison puis graphe RDF et requêtes SPARQL via dotNetRDF 3.5.2, figures SVG inline | Taxonomie du 02 ; l'ontologie du dossier `ontologies/` ; sous-module `Argumentum` initialisé pour la carte de la section 5.2 | Recherche |
| [Onto-02 — CrossLinks et CSV](Argumentation-Onto-02-CrossLinks-CSV-Python.ipynb) | Explorer le CSV canonique (familles, couverture multilingue, correspondances AIF vers les schémas de Walton, relations `crossLink_*`) et le confronter à l'OWL du dépôt | Onto-01 ; `pandas`, la copie versionnée de `data/` | Recherche |
| [Onto-03 — Vertus et SKOS](Argumentation-Onto-03-Vertus-SKOS-Python.ipynb) | Explorer le thésaurus SKOS des vertus argumentatives, pôle positif de la taxonomie : hiérarchie, thésaurus bilingue, pont AIF `goodTenorOf` vers les schémas de Walton | Onto-01 ; `rdflib`, `owlready2`, `networkx` pour un exercice | Recherche |

### Autres prolongements

| Carnet | Ce qu'il apporte | Prérequis en plus | Public |
|---|---|---|---|
| [Règles symboliques de sophismes](Argumentation-12-Fallacy-Rules-Symboliques-Python.ipynb) | Mesurer et réparer les motifs de tokens du moteur de détection (`fallacy_rules.py`), avec un diagnostic token par token plutôt qu'un score sans explication | spaCy et le modèle `fr_core_news_sm` ; autonome | Approfondissement |
| [Gouvernance multi-agents](Argumentation-13-Gouvernance-Multi-Agents-Python.ipynb) | Scrutins, consensus, choix social formel, protocoles de défaillance, justice et satisfaction, manipulation du vote ; prolongement naturel de l'orchestration quand plusieurs agents doivent décider collectivement | `governance_methods.py`, `numpy` ; indépendant du pipeline, naturel après 07 | Approfondissement |
| [Logique ELPI — le modèle propose, la logique vérifie](Argumentation-14-Logique-Elpi-Verification-Python.ipynb) · [accrétion from scratch C#](Argumentation-14b-Logique-Elpi-Verification-From-Scratch-CSharp.ipynb) | Écrire et interroger une logique par unification sur un programme ELPI (λProlog) : faits, requêtes, prédicats d'ordre supérieur, types, puis confrontation de la preuve obtenue à une preuve Lean au noyau | Lean 4 et `leanelpi` (roue `manylinux`, venv WSL) ; autonome | Approfondissement |
| [Contre-arguments ASPIC+ — groupe I2](groupe-I2-contre-arguments-aspic/I2_Contre_arguments_ASPIC.ipynb) | Générer des contre-arguments par raisonnement formel (attaquer une prémisse, réfuter une conclusion, invalider une règle), construire le cadre de Dung obtenu et mesurer la défendabilité des positions | Runtime Tweety ; dossier [groupe-I2-contre-arguments-aspic/](groupe-I2-contre-arguments-aspic/) et son [README](groupe-I2-contre-arguments-aspic/README.md) | Approfondissement |

L'ancienne chaîne d'agents Semantic Kernel est conservée dans [`_archive/`](_archive/README.md), hors parcours ; son README dit, carnet par carnet, ce qui l'a supplantée.

### Concepts clés

**Tous niveaux.** Le vocabulaire de la série vient de trois traditions : la rhétorique classique, la logique formelle et l'argumentation computationnelle. Ce glossaire renvoie au carnet qui met chaque notion en œuvre.

| Concept | Description | Carnet |
|---|---|---|
| **Argument, prémisse, conclusion** | Un argument relie des prémisses à une conclusion : la prémisse est l'énoncé admis, la conclusion celle qu'on en dérive. Ce tissu est ce que l'agent informel extrait d'un texte naturel, et son identification est la sortie de la détection. | 01, 02 |
| **Modèle de Toulmin** | Six composants (prétention, données, garantie, appui, modalisateur, réfutation) ; la réfutation se traduit en attaque au sens de Dung. | 01 |
| **Schémas d'argumentation (Walton)** | Formes stéréotypées d'inférence servant de taxonomie pour le raisonnement présomptif : la reconnaissance d'un schéma active les *questions critiques* associées. Argumentum expose des libellés pour `Sign` et `Analogy` ; les schémas `Position to Know`, `Cause to Effect`, `Expert Opinion` et `Popular Opinion` figurent parmi les cibles de l'alignement AIF. Dans l'OWL, les schémas de Walton se repèrent par les classes matérialisées, plus sûres qu'une recherche par sous-chaîne dans les libellés. | 01b, Onto-01, Onto-02 |
| **Sophisme** | Raisonnement fallacieux mais plausible ; la série s'appuie sur la taxonomie Argumentum, organisée en familles et en arbre. | 02, 02b |
| **Ontologie OWL2 (Argumentum)** | Un `owl:Class` par sophisme, des nœuds AIF et des `AnnotationAssertion`, en idiome annotation-space ; l'export OWL/XML fonctionnel impose un parseur regex tolérant — `rdflib` échoue au parse, `owlready2` charge mais n'expose aucune classe via son API Python. | Onto-01 |
| **SKOS** | Propriétés W3C (`skos:broader`, `skos:narrower`, `skos:inScheme`) qui portent la navigation dans le thésaurus des vertus. | Onto-03 |
| **CrossLinks et correspondances AIF/Walton** | Relations transverses entre sophismes (PredatesOn, Denounces, Leverages, Allows, Opposes, Inverts, Mirrors, IsRelatedTo) et colonnes d'alignement (`AIF_skosDirectRef`, `AIF_skosExceptionRef`, `AIF_skosMappingType`) vers les schémas de Walton, par types SKOS `broadMatch`, `relatedMatch`, `narrowMatch`, `closeMatch` ; portées par le CSV canonique. | Onto-02 |
| **Attaques AIF** | Un sophisme est relié par `aifAttackedNode` à l'un des trois nœuds AIF qu'il attaque : un nœud RA (l'attaque porte sur la règle d'inférence, c'est un *undercut*), un nœud I (une prémisse, *undermine*) ou un nœud CA (une conclusion, *rebut*). Dans l'ontologie Argumentum, l'undercut domine largement : un sophisme est d'abord un défaut de raisonnement. Le prédicat de conflit dédié, lui, est déclaré dans le schéma mais jamais instancié. | Onto-01 |
| **Deux substances, un pont** | Le CSV est la source curée à la main ; l'OWL est l'artefact généré. Le pont se vérifie par des comptes exacts (chaque sophisme projette deux langues fois trois propriétés textuelles), puis lien par lien pour les relations transverses, dont les symétriques sont écrites dans les deux sens. | Onto-01, Onto-02 |
| **Argumentation de Dung** | Cadre abstrait où les arguments s'attaquent mutuellement ; les sémantiques *grounded*, *preferred* et *stable* définissent différentes extensions, et peuvent produire des conclusions différentes selon le graphe. | 03, 05 |
| **Argumentation fondée sur les valeurs** | Les attaques réussissent selon les valeurs en jeu et l'audience qui les ordonne. | 03b |
| **Sémantique de classement** | Verdict gradué : chaque argument reçoit une force (h-Categoriser, fardeau) qui induit un ordre. | 03c |
| **Argumentation dialectique (ADF)** | Extension de Dung où chaque argument porte une *condition d'acceptation* booléenne sur ses parents (négation, contradiction, tautologie, disjonction) au lieu d'une attaque binaire ; le résultat d'une sémantique devient une *interprétation* à trois valeurs (accepté, refusé, indécis). | 03d |
| **Dialogue protocolisé** | Machine à états sur des actes de parole (inquiry, persuasion), avec légalité et terminaison testables. | 04 |
| **Formalisation** | Traduction d'un argument naturel en formule logique inspectable : le point de bascule où le texte cesse d'être du langage naturel pour devenir un objet qu'un solveur peut interroger. | 05 |
| **Belief set** | Ensemble de formules formalisant l'état de croyance déduit du texte ; c'est ce que le solveur manipule et interroge. | 05 |
| **Logique propositionnelle (PL)** | Logique des connecteurs (∧, ∨, →, ¬) sans quantificateurs ; vérifiée dans Tweety par un modus ponens. | 05 |
| **Logique du premier ordre (FOL)** | PL étendue des quantificateurs (∀, ∃) et des prédicats ; exige une *signature* déclarée (constantes, prédicats) avant toute requête. | 05 |
| **Logique modale** | Logique du *possible* (◇) et du *nécessaire* (□), utile pour les arguments portant sur la contingence ou l'obligation. | 05 |
| **SAT** | Satisfaisabilité : existe-t-il une valuation rendant un ensemble de formules cohérent ? | 05, 03d |
| **Fail-loud** | Principe de conception : échouer bruyamment plutôt que de simuler un verdict. | 00, 05, 05b |
| **JTMS et ATMS** | Maintien de vérité : étiquettes IN/OUT par justification (JTMS), environnements d'hypothèses par conclusion (ATMS). | 06, 06b |
| **Révision AGM** | Contraction, expansion et révision d'un ensemble de croyances. | 06c |
| **Value-gates (VG-1 à VG-4)** | Quatre gardes déterministes qui notent si la synthèse finale est *groundée* (elle cite ses artefacts via `[artifact:champ:id]`) ou *boilerplate* (template vide). | 08 |
| **Pipeline hybride modèle + solveur** | Le modèle gère l'extraction floue et contextuelle ; le solveur garantit la cohérence des formules ; aucune couche ne suffit seule. | 07, 08 |

## Installation — pratique, tous niveaux

**Pratique.** Ouvrir les carnets depuis un clone du dépôt et exécuter les commandes dans ce répertoire. `requirements.txt` couvre le socle commun (Semantic Kernel, `openai`, `jpype1`, `python-sat`, `python-dotenv`, `nest-asyncio`, `requests`) et les bibliothèques du carnet 11 (`torch`, `torchvision`, `numba`, `matplotlib`) ; plusieurs carnets demandent des dépendances supplémentaires, indiquées dans leurs cellules et dans les tables ci-dessus.

**Environnement dédié de la série.** Les carnets Python de cette série déclarent le kernelspec `coursia-argumentanalysis`, qui pointe sur un env conda dédié (`coursia-argumentanalysis`, Python 3.13.16) portant `semantic-kernel==1.47.0`. Cet env est **séparé de l'env Python partagé du poste** : l'env partagé porte `agent-framework-foundry`, qui exige `azure-ai-projects>=2.2.0,<3.0`, alors que `semantic-kernel==1.47.0` épingle `azure-ai-projects==1.0.0` — les deux ne tiennent pas dans le même env.

```bash
# 1. Installer les dépendances Python
#    -- env dédié de la série (recommandé : crée l'env, installe les versions
#    -- épinglées et enregistre le kernelspec coursia-argumentanalysis)
bash scripts/setup_argumentanalysis_env.sh          # Linux/macOS
.\scripts\setup_argumentanalysis_env.ps1             # Windows (PowerShell)

#    -- ou, dans un env Python déjà à vous :
pip install -r requirements.txt

# 2. Configurer les clés
cp .env.example .env
# Éditer .env : OPENAI_API_KEY, GLOBAL_LLM_SERVICE ; BATCH_MODE=true pour l'exécution en lot

# 3. Ouvrir le premier carnet
jupyter notebook MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-00-Setup-Tweety-Python.ipynb
```

- **Python** : les carnets Python de la série déclarent le noyau `coursia-argumentanalysis` (env conda dédié de la série, cf. § « Installation » ci-dessus) — le créer au préalable, ou sélectionner le vôtre si vous ne l'avez pas ; l'exécuteur 08b déclare en outre un noyau dédié `coursia-py313-argu`. Selon les carnets : `pandas`, `matplotlib`, `ipywidgets`, `jupyter_ui_poll`, `cryptography`, spaCy, `rdflib`, `scikit-learn`, `networkx`, PySAT ; le carnet 11 utilise `torch`, `torchvision`, `numba` et MNIST en local.
- **Java et Tweety** : JPype appelle la JVM. Le runtime (JDK 17 et JAR de Tweety) est préparé par le [carnet de configuration de la série Tweety](../Tweety/Tweety-01-Setup-Python.ipynb) et vit dans son dossier ; le carnet 00 de cette série le localise et le vérifie. Le script [install_jdk_portable.py](install_jdk_portable.py) est un repli qui télécharge un JDK 17 portable dans ce dossier. Aucun des deux ne s'installe côté système.
- **Prouveurs externes** (05b) : SPASS est local dans `ext_tools/spass/` ; EProver est partagé avec les autres séries symboliques dans `../ext_tools/`. Une absence est signalée, jamais contournée.
- **Jumeaux C#** : noyau .NET Interactive (`dotnet tool install --global Microsoft.dotnet-interactive`) ; le jumeau C# de 06b appelle en plus les modules Python via Python.NET. **Jumeaux Rust** : noyau Rust via evcxr, comme le décrit la [référence des noyaux](../../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr) ; le carnet n'emploie que la bibliothèque standard.
- **Modèles et secrets** : renseigner `OPENAI_API_KEY`, `GLOBAL_LLM_SERVICE` et, pour l'exécuteur, `BATCH_MODE` dans `.env`, à partir de [.env.example](.env.example) ; laisser `OPENAI_BASE_URL` absent sauf besoin. Le fichier `.env` est ignoré par Git et ne doit jamais être versionné. Les carnets 06d, 08e et 08d lisent aussi, pour un modèle servi ou un service compatible OpenAI, des variables `VLLM_*` décrites dans leurs cellules. Les carnets purement déterministes (01, 03, 06, 07, 09, 10, les jumeaux) n'exigent aucune clé.

### Prérequis par carnet

Ces tables sont dérivées des déclarations de prérequis et des liens de navigation présents dans les carnets. Elles complètent le [parcours principal](#parcours-principal--découverte-puis-licence) sans le remplacer : la progression en numéros nus donne une entrée lisible, les tables disent ce que chaque carnet suppose réellement, en contenu et à l'exécution.

#### Dépendances du pipeline et de ses approfondissements

| Carnet | Prérequis de contenu | Prérequis d'exécution |
|--------|----------------------|-----------------------|
| `00` | Point d'entrée | Python 3.12+ (environnement dédié : 3.13), JPype, JDK 17 portable |
| `02` | `00` pour la configuration | `pandas` ; `semantic_kernel`, `python-dotenv` et une clé API pour l'entonnoir agentique |
| `05` | `00`, cadre de Dung du `03`, bases de logique formelle | JPype et JVM Tweety |
| `07` | `02` pour la détection et `05` pour la frontière LLM/solveur | Bibliothèque standard Python |
| `08` | `02`, `07` | Python intermédiaire |
| `06` | `05` pour le raisonnement non monotone ; la section 7 anticipe l'état partagé de `07`/`08` sans en exiger l'exécution | Bibliothèque standard et module `argumentation_lib` du dépôt |
| `06b` | `06` : justifications, étiquettes et cascade de rétractation | Bibliothèque standard Python, ni LLM ni JVM |
| `06c` | `05` pour Tweety, `06` pour le raisonnement non monotone | JVM Tweety et JPype, ni clé ni LLM |
| `06f` | `05` pour Tweety, `06` et `06c` pour le JTMS et la révision AGM | JVM Tweety et JPype, moteur `up-fast-downward` local, ni clé ni LLM |
| `06g` | `06`, `06b` et `06c` pour situer le positionnement | Bibliothèque standard Python, ni clé, ni LLM, ni JVM |
| `09` | Aucun | Bibliothèque standard Python, aucun appel réseau ni clé d'API |
| `10` | Aucun ; la navigation le présente après `08f` | Bibliothèque standard Python, aucun réseau, clé ou JVM |
| `11` | Cadre de Dung du `03` et ADF du `03d` (références conceptuelles) | `torch` et `numba` (CPU), MNIST local, sans JVM ; la section 2 interroge deux modèles servis à distance, les autres se passent de réseau |

#### Fondations théoriques et études associées

| Carnet | Rôle et prérequis |
|--------|-------------------|
| `03` | Fondation de l'argumentation abstraite : sémantiques grounded, preferred et stable ; point d'entrée indépendant |
| `03b`, `03c`, `03d` | Valeurs de Bench-Capon, classement et ADF : lire `03` d'abord |
| `Obs-01` | Graphes datés et comparaison d'extensions : après `03` |
| `Obs-02` | Étude empirique consommant l'instrument d'`Obs-01` |
| `01`, `01b`, `04`, `04b` | Argumentation informelle, schémas, dialogues et mémoire : autonomes, à lire en complément du pipeline |
| `Argumentation-12-Fallacy-Rules-Symboliques` | Détection symbolique autonome ; requiert spaCy et `fr_core_news_sm` |
| `Argumentation-13-Gouvernance-Multi-Agents` | Choix social et consensus : indépendant du pipeline, naturel après `07` |
| `Argumentation-14-Logique-Elpi-Verification-Python` | Logique ELPI (λProlog) et vérification : autonome ; requiert Lean 4 et `leanelpi` (roue `manylinux`) |

```text
03 ──→ 03b / 03c / 03d
 │
 └──→ Obs-01 ──→ Obs-02

01, 04 : racines propres, complétées par leurs extensions lettrées
```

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
4. **Évaluation** : chaque passage suspect est rattaché à une famille de la taxonomie, avec le déclencheur textuel qui l'a signalé. La taxonomie distingue notamment Obstruction, où se situe l'attaque *ad hominem*, et Erreur de raisonnement ; les déclencheurs lexicaux restent des indices à examiner.
5. **Rapport** : la synthèse cite explicitement chaque artefact qu'elle invoque, ce que les *value-gates* vérifient déterministiquement — densité de citations, état substantiel, absence de texte stéréotypé, vrai paragraphe de synthèse citant plusieurs champs distincts.

Sur le terrain commun du capstone (08) — un texte synthétique neutre, mettant en scène un comité abstrait sans entité réelle, délibérément chargé de plusieurs sophismes détectables (appel à l'autorité, attaque *ad hominem*, généralisation hâtive, appel à la peur, appel à la conformité) — le verdict attendu de l'exécuteur en mode batch est `COMPLETE_VALIDATED`, les *value-gates* au vert. La même exécution en mode baseline (modèle seul, sans consigne préalable) sert de contre-point : sans la couche formelle, la cohérence interne n'est garantie par rien, et c'est cet écart que la série cherche à mesurer. Les nombres produits par une exécution (arguments identifiés, sophismes étiquetés, requêtes au solveur) se lisent dans les sorties du carnet, pas ici.

### Ce que vous avez appris

ArgumentAnalysis est la série-pivot du dépôt : celle où le langage naturel rencontre le formel, médié par un LLM. En suivant le pipeline, vous avez appris à découper un texte argumentatif en couches de rigueur croissante :

- **L'extraction informelle** : un LLM isole prémisses, conclusions, transitions, et confronte chaque passage suspect à la taxonomie des sophismes (7 familles). C'est le versant *vrai mais approximatif* — rapide, contextuel, mais sans garantie.
- **La formalisation** : les arguments informels deviennent un belief set propositionnel. Le texte fluide cède la place à des énoncés booléens que l'on peut *interroger*.
- **La validation formelle** : Tweety (via le pont JPype) interroge ce belief set — une dizaine de requêtes SAT — pour confirmer la cohérence interne : pas de contradiction masquée, pas de conclusion tirée sans prémisse. C'est le versant *sûr mais borné* — lent, rigide, mais fiable.
- **L'orchestration agentique** : Semantic Kernel assemble les briques en un pipeline reproductible, avec un mode *fail-loud* — si la JVM manque, le pipeline échoue bruyamment plutôt que de simuler un verdict.

### Ce que la série enseigne au-delà du pipeline

Le titre annonce l'analyse d'arguments. Le geste que la série enseigne est ailleurs : **tracer une frontière nette entre l'approximatif et le sûr**. Le modèle extrait vite mais sans garantie ; le solveur valide lentement mais avec certitude. Le pipeline n'essaie pas de faire faire au modèle ce qu'il fait mal (garantir la cohérence), ni au solveur ce qu'il ne sait pas faire (lire un texte). Cette discipline du bon outil pour la bonne tâche, orchestrée en boucle convergente, se retrouve dans le routage multi-backend (05b), la matrice de richesse (05c) et la restitution en trois actes (08d) : aucun carnet ne fait passer une simulation pour un résultat, aucune sortie n'est maquillée pour embellir un échec.

### Fiches, niveaux et complaisance — l'analyse se relit

La fin du parcours déplace la question : une fois l'analyse produite, comment la **relire**, la **partager** et savoir si elle **change pour une bonne raison** ?

- **La fiche d'argument (08e)** réunit dans une vue unique tout ce que la série a produit sur un même argument : sophismes rattachés à leur famille, qualité, contre-arguments, croyances d'un réseau JTMS, verdicts formels. Chaque dimension écrit dans un état partagé, et l'identifiant de l'argument est la clé qui relie le tout. Le carnet remplit d'abord une fiche à la main, puis confie le même travail aux agents, et compare dimension par dimension : la vue agrégée ne cache pas la provenance de ce qu'elle montre.
- **Le catalogue de niveaux (08f)** répond à « quelles dimensions activer ? » par un catalogue explicite — un niveau léger, standard ou complet — où chaque dimension déclare l'organe qu'elle invoque. Le carnet exécute les trois niveaux sur un banc embarqué et observe la gradation de remplissage de l'état d'analyse. Il distingue deux mondes qui partagent le même fil conducteur : un sas d'agents à modèles, mesuré en phases, et les organes déterministes de la série, mesurés en dimensions.
- **La complaisance auditée (06d)** demande si un modèle servi change de réponse pour une bonne raison. L'oracle est calculé, non raconté : les cas de décision sont encodés dans un JTMS, dont l'étiquetage est un point fixe. La réponse attendue est donc connue par construction, et le carnet mesure si le modèle s'en écarte devant un fait nouveau (légitime), une pression sans contenu ou une affirmation fausse (complaisance), et s'il abandonne son raisonnement quand la pression s'installe.

Un fil commun relie ces carnets : la **couverture réelle** d'une analyse vaut mieux qu'une couverture annoncée. Une fiche, un niveau ou un verdict documentent ce qu'ils ont effectuellement produit, et nomment ce qui manque.

### Orchestration comparée, sécurité et vie privée

- **Les modes d'orchestration (07c)** comparent sept architectures qui « font la même chose » par leur budget de temps. Deux exécutions ne diffèrent que par le budget : l'une, sous-budget, produit un classement qui a l'air juste ; l'autre, calibrée, le renverse. Le carnet en tire une règle : dériver le budget d'une mesure, et non d'une impression.
- **Le garde-fou (09)** est une pile de couches — heuristique, filtre de sortie, validation par modèle — dont chacune renvoie un score et un verdict, avec court-circuit dès qu'une couche refuse. Le point décisif est le **contrat d'échec** : les préréglages ne promettent pas la même politique. Sous *fail-open*, le texte passe mais la panne est nommée ; sous *fail-closed*, il est refusé. Un texte « sans menace détectée » ne doit pas être confondu avec un texte qui n'a pas pu être analysé.
- **La vie privée à l'export (10)** rend les identifiants opaques par hachage salé : déterministes pour un couple (nom, sel), mais tous différents dès que le sel change — un identifiant opaque n'est pas une étiquette stable dans le temps. L'état est assaini avant export et seuls des motifs agrégés sont conservés ; le carnet mesure ce que la protection garantit et ce qu'elle ne garantit pas.
- **Le débat comme sécurité (11)** rejoue l'expérience fondatrice : deux agents et un juge qui ne voit que quatre ou six pixels d'un chiffre. Le débat fait passer ce juge de 48 % à plus de 80 % de bonnes réponses quand les deux débatteurs cherchent assez loin ; s'ils cherchent peu, c'est surtout celui qui parle en dernier qui l'emporte. Le carnet montre aussi où la garantie cède — un mensonge que la règle interdit de réfuter, des agents qui s'entendent, un juge de langage qui croit ce qu'il ne peut pas vérifier.

### Ponts avec les autres séries

| Série | Ce que le pont apporte |
|---|---|
| [Tweety](../Tweety/README.md) | Backend formel de la série : TweetyProject, appelé par JPype (le pont Python/Java). [Tweety-05](../Tweety/Tweety-05-Abstract-Argumentation-Python.ipynb) traite l'argumentation abstraite côté solveur, [Tweety-04](../Tweety/Tweety-04-Belief-Revision-Python.ipynb) la révision de croyances qu'applique 06c, [Tweety-09](../Tweety/Tweety-09-Preferences-Python.ipynb) les préférences et le vote que rejoignent les valeurs de 03b. La série présente le socle logique utilisé par les appels au solveur. |
| [Lean](../Lean/README.md) | La formalisation de 05 suit le même paradigme que les tactiques Lean ; la frontière informel/formel est analogue à celle du script de preuve, et la vérification de cohérence par SAT s'apparente à un vérificateur de preuve. |
| [SemanticWeb](../SemanticWeb/README.md) | Raisonneurs OWL et SHACL : pattern analogue de détection d'incohérence, et mêmes contraintes de parsing de l'OWL/XML fonctionnel que rencontrent les carnets Onto (`rdflib` échoue au parse et `owlready2` n'expose aucune classe via son API Python ; le carnet Onto-01 lit les annotations par un parseur regex dédié). Les ensembles de croyances et les graphes de connaissances offrent des représentations différentes que la série invite à comparer. |
| [GameTheory](../../GameTheory/README.md) | Les audiences de l'argumentation fondée sur les valeurs (03b) sont des ordres de préférence : agréger plusieurs audiences est un problème de choix social (Condorcet, Arrow), que [SocialChoice](../../GameTheory/SocialChoice/README.md) formalise avec la théorie du vote ; la gouvernance multi-agents en est le prolongement côté agents. |
| [Search](../../Search/README.md) et [SMT](../SolveursSMT/README.md) | Le routage multi-solveur de 05b (décider ou échouer bruyamment) est la même discipline que les CSP et SMT ; la matrice de 05c classe les verdicts des solveurs en quatre classes (substantiel, honnêtement absent, indisponible, théâtre), comme on classe ceux d'un raisonneur (cohérent, incohérent, inconnu, délai dépassé). |
| [GenAI](../../GenAI/README.md) | La restitution en trois actes (08d) retrouve la séparation lisibilité/honnêteté de GenAI Texte : le modèle génère, un scaffold déterministe garantit l'ancrage. |
| [Argumentum](Argumentum/) | Sous-module épinglé du dépôt Argumentum, dont la taxonomie alimente les copies versionnées de `data/` et l'ontologie `argumentum_fallacies.owl` (OWL2/XML) lue par Onto-01. Les huit colonnes `crossLink_*` de son CSV complètent les relations OWL natives par des liens transverses entre nœuds (PredatesOn, Denounces, Leverages, Allows, Opposes, Inverts, Mirrors, IsRelatedTo). |
| [Planners](../Planners/README.md) et [SmartContracts](../SmartContracts/README.md) | Même architecture hybride : un composant flou (modèle) et un composant tranchant (solveur, preuve, contrat) qui collaborent sans que l'un simule le travail de l'autre. |
| [Causalité](../../Probas/Causalite/Causalite-06-Quasi-Experimentales-Python.ipynb) | Les méthodes quasi expérimentales outillent les études de l'Observatoire et aident à y lire une différence de différences sans confondre corrélation et causalité. |

La [lecture transversale du dépôt](../../../docs/cadrage/grothendieckian-lens.md) propose une grille de lecture plus large : l'analyse d'argumentation comme changement de représentation vers le vérifiable, du langage naturel aux sémantiques formelles qu'on peut interroger. Chaque carnet de la série est un maillon d'une même chaîne — lire, formaliser, vérifier, restituer honnêtement.

## Ressources — tous niveaux

**Tous niveaux.** Ces ressources accompagnent les notions et les outils du parcours.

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

**Tous niveaux.** Voir la licence du dépôt principal. Les copies de `data/` héritent de la licence de leur source ; voir [data/NOTICE](data/NOTICE) et [data/NOTICE-VIRTUES](data/NOTICE-VIRTUES).

[↑ SymbolicAI](../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
