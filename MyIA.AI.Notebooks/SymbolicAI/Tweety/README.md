# TweetyProject — raisonner avec des connaissances explicites

[↑ SymbolicAI](../README.md) | [SemanticWeb →](../SemanticWeb/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI-Tweety
pedagogical_count: 41
breakdown: Tweety=41
maturity: BETA=39, ALPHA=2
-->

**Ce que vous y apprenez.** Cette série découvre l'intelligence artificielle symbolique avec [TweetyProject](https://tweetyproject.org/). TweetyProject est une collection de bibliothèques Java couvrant plusieurs domaines. Le décompte exact des notebooks et leur maturité figurent dans le catalogue généré ci-dessus ; la série cible la version **Tweety 1.30**.

- **Logiques formelles** : Propositionnelle, Premier ordre, Modale, Description, QBF
- **Argumentation computationnelle** : Dung, ASPIC+, DeLP, ABA, ADF
- **Révision de croyances** : AGM, Mesures d'incohérence, MUS/MCS
- **Agents et dialogues** : Multi-agents, Protocoles argumentatifs
- **Préférences et vote** : Ordres de préférence, Agrégation

## Série en quelques mots

**Découverte.** **À qui s'adresse cette série** : étudiants en IA, chercheurs en argumentation computationnelle, développeurs intéressés par le raisonnement formel, et tout curieux souhaitant comprendre les bases mathématiques derrière le raisonnement explicite. Aucun prérequis en logique formelle n'est supposé : les concepts sont introduits progressivement, des opérateurs propositionnels de base jusqu'aux sémantiques d'argumentation les plus avancées.

À l'heure des modèles statistiques et des LLMs, pourquoi étudier ces logiques symboliques ? Parce qu'elles apportent ce que l'apprentissage seul ne garantit pas : un raisonnement **explicite, vérifiable et explicable**. L'argumentation computationnelle (cadres de Dung, ASPIC+, ABA) modélise la façon dont des agents confrontent des arguments, gèrent les contradictions et aboutissent à des conclusions justifiées — avec des applications en raisonnement juridique, en aide à la décision, en négociation multi-agents, et de plus en plus comme couche de contrôle au-dessus des LLMs (détecter les incohérences, structurer un débat). La révision de croyances (AGM) formalise comment un agent rationnel met à jour ses connaissances face à une information nouvelle ou contradictoire. L'intérêt de TweetyProject est de réunir tous ces formalismes sous un même toit : on expérimente d'une logique à l'autre sans avoir à réimplémenter chaque solveur.

Le pitch de Tweety tient en un mot : **explicabilité**. Là où un LLM produit une réponse, Tweety produit un *argument* — une chaîne de raisonnement inspectable, attaquable, défendable. Les logiques changent (propositionnelle, FOL, modale, DL), les *frameworks* changent (Dung, ASPIC+, ABA), mais l'exigence reste — *raisonner de façon transparente, pas opaquement*. C'est elle que vous emportez au-delà de cette série, et c'est ce qui fait de l'IA symbolique un garde-fou naturel pour l'IA générative.

### Symbolique vs. Statistique

Pour comprendre où se positionne cette série, voici une comparaison entre les approches symbolique et statistique de l'IA :

| Aspect | IA Symbolique (TweetyProject) | IA Statistique (ML/LLMs) |
|--------|-------------------------------|--------------------------|
| **Représentation** | Logiques formelles (PL, FOL, DL) | Vecteurs embeddings, poids neuronaux |
| **Raisonnement** | Déduction formelle, vérification | Inférence probabiliste, approximation |
| **Vérifiabilité** | Preuves mathématiques, solveurs | Benchmarks empiriques, statistiques |
| **Explicabilité** | Chaînes de raisonnement lisibles | Boîte noire, attention maps |
| **Incohérence** | Détection MUS/MCS, SAT solver | Gradient instability, divergence |
| **Force** | Garanties de correction | Adaptabilité, généralisation |
| **Limite** | Complexe à grande échelle | Manque de garanties formelles |

Cette série ne propose pas de choisir l'un ou l'autre, mais de **comprendre les deux**. L'intersection est d'ailleurs le front actif de la recherche : argumentation pour contrôler les LLMs, logiques neuronales, vérification formelle de modèles génératifs.

## Comment lire ce README

**Tous niveaux.** Le dépôt se lit à trois vitesses ([choisir sa vitesse de lecture](../../../README.md#choisir-sa-vitesse-de-lecture)) ; la série Tweety aussi :

| Vitesse | Vous voulez… | Lisez… |
|---|---|---|
| **Découverte** | comprendre ce que Tweety peut faire pour vous | [Série en quelques mots](#série-en-quelques-mots), puis le [parcours principal](#parcours-principal), en suivant ses numéros nus |
| **Licence** | maîtriser un palier (logiques, argumentation, causalité…) | le parcours principal d'un palier (ses numéros nus), puis ses [approfondissements](#approfondissements) quand une lettre vous retient |
| **Recherche** | les laboratoires croisés Python/Lean, les compagnons natifs Lean, le lac d'argumentation | [Pour aller plus loin](#pour-aller-plus-loin), puis, dans chaque palier, les lettres et les `*-Lean*` |

### Lire un nom de fichier

Un nom de notebook Tweety suit la forme `Tweety-<NN>[<lettre>]-<Titre>-<Noyau?>.ipynb` :

| Élément | Exemple | Ce qu'il vous dit |
|---|---|---|
| numéro nu `01`–`12` | `Tweety-01-Setup-Python` | une marche du parcours principal : on peut s'arrêter là |
| lettre après le numéro | `Tweety-02b-Semantics-CSharp` | un approfondissement du palier `02`, facultatif |
| suffixe `-Python` / `-CSharp` / `-Lean` / `-Lean-Python` | `Tweety-03b-Modal-Lab-Lean-Python` | le kernel à installer ; `-Lean-Python` désigne un notebook Python qui pilote Lean |

Le suffixe du port C# s'écrit `-CSharp` dans toute la série ; la colonne **Stack** des tables fait foi.

### Deux implémentations, un même contenu

Les notebooks utilisent **deux implémentations** pour exécuter TweetyProject, selon le langage d'apprentissage visé :

| Implémentation | Stack | Kernel | JVM requise ? | Notebooks |
|---|---|---|---|---|
| **Python** (originelle) | JPype (pont Java↔Python) | Python 3 | Oui (JDK téléchargé par le setup) | `Tweety-01` à `Tweety-12` (+ `Tweety-02d-FOL-Lab-Lean-Python` labo FOL croisé, `Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python` calculs de preuve Hilbert/LK, `Tweety-05d-Stable-Synthesis-Lean-Python` synthèse Z3→Lean, `Tweety-05e-Propositional-Lab-Lean-Python` laboratoire propositionnel, `Tweety-03b-Modal-Lab-Lean-Python` laboratoire modal et `Tweety-02f-Modal-Zoo-Lean-Python` sous-cube modal certifié — huit systèmes et leur diagramme de Hasse), et le compagnon natif `Tweety-05b-Argumentation-Lean` (kernel Lean) |
| **C#/.NET** (port natif) | IKVM 8.14.0 (recettes de build ; runtime 8.14.0 ou 8.15.0 selon la DLL chargée, cf. [dotnet-build/README.md](dotnet-build/README.md)) | `.net-csharp` | **Non** (runtime IKVM pur .NET) | les notebooks `-CSharp` (de `Tweety-02-Basic-Logics-CSharp` à `Tweety-11-Causal-CSharp` ; ex. `2b-Semantics`, `3-Dung`, `4-Aspic` — inventaire chiffré au catalogue) |

Les deux implémentations couvrent les mêmes concepts fondamentaux (logique propositionnelle, sémantique des mondes possibles, logique du premier ordre, argumentation de Dung) ; le port C# les expose **sans JVM**, directement dans le runtime .NET, ce qui les rend exécutables côté .NET Interactive comme n'importe quel notebook C#. Les notebooks `-CSharp` vivent **à côté** de leurs homologues Python (pas dans un sous-dossier), pour faciliter la comparaison des deux stacks sur un même concept.

**Schéma de numérotation C#** : la série Tweety mêle deux conventions de nommage pour le port C# :

- **Twin par numéro** : `Tweety-NN-<Topic>-CSharp` jumelle le notebook Python `Tweety-NN-<Topic>-Python` (ex. `Tweety-02-Basic-Logics-Python` + `-CSharp`, `Tweety-05-Abstract-Argumentation-Python` + `-CSharp`). Le `-CSharp` apparaît à côté du Python pour la comparaison stack-à-stack.
- **Extension C#-only par suffixe lettre** : `Tweety-02b-Semantics-CSharp`, `Tweety-02c-FOL-CSharp`, `Tweety-03-Conditional-Logics-CSharp`, `Tweety-03-ModalLogic-CSharp`, `Tweety-03-QBF-CSharp` sont des extensions logiques pures sous le bloc 3 (Advanced Logics).

**Cas Dung(3) / Aspic(4) — particularité** : `Tweety-03-Dung-CSharp` et `Tweety-04-Aspic-CSharp` sont des extensions C#-only de **l'argumentation computationnelle** placées sous les numéros 3 (logique) et 4 (révision AGM) **par proximité chronologique d'implémentation**. La coexistence (Dung sous 3, ASPIC+ sous 4) est documentée comme intentionnelle et pédagogiquement défendable (comparaison directe stack-à-stack entre Python et C# possible). La table du parcours principal les lit comme des **détours facultatifs** : Dung C# après le palier 05, ASPIC+ C# après le palier 06 ; les fichiers gardent leur numéro et leur nom historiques.

## Parcours principal

**Découverte.** Chaque ligne du tableau constitue un palier ; choisissez le langage qui vous convient. Les notebooks C# supplémentaires du palier 03 portent des sujets distincts, indiqués explicitement dans la colonne de droite ; les détours C# d'argumentation se lisent après les paliers 05 et 06.

```mermaid
flowchart LR
    P1["<b>Phase 1</b><br/>Fondations<br/>logiques PL / FOL / DL / modale<br/>NB 1-3"]
    P2["<b>Phase 2</b><br/>Révision de croyances<br/>AGM, MUS, MaxSAT<br/>NB 4"]
    P3["<b>Phase 3</b><br/>Argumentation<br/>Dung + ASPIC/DeLP<br/>NB 5-6"]
    P4["<b>Phase 4</b><br/>Frameworks avancés<br/>ADF, WAF, ranking, probabiliste, revendications<br/>NB 7-7c"]
    P5["<b>Phase 5</b><br/>Applications<br/>dialogues, vote, préférences<br/>NB 8-9"]
    P1 --> P2 --> P3 --> P4 --> P5
    classDef core fill:#fff3cd,stroke:#856404,stroke-width:2px,color:#856404;
    class P3 core;
```

Le cœur de la série est la **Phase 3** (argumentation, surlignée) — les fondations logiques et la révision de croyances y mènent, les frameworks avancés et les applications en découlent. Le détail de chaque phase suit.

| # | Notebook | Ce qu'on y apprend | Stack | Pour approfondir |
|---|---|---|---|---|
| 01 | [Tweety-01-Setup-Python](Tweety-01-Setup-Python.ipynb) · [jumeau C#](Tweety-01-Setup-CSharp.ipynb) | Chaîne JVM → JPype → JARs → solveurs externes | Python | — |
| 02 | [Tweety-02-Basic-Logics-Python](Tweety-02-Basic-Logics-Python.ipynb) | Logique propositionnelle (SAT, pySAT) et du premier ordre (FOL, EProver) | Python · [C#](Tweety-02-Basic-Logics-CSharp.ipynb) | [02b](Tweety-02b-Semantics-CSharp.ipynb) · [02c](Tweety-02c-FOL-CSharp.ipynb) · [02d](Tweety-02d-FOL-Lab-Lean-Python.ipynb) · [02e](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) · [02f](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) · renvoi transversal : [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) |
| 03 | [Tweety-03-Advanced-Logics-Python](Tweety-03-Advanced-Logics-Python.ipynb) | Ontologies OWL (DL), logique modale (SPASS), QBF, conditionnelle | Python · [C#](Tweety-03-Advanced-Logics-CSharp.ipynb) | [03b](Tweety-03b-Modal-Lab-Lean-Python.ipynb) · [Conditionnelle C#](Tweety-03-Conditional-Logics-CSharp.ipynb) · [Modale C#](Tweety-03-ModalLogic-CSharp.ipynb) · [QBF C#](Tweety-03-QBF-CSharp.ipynb) |
| 04 | [Tweety-04-Belief-Revision-Python](Tweety-04-Belief-Revision-Python.ipynb) | MUS, MaxSAT, Mesures d'incohérence, AGM | Python · [C#](Tweety-04-Belief-Revision-CSharp.ipynb) | — |
| 05 | [Tweety-05-Abstract-Argumentation-Python](Tweety-05-Abstract-Argumentation-Python.ipynb) | Dung AF, sémantiques grounded/stable/CF2, frameworks aléatoires | Python · [C#](Tweety-05-Abstract-Argumentation-CSharp.ipynb) | [05b](Tweety-05b-Argumentation-Lean.ipynb) · [05d](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) · [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) · détour facultatif : [Dung C#](Tweety-03-Dung-CSharp.ipynb) |
| 06 | [Tweety-06-Structured-Argumentation-Python](Tweety-06-Structured-Argumentation-Python.ipynb) | ASPIC+, DeLP, ABA, ASP — quel cadre selon le domaine | Python · [C#](Tweety-06-Structured-Argumentation-CSharp.ipynb) | détour facultatif : [ASPIC+ C#](Tweety-04-Aspic-CSharp.ipynb) |
| 07 | [Tweety-07-Extended-Frameworks-Python](Tweety-07-Extended-Frameworks-Python.ipynb) | ADF, Bipolar, WAF, SAF, SetAF, Extended | Python · [C#](Tweety-07-Extended-Frameworks-CSharp.ipynb) | [07b Python](Tweety-07b-Ranking-Probabilistic-Python.ipynb) · [07b C#](Tweety-07b-Ranking-Probabilistic-CSharp.ipynb) · [07c](Tweety-07c-Claim-Augmented-Python.ipynb) |
| 08 | [Tweety-08-Agent-Dialogues-Python](Tweety-08-Agent-Dialogues-Python.ipynb) | Agents, dialogues argumentatifs, loteries | Python · [C#](Tweety-08-Agent-Dialogues-CSharp.ipynb) | — |
| 09 | [Tweety-09-Preferences-Python](Tweety-09-Preferences-Python.ipynb) | Préférences, théorie du vote (Borda, Condorcet) | Python · [C#](Tweety-09-Preferences-CSharp.ipynb) | — |
| 10 | [Tweety-10-MLN-Python](Tweety-10-MLN-Python.ipynb) | Markov Logic Networks : FOL pondérée, marginales, exceptions (le pingouin) | Python · [C#](Tweety-10-MLN-CSharp.ipynb) | — |
| 11 | [Tweety-11-Causal-Python](Tweety-11-Causal-Python.ipynb) | do-calculus de Pearl, interventions, contrefactuels | Python · [C#](Tweety-11-Causal-CSharp.ipynb) · [Rust](Tweety-11-Causal-Rust.ipynb) | — |
| 12 | [Tweety-12-Grounded-Via-TweetyProject-Python](Tweety-12-Grounded-Via-TweetyProject-Python.ipynb) | Bouclage de la sémantique grounded entre Python et Lean | Python | — |

Le parcours **s'arrête où vous voulez** : le palier 5 (argumentation abstraite) ou le palier 6 (argumentation structurée) se suffisent à eux-mêmes pour qui ne vise que la modélisation du raisonnement. Le notebook 12 demande en plus le noyau Lean et le lake `argumentation_lean`.

### Les cinq phases

#### Phase 1 : Fondations (Notebooks 1-3)

La série débute avec le notebook 1 (Setup) qui configure toute l'environnement : téléchargement automatique du JDK Zulu, des JARs des modules TweetyProject 1.30 (plus 3 dépendances externes), et des outils externes (Clingo pour ASP, SPASS pour la logique modale, EProver pour le premier ordre). Une fois la JVM initialisée via JPype, le notebook 2 plonge dans les logiques fondamentales : la logique propositionnelle avec les opérateurs booléens, la satisfaisabilité (SAT) via pySAT, et la logique du premier ordre avec la construction de signatures et le raisonnement avec EProver. Le notebook 3 étend ces fondations aux logiques de Description (DL) pour les ontologies, la logique modale (nécessité/possibilité) pour le raisonnement sur les mondes possibles, les formules booléennes quantifiées (QBF), et la logique conditionnelle pour le raisonnement defeasible. À l'issue de cette phase, vous maîtrisez les outils de base du raisonnement formel.

#### Phase 2 : Révision de Croyances (Notebook 4)

Ce notebook unique introduit la gestion de l'incohérence dans les systèmes intelligents. Plutôt que d'échouer face à des connaissances contradictoires, un système rationnel doit identifier les sources de conflit (MUS - Minimal Unsatisfiable Subsets), mesurer l'incohérence (scores et indices), et réélaborer ses croyances (révision AGM). Les outils pratiques incluent MaxSAT pour l'optimisation sous contraintes et le raisonnement multi-agents avec CrMas. C'est un pont entre les logiques pures et les systèmes multi-agents.

#### Phase 3 : Argumentation — De l'abstrait au structuré (Notebooks 5-6)

Les notebooks 5 et 6 constituent le cœur de la série. Le notebook 5 introduit l'argumentation abstraite de Dung (1995) : un cadre où des arguments s'attaquent mutuellement sans regarder leur contenu interne. On y explore les sémantiques classiques (grounded, preferred, stable, semi-stable), la sémantique CF2 pour les cycles, et les nouveautés 1.30 (équivalence de frameworks, explications, raisonnement causal). Le notebook 6 monte d'un cran de granularité avec l'argumentation structurée : ASPIC+ (arguments construits à partir de règles defeasibles), DeLP (logique defeasible programmée), ABA (argumentation par hypothèse), et l'Answer Set Programming (ASP) via Clingo. La comparaison entre ces cadres montre que chacun offre un compromis différent entre expressivité et calculabilité.

#### Phase 4 : Frameworks avancés et probabilistes (Notebooks 7-7c)

Le notebook 07 explore les extensions du cadre de Dung : ADF (Abstract Dialectical Frameworks, où les arguments peuvent avoir plusieurs préconditions), les frameworks bipolaires (support + attaque), les WAF (Weighted Argument Frameworks avec attaques pondérées), les SAF (Social Argumentation Frameworks), les SetAF (attaques collectives), et les frameworks étendus (attaques récursives sur des attaques). Le notebook 7b aborde deux axes différents : les sémantiques de classement (ranking) qui assignent un niveau de crédibilité à chaque argument plutôt que des extensions binaires, et l'argumentation probabiliste où les arguments portent des probabilités. Le notebook 07c ajoute aux arguments la conclusion qu'ils soutiennent (cadres à revendications) : maximiser sur les arguments ou sur les conclusions ne donne alors plus toujours la même réponse, et les raisonneurs Tweety correspondants y sont confrontés à la définition.

#### Phase 5 : Applications multi-agents (Notebooks 8-9)

La série se conclut par deux notebooks applicatifs. Le notebook 8 modélise les dialogues argumentatifs entre agents : protocoles d'échange, jeux grounded, et loteries argumentatives. Le notebook 9 traite des préférences et de la théorie du vote : ordres de préférence, règles d'agrégation (Borda, Condorcet, Copeland), et leur connexion avec l'argumentation. C'est la passerelle vers la théorie des jeux et le choix social.

### Parcours alternatifs

#### Parcours logique (focus fondations)

Pour ceux qui souhaitent une base solide en logiques formelles avant l'argumentation :

1. **Setup** (1) → **Logiques de base** (2) → **Logiques avancées** (3) → **Révision** (4)
2. Puis choisir : **Argumentation abstraite** (5) pour la théorie pure, ou **Applications** (8-9) pour les cas d'usage

#### Parcours argumentation intensive (focus 5-7b)

Pour les étudiants en argumentation computationnelle, aller droit au but :

1. **Setup rapide** (1) : ne garder que la partie configuration JVM
2. **Logiques de base** (2) : section PL uniquement, skip FOL si déjà connu
3. **Argumentation abstraite** (5) : Dung + sémantiques
4. **Argumentation structurée** (6) : ASPIC+ et DeLP
5. **Frameworks avancés** (07) : ADF + bipolarité
6. **Ranking et probabiliste** (7b) : sémantiques de classement

#### Parcours applications (focus 8-9)

Pour les praticiens intéressés par les applications multi-agents :

1. **Setup** (1) + **Logiques de base** (2) : juste pour l'environnement
2. **Argumentation abstraite** (5) : sémantiques de Dung essentielles
3. **Dialogues multi-agents** (8) : protocoles et jeux grounded
4. **Préférences et vote** (9) : théorie du vote et agrégation

### Du raisonnement à la délibération

Le parcours part des formules propositionnelles et de leurs modèles, puis ajoute prédicats et quantificateurs. Les logiques de description servent aux ontologies ; la logique modale introduit des mondes accessibles ; les QBF quantifient des variables booléennes ; les logiques conditionnelles raisonnent sur des règles sujettes à exception. En présence de contradictions, la révision distingue expansion, contraction et intégration cohérente d'une information : les MUS localisent des conflits et MaxSAT cherche une satisfaction partielle.

Dans un cadre abstrait, les arguments sont des nœuds et leurs attaques des relations. Les sémantiques grounded, preferred, stable, complete, semi-stable et ideal peuvent répondre différemment, notamment en présence de cycles : le notebook 05 mesure sur un cycle impair l'absence d'extension stable et montre comment CF2 répare ce vide. ASPIC+ ouvre ensuite la boîte noire : prémisses, règles strictes ou défaisables et conflits entre arguments rendent leur construction explicite ; DeLP, ABA et l'answer set programming complètent le comparatif. Les cadres étendus ajoutent conditions d'acceptation, supports, poids, valeurs ou attaques collectives ; le classement remplace le choix binaire par des degrés.

Les dialogues appliquent ces mécanismes aux échanges d'agents : le notebook 08 déroule les jeux grounded et les loteries argumentatives ; les préférences et règles de vote du notebook 09, notamment Borda, Condorcet et Copeland, déplacent la question vers une décision collective, avec une section qui demande si le consensus de l'exemple est représentatif. Les réseaux logiques de Markov pondèrent des formules pour traiter les exceptions ; les modèles causaux du notebook 11 distinguent observer, intervenir et raisonner en contrefactuel, du baromètre au réseau Sprinkler. Enfin, le notebook 12 confronte un calcul grounded naïf au moteur Tweety et relie l'itération à une formalisation Lean : une implémentation qui oublie la défense peut produire un résultat trompeur.

### Ce que le parcours fait acquérir

Tweety est l'outil où **le raisonnement devient explicite et vérifiable** — le contre-pied des approches purement statistiques. En parcourant cette série, vous allez du connecteur booléen au débat multi-agent :

- **Les logiques classiques** (notebooks 1-4) : propositionnelle, du premier ordre, modale, de description. Un même énoncé se *décide* mécaniquement — un SAT solver tranche, un reasoner DL classe, sans intuition.
- **L'argumentation** (notebooks 5-7b) : la contribution la plus originale de Tweety. Les *frameworks* de Dung, ASPIC+, ABA, ADF, l'argumentation bipolaire et probabiliste — chaque modèle définit non pas « quelle conclusion est vraie » mais « quel argument résiste à l'attaque ». C'est une logique du *débat*, pas de la vérité.
- **Les applications** (notebooks 8-9) : dialogues multi-agents, préférences et vote. La boucle se ferme — du raisonnement individuel à la délibération collective.

### Un framework de Dung, visualisé

L'argumentation abstraite de Dung (notebook 5) se réduit à un **graphe orienté** : des nœuds (les arguments) et des flèches (les attaques). La question n'est pas « l'argument est-il vrai ? » mais **« survit-il aux attaques ? »** — c'est ce que calculent les sémantiques. Exemple minimal :

```mermaid
flowchart LR
    C(["<b>C</b>"]) -->|"attaque"| B["<b>B</b>"]
    B -->|"attaque"| A["<b>A</b>"]
    classDef acc fill:#d4edda,stroke:#28a745,stroke-width:2px,color:#155724;
    classDef rej fill:#f8d7da,stroke:#dc3545,stroke-width:2px,color:#721c24;
    class C acc;
    class A acc;
    class B rej;
```

**Extension grounded** : `C` n'est attaqué par personne → **accepté** ; `B` est attaqué par l'accepté `C` → **rejeté** ; `A` n'est attaqué que par le rejeté `B` → **accepté**. D'où `{A, C}`. La règle se tient en une phrase : *un argument est acceptable si tous ses attaquants sont eux-mêmes défaits*. Les sémantiques preferred/stable, les cycles (CF2) et le raisonnement causal du notebook 5 raffinent ce même calcul.

## Approfondissements

**Licence et recherche.** Une section par palier qui ouvre des lettres. Chaque lettre est **facultative** : on l'ouvre si le palier vous retient ou si vous préparez un pont vers un autre cours. Les laboratoires Python/Lean se lisent **après** avoir installé le noyau Lean (`elan toolchain install stable`, kernel Lean 4) ; les compagnons Lean natifs n'ont besoin que du noyau Lean.

### Laboratoires croisés : calculer, contrôler, certifier

Les laboratoires confrontent des opérations de nature différente : un moteur produit une réponse ou un témoin, un calcul indépendant permet de le contrôler, puis Lean vérifie des objets formels. En premier ordre, le laboratoire 02d interroge une même théorie avec `SimpleFolReasoner`, énumère des interprétations en Python et relie conséquences et contre-modèles à Lean : une réponse négative à une requête n'est pas nécessairement une preuve de sa négation. Le laboratoire 05e applique cette distinction à la validité, la satisfiabilité et l'insatisfiabilité propositionnelles.

Le laboratoire 02e oppose une preuve de Hilbert, suite d'axiomes et de modus ponens, à une dérivation en arbre dans le calcul des séquents LK ; il étudie l'élimination des coupures. Le laboratoire 03b relie les axiomes modaux aux propriétés des cadres de Kripke : réflexivité, transitivité et caractère euclidien. Le zoo modal 02f extrait des profils formalisés, recalcule leur ordre en Python et dessine le diagramme correspondant : des systèmes peuvent être incomparables plutôt que simplement classés du plus faible au plus fort.

Avec 05d, Z3 cherche une extension stable et Lean vérifie le témoin : le générateur et le vérificateur ont des rôles distincts. Le compagnon natif 05b expose quant à lui la fonction caractéristique et le point fixe grounded dans `argumentation_lean`.

### Autour de 02 — sémantique propositionnelle, FOL, et laboratoires

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 02a | [Tweety-02-Basic-Logics-CSharp](Tweety-02-Basic-Logics-CSharp.ipynb) | Jumeau C#/.NET du 02 (IKVM) : formules, `PlParser`, `PlBeliefSet`, `PossibleWorld` et `SimplePlReasoner` — le premier pont Java→.NET de la série | C# et .NET Interactive | Licence |
| 02b | [Tweety-02b-Semantics-CSharp](Tweety-02b-Semantics-CSharp.ipynb) | Sémantique propositionnelle .NET (mondes possibles) : `PlSignature`, `PossibleWorldIterator`, `PossibleWorld.satisfies` et `SatReasoner.query` — le côté sémantique (énumération) opposé au côté syntaxique (SAT) | C# et .NET Interactive | Licence |
| 02c | [Tweety-02c-FOL-CSharp](Tweety-02c-FOL-CSharp.ipynb) | FOL porté .NET via IKVM (`tweetyproject.logics.fol.*` réel, DLL `tweety-pl`) : termes, prédicats, atomes et quantificateurs, syllogisme par `SimpleFolReasoner`, contrôle négatif, monde ouvert (`false` ≠ « non »), complexité | C#, quantificateurs | Licence |
| 02d | [Tweety-02d-FOL-Lab-Lean-Python](Tweety-02d-FOL-Lab-Lean-Python.ipynb) | **Labo croisé** : un même syllogisme exécuté par `SimpleFolReasoner` (six verdicts) et certifié par le noyau Lean sur le corpus **FFL épinglé** — conséquences quantifiées, contre-modèles finis exhibés ; la distinction `FALSE` ≠ « négation prouvée » y est mesurée | Python, FOL et environnement Lean (WSL, elan) | Recherche |
| 02e | [Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) | **Calculs de preuve** : trois axiomes de Hilbert vérifiés par deux oracles réels (`SimplePlReasoner`, `SatReasoner`), une preuve de Hilbert construite par **chaînage avant** (coût mesuré), puis le calcul des séquents **LK** — hauteur et taille d'un arbre **avant/après** élimination des coupures, le Hauptsatz étant invoqué comme **théorème du noyau** (`Derivation.Canonical.constructiveHauptsatz`, témoin `IsCutFree`) ; le syllogisme hypothétique que le chaînage avant ne retrouve pas est rapporté comme résultat négatif | Logique propositionnelle, Lean et calculs de preuve | Recherche |
| 02f | [Tweety-02f-Modal-Zoo-Lean-Python](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) | **Zoo modal certifié** : huit systèmes normaux (`K`, `KD`, `KT`, `KTB`, `K4`, `S4`, `KD45`, `S5`) et **l'ordre** qui les relie. Les listes du module `FormalLogic.ModalZoo` sont **exportées** par `lake env lean` (`ModalZoo.toJson`), l'ordre est **recalculé** en Python sur les seuls profils exportés, puis la carte est dessinée : 21 inclusions strictes sur 28 paires du cube, dont 11 arêtes de couverture, et 7 paires **incomparables** — chacune certifiée par le noyau (`strict_of_mem_covers`, `incomparable_of_mem`, `#print axioms`) | Logique modale, WSL et environnement Lean | Recherche |

Le laboratoire [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) prend ce palier comme compagnon : sa cellule 0 le présente comme compagnon de 02 et de Lean-03. Il reste décrit sous « Autour de 05 » ; ce renvoi est transversal, sans déplacement.

### Autour de 03 — logiques avancées : modal et laboratoire

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 03b | [Tweety-03b-Modal-Lab-Lean-Python](Tweety-03b-Modal-Lab-Lean-Python.ipynb) | **Labo modal croisé** : schémas `K`/`T`/`4`/`5` — syntaxe `MlParser` Tweety (bug SPASS documenté), balayage exhaustif des 512 cadres 3-mondes en Python (correspondances T/réflexif, 4/transitif, 5/euclidien mesurées en égalités exactes), certificats du kernel Lean sur le pont `FormalLogic.ModalBridge` | Modalité, Python et Lean | Recherche |
| 03c-DL | [Tweety-03-Advanced-Logics-CSharp](Tweety-03-Advanced-Logics-CSharp.ipynb) | Logiques de description en C#/.NET (module `logics-dl`) : TBox/ABox, `DlParser`, `NaiveDlReasoner` ; limites connues sous IKVM avec Java 17 : conflits de noms entre `logics.ml` + `logics.cl` + `logics.qbf` chargés simultanément | C#, logiques de description | Licence |
| 03c-CL | [Tweety-03-Conditional-Logics-CSharp](Tweety-03-Conditional-Logics-CSharp.ipynb) | Logique conditionnelle .NET (IKVM, module `logics-cl`) : `ClBeliefSet`, `ClParser`, raisonneurs `SimpleCReasoner`, `ZReasoner` (Système Z) et `RuleBasedCReasoner` (Système P) ; diagnostic IKVM avec verdict exact | C#, conditionnelles | Licence |
| 03c-ML | [Tweety-03-ModalLogic-CSharp](Tweety-03-ModalLogic-CSharp.ipynb) | Logique modale .NET (IKVM, module `logics-ml`) : `[]`/`<>`, `MlBeliefSet`, `MlParser`, systèmes K/D/T/S4/S5, usages épistémique, déontique et temporel ; SPASS optionnel | C#, modalité | Licence |
| 03c-QBF | [Tweety-03-QBF-CSharp](Tweety-03-QBF-CSharp.ipynb) | QBF .NET (IKVM, module `logics-qbf`) : `QbfParser`, `QdimacsParser`, `QCirParser`, `NaiveQbfReasoner`, `CaqeSolver`, `CadetSolver`, `QuteSolver`, `GhostQSolver` ; état réel du module sous IKVM ; exercice de model checking `AG(p -> EF q)` | C#, QBF | Licence |

### Autour de 04 — belief revision

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 04c-BR | [Tweety-04-Belief-Revision-CSharp](Tweety-04-Belief-Revision-CSharp.ipynb) | Belief Revision .NET (IKVM, module `beliefdynamics`) : base incohérente, contraction par noyaux, identité de révision, pingouin non-monotone ; expansion, contraction et révision AGM expliquées | C#, ensembles | Licence |

### Autour de 05 — argumentation abstraite et compagnons Lean

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 05b | [Tweety-05b-Argumentation-Lean](Tweety-05b-Argumentation-Lean.ipynb) | **Compagnon natif** (kernel Lean) : preuve formelle 0-sorry de Dung dans le lake `argumentation_lean` (grounded = plus petit point fixe, Knaster–Tarski), `#check` + `#print axioms` in-kernel ; sans-conflit et défense, `ArgLattice`, morphisme monotone, cinq extensions, lemme fondamental | Noyau Lean et lake construit | Recherche |
| 05c | [Tweety-05-Abstract-Argumentation-CSharp](Tweety-05-Abstract-Argumentation-CSharp.ipynb) | Twin C# Dung AF **from-scratch** (BCL .NET, pas IKVM/JVM) : fonction caractéristique, acceptabilité, ensembles admissibles/complets, sémantiques grounded (plus petit point fixe) / stable / preferred, labeling 3 valeurs (in/out/undec), génération aléatoire ; puis la parité avec la lib réelle via IKVM : CF2 et neuf notions d'équivalence | C# et .NET Interactive | Licence |
| 03c-Dung | [Tweety-03-Dung-CSharp](Tweety-03-Dung-CSharp.ipynb) | Argumentation de Dung .NET (IKVM, module `arg-dung`) : frameworks, attaques et cycles, sémantiques grounded/stable/preferred/complete, cycle à trois et auto-attaque | C#, cadres de Dung | Licence |
| 05d | [Tweety-05d-Stable-Synthesis-Lean-Python](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) | **Synthèse certifiée** d'extensions stables : spécification → **Z3** (générateur ≠ vérificateur) → témoin `{1, 2, 5}` → certificat Lean `by decide` dans le lake `argumentation_lean` (module `Argumentation.Synthesis`) ; cas UNSAT du 3-cycle certifié (`afB_no_stable`) | Python, Z3 et Lean | Recherche |
| 05e | [Tweety-05e-Propositional-Lab-Lean-Python](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) | **Compagnon transversal** : trois formules-témoins (`SYL` valide, `ORB` satisfiable non valide, `CONTR` insatisfiable) traversent **trois lectures** — Tweety via JPype (verdicts et contre-modèles **calculés**), recomptage Python indépendant des 8 mondes du fragment `{a, b, c}`, certification du kernel Lean natif sur **Foundation (FFL)** au commit épinglé ; la même chaîne de formule est sérialisée pour les deux moteurs | Logique propositionnelle, Python et Lean | Recherche |

### Autour de 06 — argumentation structurée et jumeau .NET

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 06c | [Tweety-06-Structured-Argumentation-CSharp](Tweety-06-Structured-Argumentation-CSharp.ipynb) | Twin C# ASPIC+ from-scratch (BCL, pas IKVM) : axiomes, règles, construction récursive des arguments par point fixe, attaques rebut, conversion Dung + grounded ; DeLP/ABA/ASP conceptuels ; puis la parité avec la lib Tweety réelle via IKVM | C# et .NET Interactive | Licence |
| 04c-Aspic | [Tweety-04-Aspic-CSharp](Tweety-04-Aspic-CSharp.ipynb) | ASPIC+ .NET (IKVM, module `arg-aspic`) : axiome / règle stricte `->` / défaisable `=>`, conversion `asDungTheory()`, exemple canonique du pingouin (une extension fondée, deux préférées, deux stables), exercice de débat juridique ou médical | C#, argumentation | Licence |

### Autour de 07 — cadres étendus et probabilistes

Le palier 07 est porté par le **07** (Python) et son jumeau C# ; le **07b** (classement et probabilités) et le **07c** (argumentation à revendications) en sont les approfondissements.

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 07 (C#) | [Tweety-07-Extended-Frameworks-CSharp](Tweety-07-Extended-Frameworks-CSharp.ipynb) | Twin C# hybride : ADF/SetAF/EAF/VAF from-scratch (BCL, Kleene 3-valued) + lib Tweety réelle via IKVM (DLL shade versionnée à la racine, rebuildable via `dotnet-build/rebuild-7a.sh`) | C# et .NET Interactive | Licence |
| 07b | [Tweety-07b-Ranking-Probabilistic-Python](Tweety-07b-Ranking-Probabilistic-Python.ipynb) | Sémantiques de classement (ranking) : `Categorizer`, Burden-Based, Discussion-Based, Tuples*, SAF-Based ; distributions sur sous-graphes, loteries et utilité ; section de parité cross-langage | Cadres de Dung et notions de probabilité | Licence |
| 07b (C#) | [Tweety-07b-Ranking-Probabilistic-CSharp](Tweety-07b-Ranking-Probabilistic-CSharp.ipynb) | Logique conditionnelle probabiliste relationnelle (IKVM, module `logics-rpcl`) : `RelationalProbabilisticConditional` (B\|A)[p], `RpclBeliefSet`, `RpclMeReasoner` (Maximum Entropy), `ReferenceWorld`, exercice de chaînage causal médical — un angle différent du 07b Python | Logique du premier ordre, probabilités et C# | Licence |
| 07c | [Tweety-07c-Claim-Augmented-Python](Tweety-07c-Claim-Augmented-Python.ipynb) | Argumentation à revendications (CAF) : cadres bien formés, sémantiques héritées ou calculées sur les conclusions (Dvořák, Rapberger, Woltran, KR 2020), implémentation vérifiée contre les exemples publiés, raisonneurs `SimpleCl*Reasoner` de Tweety confrontés à la définition | Cadres de Dung (05) | Licence / Master |

### Autour de 08 et 09 — applications multi-agents

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 08c | [Tweety-08-Agent-Dialogues-CSharp](Tweety-08-Agent-Dialogues-CSharp.ipynb) | Twin C# dialogues argumentatifs from-scratch (BCL .NET, pas IKVM/JVM ; Dung AF + agents à commitment store + protocole Claim/Argue/Concede/Retract + loterie argumentative Monte-Carlo), scénarios de négociation immobilière et de télétravail ; puis la parité via la DLL `tweety-dialogues` | C# et .NET Interactive | Licence |
| 09c | [Tweety-09-Preferences-CSharp](Tweety-09-Preferences-CSharp.ipynb) | Préférences .NET (IKVM, module `org.tweetyproject.preferences`) : ordres de préférence, agrégation Borda/Condorcet/Copeland, même plan que le 09 Python, exercices ; conclusion du port C# de la série | C# et .NET Interactive | Licence |

### Autour de 10 et 11 — synthèse

| Lettre | Notebook | Ce que cette lettre ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 10c | [Tweety-10-MLN-CSharp](Tweety-10-MLN-CSharp.ipynb) | MLN porté .NET (IKVM, DLL `tweety-mln`) : `MarkovLogicNetwork`, formules strictes et pondérées, mêmes parties que le 10 Python, raisonneurs approximatifs et par échantillonnage ; vérification indépendante du moteur | C# et .NET Interactive | Licence |
| 11c | [Tweety-11-Causal-CSharp](Tweety-11-Causal-CSharp.ipynb) | Twin C# moteur causal booléen from-scratch .NET : SCM booléens (atomes de fond/expliqués), observation/intervention/contrefactuel, baromètre, réseau Sprinkler (cinq verdicts), contrefactuels par mondes possibles ; parité jpype ⇔ IKVM | C# et .NET Interactive | Licence |

### Concepts clés

| Concept | Description |
|---------|-------------|
| **Logique Propositionnelle** | Opérateurs booléens, DNF, satisfaisabilité (SAT) |
| **Logique du Premier Ordre** | Quantificateurs (∀, ∃), prédicats, fonctions |
| **Logique de Description** | Ontologies, TBox/ABox, sous-typage, OWL |
| **Logique Modale** | Nécessité (□) et possibilité (◇), mondes possibles |
| **Argumentation de Dung** | Frameworks abstraits, attaques, sémantiques (grounded, stable) |
| **Argumentation structurée** | Arguments construits à partir de prémisses et règles |
| **Révision AGM** | Mise à jour rationnelle de croyances face à l'information contradictoire |
| **MUS/MCS** | Sous-ensembles insatisfaisables/maximaux — identifier les conflits |
| **Answer Set Programming** | Programmation par modèles (ASP) via Clingo |
| **Agrégation de préférences** | Borda, Condorcet, Copeland — combiner des opinions |

### Domaines d'application

| Domaine | Notebooks | Exemple concret |
|---------|-----------|----------------|
| **Juridique** | 5, 6, 8 | Argumentation légale, débats en cour, preuve par argument |
| **Aide à la décision** | 4, 9 | Diagnostic médical, planification de ressources, vote |
| **Multi-agents** | 8 | Négociation automatique, protocoles de dialogue |
| **Ontologies** | 3 | Représentations de connaissances, OWL, Web sémantique |
| **Vérification formelle** | 2, 3, 4 | SAT/SMT solving, proof checking, model checking |
| **LLM control** | 5, 6, 7b | Détection d'incohérences, structuration de débats, argumentation probabiliste |

### Exemples concrets

Derrière chaque cadre de la série se cache une application réelle ou un problème de recherche actif :

- **L'argumentation de Dung** (notebook 5) est le fondement mathématique de nombreux systèmes d'aide à la décision juridique : des arguments se confrontent, les sémantiques déterminent quels arguments sont "acceptables", et le résultat guide la conclusion. C'est aussi la base des frameworks d'explicabilité des LLMs — détecter les incohérences entre réponses d'un modèle.
- **ASPIC+ et DeLP** (notebook 6) modélisent des débats où les arguments ont une structure interne : prémisses, règles defeasibles, et priorités. Applications en aide à la décision médicale, en gestion de conflits de règles, et en vérification de contrats.
- **La révision de croyances AGM** (notebook 4) formalise comment un système rationnel met à jour ses connaissances quand une information contradictoire arrive. Applications en intégration de données, diagnostic de bases de connaissance, et fusion de sources d'information.
- **Les frameworks étendus** (notebook 07) généralisent Dung pour capturer des situations réelles où des arguments ont plusieurs préconditions (ADF), où des attaques ont des poids variés (WAF), ou des groupes d'arguments attaquent collectivement (SetAF).
- **La théorie du vote** (notebook 9) est au cœur des systèmes de recommandation collective, de l'agrégation de préférences en intelligence artificielle, et des mécanismes d'incitation (mechanism design).

### Du symbolique au statistique : le notebook 10 (MLN)

Le notebook 10 introduit les **Markov Logic Networks**, qui font varier le « degré de logique » d'une formule via son poids `w`. À une extrémité (`w → ∞`), on retrouve la **logique classique** (un seul monde violant rend la base inconsistante) ; à l'autre (`w = 0`), la **statistique pure** (tous les mondes équiprobables). Le **paradoxe du pingouin** illustre comment ce spectre résout des cas qu'aucune des deux extrêmes ne sait traiter seule :

```mermaid
flowchart LR
    LOGIC["<b>Logique classique</b><br/>FOL stricte<br/><i>w → ∞ (règle dure)</i><br/>un seul monde violant = ⊥"]
    MLN["<b>Markov Logic Network</b><br/>P(world) ∝ exp(Σ wᵢ · nᵢ)<br/>chaque formule FOL = une contrainte <i>souple</i>"]
    STAT["<b>Statistique pure</b><br/>mondes équiprobables<br/><i>w = 0 (aucune contrainte)</i>"]
    LOGIC -.->|"poids croissant"| MLN
    MLN -.->|"poids décroissant"| STAT
    PENG(["<b>Paradoxe du pingouin</b> — discrimine les deux extrêmes<br/>Flies(tweety) = 0.00 : l'exception stricte « pingouin ⇒ ¬vole » l'emporte<br/>Flies(robin)  = 0.79 : la règle pondérée « oiseau ⇒ vole » seule, sans exception"])
    MLN --> PENG
```

### L'échelle causale de Pearl (notebook 11 — Causalité)

Le notebook 11 monte d'un niveau par rapport aux approches probabilistes : il distingue **corrélation** et **causalité** grâce à l'opérateur `do(X)`. Judea Pearl formalise cette distinction par une **échelle à trois niveaux**, chaque saut étant inaccessible au niveau inférieur. Le scénario du **baromètre** illustre le saut crucial entre les niveaux 1 et 2 : observer la baisse du baromètre prédit la pluie (corrélation via l'orage), mais **forcer** le baromètre à baisser ne fait pas pleuvoir (pas de causalité) :

```mermaid
flowchart TD
    L1["<b>Niveau 1 — Association</b><br/>observe(X) → Y<br/>P(rain | drops) = <b>True</b><br/><i>corrélation : drops et rain coïncident via le confondeur storm</i>"]
    L2["<b>Niveau 2 — Intervention</b><br/>do(X) → Y<br/>P(rain | do(drops)) = <b>False</b><br/><i>l'opérateur do ROMPT l'équation storm → drops ; drops ne porte plus d'info sur rain</i>"]
    L3["<b>Niveau 3 — Contrefactuel</b><br/>« si X avait été différent, Y aurait-il eu lieu ? »<br/>observe(wet) ∧ ¬sprinkler → wet = <b>True</b><br/><i>twin model : rain aurait suffi à mouiller l'herbe</i>"]
    L1 -->|"saut inaccessible à la statistique seule"| L2
    L2 -->|"saut inaccessible à l'intervention seule"| L3
```

La signature du do-calculus — **P(rain | drops) ≠ P(rain | do(drops))** — est exactement ce que la logique classique (notebooks 1-4) et les MLN (notebook 10) restent **incapables d'exprimer** : ils ne connaissent que l'association.

## Sous-séries

**Recherche.** Trois objets accompagnent les notebooks sans être des marches du parcours.

- Le lake [`argumentation_lean/`](argumentation_lean/README.md) : lake Lean 4 (toolchain `v4.33.0`) qui porte les fichiers `.lean` du dossier `Argumentation/` — les modules Basic, Characteristic, Extensions, Fundamental, Grounded, Synthesis, chacun avec son sibling `_en`. C'est lui que certifient 05b, 05d et 12. Voir aussi [l'inventaire Lean](LEAN_INVENTORY.md) pour les projets, modules et dépendances.
- Le lake [`formal_logic_lean/`](../Lean/formal_logic_lean/README.md), voisin de la série : il porte le corpus **FFL épinglé** (Foundation), le module `FormalLogic.ModalZoo` et le pont `FormalLogic.ModalBridge`, mobilisés par les laboratoires 02d, 02e, 02f, 03b et 05e.
- Le dossier [`_probes/`](_probes/) : une [sonde d'initialisation IKVM](_probes/Tweety-IKVM-Init-Probe.ipynb), instrument de mesure et non une étape d'apprentissage — elle configure le runtime IKVM, le bootstrap, charge une DLL convertie et invoque des méthodes Java recompilées ; utile pour diagnostiquer .NET après le notebook 01.

Les notebooks 5 et 6 sont la **couche Tweety** de la sous-série Argumentation : ils portent les fondations de Dung et d'ASPIC+. **Argumentum**, le partenaire agentique, vit dans un dépôt externe et applique ces sémantiques à des textes. Voir [ArgumentAnalysis](../ArgumentAnalysis/README.md) pour la série partenaire, et le sous-module pour le code source de l'agent — il vit dans `ArgumentAnalysis/Argumentum`. La sous-série Argumentation a son propre parcours principal — Argumentum est un dépôt partenaire, ce README n'en est pas l'inventaire.

## Installation

**Pratique.** Depuis le dossier Tweety, installer les dépendances Python et ouvrir le notebook de configuration :

```bash
# 1. Installer les packages Python
pip install jpype1 requests tqdm clingo z3-solver python-sat

# 2. Ouvrir le notebook de setup (auto-télécharge JDK + JARs)
jupyter notebook Tweety-01-Setup-Python.ipynb

# 3. Exécuter toutes les cellules, puis passer à Tweety-02
```

JDK 17 et les JARs (modules TweetyProject 1.30 + dépendances externes : args4j, commons-math, sat4j) sont téléchargés automatiquement par le notebook de setup. Aucune installation système requise.

### Niveau mathématique attendu

Cette série suppose une **maîtrise de base en logique et raisonnement** :

| Concept | Utilisation dans la série | Notes de révision |
|---|---|---|
| Logique propositionnelle (ET, OU, NON, →) | Notebook 2 (PL), 5+ (argumentation) | Tables de vérité, DNF/CNF, satisfaisabilité |
| Logique du premier ordre (quantificateurs) | Notebook 2 (FOL), 3 (DL) | ∀, ∃, variables, prédicats |
| Graphes (nœuds, arêtes) | Notebook 5 (Dung AF), 07 (SetAF) | Chemins, cycles, orientés |
| Ensembles (inclusion, union, intersection) | Partout (extensions, bases) | Ensembles finis, parties |
| Raisonnement par récurrence | Notebook 3 (DL), 5 (sémantiques) | Principe de récurrence bien-fondée |

**Inutile de maîtriser** : théorie de la preuve formelle, complexité computationnelle avancée (la complexité des sémantiques de Dung est expliquée en contexte). Les concepts logiques sont introduits progressivement dans chaque notebook.

### Prérequis techniques

#### Python et dépendances

```bash
pip install jpype1 requests tqdm clingo z3-solver python-sat
```

Le fichier [requirements.txt](requirements.txt) liste les mêmes paquets (JPype1, python-sat, z3-solver, networkx, matplotlib, requests, tqdm) ; `pip install -r requirements.txt` convient aussi.

#### Java/JVM

- **JDK 17+** — téléchargé automatiquement (Zulu) par le notebook de setup
- **JPype** — bridge Python ↔ Java (charge automatiquement les JARs)

#### Outils externes (optionnels mais recommandés)

| Outil | Usage | Installation |
|-------|-------|--------------|
| **Clingo 5.4+** | ASP (Answer Set Programming) | `download_tweety_tools.py --clingo` |
| **SPASS** | Logique modale | Binaire inclus ou auto-download Linux |
| **EProver** | FOL haute performance | Installation manuelle ou dossier inclus |
| **Z3** | SMT solver, MARCO | `pip install z3-solver` |
| **PySAT** | SAT/MaxSAT moderne | `pip install python-sat` |

#### C#/.NET

Les notebooks `-CSharp` s'exécutent avec .NET Interactive. Certains chargent les assemblages IKVM livrés à côté d'eux (`org.tweetyproject.tweety-*.dll`, placés à côté du notebook qui les charge), d'autres présentent des implémentations pédagogiques en C# pur sur la base de classes .NET, sans JVM. Les recettes de build (un `*.csproj` à `<IkvmReference>` + son POM shade par module) et leurs versions sont documentées dans [dotnet-build/README.md](dotnet-build/README.md). La version du runtime IKVM peut différer entre assemblages : suivre la recette du module utilisé.

#### Lean (laboratoires et compagnons)

Les laboratoires croisés Python/Lean exigent WSL et `elan` (`elan toolchain install stable`), puis la construction du lake indiqué dans leurs cellules ; le compagnon natif 05b n'a besoin que du noyau Lean (`jupyter kernelspec list` pour le vérifier).

### Vérification de l'environnement

```bash
# Lancer le notebook de setup
jupyter notebook Tweety-01-Setup-Python.ipynb
# Exécuter toutes les cellules — il télécharge JDK, JARs, outils externes

# Ou utiliser le script de validation, depuis le dossier scripts/
python scripts/verify_all_tweety.py --quick
```

### Architecture

```text
Tweety/
├── Tweety-NN-*.ipynb                              # les notebooks de la série (tables ci-dessus)
├── tweety_init.py                                 # Module d'initialisation JPype/JVM
├── requirements.txt                               # Dépendances Python (JPype1, python-sat, z3-solver, networkx, matplotlib)
├── org.tweetyproject.tweety-*.dll                 # Assemblages .NET (shades IKVM), un par module C#
├── dotnet-build/                                  # Build Maven/.csproj des shades IKVM
├── libs/                                          # JARs Tweety (modules 1.30 + deps externes) — téléchargé
├── jdk-17-portable/                               # JDK Zulu — téléchargé auto par le setup
├── ext_tools/                                     # Solveurs externes (Clingo, SPASS, EProver) — téléchargé
├── resources/                                     # Fichiers d'exemples — téléchargé
├── scripts/
│   ├── download_tweety_tools.py                  # Téléchargement des dépendances
│   ├── verify_all_tweety.py                      # Validation
│   ├── validate_syntax.py                        # Validation syntaxe Python
│   ├── sat_calibration.py                        # Calibration SAT
│   ├── sat_comparison_demo.py                    # Démo comparative SAT
│   ├── test_*.py                                  # Tests unitaires de ces scripts
│   └── _archive/                                  # Scripts archivés (reorganize_tweety.py)
├── _probes/                                       # Sonde de diagnostic IKVM
├── argumentation_lean/                            # Lake Lean 4 (modules .lean + siblings _en)
├── LEAN_INVENTORY.md                              # Inventaire des projets Lean 4 de la série
└── README.md                                      # Ce fichier
```

> **Note** : les dossiers `libs/`, `jdk-17-portable/`, `ext_tools/` et `resources/` sont des répertoires d'exécution (non suivis par Git, téléchargés automatiquement par `Tweety-01-Setup-Python.ipynb` ou `scripts/download_tweety_tools.py`).

### Notebooks qui importent `tweety_init`

Les notebooks listés ci-dessous importent le module d'initialisation `tweety_init` (JVM JPype) au lieu de dérouler eux-mêmes la configuration de la JVM :

| Notebook | Cellule | Import |
|---|---|---|
| `Tweety-02d-FOL-Lab-Lean-Python.ipynb` | 2 | `from tweety_init import init_tweety` |
| `Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb` | 2 | `from tweety_init import init_tweety` |
| `Tweety-03b-Modal-Lab-Lean-Python.ipynb` | 2 | `from tweety_init import init_tweety` |
| `Tweety-04-Belief-Revision-Python.ipynb` | 1 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-05-Abstract-Argumentation-Python.ipynb` | 1 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-06-Structured-Argumentation-Python.ipynb` | 1 | `from tweety_init import init_tweety, EXTERNAL_TOOLS, get_tool_path, print_tools_summary` |
| `Tweety-07-Extended-Frameworks-Python.ipynb` | 1 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-07b-Ranking-Probabilistic-Python.ipynb` | 3 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-07c-Claim-Augmented-Python.ipynb` | 3 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-08-Agent-Dialogues-Python.ipynb` | 1 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-09-Preferences-Python.ipynb` | 1 | `from tweety_init import init_tweety, print_tools_summary` |
| `Tweety-10-MLN-Python.ipynb` | 1 | `from tweety_init import init_tweety` |
| `Tweety-11-Causal-Python.ipynb` | 4 | `from tweety_init import init_tweety` |

Les autres notebooks Python de la série configurent la JVM eux-mêmes, dans une cellule de code dédiée : `Tweety-01-Setup-Python.ipynb` (section 1.6), `Tweety-02-Basic-Logics-Python.ipynb`, `Tweety-03-Advanced-Logics-Python.ipynb`, `Tweety-05e-Propositional-Lab-Lean-Python.ipynb` et `Tweety-12-Grounded-Via-TweetyProject-Python.ipynb` (cellule 2). `Tweety-02f-Modal-Zoo-Lean-Python.ipynb`, `Tweety-05b-Argumentation-Lean.ipynb` et `Tweety-05d-Stable-Synthesis-Lean-Python.ipynb` n'utilisent pas la JVM.

### Outils externes : script de téléchargement

Un script autonome est disponible pour télécharger toutes les dépendances :

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Tweety

# Télécharger tout (JARs, ressources, outils)
python scripts/download_tweety_tools.py --all

# Télécharger uniquement les JARs
python scripts/download_tweety_tools.py --jars

# Télécharger uniquement les ressources
python scripts/download_tweety_tools.py --resources

# Télécharger Clingo (ASP solver)
python scripts/download_tweety_tools.py --clingo

# Voir toutes les options
python scripts/download_tweety_tools.py --help
```

#### Liste des dépendances

| Outil | Usage | Téléchargement Auto | Versionné Git |
|-------|-------|---------------------|---------------|
| **Clingo** | ASP (Answer Set Programming) | Oui (Win/Linux) | Oui (binaire Windows) |
| **SPASS** | Logique Modale | Oui (Linux) | Oui (binaire + docs Windows) |
| **EProver** | FOL haute performance | Non | Oui (installation complète) |
| **Z3** | SMT solver, MARCO | `pip install z3-solver` | N/A (package Python) |
| **PySAT** | SAT/MaxSAT moderne | `pip install python-sat` | N/A (package Python) |
| **Native SAT** | Bibliothèques SAT JNI | Oui | Oui (DLLs Minisat, Lingeling) |
| **JDK 17** | JVM pour JPype | Oui (Zulu) | Non (trop volumineux) |
| **JARs Tweety** | Bibliothèques Java | Oui (Maven Central) | Non (trop volumineux) |
| **Resources** | Fichiers exemples | Oui (GitHub) | Non (fichiers de données) |

#### Notes d'installation

##### Clingo

- Télécharge automatiquement pour Windows et Linux
- Version 5.4.0 depuis GitHub releases (potassco/clingo)
- Si déjà installé dans le PATH, utilise la version système

##### SPASS (Windows)

- Le téléchargement automatique n'est PAS disponible sur Windows (l'installeur ne peut pas être automatisé)
- **Deux options** :

  1. Utiliser le binaire déjà inclus dans le dépôt Git (`ext_tools/spass/SPASS.exe`)
  2. Installation manuelle :
     - Télécharger depuis <https://www.spass-prover.org/download/binaries/>
     - Exécuter l'installeur `spass30windows.exe`
     - Copier `SPASS.exe` et le dossier `SPASS-3.0/` vers `ext_tools/spass/`

##### SPASS (Linux)

- Télécharge automatiquement (version 64-bit ou 32-bit selon l'architecture)

##### EProver

- Doit être installé manuellement : <https://eprover.org/>
- L'installation complète est déjà incluse dans `../ext_tools/EProver/`
- Contient tous les utilitaires : eprover, eground, enormalizer, etc.

##### Bibliothèques natives SAT

- DLLs Windows (Minisat, Lingeling, Picosat) pour Tweety JNI
- Téléchargeables automatiquement ou déjà incluses dans `libs/native/`

### Validation des notebooks

#### Script de vérification

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Tweety/scripts

# Vérification structurelle rapide
python verify_all_tweety.py --quick

# Vérification environnement
python verify_all_tweety.py --check-env

# Analyse des sorties existantes
python verify_all_tweety.py --analyze-outputs --verbose

# Exécution complète (lent)
python verify_all_tweety.py --execute --verbose

# Notebook spécifique
python verify_all_tweety.py --notebook Tweety-02 --analyze-outputs
```

#### Options disponibles

| Option | Description |
|--------|-------------|
| `--quick` | Validation structure uniquement |
| `--check-env` | Vérifier JDK, JARs, outils |
| `--analyze-outputs` | Analyser sorties existantes |
| `--execute` | Exécution Papermill complète |
| `--cell-by-cell` | Exécution cellule par cellule |
| `--execute-missing` | Exécuter cellules sans output |
| `--clean-errors` | Nettoyer sorties en erreur |
| `--verbose` | Sortie détaillée |
| `--json` | Format JSON (CI/CD) |

### FAQ / Troubleshooting

#### `JPypeError` ou JVM déjà démarrée

Tweety utilise JPype pour intégrer la JVM. Si un notebook signale que la JVM est déjà démarrée, c'est que le notebook précédent ne l'a pas arrêtée proprement. Relancer Jupyter et exécuter depuis le notebook 1.

#### Clingo non trouvé

Si `clingo` n'est pas dans le PATH, utiliser le script de téléchargement :

```bash
python scripts/download_tweety_tools.py --clingo
```

Le binaire Windows sera téléchargé dans `ext_tools/`.

#### EProver ne répond pas ou heap space

EProver peut bloquer sur des formules FOL complexes avec égalité. La solution est d'utiliser un solveur plus léger ou de réduire la taille de la base de connaissances. Voir la section "Limitations connues" ci-dessus.

#### Erreur de chargement d'un JAR Tweety

Vérifier que la version Tweety dans `Tweety-01-Setup-Python.ipynb` correspond à la version téléchargée. La version recommandée est 1.30. Pour changer de version, modifier la variable `TWEETY_VERSION` puis relancer le notebook 1.

#### `ClassCastException` en argumentation

Le notebook 5 signale un bug connu (AF Learning — ClassCastException). La section correspondante est désactivée. Suivre les autres sections sans problème.

#### JPype lent au premier appel

Le premier appel à un module Java déclenche le chargement de la JVM et des classes Tweety. Attendez 5-10 secondes avant la première réponse. Les appels suivants sont rapides.

#### Comment passer d'un notebook à l'autre ?

Chaque notebook présuppose la configuration faite dans Tweety-01-Setup (JDK, JARs, JVM). Une fois le notebook 1 exécuté, les notebooks 2 à 12 peuvent être exécutés dans l'ordre logique de la série. Les outils externes (Clingo, SPASS, EProver) sont configurés par le notebook 1.

### Versions TweetyProject

| Version | Date | Nouveautés |
|---------|------|------------|
| **1.28** | Janvier 2025 | arg.caf, k-admissibility, API refactoring |
| **1.29** | Juillet 2025 | arg.eaf (Epistemic AF), graph rendering |
| **1.30** | Janvier 2026 | causal reasoning, arg.explanations, equivalence checking |

La version est configurable dans `Tweety-01-Setup-Python.ipynb` (variable `TWEETY_VERSION`). La version 1.30 est recommandée — elle inclut les sémantiques de causalité, les explications en argumentation, et le checking d'équivalence de frameworks.

## Pour aller plus loin

**Recherche.** Les résultats formels et les limites des moteurs demandent de distinguer calcul, hypothèses et certificats.

### Ponts causaux — le do-calculus au-delà du symbolique

Tweety raisonne sur le do-calculus en **logique propositionnelle** : `do(X)` y est *qualitatif* — un atome forcé, un SCM réécrit, une réponse vrai/faux. C'est idéal pour *voir* la différence entre `observe` et `do` sans nombres, mais Tweety **ne chiffre pas** un effet causal ni ne lève quantitativement un paradoxe de Simpson. Les séries probabilistes du dépôt reprennent **exactement ce notebook** avec des distributions :

- [Infer-05-Causal-Inference-CSharp](../../Probas/Infer/Infer-05-Causal-Inference-CSharp.ipynb) — le **jumeau distributionnel par message passing** : `P(Y|do(X))` calculé par mutilation de graphe en Infer.NET (EP/VMP), ajustements backdoor / front-door, paradoxe de Simpson résolu numériquement.
- [PyMC-05-Causal-Inference-Python](../../Probas/PyMC/PyMC-05-Causal-Inference-Python.ipynb) — la version **MCMC** avec l'opérateur natif `pm.do` et le contrefactuel par abduction.
- [ICT-04-CausalEmergence-Python](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb) — le même `do` monte d'un cran : à **quelle échelle** un système fait-il le plus de travail causal ?

Vue d'ensemble des quatre paradigmes : le [README IIT](../../IIT/README.md#ponts-causaux--le-do-calculus-de-pearl-à-travers-les-paradigmes), section « Ponts causaux : le do-calculus de Pearl à travers les paradigmes ».

### Formalisations Lean

Les laboratoires confrontent certains résultats calculés par Tweety à des formalisations dans deux lakes : `argumentation_lean` (Dung, extensions, synthèse stable — notebooks 05b, 05d, 12) et [`formal_logic_lean`](../Lean/formal_logic_lean/README.md) (FOL, séquents, zoo modal — laboratoires 02d, 02e, 02f, 03b, 05e). Consulter [l'inventaire Lean](LEAN_INVENTORY.md) pour les projets, modules et dépendances, sans confondre résultat calculé et preuve vérifiée.

### Ponts avec les autres séries

| Série | Connection | Détails |
|-------|------------|---------|
| **[ArgumentAnalysis](../ArgumentAnalysis/README.md)** | Argumentation agentique | Utilise Tweety comme backend Java pour le raisonnement argumentatif. Les sémantiques de Dung (notebook 5) sont directement appliquées dans l'analyse de textes : détection de sophismes via cadres de Dung, avec Semantic Kernel pour le contrôle des LLMs. |
| **[Lean](../Lean/README.md)** | Vérification formelle | Les logiques propositionnelles et FOL (notebooks 2-3) correspondent aux tactiques de preuve Lean. Les SAT solvers de Tweety complètent la vérification Lean ; les logiques modales et QBF s'y formalisent dans l'assistant de preuve Lean 4. |
| **[SmartContracts](../SmartContracts/README.md)** | Méthodes formelles | La vérification formelle SC-14 (Certora/SMTChecker) utilise les mêmes solveurs SAT/SMT. La logique propositionnelle de Tweety est la base des invariants Solidity ; la révision de croyances (notebook 4) y devient une logique de mise à jour on-chain. |
| **[SemanticWeb](../SemanticWeb/README.md)** | Logique de Description / OWL | La logique de Description (Tweety-3) est le fondement du raisonnement OWL : les ontologies OWL DL (SW-6/SW-7) utilisent les mêmes solveurs DL que Tweety — même formalisme, deux écosystèmes. |
| **[GameTheory](../../GameTheory/SocialChoice/README.md)** | Théorie du vote | Le notebook 9 (Préférences/Vote) couvre les concepts de choix social formalisés dans `GameTheory/SocialChoice/` (Arrow, Sen, Voting) : les préférences individuelles y deviennent une fonction de choix social (Borda, Condorcet, Arrow). |
| **[ML](../../ML/)** | Inférence causale | Le do-calculus de Pearl du notebook 11 correspond aux modèles causaux structurels (Pearl 2009) traités avec des distributions ; voir [Ponts causaux](#ponts-causaux--le-do-calculus-au-delà-du-symbolique). |
| **[Planners](../Planners/README.md)** | Planification argumentative | Les dialogues argumentatifs (notebook 8) peuvent être modélisés comme des problèmes de planification PDDL. |
| Lecture transversale | [La mer qui monte](../../../docs/cadrage/grothendieckian-lens.md) | Grille de lecture grothendieckienne du dépôt : changement de représentation, certification A/B/C |

Tweety est le **carrefour logique** du dépôt — chaque sous-série partenaire (Lean, SemanticWeb, ArgumentAnalysis, GameTheory, SmartContracts, ML) y trouve un point d'entrée formel vers l'argumentation computationnelle. Le pipeline complet relie les **notebooks** (qui motivent la pertinence du raisonnement explicite) aux **ports C#/.NET** (qui rendent Tweety invocable sans JVM, via IKVM) et aux **lakes** (qui formalisent les théorèmes sous-jacents, comme Arrow en Lean 4).

### Limitations connues

Limitations constatées à l'origine sous Tweety 1.28/1.29 et toujours documentées dans les notebooks courants (série 1.30 — le notebook 4 cite les changements de package 1.28 pour CrMas, le notebook 5 le `ClassCastException`) :

| Limitation | Impact | Contournement |
|------------|--------|---------------|
| **CrMas/InformationObject** | Section révision multi-agents échoue | API refactorisée, classe supprimée |
| **SimpleMlReasoner** | Bloque indéfiniment | Utiliser SPASS externe |
| **AF Learning** | ClassCastException | Bug interne, section désactivée |
| **ADF natif SAT** | Raisonnement ADF incomplet | Nécessite solveur SAT natif (non JPype) |
| **FOL avec égalité** | Heap space sur grandes requêtes | Utiliser EProver externe |

S'y ajoutent, côté .NET, les conflits de chargement entre modules du notebook C# des logiques avancées (préférer les notebooks C# spécialisés pour étudier séparément chaque formalisme), et SPASS sous Windows, qui requiert les droits administrateur.

### Modules TweetyProject couverts

#### Logiques (Notebooks 2-3)

| Module | Description | Notebook |
|--------|-------------|----------|
| `logics.pl` | Logique Propositionnelle | 2 |
| `logics.fol` | Logique du Premier Ordre | 2 |
| `logics.dl` | Logique de Description | 3 |
| `logics.ml` | Logique Modale | 3 |
| `logics.qbf` | Quantified Boolean Formulas | 3 |
| `logics.cl` | Logique Conditionnelle | 3 |
| `logics.mln` | Markov Logic Networks (FOL pondérée) | 10 |
| `causal` | Raisonnement causal (do-calculus, SCM, contrefactuels) | 11 |

#### Révision de Croyances (Notebook 4)

| Module | Description |
|--------|-------------|
| `beliefdynamics` | Opérateurs de révision AGM |
| `logics.pl.analysis` | Mesures d'incohérence |
| `logics.pl.sat` | MUS, MaxSAT |

#### Argumentation (Notebooks 5-7)

| Module | Description | Notebook |
|--------|-------------|----------|
| `arg.dung` | Frameworks de Dung | 5 |
| `arg.aspic` | ASPIC+ | 6 |
| `arg.delp` | Defeasible Logic Programming | 6 |
| `arg.aba` | Assumption-Based Argumentation | 6 |
| `lp.asp` | Answer Set Programming | 6 |
| `arg.adf` | Abstract Dialectical Frameworks | 07 |
| `arg.bipolar` | Frameworks Bipolaires | 07 |
| `arg.weighted` | Frameworks Pondérés | 07 |
| `arg.social` | Argumentation Sociale | 07 |
| `arg.setaf` | Attaques Collectives | 07 |
| `arg.extended` | Attaques Récursives | 07 |
| `arg.rankings` | Sémantiques de Classement | 7b |
| `arg.prob` | Argumentation Probabiliste | 7b |

#### Agents et Préférences (Notebooks 8-9)

| Module | Description | Notebook |
|--------|-------------|----------|
| `agents` | Framework agents de base | 8 |
| `agents.dialogues` | Dialogues argumentatifs | 8 |
| `agents.dialogues.oppmodels` | Jeux grounded (ArguingAgent) | 8 |
| `agents.dialogues.lotteries` | Loteries argumentatives | 8 |
| `preferences` | Ordres de préférence, agrégation | 9 |

Selon le notebook, certaines notions sont illustrées conceptuellement ou par une implémentation pédagogique (notamment dans les jumeaux C# from-scratch) plutôt que par un appel direct au module.

### Prochaines étapes

- **Appliquez l'argumentation à du texte réel** : la série **[ArgumentAnalysis](../ArgumentAnalysis/README.md)** utilise Tweety comme backend pour analyser des argumentations naturelles — c'est le terrain où les sémantiques de Dung rencontrent du langage humain.
- **Certifiez** : les SAT/SMT solvers de Tweety et la vérification formelle partagent le même socle. La série **[Lean](../Lean/README.md)** pousse la logique jusqu'à la preuve de programmes ; **[SmartContracts](../SmartContracts/README.md)** (SC-14) l'applique aux invariants Solidity.
- **Reliez aux ontologies** : la logique de description de Tweety-3 est le moteur de raisonnement OWL. La série **[SemanticWeb](../SemanticWeb/README.md)** (SW-6/SW-7) en fait le cœur des graphes de connaissances.
- **Élargissez au choix social** : le notebook 9 (vote, préférences) est la porte d'entrée vers la théorie du choix social formalisée en Lean dans la série **[GameTheory](../../GameTheory/SocialChoice/README.md)** (Arrow, Sen, Voting).
- Les ponts détaillés ci-dessus (`## Ponts avec les autres séries`) cartographient l'ensemble de ces connexions ; la [Lecture transversale](../../../docs/cadrage/grothendieckian-lens.md) les relie au fil rouge du dépôt.

## Ressources

**Tous niveaux.**

### Références académiques

| Référence | Couverture |
|-----------|------------|
| Dung, "On the Acceptability of Arguments" (1995) | Notebook 5, sémantiques de Dung |
| Modgil & Prakken, "The ASPIC+ Framework" (2014) | Notebook 6, argumentation structurée |
| Alchourrón, Gärdenfors & Makinson, "On the Logic of Theory Change" (1985) | Notebook 4, révision AGM |
| Enderton, *A Mathematical Introduction to Logic* (2001) | Notebooks 2-3, logiques formelles |
| Besnard & Hunter, *Elements of Argumentation* (2008) | Notebooks 5-7, théorie argumentation |
| Brewka, Eiter & Truszczynski, "Answer Set Programming at a Glance" (2011) | Notebook 6, ASP/Clingo |
| Russell & Norvig, *AIMA* 4e éd., ch. 7-8 | Cadre général logique et SAT |
| Gärdenfors & Makinson (1988) | Notebook 4, enracinement épistémique (caractérisation AGM) |
| Caminada (2006); Modgil & Caminada (2009) | Notebook 5, labellings trivalués (in/out/undec) |
| Baroni et al. (2005) | Notebook 5, sémantique CF2 (cycles impairs) |
| García & Simari, "Defeasible Logic Programming" (2004) | Notebook 6, DeLP |
| Brewka & Woltran, "Abstract Dialectical Frameworks" (2010) | Notebook 07, ADF |
| Cayrol & Lagasquie-Schiex (2005) | Notebook 07, frameworks bipolaires (BAF) |
| Bonzon, Delobelle, Konieczny & Maudet (2016) | Notebook 7b, sémantiques de classement |
| Arrow, "Social Choice and Individual Values" (1951) | Notebook 9, théorème d'impossibilité (choix social) |

### Ressources en ligne

- [TweetyProject](https://tweetyproject.org/) et sa [documentation API](https://tweetyproject.org/api/).
- [Code source de TweetyProject](https://github.com/TweetyProjectTeam/TweetyProject) et [documentation JPype](https://jpype.readthedocs.io/).
- [SPASS](https://www.spass-prover.org/download/binaries/) et [EProver](https://eprover.org/) pour les solveurs externes.
- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) pour l'inventaire et la maturité des notebooks.

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT.
TweetyProject est sous licence LGPL 3.0.
