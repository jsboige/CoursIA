# TweetyProject — raisonner avec des connaissances explicites

[↑ SymbolicAI](../README.md) | [SemanticWeb →](../SemanticWeb/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI-Tweety
pedagogical_count: 39
breakdown: Tweety=39
maturity: BETA=37, ALPHA=2
-->

Cette série découvre l'intelligence artificielle symbolique avec [TweetyProject](https://tweetyproject.org/), bibliothèque Java de logique et d'argumentation. Elle s'adresse aux étudiants, développeurs et chercheurs qui savent programmer en Python ou en C#. Les notions de logique sont introduites progressivement ; une familiarité avec les ensembles et les graphes facilite la suite. Les approches symboliques rendent règles et arguments inspectables ; les approches statistiques apprennent des régularités et généralisent à partir des données. Elles sont complémentaires : les réseaux logiques de Markov associent par exemple formules et poids probabilistes. Le fil rouge de la série est l'**explicabilité** : là où un modèle de langage produit une réponse, Tweety produit un argument, une chaîne de raisonnement que l'on peut inspecter, attaquer et défendre.

## Comment lire ce README

**Découverte.** Le dépôt suit le principe des parcours à plusieurs vitesses : [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture).

- Vous découvrez : suivez les numéros du parcours principal.
- Vous creusez un palier : ouvrez sa section dans les approfondissements.
- Vous cherchez la recherche en cours : consultez les sous-séries et « Pour aller plus loin ».

Un nom de carnet se lit `Tweety-<NN>[<lettre>]-<Titre>-<Noyau>.ipynb`. Un numéro nu (`Tweety-05-...`) est une marche du parcours principal. Une lettre après le numéro (`Tweety-02b-...`) signale un approfondissement facultatif de ce palier. Le suffixe donne le noyau à installer : `-Python`, `-CSharp` ou `-Lean`, et `-Lean-Python` pour un carnet Python qui pilote Lean.

## Parcours principal

**Découverte à pratique.** Chaque ligne constitue un palier ; choisissez le langage qui vous convient. Les carnets C# supplémentaires des paliers 03 et 04 portent des sujets distincts, indiqués explicitement sur leur ligne.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Installation Python](Tweety-01-Setup-Python.ipynb) | Préparer la JVM, JPype, les modules Java et les solveurs. | Découverte | — |
| 02 | [Python](Tweety-02-Basic-Logics-Python.ipynb) · [C#](Tweety-02-Basic-Logics-CSharp.ipynb) | Formules propositionnelles, satisfaisabilité et premiers raisonnements logiques. | Découverte | [02b](Tweety-02b-Semantics-CSharp.ipynb) · [02c](Tweety-02c-FOL-CSharp.ipynb) · [02d](Tweety-02d-FOL-Lab-Lean-Python.ipynb) · [02e](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) · [02f](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) |
| 03 | [Logiques avancées Python](Tweety-03-Advanced-Logics-Python.ipynb) · [C#](Tweety-03-Advanced-Logics-CSharp.ipynb) · [Conditionnelle C#](Tweety-03-Conditional-Logics-CSharp.ipynb) · [Dung C#](Tweety-03-Dung-CSharp.ipynb) · [Modale C#](Tweety-03-ModalLogic-CSharp.ipynb) · [QBF C#](Tweety-03-QBF-CSharp.ipynb) | Explorer ontologies, modalités, formules booléennes quantifiées et conditionnelles ; le carnet Dung introduit également les attaques entre arguments. | Licence | [03b](Tweety-03b-Modal-Lab-Lean-Python.ipynb) |
| 04 | [Révision Python](Tweety-04-Belief-Revision-Python.ipynb) · [C#](Tweety-04-Belief-Revision-CSharp.ipynb) · [ASPIC+ C#](Tweety-04-Aspic-CSharp.ipynb) | Identifier les incohérences, réviser des croyances et construire des arguments à partir de règles. | Licence | — |
| 05 | [Python](Tweety-05-Abstract-Argumentation-Python.ipynb) · [C#](Tweety-05-Abstract-Argumentation-CSharp.ipynb) | Modéliser attaques et acceptabilité dans les cadres de Dung ; comparer les sémantiques. | Licence | [05b](Tweety-05b-Argumentation-Lean.ipynb) · [05d](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) · [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) |
| 06 | [Python](Tweety-06-Structured-Argumentation-Python.ipynb) · [C#](Tweety-06-Structured-Argumentation-CSharp.ipynb) | Construire des arguments structurés : ASPIC+, règles et approches apparentées. | Licence | — |
| 07 | [Python](Tweety-07-Extended-Frameworks-Python.ipynb) · [C#](Tweety-07-Extended-Frameworks-CSharp.ipynb) | Étendre les cadres abstraits avec supports, attaques collectives et autres relations. | Licence | [07b Python](Tweety-07b-Ranking-Probabilistic-Python.ipynb) · [07b C#](Tweety-07b-Ranking-Probabilistic-CSharp.ipynb) |
| 08 | [Python](Tweety-08-Agent-Dialogues-Python.ipynb) · [C#](Tweety-08-Agent-Dialogues-CSharp.ipynb) | Faire dialoguer des agents au moyen de protocoles argumentatifs. | Licence | — |
| 09 | [Python](Tweety-09-Preferences-Python.ipynb) · [C#](Tweety-09-Preferences-CSharp.ipynb) | Représenter les préférences et agréger des choix par des règles de vote. | Licence | — |
| 10 | [Python](Tweety-10-MLN-Python.ipynb) · [C#](Tweety-10-MLN-CSharp.ipynb) | Associer formules du premier ordre et poids dans les réseaux logiques de Markov. | Licence | — |
| 11 | [Python](Tweety-11-Causal-Python.ipynb) · [C#](Tweety-11-Causal-CSharp.ipynb) | Distinguer observation, intervention et raisonnement contrefactuel. | Licence | — |
| 12 | [Python](Tweety-12-Grounded-Via-TweetyProject-Python.ipynb) | Calculer une extension grounded avec Tweety et la confronter à une formalisation Lean ; voir [Formalisations Lean](#formalisations-lean). | Recherche | — |

### Parcours ciblés

Trois raccourcis, une fois le carnet 01 exécuté :

- **Fondations logiques** : 02, 03 et 04, puis l'argumentation abstraite (05) pour la théorie ou les applications (08-09) pour les cas d'usage.
- **Argumentation computationnelle** : la partie propositionnelle de 02, puis 05 (Dung et ses sémantiques), 06 (ASPIC+, DeLP), 07 (ADF, bipolarité) et 07b (classement et probabilités).
- **Applications multi-agents** : 02 pour l'environnement, 05 pour les sémantiques de Dung, puis 08 (protocoles de dialogue) et 09 (préférences et vote).

### Ce que le parcours fait acquérir

- **Les logiques classiques** (02-04) : propositionnelle, premier ordre, modale, description. Un même énoncé se décide mécaniquement : un solveur SAT tranche, un raisonneur de logique de description classe.
- **L'argumentation** (05-07b), la contribution la plus originale de Tweety : Dung, ASPIC+, ABA, ADF, argumentation bipolaire et probabiliste. Chaque modèle définit non pas quelle conclusion est vraie, mais quel argument résiste aux attaques : une logique du débat.
- **Les applications** (08-11) : dialogues entre agents, préférences et vote, puis le passage vers le statistique (réseaux logiques de Markov) et le causal. La boucle va du raisonnement individuel à la délibération collective.

### Concepts clés et applications

Une formule propositionnelle combine des propositions par des opérateurs booléens ; la logique du premier ordre ajoute prédicats et quantificateurs. Les logiques de description décrivent des ontologies, tandis que la logique modale exprime nécessité et possibilité. La révision AGM étudie la mise à jour des croyances ; les sous-ensembles minimaux insatisfaisables (MUS) aident à localiser les conflits. En argumentation, une sémantique choisit les ensembles d'arguments acceptables selon leurs attaques. Les arguments structurés ajoutent prémisses et règles, tandis que l'ASP décrit des solutions par modèles.

Ces techniques servent notamment à l'aide à la décision, au raisonnement juridique, aux ontologies, à la négociation multi-agents, à la vérification et à l'agrégation de préférences. Elles peuvent aussi structurer ou vérifier certaines réponses de modèles de langage sans garantir leur exactitude générale.

Un cadre de Dung (carnet 05) se réduit à un graphe orienté : les nœuds sont les arguments, les flèches les attaques. La question n'est pas « l'argument est-il vrai ? » mais « survit-il aux attaques ? ».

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

C n'a pas d'attaquant : l'extension grounded l'accepte. B, attaqué par C accepté, est rejeté. A n'est attaqué que par B rejeté : il est accepté, d'où `{A, C}`. Un argument est acceptable si tous ses attaquants sont eux-mêmes défaits ; les sémantiques preferred et stable, et le traitement des cycles (CF2), raffinent ce même calcul.

### Du symbolique au statistique et au causal

Les réseaux logiques de Markov donnent un poids aux formules : une contrainte fortement pondérée pénalise ses violations, tandis qu'un poids nul ne privilégie aucune interprétation par cette formule. L'exemple du pingouin combine une règle générale sur les oiseaux et une exception.

L'échelle causale distingue l'**association** observée, l'**intervention** `do(X)` qui remplace une équation du modèle, et le **contrefactuel**, qui interroge ce qui se serait produit autrement dans une situation donnée. Un baromètre peut prédire la pluie sans que forcer son aiguille à baisser ne provoque la pluie. Les modèles qualitatifs du carnet 11 illustrent cette distinction ; ils ne chiffrent pas à eux seuls un effet causal.

## Approfondissements

**Approfondissement et recherche.** Ces carnets sont facultatifs ; les suffixes indiquent le palier, non une étape imposée pour poursuivre.

### Autour de 02 — sémantique et preuves

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 02b | [Sémantique C#](Tweety-02b-Semantics-CSharp.ipynb) | Mondes possibles et interprétation des formules. | C# et .NET Interactive | Licence |
| 02c | [Premier ordre C#](Tweety-02c-FOL-CSharp.ipynb) | Signatures, prédicats et formules du premier ordre avec Tweety. | C#, quantificateurs | Licence |
| 02d | [Laboratoire FOL](Tweety-02d-FOL-Lab-Lean-Python.ipynb) | Compare raisonnement Tweety et certificats Lean sur des conséquences et contre-modèles. | Python, FOL et environnement Lean | Recherche |
| 02e | [Hilbert et Gentzen](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) | Construit des preuves et examine l'élimination des coupures dans le calcul des séquents. | Logique propositionnelle, Lean et calculs de preuve | Recherche |
| 02f | [Zoo modal](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) | Compare des systèmes modaux, leurs inclusions et leurs profils certifiés. | Logique modale et environnement Lean | Recherche |

### Autour de 03 — cadres modaux

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 03b | [Laboratoire modal](Tweety-03b-Modal-Lab-Lean-Python.ipynb) | Relie axiomes modaux, propriétés de cadres de Kripke et certificats Lean. | Modalité, Python et Lean | Recherche |

### Autour de 05 — argumentation certifiée

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 05b | [Argumentation Lean](Tweety-05b-Argumentation-Lean.ipynb) | Vérifie les définitions et théorèmes de Dung dans le lake `argumentation_lean`. | Noyau Lean et lake construit | Recherche |
| 05d | [Synthèse stable](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) | Cherche une extension avec Z3 puis vérifie son certificat dans `argumentation_lean`. | Python, Z3 et Lean | Recherche |
| 05e | [Laboratoire propositionnel](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) | Compare Tweety, énumération Python et certification Lean sur les mêmes formules. | Logique propositionnelle, Python et Lean | Recherche |

### Autour de 07 — classement et incertitude

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|---|---|---|---|---|
| 07b | [Python](Tweety-07b-Ranking-Probabilistic-Python.ipynb) · [C#](Tweety-07b-Ranking-Probabilistic-CSharp.ipynb) | Classe les arguments et étudie leur incertitude probabiliste. | Cadres de Dung et notions de probabilité | Licence |

## Sous-séries

**Pratique.** Le dossier [_probes](_probes/) contient une [sonde d'initialisation IKVM](_probes/Tweety-IKVM-Init-Probe.ipynb), utile après le [carnet d'installation](Tweety-01-Setup-Python.ipynb) pour diagnostiquer .NET ; c'est un instrument technique, pas un parcours pédagogique. Ce dossier ne comporte pas de README propre.

## Installation

**Pratique.** Depuis le dossier Tweety, installer les dépendances Python et ouvrir le carnet de configuration :

```bash
pip install -r requirements.txt
pip install jpype1 requests tqdm clingo z3-solver python-sat
jupyter notebook Tweety-01-Setup-Python.ipynb
```

Le carnet prépare le JDK, les JARs et les outils nécessaires à JPype. Les carnets C# utilisent .NET Interactive ; certains chargent les assemblages IKVM fournis, d'autres présentent des implémentations pédagogiques en C# pur. Les recettes et versions de compilation sont détaillées dans [dotnet-build](dotnet-build/README.md). Les laboratoires Python/Lean demandent également une installation Lean et les projets indiqués dans leurs cellules ; le compagnon natif demande un noyau Lean.

### Architecture et outils externes

Python appelle les bibliothèques Java par JPype et une JVM ; côté C#, IKVM permet de charger les assemblages Java convertis dans .NET. `tweety_init.py` centralise l'initialisation pour certains carnets. Les JARs, ressources et outils téléchargés sont des données d'exécution ; les recettes de conversion .NET vivent dans `dotnet-build/`.

Clingo résout les programmes ASP ; SPASS sert au raisonnement modal, EProver au premier ordre, Z3 aux contraintes SMT et PySAT aux problèmes SAT/MaxSAT. Le script de téléchargement permet de préparer les ressources :

```bash
python scripts/download_tweety_tools.py --all
python scripts/download_tweety_tools.py --clingo
python scripts/download_tweety_tools.py --help
```

La disponibilité des binaires dépend du système : consulter les instructions du carnet de configuration et les sites des outils si un solveur n'est pas détecté.

Le script de vérification contrôle l'environnement et les carnets, depuis le dossier `scripts/` :

```bash
python verify_all_tweety.py --check-env            # JDK, JARs, outils externes
python verify_all_tweety.py --quick                # structure des carnets
python verify_all_tweety.py --analyze-outputs -v   # sorties existantes
python verify_all_tweety.py --execute -v           # exécution complète (lente)
python verify_all_tweety.py --notebook Tweety-02 --analyze-outputs
```

D'autres options (`--cell-by-cell`, `--execute-missing`, `--json`, `--timeout`) sont listées par `--help`.

### FAQ et versions

- **JVM déjà démarrée ou erreur JPype** : redémarrer le noyau Jupyter, puis réinitialiser Tweety ; une JVM déjà lancée ne peut pas recevoir un nouveau chemin de classes comme au démarrage.
- **Clingo introuvable** : vérifier le PATH ou utiliser l'option `--clingo` du script ci-dessus.
- **EProver lent ou mémoire insuffisante** : réduire la base ou la formule et vérifier la configuration du solveur.
- **JAR non chargé** : contrôler les fichiers téléchargés et la variable `TWEETY_VERSION` du carnet de configuration, puis redémarrer le noyau.
- **Chargement initial lent** : le premier appel initialise la JVM et charge les classes ; attendre la fin de cette initialisation.
- **Ordre des carnets** : chaque carnet présuppose la configuration faite par le carnet 01 (JDK, JARs, JVM, outils externes) ; une fois celui-ci exécuté, les suivants se lisent dans l'ordre du parcours.

La configuration recommande TweetyProject 1.30, qui comprend notamment des modules d'explication et de causalité. Les versions antérieures 1.28 et 1.29 diffèrent par leurs API et modules ; vérifier la compatibilité avant de changer `TWEETY_VERSION`. Les versions du runtime IKVM peuvent aussi différer entre assemblages et carnets : suivre la recette du module utilisé.

## Pour aller plus loin

**Recherche.** Les résultats formels et les limites des moteurs demandent de distinguer calcul, hypothèses et certificats.

### Formalisations Lean

Le projet `argumentation_lean` formalise les notions de Dung et les extensions ; les approfondissements 05b et 05d le mobilisent. Le carnet 12 confronte le calcul grounded de Tweety à une formalisation. Consulter [l'inventaire Lean](LEAN_INVENTORY.md) pour les projets, modules et dépendances, sans confondre résultat calculé et preuve vérifiée.

### Limitations connues

Les carnets documentent des difficultés selon les modules et versions : changement d'API CrMas, blocage possible de `SimpleMlReasoner`, exception `ClassCastException` dans AF Learning, dépendance de certains raisonnements ADF à un solveur SAT natif, et coût mémoire des requêtes FOL avec égalité. SPASS ou EProver peuvent être nécessaires selon le problème. Le carnet C# des logiques avancées signale des conflits de chargement entre modules : préférer les carnets C# spécialisés pour étudier séparément les formalismes concernés.

### Modules TweetyProject couverts

Les logiques utilisent notamment `logics.pl`, `logics.fol`, `logics.dl`, `logics.ml`, `logics.qbf`, `logics.cl` et `logics.mln` ; `beliefdynamics` et les analyses propositionnelles abordent la révision et l'incohérence. L'argumentation mobilise `arg.dung`, `arg.aspic`, `arg.delp`, `arg.aba`, `arg.adf`, `arg.bipolar`, `arg.weighted`, `arg.social`, `arg.setaf`, `arg.extended`, `arg.rankings` et `arg.prob`, ainsi que `lp.asp`. Les modules `agents`, `agents.dialogues`, `preferences` et `causal` introduisent les dialogues, le choix social et la causalité. Selon le carnet, certaines notions sont illustrées conceptuellement ou par une implémentation pédagogique plutôt que par un appel direct au module.

### Ponts avec les autres séries

- [ArgumentAnalysis](../ArgumentAnalysis/README.md) relie les cadres argumentatifs à l'analyse de textes.
- [Lean](../Lean/README.md) approfondit la preuve formelle ; [SemanticWeb](../SemanticWeb/README.md) développe ontologies et logique de description.
- [SmartContracts](../SmartContracts/README.md) illustre la vérification d'invariants ; [Planners](../Planners/README.md) étudie la planification et ses solveurs.
- [GameTheory](../../GameTheory/README.md) approfondit préférences, vote et choix social.
- [Infer — causalité](../../Probas/Infer/Infer-05-Causal-Inference.ipynb) et [PyMC — causalité](../../Probas/PyMC/PyMC-05-Causal-Inference.ipynb) reprennent le carnet 11 avec des distributions : `P(Y|do(X))` par mutilation de graphe, ajustements backdoor et front-door, paradoxe de Simpson résolu numériquement ; [ICT — émergence causale](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb) interroge l'échelle de description causale. Le [README IIT](../../IIT/README.md#ponts-causaux--le-do-calculus-de-pearl-à-travers-les-paradigmes) compare ces paradigmes.
- La [lecture transversale](../../../docs/cadrage/grothendieckian-lens.md) relie ces ponts au fil rouge du dépôt.

## Ressources

**Tous niveaux.**

| Référence | Carnets |
|---|---|
| Dung, « On the Acceptability of Arguments » (1995) | 05, sémantiques de Dung |
| Caminada (2006) ; Modgil & Caminada (2009) | 05, labellings trivalués (in/out/undec) |
| Baroni et al. (2005) | 05, sémantique CF2 (cycles impairs) |
| Modgil & Prakken, « The ASPIC+ Framework » (2014) | 06, argumentation structurée |
| García & Simari, « Defeasible Logic Programming » (2004) | 06, DeLP |
| Brewka, Eiter & Truszczynski, « Answer Set Programming at a Glance » (2011) | 06, ASP et Clingo |
| Brewka & Woltran, « Abstract Dialectical Frameworks » (2010) | 07, ADF |
| Cayrol & Lagasquie-Schiex (2005) | 07, cadres bipolaires |
| Bonzon, Delobelle, Konieczny & Maudet (2016) | 07b, sémantiques de classement |
| Besnard & Hunter, *Elements of Argumentation* (2008) | 05-07, théorie de l'argumentation |
| Alchourrón, Gärdenfors & Makinson, « On the Logic of Theory Change » (1985) | 04, révision AGM |
| Gärdenfors & Makinson (1988) | 04, enracinement épistémique |
| Enderton, *A Mathematical Introduction to Logic* (2001) | 02-03, logiques formelles |
| Russell & Norvig, *AIMA* 4e éd., chap. 7-8 | cadre général, logique et SAT |
| Arrow, « Social Choice and Individual Values » (1951) | 09, théorème d'impossibilité |

- [TweetyProject](https://tweetyproject.org/) et sa [documentation API](https://tweetyproject.org/api/).
- [Code source de TweetyProject](https://github.com/TweetyProjectTeam/TweetyProject) et [documentation JPype](https://jpype.readthedocs.io/).
- [SPASS](https://www.spass-prover.org/download/binaries/) et [EProver](https://eprover.org/) pour les solveurs externes.
- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) pour l'inventaire et la maturité des carnets.

## Licence

**Tous niveaux.** Les notebooks sont distribués sous licence MIT ; TweetyProject est sous licence LGPL 3.0.
