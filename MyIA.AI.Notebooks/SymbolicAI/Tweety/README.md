# TweetyProject — Que peut-on encore conclure ?

<!-- CATALOG-STATUS
series: SymbolicAI-Tweety
pedagogical_count: 39
breakdown: Tweety=39
maturity: BETA=37, ALPHA=2
-->

[↑ IA symbolique](../README.md) · [Analyse de l’argumentation](../ArgumentAnalysis/README.md) · [Web sémantique](../SemanticWeb/README.md)

Sur le tableau, quelqu’un a écrit `a → b → c`. Dans le carnet Python, le programme conclut que `c` est vrai. Dans un carnet C#, l’écran montre un monde où `a`, `b` et `c` sont tous faux. Les deux programmes ont raison. Il faut relire une ligne de la base de connaissances pour voir pourquoi.

Quelques séances plus tard, vous dessinerez les mêmes flèches pour reconstituer un débat. Cette fois, `a` conteste `b`, qui conteste `c`. Si personne ne s’en prend à `a`, son intervention peut sauver `c`. Que se passe-t-il si `a` conteste aussi `c` ? En logique, la flèche directe de `a` à `c` n’ajoutait rien aux deux implications de départ. Dans le débat, elle change le dénouement.

**De quelle information et de quelle règle dépend une conclusion ?** C’est la question que la série vous propose de garder en tête en passant des formules aux débats, puis aux décisions collectives et aux explications causales. Les bibliothèques Java de [TweetyProject](https://tweetyproject.org/) permettent d’essayer plusieurs manières de raisonner sur de petits exemples. On peut dessiner les cas possibles, interroger le moteur et, quand les deux résultats diffèrent, retrouver l’hypothèse qui manque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première rencontre**, ouvrez les sorties de [la logique propositionnelle](#la-ligne-qui-change-la-réponse) et gardez une feuille de papier pour le [débat à trois arguments](#quand-la-flèche-devient-une-attaque). Vous pouvez suivre les deux expériences sans installation.
- **Pour apprendre à modéliser**, suivez le parcours principal. Les premières étapes introduisent les connecteurs et les quantificateurs. Pour la suite, il est utile de savoir lire un ensemble, une inclusion et un graphe orienté.
- **Pour animer une séance sur les décisions collectives**, partez du graphe d’attaque, donnez la parole aux agents puis [réunissez le jury](#du-dialogue-au-vote). Demandez à chacun de prévoir le résultat avant d’ouvrir les sorties.
- **Pour étudier une preuve**, choisissez un laboratoire dans les approfondissements. Suivez la même formule depuis l’essai sur des exemples jusqu’à [l’énoncé que Lean vérifie](#ce-que-dit-le-théorème).

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Préparer une première expérience](Tweety-01-Setup-Python.ipynb) | Retrouver la machine virtuelle Java, les bibliothèques chargées et les solveurs disponibles. | Pratique | [Choisir son environnement](#installation-et-prérequis) |
| 02 | [Formules et modèles](Tweety-02-Basic-Logics-Python.ipynb) | Construire une formule, chercher un monde qui la satisfait et établir une conséquence. | Découverte | [C#](Tweety-02-Basic-Logics-CSharp.ipynb) · [02b](Tweety-02b-Semantics-CSharp.ipynb) · [02c](Tweety-02c-FOL-CSharp.ipynb) · [02d](Tweety-02d-FOL-Lab-Lean-Python.ipynb) · [02e](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb) · [02f](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) |
| 03 | [Changer de langage logique](Tweety-03-Advanced-Logics-Python.ipynb) | Décrire des catégories, des mondes accessibles, des choix booléens quantifiés ou des règles qui admettent des exceptions. | Licence | [Description en C#](Tweety-03-Advanced-Logics-CSharp.ipynb) · [03b](Tweety-03b-Modal-Lab-Lean-Python.ipynb) |
| 04 | [Réviser ses croyances](Tweety-04-Belief-Revision-Python.ipynb) | Isoler une contradiction et décider ce qu’on peut conserver en acceptant une nouvelle information. | Licence | [Révision en C#](Tweety-04-Belief-Revision-CSharp.ipynb) |
| 05 | [Argumentation abstraite](Tweety-05-Abstract-Argumentation-Python.ipynb) | Chercher les arguments que l’on peut accepter ensemble et comparer les critères dans un cycle. | Découverte et licence | [C#](Tweety-05-Abstract-Argumentation-CSharp.ipynb) · [05b](Tweety-05b-Argumentation-Lean.ipynb) · [05d](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb) · [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) |
| 06 | [Argumentation structurée](Tweety-06-Structured-Argumentation-Python.ipynb) | Construire les arguments à partir de faits et de règles, puis retrouver l’origine d’une attaque. | Licence | [C#](Tweety-06-Structured-Argumentation-CSharp.ipynb) |
| 07 | [Cadres étendus](Tweety-07-Extended-Frameworks-Python.ipynb) | Modéliser un soutien, une attaque collective ou une condition d’acceptation. | Master | [C#](Tweety-07-Extended-Frameworks-CSharp.ipynb) · [07b](Tweety-07b-Ranking-Probabilistic-Python.ipynb) |
| 08 | [Dialogues entre agents](Tweety-08-Agent-Dialogues-Python.ipynb) | Suivre ce qu’un agent s’engage à défendre et ce qu’il espère gagner à intervenir. | Licence | [C#](Tweety-08-Agent-Dialogues-CSharp.ipynb) |
| 09 | [Préférences et vote](Tweety-09-Preferences-Python.ipynb) | Comparer un classement par points aux résultats des duels entre candidats. | Licence | [C#](Tweety-09-Preferences-CSharp.ipynb) |
| 10 | [Réseaux logiques de Markov](Tweety-10-MLN-Python.ipynb) | Donner un poids à une règle et mesurer l’effet d’une exception sur la probabilité d’une conclusion. | Master | [C#](Tweety-10-MLN-CSharp.ipynb) |
| 11 | [Modèles causaux](Tweety-11-Causal-Python.ipynb) | Comparer ce qu’on apprend en regardant un instrument et ce qu’on provoque en déplaçant son aiguille. | Master | [C#](Tweety-11-Causal-CSharp.ipynb) |
| 12 | [Retour au graphe d’attaque](Tweety-12-Grounded-Via-TweetyProject-Python.ipynb) | Confronter une itération écrite à la main à l’extension calculée par la bibliothèque. | Master et recherche | [Du calcul au point fixe](#le-retour-aux-trois-flèches) |

Le titre aide à choisir entre deux carnets qui portent le même numéro. En C#, le carnet `03-Dung` rejoint l’argumentation abstraite du 05 et le `04-Aspic` l’argumentation structurée du 06. Vous pouvez les lire au moment de rencontrer ces sujets. Une lettre après le numéro ouvre un détour facultatif, décrit ci-dessous.

## Approfondissements — De la licence à la recherche

### La ligne qui change la réponse

Dans [02b, les mondes possibles en C#](Tweety-02b-Semantics-CSharp.ipynb), les flèches abrègent deux formules, `a → b` et `b → c`. Un monde indique quelles lettres sont vraies. Une implication est fausse dans un seul cas, lorsque sa prémisse est vraie et sa conclusion fausse. Appliquez ce critère aux huit mondes possibles. Voici ceux qui restent.

| Lettres vraies | Les deux implications tiennent-elles ? | Au moins une lettre est-elle vraie ? |
|---|---|---|
| Aucune | Oui | Non |
| `c` | Oui | Oui |
| `b, c` | Oui | Oui |
| `a, b, c` | Oui | Oui |

Dans le [02 Python](Tweety-02-Basic-Logics-Python.ipynb), cherchez `kb_str` près de `SimplePlReasoner`. Une ligne supplémentaire impose `a || b || c`. Elle écarte précisément le premier monde. Dans tous les autres, `c` est vrai. Le commentaire affiché sous la réponse du moteur cite les deux implications. Il vous appartient maintenant de le compléter.

Pour vérifier une conséquence avec un solveur de satisfaisabilité (SAT), ajoutez la négation de la conclusion à la base. Si vous trouvez un monde qui satisfait encore le tout, vous tenez un contre-exemple. Essayez avec `¬c` avant et après l’ajout de la disjonction. Les [scripts de comparaison](scripts/README.md) donnent un autre exercice où deux solveurs proposent des solutions différentes à une même formule.

Passez aux prédicats avec [02c, le premier ordre en C#](Tweety-02c-FOL-CSharp.ipynb). Si tous les humains sont mortels et que Socrate est un humain, la conclusion suit. Que sait-on de Platon ? Dans un monde ouvert, l’échec d’une requête vous laisse encore la possibilité de chercher un modèle où elle est vraie. Essayez aussi la requête opposée.

### Du langage au raisonneur

La logique de description du 03 sépare les relations entre catégories, dans la *TBox*, des faits sur les individus, dans l’*ABox*. En lisant les requêtes du [carnet C#](Tweety-03-Advanced-Logics-CSharp.ipynb), demandez-vous quelle assertion changer pour faire basculer une réponse. Le [03 Python](Tweety-03-Advanced-Logics-Python.ipynb) élargit ensuite l’expérience à d’autres langages. Lisez chaque sortie jusqu’à la dernière opération réellement effectuée.

| Question | Où regarder | Limite visible dans les sorties |
|---|---|---|
| Une propriété est-elle vraie dans tous les mondes accessibles ? | [Logique modale en C#](Tweety-03-ModalLogic-CSharp.ipynb) | Le lecteur de formules reconnaît les modalités. Côté Python, la traduction vers le format DFG de SPASS fait obstacle à l’essai de raisonnement. |
| Existe-t-il un choix de vérité qui convient ? | [Formules booléennes quantifiées en C#](Tweety-03-QBF-CSharp.ipynb) | On peut rendre `a` vrai. Le raisonneur embarqué renvoie pourtant `false` pour `∃a. a`. Le témoin propositionnel `a ∨ ¬a` réussit. |
| Que déduire d’une règle qui admet des exceptions ? | [Logique conditionnelle en C#](Tweety-03-Conditional-Logics-CSharp.ipynb) | L’assemblage se charge. Les types attendus restent inaccessibles dans cet essai et le code des raisonneurs est présenté en commentaire. |

Pour travailler la modalité malgré la difficulté de traduction, ouvrez le [laboratoire 03b](Tweety-03b-Modal-Lab-Lean-Python.ipynb). Dans un cadre de Kripke, chaque monde voit certains mondes, parfois lui-même. Si un monde ne se voit pas, donnez à une proposition la valeur « vrai » partout où il regarde et « faux » chez lui. Vous venez de construire un contre-exemple à `□p → p`. Le carnet retrouve exactement cette correspondance en examinant les 512 relations possibles sur trois mondes. Le [laboratoire 02f](Tweety-02f-Modal-Zoo-Lean-Python.ipynb) élargit la question aux systèmes de logique modale. Sur son diagramme, cherchez pourquoi K4 et KT sont incomparables.

### Changer d’avis sans tout perdre

La [révision en C#](Tweety-04-Belief-Revision-CSharp.ipynb) part de `a`, `a → b` et `¬c`. On vient d’apprendre `¬b`. Une simple addition laisse déduire à la fois `b` et `¬b`. Le programme conserve finalement `a`, `¬b` et `¬c`. Il a renoncé à la règle. Quel autre choix aurait permis de conserver cette règle ?

L’identité de Levi décrit la révision comme une contraction suivie d’une expansion. On retire d’abord assez de la base pour qu’elle cesse d’impliquer ce que la nouvelle information contredit. On introduit ensuite cette information. La théorie AGM donne des critères pour examiner la rationalité de ce changement.

Dans le [04 Python](Tweety-04-Belief-Revision-Python.ipynb), un sous-ensemble minimal insatisfaisable (MUS) localise un conflit. Enlevez-en une formule quelconque et ce sous-ensemble redevient satisfaisable. D’autres conflits peuvent subsister ailleurs dans la base. C’est là qu’intervient le choix des corrections. Dans l’exemple MaxSAT, les poids donnent un coût aux renoncements. Le coût optimal affiché vaut 25. Si vous modifiez les poids sans toucher aux formules, quelles contradictions retrouverez-vous ?

### Quand la flèche devient une attaque

Lisez maintenant les flèches de gauche à droite comme des objections. Un groupe défend un argument lorsqu’il peut répondre à **chacun** de ses attaquants en l’attaquant à son tour. Un argument sans attaquant est donc défendu dès le départ.

```mermaid
flowchart LR
    A["a"] -->|attaque| B["b"]
    B -->|attaque| C["c"]
    A -.->|objection supplémentaire| C
```

Cachez d’abord la flèche pointillée. L’argument `a` est à l’abri. Il attaque `b`, le seul adversaire de `c`. Au tour suivant, `c` est défendu. Le groupe obtenu en partant de l’ensemble vide et en reprenant à chaque tour tous les arguments défendus s’appelle ici l’**extension fondée** (*grounded*). Elle vaut `{a, c}`. Rétablissez la flèche pointillée. Pour continuer de défendre `c`, il faudrait répondre à `a`. Personne ne le fait. Il reste `{a}`.

Le [03 Dung en C#](Tweety-03-Dung-CSharp.ipynb) permet d’essayer un cycle et une auto-attaque. Le 05 pousse la comparaison plus loin. Dessinez `a → b → c → d → e → a`. Une extension **stable** doit rester sans conflit interne et attaquer tout argument laissé dehors. Choisir `a` impose d’écarter `b`, puis de retenir `c` puisque son unique attaquant est écarté. Continuez jusqu’à rejoindre le point de départ. Où l’alternance se brise-t-elle ?

| Critère sur le cycle impair du 05 | Sortie | Lecture |
|---|---|---|
| Stable | `[]` | Aucun ensemble ne remplit les conditions. |
| Préférée | `[{}]` | Une seule extension est maximale parmi les ensembles admissibles. Elle est vide. |
| CF2 | `{a,c}`, `{a,d}`, `{b,d}`, `{b,e}`, `{c,e}` | Sur cette composante fortement connexe, on retient les ensembles sans conflit maximaux pour l’inclusion. |

Entre « aucune réponse » et « une réponse qui ne retient rien », la différence tient à une paire d’accolades. Elle compte si un programme doit décider de solliciter un nouvel argument ou d’appliquer un autre critère.

### D’où viennent les objections

Dans le [06 Python](Tweety-06-Structured-Argumentation-Python.ipynb), partez des faits `b` et `c`. Une règle permet d’inférer `d` à partir de `b`. Une autre conduit de `b` et `c` à `a`, puis une dernière de `a` à `¬d`. ASPIC+ conserve la construction des deux arguments et fait apparaître leurs attaques mutuelles. L’extension fondée conserve les arguments pour `b`, `c` et `a`. Elle laisse les deux conclusions adverses en suspens.

Le [04 ASPIC+ en C#](Tweety-04-Aspic-CSharp.ipynb) distingue les règles strictes de celles qu’une exception peut faire céder. Dans le [06 C#](Tweety-06-Structured-Argumentation-CSharp.ipynb), comparez les attaques construites par le code pédagogique à celles du moteur. Pour déplacer la question vers les hypothèses que l’on peut contester, revenez en Python à l’argumentation par hypothèses (ABA). Pour étudier des règles sujettes à exception, suivez le programme DeLP. La dernière expérience passe par Clingo pour calculer des ensembles de réponses (ASP).

Le 07 donne au désaccord d’autres formes. Deux témoignages peuvent être convaincants ensemble alors qu’aucun ne suffit à lui seul. Dessiner deux attaques indépendantes changerait le sens de ce témoignage collectif. Dans l’exemple SetAF, le calcul retrouve `{b, c, d}` dans les deux langages. Comparez cette représentation aux conditions d’acceptation des cadres dialectiques abstraits (ADF), puis aux cadres où un argument peut en soutenir un autre, où une attaque porte un poids ou devient elle-même la cible d’une attaque.

Le [07b Python](Tweety-07b-Ranking-Probabilistic-Python.ipynb) demande ensuite de classer les arguments. Le score produit par `Categorizer` et la fréquence d’acceptation sur des sous-graphes aléatoires répondent à deux questions différentes. Le [07b C#](Tweety-07b-Ranking-Probabilistic-CSharp.ipynb) étudie des probabilités conditionnelles relationnelles. Dans la sortie conservée, le solveur configuré refuse l’optimisation sous contraintes. Les probabilités marginales restent à calculer.

### Du dialogue au vote

Dans le [08 C#](Tweety-08-Agent-Dialogues-CSharp.ipynb), un agent défend le télétravail. Faute de contre-argument jouable, son adversaire concède le point. Dans la négociation immobilière, c’est le proposant qui retire sa thèse. Pour expliquer la victoire, retrouvez les engagements de l’agent qui devait parler et le coup qu’il aurait pu jouer. Dans le [08 Python](Tweety-08-Agent-Dialogues-Python.ipynb), la loterie argumentative donne au compromis une probabilité d’acceptation de 0,750 dans l’exemple de négociation. Quelle information sur les arguments disponibles faudrait-il connaître pour passer d’une telle prévision à l’explication d’une partie précise ?

Dans le [jury du 09 C#](Tweety-09-Preferences-CSharp.ipynb), chaque membre classe les projets. Recopiez les bulletins et cachez la fin de la cellule. À qui le jury donnera-t-il le premier prix ?

| Règle | Calcul à refaire | Résultat pour ce jury |
|---|---|---|
| Borda | Attribuer trois points au premier, deux au deuxième, un au troisième et zéro au dernier. | A obtient neuf points, devant C avec huit. |
| Condorcet | Chercher un projet que la majorité place devant chaque rival en duel. | Aucun ne gagne tous ses duels. |
| Copeland | Soustraire les défaites aux victoires dans les duels. | A et B ont le même score de +1. Le programme affiche A. |

Le comité a-t-il prévu une règle de départage ? Changez seulement l’ordre de présentation des projets dans le programme, en gardant les préférences intactes. Indiquez à l’avance quels nombres devraient rester identiques.

### Deux façons de prendre au sérieux une exception

Dans le [10 Python](Tweety-10-MLN-Python.ipynb), « les oiseaux volent » devient une règle pondérée dans un réseau logique de Markov. Chaque monde reçoit un poids qui dépend des instances de formules qu’il satisfait. Une règle de poids nul cesse de favoriser certains mondes. Les autres règles continuent de compter.

La règle stricte sur les pingouins exclut le vol de l’oiseau auquel elle s’applique. Pour l’autre oiseau de l’exemple, la probabilité de vol affichée vaut 0,787. Revenez maintenant au [pingouin du 04](Tweety-04-Aspic-CSharp.ipynb). Quel calcul vous permet de citer l’argument qui s’oppose au vol ? Lequel vous permet de donner une probabilité ?

Avant de comparer les langages, comparez les méthodes. Sur une même requête du 10, la valeur de référence affichée vaut 0,8301. L’estimation par échantillonnage donne 0,8905 dans la trace Python et 0,8381 dans [celle de C#](Tweety-10-MLN-CSharp.ipynb). Pour savoir si l’un des calculs est plus précis, il faudrait répéter les tirages à budget comparable et observer la distribution des écarts.

### La flèche que l’on coupe

Le [11](Tweety-11-Causal-Python.ipynb) donne une troisième lecture des flèches. L’orage fait baisser le baromètre et provoque la pluie. Dans le modèle booléen du carnet, apprendre que l’aiguille est descendue permet de conclure qu’il pleut. Si vous déplacez l’aiguille vous-même, quelle information avez-vous apprise sur l’orage ?

```mermaid
flowchart LR
    subgraph O["Observer"]
        S["Orage"] --> D["Baisse de l’aiguille"]
        S --> R["Pluie"]
    end
    subgraph I["Intervenir"]
        A["Action imposée"] --> B["Baisse de l’aiguille"]
        T["Orage"] --> P["Pluie"]
    end
```

L’intervention `do(drops=True)` remplace l’équation du baromètre par une constante. L’équation de la pluie reste intacte. La réponse `False` à la requête indique alors que la pluie ne découle plus des données disponibles. Il peut toujours pleuvoir. Ces réponses sont des verdicts logiques. Pour chiffrer un effet, il faut préciser la distribution des causes.

Avec l’arroseur, une nouvelle question se pose. L’herbe est mouillée. L’aurait-elle été si l’arroseur était resté éteint ? Cherchez ce que l’on conserve du monde observé dans le monde contrefactuel. Le [11 C#](Tweety-11-Causal-CSharp.ipynb) permet de suivre le raisonnement dans le code avant de comparer les réponses à celles de la bibliothèque.

### Le retour aux trois flèches

Le [12](Tweety-12-Grounded-Via-TweetyProject-Python.ipynb) reprend notre graphe avec l’objection supplémentaire. La fonction caractéristique `F` envoie un ensemble `S` sur l’ensemble des arguments qu’il défend. Voici deux manières de transformer `S`.

| Point de départ | Arguments défendus par `S` | Arguments attaqués par `S` |
|---|---|---|
| `∅` | `{a}` | `∅` |
| `{a}` | `{a}` | `{b, c}` |

Le carnet teste la variante fautive sur `{a}` et trouve `{b, c}`. Essayez aussi la première ligne du tableau. En partant du vide, la colonne de droite donne un résultat qui ne change plus dès le premier calcul. Elle a convergé. Elle a aussi laissé de côté le seul argument que personne ne conteste. La colonne du milieu retrouve l’extension fondée que vous aviez calculée sur le dessin.

Dans les sorties du premier exercice, `Python=None` signale une fonction à compléter. Avancez jusqu’à la correction, puis jusqu’à la variante qui confond attaque et défense. La première divergence vous invite à écrire le programme. La seconde vous oblige à relire sa définition.

### Quand une recherche s’arrête

Dans le [02d](Tweety-02d-FOL-Lab-Lean-Python.ipynb), le moteur répond à des questions du premier ordre. Python explore ensuite les interprétations de quatre prédicats sur deux individus. Parmi les 256 possibilités, douze satisfont la théorie. Pour réfuter une conséquence générale, un seul contre-modèle suffit. Pour établir une conséquence sur tout domaine, il reste à dépasser la taille de cet exemple.

Dans le [02e](Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb), la recherche de preuves établit `p → p` en cinq étapes. Avec les instances d’axiomes retenues, elle ne retrouve pas le syllogisme hypothétique, pourtant reconnu valide par les deux tests sémantiques. Comparez les formules intermédiaires autorisées, puis suivez une dérivation en arbre dans le calcul des séquents. Que devient l’arbre quand on élimine les coupures ?

Le [05e](Tweety-05e-Propositional-Lab-Lean-Python.ipynb) offre une expérience plus courte. Faites passer une formule valide, une disjonction et une contradiction par la table de vérité, le raisonneur et le vérificateur de preuves. Pour chaque réponse négative, précisez quelle propriété vous cherchiez à établir.

### Ce que dit le théorème

Le [projet d’argumentation](argumentation_lean/README.md) définit l’extension fondée comme le plus petit point fixe de la fonction de défense. Dans [Grounded.lean](argumentation_lean/Argumentation/Grounded.lean), lisez les hypothèses de `grounded_least_complete`. Si une extension est complète, elle contient l’extension fondée. Prouver dans ce développement que l’extension fondée est elle-même complète constitue une étape distincte, encore signalée comme ouverte. Repérez aussi les axiomes qu’affiche `#print axioms` dans le 05b.

Dans le [05d](Tweety-05d-Stable-Synthesis-Lean-Python.ipynb), Z3 propose `{1, 2, 5}`. Ouvrez [Synthesis.lean](argumentation_lean/Argumentation/Synthesis.lean), retrouvez les attaques et vérifiez à la main que le groupe est sans conflit et atteint tous les arguments extérieurs. Lean vérifie ce témoin. Pour le cycle à trois sommets, la tâche change de nature. Il faut exclure tous les candidats. Comment écririez-vous la différence entre « je n’en ai trouvé aucun » et « il n’en existe aucun » ?

## Installation et prérequis

Les résultats cités sont ceux des exécutions conservées. Pour refaire un calcul, choisissez le noyau d’après le suffixe du fichier. Gardez une copie du carnet initial pour comparer les sorties et distinguer un exercice ouvert d’un exemple exécuté.

### Python et la machine virtuelle Java

Depuis le dossier de cette série, dans un environnement Python dédié, préparez les [dépendances](requirements.txt) puis ouvrez le carnet de configuration.

```bash
python -m pip install jupyter -r requirements.txt
jupyter notebook Tweety-01-Setup-Python.ipynb
```

Le 01 prépare un JDK 17 et les archives Java de TweetyProject, en visant la version 1.30. JPype donne accès aux classes Java depuis Python. Plusieurs carnets s’appuient sur [l’initialisation partagée](tweety_init.py), d’autres préparent directement la machine virtuelle. Si vous changez les bibliothèques chargées, redémarrez le noyau avant de reprendre l’initialisation.

Dans l’exécution conservée du 01, la machine virtuelle démarre sans SPASS configuré. Regardez ensuite les besoins de l’exercice choisi. Le premier ordre peut mobiliser [EProver](https://eprover.org/), la logique modale [SPASS](https://www.spass-prover.org/download/binaries/), la programmation par ensembles de réponses l’exécutable Clingo, et certains cadres dialectiques un solveur SAT natif. Pour les exercices ASP, vous pouvez ajouter la bibliothèque Python avec `python -m pip install clingo`. Le 06 appelle un programme externe. Vérifiez aussi le chemin de cet exécutable.

<details>
<summary>Diagnostiquer une installation ou un rapport vide</summary>

**La machine virtuelle démarre, mais la preuve modale échoue.** Vérifiez séparément que le solveur SPASS est installé. Le [programme de téléchargement](scripts/download_tweety_tools.py) prévoit une récupération automatique pour Linux. Sous Windows, si le solveur manque, utilisez l’installateur proposé par [SPASS](https://www.spass-prover.org/download/binaries/). Le script attend dans `ext_tools/spass/` à la fois `SPASS.exe` et le dossier `SPASS-3.0/` issu de l’installation. Relancez le contrôle de l’environnement avant de reprendre le carnet.

Depuis ce même dossier, inspectez d’abord les options du programme de téléchargement et la sélection du vérificateur.

```bash
python scripts/download_tweety_tools.py --help
python scripts/verify_all_tweety.py --check-env
python scripts/verify_all_tweety.py --quick --analyze-outputs --notebook Tweety-01-Setup-Python --json
```

L’installation des archives Java peut retirer d’anciennes versions. Le [guide des scripts](scripts/README.md) détaille les options de conservation et les modes qui réécrivent les carnets. Le vérificateur cherche les noms dans une liste fixe. Avec `--notebook Tweety-12`, on peut obtenir zéro erreur et une sélection vide. Lisez `notebooks_found` et les noms retenus.

Si une note ancienne signale un module indisponible, comparez les versions et les sorties. Les classes de révision multi-agents CrMas se chargent dans la trace du 04 Python. Dans le 05, la section d’apprentissage d’un graphe reste désactivée à la suite d’une `ClassCastException`. Le reste des calculs d’extensions peut s’étudier séparément.

</details>

### C# et .NET Interactive

Les fichiers `-CSharp` se lisent avec le noyau `.net-csharp`. Certains exemples reconstruisent l’algorithme avec les classes de base de .NET puis interrogent une bibliothèque Java convertie en DLL par IKVM. Cherchez à quel endroit le carnet passe d’une mise en œuvre à l’autre.

En cas d’erreur de chargement, la [sonde IKVM](_probes/Tweety-IKVM-Init-Probe.ipynb) permet de vérifier l’amorçage du moteur et le calcul d’une racine carrée par une classe Java convertie. Il reste à trouver dans l’assemblage du cours le type dont vous avez besoin. Pour le 07, par exemple, les modules SetAF et Extended ont leurs propres DLL. Le [guide de reconstruction](dotnet-build/README.md) relie chaque projet à son archive d’entrée, à la version d’IKVM et à une opération à vérifier dans le carnet.

### Lean et les laboratoires croisés

Les fichiers `-Lean-Python` s’ouvrent avec le noyau Python. Ils appellent Lean selon les commandes du laboratoire. Le [05b](Tweety-05b-Argumentation-Lean.ipynb) utilise directement un noyau Lean et importe le projet d’argumentation. Vérifiez les noyaux avec `jupyter kernelspec list`. Pour les cellules qui passent par WSL, installez aussi `elan` dans cet environnement et vérifiez le chemin du projet.

Suivez la version inscrite dans le [fichier de la chaîne de compilation](argumentation_lean/lean-toolchain). Depuis `argumentation_lean/`, la commande `lake build Argumentation` prépare les modules avec Mathlib. Les expériences de logique formelle emploient [un autre projet Lean](../Lean/formal_logic_lean/README.md) et sa version fixée de la bibliothèque Foundation. La première construction peut demander des téléchargements et de l’espace disque.

## Pour aller plus loin — Recherche

### Peut-on reproduire un désaccord entre deux solveurs ?

Revenez à la génération aléatoire du [05 Python](Tweety-05-Abstract-Argumentation-Python.ipynb). Chaque graphe a dix arguments et le paramètre de probabilité d’attaque vaut 0,3. Dans la sortie conservée, 92 des 100 graphes admettent une extension stable. Le commentaire en compte 91. La taille moyenne de l’extension fondée passe elle aussi de 0,83 dans la sortie à 0,87 dans le commentaire. Le générateur tire de nouveaux graphes à chaque exécution.

Pour comparer deux solveurs, conservez donc pour chaque tirage la liste des arguments, y compris les arguments isolés, et celle des attaques. Donnez exactement ces listes aux deux programmes. Comparez les extensions graphe par graphe, à l’ordre près. Deux solveurs qui trouvent autant de graphes avec une extension stable pourraient-ils être en désaccord sur un cas particulier ? Si vous trouvez un tel cas, retirez les attaques une à une tant que le désaccord persiste. Essayez de le trancher à la main.

### Changer de terrain

- **Du texte au graphe.** Dans [ArgumentAnalysis](../ArgumentAnalysis/README.md), choisissez une objection en langue naturelle. Construisez deux graphes qui diffèrent par une seule attaque. Quelle phrase du texte justifie ce choix ? La [lecture transversale du cours](../../../docs/cadrage/grothendieckian-lens.md) prolonge la question du changement de représentation.
- **Du débat à la décision.** [Choix social](../../GameTheory/SocialChoice/README.md) étudie les propriétés d’une règle de vote au-delà d’un profil. [Planification](../Planners/README.md) permet d’envisager un tour de parole comme une action soumise à des conditions.
- **De l’intervention à la mesure.** [Infer.NET](../../Probas/Infer/Infer-05-Causal-Inference.ipynb) et [PyMC](../../Probas/PyMC/PyMC-05-Causal-Inference.ipynb) introduisent des distributions là où notre baromètre répond par un booléen. [Émergence causale](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb) demande ensuite à quelle échelle décrire le système.

## Ressources — Tous niveaux

La [documentation de l’API](https://tweetyproject.org/api/), le [code de TweetyProject](https://github.com/TweetyProjectTeam/TweetyProject) et la [documentation JPype](https://jpype.readthedocs.io/) permettent de remonter d’un appel Python à la classe Java. L’[inventaire Lean](LEAN_INVENTORY.md) situe les modules formels. Le [catalogue](../../../COURSE_CATALOG.generated.md) recense les carnets de la série.

<details>
<summary>Retrouver les textes de référence par question</summary>

| Question | Lectures |
|---|---|
| Que peut-on déduire ou réviser ? | *A Mathematical Introduction to Logic* (2001), *On the Logic of Theory Change* (1985). |
| Pourquoi un argument est-il acceptable ? | *On the Acceptability of Arguments and its Fundamental Role in Nonmonotonic Reasoning, Logic Programming and n-Person Games* (1995), *Elements of Argumentation* (2008). |
| Comment construire une objection ? | *Defeasible Logic Programming* (2004), *The ASPIC+ Framework for Structured Argumentation* (2014), *Answer Set Programming at a Glance* (2011). |
| Comment élargir le cadre ou passer au collectif ? | *Abstract Dialectical Frameworks* (2010), *Social Choice and Individual Values* (1951). |

</details>

Les carnets relèvent de la [licence MIT du dépôt](../../../LICENSE). TweetyProject est distribué sous licence LGPL 3.0.
