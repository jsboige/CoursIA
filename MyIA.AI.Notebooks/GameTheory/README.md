---
pagetitle: "Théorie des Jeux - Game Theory"
---

[← Notebooks](../README.md) | [↑ ..](../README.md) | [→ RL](../ML/ApprentissageParRenforcement/README.md)

<!-- CATALOG-STATUS
series: GameTheory
pedagogical_count: 325
breakdown: root=199, SocialChoice=46, Dynamics=33, Metajeux=19, Coalitions=15, MultiAgentRL=13
maturity: BETA=312, ALPHA=10, DRAFT=3
-->

# Théorie des jeux — stratégies, équilibres et coopération

La théorie des jeux est le langage mathématique de la stratégie. Elle modélise les situations où des agents rationnels prennent des décisions dont le résultat dépend des choix des autres : enchères, négociations, élections, poker, allocation de ressources. Cette tension entre coopération et compétition traverse l'économie, les sciences politiques et l'informatique (mécanismes de vote, contrats, réseaux), et le prix Nobel d'économie a récompensé des théoriciens des jeux à sept reprises entre 1994 et 2020.

La série se lit sur deux axes complémentaires. Le premier est **pratique** : simuler des jeux avec Nashpy et OpenSpiel, calculer des équilibres, organiser des tournois itérés, explorer les algorithmes modernes (CFR). Le second est **formel** : prouver des résultats en Lean 4, de l'existence d'équilibres au théorème d'Arrow et à la valeur de Shapley. Le parcours principal couvre les jeux non coopératifs (Nash, minimax, équilibre parfait en sous-jeux) comme les jeux coopératifs (Shapley, Core).

**À qui s'adresse cette série** : étudiants en économie, informatique et mathématiques appliquées. Aucun prérequis en théorie des jeux : les concepts sont introduits depuis les matrices de gains. Une familiarité avec l'algèbre linéaire et les probabilités de base est utile. Le parcours Python s’exécute en environnement natif, à l’exception des volets OpenSpiel des carnets 13 et 17 qui utilisent l’environnement WSL sous Windows. Pour commencer sur une matrice de gains, choisissez Python, C# ou Rust. Vous apprendrez à calculer une meilleure réponse, à tester la stabilité d’un profil et à interpréter une simulation face à un résultat exact.

## Comment lire ce README

Ce README suit le principe des parcours à plusieurs vitesses du dépôt ([choisir sa vitesse de lecture](../../README.md#choisir-sa-vitesse-de-lecture)).

- **Vous découvrez le sujet** : lisez le [Parcours principal](#parcours-principal), les notebooks à numéro nu de 01 à 17, dans l'ordre. Il se suffit à lui-même.
- **Vous voulez creuser un palier** : ouvrez la section de ce palier dans [Approfondissements](#approfondissements). Une lettre (`04b`, `04c`…) creuse le palier dont elle porte le numéro : formalisation Lean, variante, résultat plus récent. Elle ne fait pas avancer dans la série.
- **Vous cherchez la matière de recherche** : la [sous-série SocialChoice](#sous-série-socialchoice), les [escaliers](#escaliers) et leurs extensions, et [Pour aller plus loin](#pour-aller-plus-loin), qui regroupe les notes techniques et les formalisations Lean.

Chaque ligne des tables annonce son public : **Découverte**, **Licence** ou **Recherche**. Pour exécuter les notebooks, voir [Installation](#installation).

Le [profil d'apprenant pré-enregistré](PROFIL-APPRENANT.md) de la série déclare, avant toute relecture, ce que l'apprenant est censé savoir en entrant et les ressources de concentration consenties.

### Lire un nom de fichier

Un nom de notebook porte toute l'information utile, toujours dans le même ordre :

```
GameTheory-<NN><lettre?>-<Titre>[-Part<N>]-<Noyau>.ipynb
```

| Élément | Exemple | Ce qu'il dit |
|---|---|---|
| `<NN>` | `04` | le palier, sur deux chiffres |
| `<lettre>` | `04b` | un approfondissement de ce palier ; absente sur le parcours principal |
| `-Part<N>` | `-Part2` | la suite d'un notebook découpé en tranches |
| `<Noyau>` | `-Python`, `-CSharp`, `-Lean`, `-Lean-Python` | le noyau d'exécution ; `-Lean-Python` désigne un notebook Python qui pilote réellement Lean (lecture d'un lake, appel à `lake`) |

Les jumeaux Python, C#, Rust et Lean d'un même notebook partagent son numéro : on choisit l'implémentation, pas le contenu. La série n'applique pas encore partout le suffixe de noyau. La passe de renommage de la série mettra chaque nom en conformité ; d'ici là, la colonne **Noyau** des tables fait foi.

### Quand un lac nouveau est légitime

Un lac nouveau dans cette série est légitime si (1) sa toolchain diverge de celle de `game_theory_lean`, (2) sa théorie est distincte au sens de la clause anti-god-lake (#4365), ou (3) à toolchain égale il est le **compagnon de construction d'un arc numéroté de carnets** — importé par au moins un carnet Lean de cet arc, sans import croisé avec le lac de la série, et sans lui imposer une dépendance (un path dep d'un lac tiers deviendrait sinon facteur commun). À défaut, c'est un module de plus de `game_theory_lean`.

Statuts tranchés par la mesure (T2 #23097) : `assignment_lean` — légitime, cas (3), compagnon de l'arc 16f ([`Coalitions-05-Lean-Affectation-Lean`](Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb), ex-`GameTheory-16f-Lean-Assignment-Lean`, importe `Assignment.KuhnMunkres`) ; `asymmetric_information_lean` — légitime, cas (3), compagnon des carnets MultiAgentRL-01 à MultiAgentRL-04 (MultiAgentRL-02 importe `AsymmetricInformation.Lemons`, MultiAgentRL-03 en importe quatre modules) avec path dep non négociable vers `lean_game_defs_ext` (#12848) que la fusion imposerait à l'ensemble des modules du lac de la série. La carte complète et rejouable : [docs/reference/lean-material-map.md](../../docs/reference/lean-material-map.md).

### Calculer une meilleure réponse sur une ligne de la matrice

Le [dilemme du voyageur](GameTheory-02c-Travelers-Dilemma-Python.ipynb) donne un premier calcul à faire avant d’installer un moteur de jeu. Deux voyageurs déclarent séparément la valeur de bagages identiques. Les déclarations sont des entiers de 2 à 100. À égalité chacun reçoit le montant déclaré. Sinon, le montant le plus faible sert de base, avec un bonus de 2 pour la déclaration basse et une pénalité de 2 pour la haute.

Si l’autre déclare 100, demander 99 rapporte **101**. Si les deux voyageurs demandent 99, chacun reçoit **99** et peut à son tour gagner une unité en demandant 98. Au plancher de 2, ce déplacement devient impossible. On comprend ainsi pourquoi aucun accord sur un montant supérieur ne résiste à une déviation unilatérale, alors que les deux voyageurs préféreraient recevoir 100.

Retrouvez la meilleure réponse dans les versions [C#](GameTheory-02c-Travelers-Dilemma-CSharp.ipynb) et [Rust](GameTheory-02c-Travelers-Dilemma-Rust.ipynb). Que devient le raisonnement si le bonus vaut exactement une unité ? Cette variation sépare une amélioration stricte d’une simple indifférence.

## Pourquoi cette série

La théorie des jeux est le **point de rencontre** entre l'optimisation (maximiser son gain), la logique (raisonner sur les croyances d'autrui) et l'informatique (algorithmes de résolution, formalisation en assistant de preuve).

La série est construite sur une **dualité délibérée simulation/preuve** :

- **Simulation (Python)** : calculer des équilibres, simuler des tournois itérés, entraîner des agents CFR. On *voit* la théorie en action : les équilibres émergent des interactions répétées, la coopération émerge de l'égoïsme même.
- **Preuve formelle (Lean 4)** : prouver l'existence d'équilibres, l'impossibilité d'Arrow, les axiomes de Shapley. On *certifie* les résultats : la machine vérifie ce que l'intuition avait suggéré.

Le notebook Python montre *pourquoi* l'équilibre de Nash est plausible ; le notebook Lean montre *pourquoi il existe forcément*. Le notebook Arrow de la sous-série SocialChoice montre que le théorème est *contre-intuitif* ; `Arrow.lean` prouve qu'il est *inévitable*.

**Parité .NET** : chaque notebook du parcours principal, à partir de 02, a un **jumeau C#** (.NET Interactive) qui réimplémente ses algorithmes sans librairie dédiée, en BCL .NET seule : élimination de Gauss pour Nash mixte, simplexe de Dantzig pour le minimax, CFR sur le poker de Kuhn, Shapley et Banzhaf, Vickrey, VCG et Gale-Shapley. La théorie se code sans boîte noire (marathon de parité #4956).

### Où la théorie des jeux sert

- **Enchères** (notebooks 11 et 16) : les mécanismes VCG et leurs dérivés fondent les enchères publicitaires en ligne et les ventes de fréquences télécom orchestrées par les États.
- **Marchés d'appariement** (notebooks 15 et 16) : Gale-Shapley affecte des élèves aux écoles et des internes aux hôpitaux. Les échanges de reins mobilisent des cycles et dépassent ce modèle biparti simple ; ces travaux relèvent d'extensions des mécanismes d'appariement (prix Nobel d'économie 2012).
- **Poker et bluff optimal** (notebook 13) : Counterfactual Regret Minimization a permis à des programmes de battre les meilleurs joueurs humains au Texas Hold'em, première résolution d'un jeu majeur à information imparfaite.
- **Vote et gouvernance** (sous-série SocialChoice) : le théorème d'Arrow et les méthodes de Condorcet ou de Borda éclairent le choix d'un mode de scrutin, du vote citoyen à la gouvernance on-chain.
- **Coopération et évolution** (notebook 06) : le tournoi d'Axelrod et les dynamiques de réplication modélisent l'émergence de la coopération en biologie, en relations internationales et dans les protocoles pair-à-pair.
- **Crédibilité et dissuasion** (notebooks 10 à 12) : induction arrière, réputation et signaling formalisent la crédibilité des menaces, de la politique monétaire à la stratégie concurrentielle.
- **Assurance et information asymétrique** ([MultiAgentRL-01](MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb)) : Akerlof, Spence et Rothschild-Stiglitz formalisent la tarification quand l'assuré connaît son risque mieux que l'assureur, et pourquoi un marché peut s'effondrer en « marché des citrons ».

## Objectifs d'apprentissage

À l'issue du parcours principal, vous serez capable de :

1. **Modéliser** une interaction stratégique sous forme normale ou extensive, et y lire dominance, meilleure réponse, ensembles d'information et menaces crédibles.
2. **Calculer** des équilibres : Nash pur et mixte (Lemke-Howson), minimax et dualité LP en jeux à somme nulle, équilibre parfait en sous-jeux par induction arrière et avant.
3. **Simuler** des dynamiques d'apprentissage et d'évolution : tournois itérés à la Axelrod, dynamique du réplicateur, processus de Moran en population finie, apprentissage multi-agent (CFR, NFSP, PSRO).
4. **Analyser** la coopération : valeur de Shapley, Core, condition de Bondareva-Shapley ; concevoir un mécanisme incitatif (principe de révélation, VCG).

Les approfondissements et la sous-série SocialChoice ajoutent deux compétences :

5. **Raisonner** sur l'agrégation collective : impossibilité d'Arrow, théorème de Sen, méthodes de Condorcet, Borda et Copeland, et leur encodage SAT résolu par Z3.
6. **Formaliser** ces résultats en Lean 4 et saisir ce que « prouver » veut dire dans un assistant de preuve.

Chaque notebook suit la même trame : introduction motivée, plan ancré, exemples exécutés, exercices corrigés, pensée pour un travail en autonomie.

### Qu’est-ce qu’un joueur peut changer seul ?

Sur une matrice de gains, garder la colonne fixe et descendre le long des lignes suffit à examiner les déviations du premier joueur. Une grande partie du cours consiste à refaire cette opération quand une ligne devient un objet plus riche.

| Situation | Ce que le joueur peut changer | Ce qui doit rester fixe pour interpréter le résultat |
|---|---|---|
| Jeu simultané | Son action ou la probabilité de ses actions | Les stratégies des autres joueurs |
| Poker | Une décision pour chaque ensemble de situations qu’il peut distinguer | Les cartes qu’il est autorisé à voir et la stratégie adverse |
| Enchère | L’annonce correspondant à sa valeur privée | La règle d’attribution et de paiement, les annonces des autres |
| Affectation | La liste de préférences qu’il déclare | Les capacités, les autres listes et le côté qui propose |
| Jeu répété | Sa réaction à chaque histoire observable | La fréquence des rencontres, le poids du futur et la façon dont les autres réagissent |

Deux déplacements deviennent alors possibles. Avec les [coalitions](Coalitions/README.md), on autorise plusieurs participants à partir ensemble. Avec le [choix social](SocialChoice/README.md), on conçoit la règle à laquelle tous vont répondre. Le même groupe d’étudiants peut ainsi étudier successivement un partage, sa stabilité et les incitations que crée la procédure de partage.

## Parcours principal

Les notebooks à numéro nu forment le parcours principal. Chacun porte un concept et ne suppose que ce qui le précède. La colonne **Pour approfondir** renvoie aux lettres du palier, décrites dans [Approfondissements](#approfondissements) ; on peut toutes les ignorer au premier passage.

Les figures qui ponctuent le parcours sont extraites des sorties réelles des notebooks ; leur provenance exacte (notebook et cellule) est documentée dans [`assets/readme/MANIFEST.md`](assets/readme/MANIFEST.md).

### Phase 1 : jeux statiques et équilibres (01 à 06)

On apprend à représenter un jeu sous forme normale, puis à le résoudre : dominance, meilleure réponse, équilibre de Nash pur et mixte, théorème minimax. La phase se termine sur l'évolution : comment la coopération émerge d'un tournoi itéré. À l'issue, les trois piliers sont en place : Nash, minimax et évolution.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 01 | Mise en route — [Python](GameTheory-01-Setup-Python.ipynb) | Installation de Nashpy et OpenSpiel, premier dilemme du prisonnier | Découverte | — |
| 02 | Forme normale — [Python](GameTheory-02-NormalForm-Python.ipynb) ([suite](GameTheory-02-NormalForm-Part2-Python.ipynb)) · [C#](GameTheory-02-NormalForm-CSharp.ipynb) ([suite](GameTheory-02-NormalForm-Part2-CSharp.ipynb)) · [Rust](GameTheory-02-NormalForm-Rust.ipynb) | Matrices de gains, dominance, meilleure réponse ; la suite énumère les supports mixtes d'un jeu N×N | Découverte | [02b](GameTheory-02b-Lean-Definitions-Lean.ipynb) · [02c](GameTheory-02c-Travelers-Dilemma-Python.ipynb) · [02d](GameTheory-02d-Epistemique-Connaissance-Commune-Python.ipynb) · [02e](GameTheory-02e-IESDS-Rationalisation-Python.ipynb) · [02f](GameTheory-02f-Lean-Apt-Zvesper-Formalisation-Publiee-Lean.ipynb) |
| 03 | Topologie des jeux 2×2 — [Python](GameTheory-03-Topology2x2-Python.ipynb) · [C#](GameTheory-03-Topology2x2-CSharp.ipynb) · [Rust](GameTheory-03-Topology2x2-Rust.ipynb) | La table périodique de Robinson-Goforth : classer tous les jeux 2×2 ordinaux et dériver leur quotient | Licence | [03b](GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb) · [03d](GameTheory-03d-Deux-Especes-de-Fleches-Python.ipynb) · [03e](GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb) |
| 04 | Équilibre de Nash — [Python](GameTheory-04-NashEquilibrium-Python.ipynb) · [C#](GameTheory-04-NashEquilibrium-CSharp.ipynb) · [Rust](GameTheory-04-NashEquilibrium-Rust.ipynb) | Nash pur et mixte, Lemke-Howson, analyse paramétrique | Découverte | [04b](GameTheory-04b-Lean-NashExistence-Lean.ipynb) · [04c](GameTheory-04c-NashExistence-Python.ipynb) · [04d](GameTheory-04d-Marchandage-Asymetrique-Python.ipynb) · [04e](GameTheory-04e-Reflective-Oracles-Python.ipynb) · [jumeau C#](GameTheory-04e-Reflective-Oracles-CSharp.ipynb) · [jumeau Rust](GameTheory-04e-Reflective-Oracles-Rust.ipynb) · [04g Python](GameTheory-04g-Supermodularite-Python.ipynb) · [04g C#](GameTheory-04g-Supermodularite-CSharp.ipynb) · [04h Python](GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb) · [04h C#](GameTheory-04h-Routing-PriceOfAnarchy-CSharp.ipynb) · [04h Lean](GameTheory-04h-Routing-PriceOfAnarchy-Lean.ipynb) · [04i Python](GameTheory-04i-Utilite-Esperee-Risque-Python.ipynb) · [04i C#](GameTheory-04i-Utilite-Esperee-Risque-CSharp.ipynb) · [04i Rust](GameTheory-04i-Utilite-Esperee-Risque-Rust.ipynb) · [04j Python](GameTheory-04j-Rationalisabilite-Python.ipynb) · [04j C#](GameTheory-04j-Rationalisabilite-CSharp.ipynb) · [04k Python](GameTheory-04k-Equilibre-Correle-Python.ipynb) · [04k C#](GameTheory-04k-Equilibre-Correle-CSharp.ipynb) · [04l Python](GameTheory-04l-Complexite-PPAD-Python.ipynb) · [04l C# (accrétion from scratch)](GameTheory-04l-Complexite-PPAD-From-Scratch-CSharp.ipynb) · [04l Rust](GameTheory-04l-Complexite-PPAD-Rust.ipynb) |
| 05 | Jeux à somme nulle — [Python](GameTheory-05-ZeroSum-Minimax-Python.ipynb) · [C#](GameTheory-05-ZeroSum-Minimax-CSharp.ipynb) · [Rust](GameTheory-05-ZeroSum-Minimax-Rust.ipynb) | Théorème minimax de von Neumann, programmation linéaire primal/dual | Découverte | [05b](GameTheory-05b-Lean-Minimax-Lean.ipynb) · [05c](GameTheory-05c-KKT-Dualite-Lagrangienne-Python.ipynb) · [jumeau C#](GameTheory-05c-KKT-Dualite-Lagrangienne-CSharp.ipynb) |
| 06 | Évolution de la confiance — [Python](GameTheory-06-EvolutionTrust-Python.ipynb) · [C#](GameTheory-06-EvolutionTrust-CSharp.ipynb) · [Rust](GameTheory-06-EvolutionTrust-Rust.ipynb) | Tournoi d'Axelrod, tit-for-tat, dynamique du réplicateur, processus de Moran en population finie | Découverte | [06b](Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb) · [06c](Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) · [06d](Dynamics/Dynamics-03-Sympathie-vs-Engagement-Python.ipynb) · [06e](Dynamics/Dynamics-04-Open-Source-Game-Theory-Python.ipynb) · [06f](Dynamics/Dynamics-05-Agents-Bornes-Python.ipynb) · [06f bis](Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb) · [06g](Dynamics/Dynamics-05-Agents-Bornes-Lean.ipynb) · [06g bis](Dynamics/Dynamics-07-Equilibres-par-Simulation-Python.ipynb) · [06h](Dynamics/Dynamics-08-Institutions-Transparentes-Python.ipynb) · [06k](Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb) · [capstone 06l](GameTheory-06l-Capstone-Dynamics-Python.ipynb) · [jumeau Rust](GameTheory-06l-Capstone-Dynamics-Rust.ipynb) |

La suite du palier 02, qui énumère les supports mixtes d'un jeu N×N, existe aussi en [Rust](GameTheory-02-NormalForm-Part2-Rust.ipynb) : elle rejoue les cellules du côté Python sur les quatre mêmes jeux (pierre-feuille-ciseaux, sa variante biaisée, dilemme du prisonnier, pile ou face), avec la bibliothèque standard seule ; seule la vérification finale diffère, par l'exploitabilité au lieu de nashpy.

Les deux figures suivantes, bâties sur le Dilemme du Prisonnier, illustrent les deux gestes fondateurs de cette phase : **représenter** un jeu, puis le **résoudre**.

![Matrice de gains 2×2 du Dilemme du Prisonnier ; la case (Défaire, Défaire) = (1, 1) est encadrée en bleu comme unique équilibre de Nash.](assets/readme/gt1-setup.png)

*`GameTheory-01-Setup-Python` — représenter un jeu sous forme normale : la matrice des gains du Dilemme du Prisonnier. Chaque case porte le couple (gain Ligne, gain Colonne) ; la case (Défaire, Défaire) = (1, 1), encadrée en bleu, est l'unique équilibre de Nash, bien que (Coopérer, Coopérer) = (3, 3) soit collectivement supérieur.*

![Le même jeu résolu par la méthode des meilleures réponses : soulignements bleus (joueur Ligne), rouges (joueur Colonne), case verte à leur intersection.](assets/readme/gt2-normalform.png)

*`GameTheory-02-NormalForm-Python` — résoudre un jeu : on souligne la meilleure réponse de chaque joueur (bleu = joueur Ligne, rouge = joueur Colonne). La seule case où les deux soulignements coïncident (en vert) est l'équilibre de Nash.*

### Phase 2 : jeux dynamiques et information incomplète (07 à 12)

Le modèle s'enrichit du temps et de l'incertitude : arbres de jeu et ensembles d'information, jeux combinatoires, induction arrière puis avant, jeux bayésiens et jeux de réputation. Cette phase présuppose la phase 1.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 07 | Forme extensive — [Python](GameTheory-07-ExtensiveForm-Python.ipynb) · [C#](GameTheory-07-ExtensiveForm-CSharp.ipynb) · [Rust](GameTheory-07-ExtensiveForm-Rust.ipynb) | Arbres de jeu, ensembles d'information, stratégies comportementales | Licence | — |
| 08 | Jeux combinatoires — [Python](GameTheory-08-CombinatorialGames-Python.ipynb) · [C#](GameTheory-08-CombinatorialGames-CSharp.ipynb) · [Rust](GameTheory-08-CombinatorialGames-Rust.ipynb) | Positions P/N, Nim, valeurs de Grundy, théorème de Sprague-Grundy | Licence | [08b](GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb) · [08c](GameTheory-08c-CombinatorialGames-Python.ipynb) · [08d](GameTheory-08d-Lean-CGT-Lean.ipynb) |
| 09 | Induction arrière — [Python](GameTheory-09-BackwardInduction-Python.ipynb) · [C#](GameTheory-09-BackwardInduction-CSharp.ipynb) · [Rust](GameTheory-09-BackwardInduction-Rust.ipynb) | Induction arrière, mille-pattes, escalade, engagement | Licence | [09b](GameTheory-09b-Commitment-Stackelberg-Python.ipynb) · [09c](GameTheory-09c-Stackelberg-SecurityGame-Python.ipynb) · [09d](GameTheory-09d-Stackelberg-PPO-Co-Design-Python.ipynb) |
| 10 | Induction avant et SPE — [Python](GameTheory-10-ForwardInduction-SPE-Python.ipynb) · [C#](GameTheory-10-ForwardInduction-SPE-CSharp.ipynb) · [Rust](GameTheory-10-ForwardInduction-SPE-Rust.ipynb) | Équilibre parfait en sous-jeux, menaces crédibles, induction avant | Licence | — |
| 11 | Jeux bayésiens — [Python](GameTheory-11-BayesianGames-Python.ipynb) · [C#](GameTheory-11-BayesianGames-CSharp.ipynb) · [Rust](GameTheory-11-BayesianGames-Rust.ipynb) | Types privés, croyances, équilibre bayésien | Licence | [11b](GameTheory-11b-Lean-BayesianGamesExt-Lean.ipynb) · [11c](GameTheory-11c-Global-Games-Python.ipynb) · [11d](GameTheory-11d-Raffinements-Sequentiels-Python.ipynb) · [11e](GameTheory-11e-Global-Games-Python.ipynb) · [11f](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-Python.ipynb) · [11f C#](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-CSharp.ipynb) · [11f Rust](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-Rust.ipynb) |
| 12 | Jeux de réputation — [Python](GameTheory-12-ReputationGames-Python.ipynb) · [C#](GameTheory-12-ReputationGames-CSharp.ipynb) · [Rust](GameTheory-12-ReputationGames-Rust.ipynb) | Signaling, cheap talk, réputation (Kreps-Wilson) | Licence | — |

![Arbre d'un jeu séquentiel (choix Out/In puis Stag/Hare) et raisonnement d'induction avant menant au SPE (In, Stag, Stag) → (4, 4).](assets/readme/gt10-spe.png)

*`GameTheory-10-ForwardInduction-SPE-Python` — l'induction avant sur la forme extensive. L'ensemble d'information de J2 (ellipse pointillée) l'empêche de distinguer les deux nœuds ; mais en jouant « In » plutôt que l'option extérieure « Out » (garantie de 2), J1 révèle son intention de jouer Stag. Ce raisonnement « brûle » l'équilibre (Hare, Hare) et sélectionne le sous-jeu parfait (In, Stag, Stag) de valeur (4, 4).*

<a id="phase-3--algorithmes-coopération-mécanismes-apprentissage-13-à-17-et-les-capstones-03c-15g-et-16l"></a>

### Phase 3 : algorithmes, coopération, mécanismes, apprentissage (13 à 17, et les capstones 03c, 15g et 16l)

La dernière phase ouvre les frontières de la discipline : CFR pour les jeux à information imparfaite, jeux différentiels, théorie coopérative, conception de mécanismes, apprentissage multi-agent. Les paliers 06, 15 et 16 servent aussi d'escalier vers trois sous-séries — [Dynamics](Dynamics/README.md), consacrée à la coopération crédible sous menace ou preuve dégradée, [Coalitions](#sous-série-coalitions), consacrée à la valeur d'un groupe, et [SocialChoice](#sous-série-socialchoice), consacrée à l'agrégation des préférences ; les capstones [06l (Dynamics)](GameTheory-06l-Capstone-Dynamics-Python.ipynb), [15g (Coalitions)](GameTheory-15g-Capstone-Coalitions-Python.ipynb) · [jumeau Rust](GameTheory-15g-Capstone-Coalitions-Rust.ipynb) et [16l (SocialChoice)](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) en sont les portes d'entrée depuis la série mère. Le palier 17 ouvre de la même façon sur une quatrième sous-série, [MultiAgentRL](#sous-série-multiagentrl) : l'information asymétrique et le self-play multi-agent y prolongent le capstone. Le [capstone 03c](GameTheory-03c-Capstone-Metajeux-Python.ipynb) · [jumeau Rust](GameTheory-03c-Capstone-Metajeux-Rust.ipynb) ferme le même parcours par l'autre bout : il **relie** les six carnets de la sous-série [Metajeux](Metajeux/README.md) autour d'une seule question — quand on change l'espace de représentation d'un jeu, qu'est-ce qui survit ?

On peut aussi entrer dans la sous-série [SocialChoice](SocialChoice/README.md) sans attendre le palier 16 : elle n'annonce aucun prérequis de théorie du choix social, et Python suffit pour l'essentiel de son parcours. Le plus simple est d'y entrer par les [méthodes de vote et leurs paradoxes](SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) — Condorcet, Borda, Copeland — puis par le [théorème d'Arrow](SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Python.ipynb), dont le carnet renvoie au précédent pour les relations de préférence. Le [capstone 16l](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) reste la porte qui présente la sous-série depuis la série mère.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 13 | Information imparfaite et CFR — [Python (WSL)](GameTheory-13-ImperfectInfo-CFR-Python.ipynb) · [C#](GameTheory-13-ImperfectInfo-CFR-CSharp.ipynb) · [Rust](GameTheory-13-ImperfectInfo-CFR-Rust.ipynb) | Counterfactual Regret Minimization, MCCFR, Deep CFR sur le poker | Licence | [13b](GameTheory-13b-Safe-Subgame-Solving-Python.ipynb) · [13b C#](GameTheory-13b-Safe-Subgame-Solving-CSharp.ipynb) · [13b Rust](GameTheory-13b-Safe-Subgame-Solving-Rust.ipynb) · [13d](GameTheory-13d-Optimistic-CFR-Python.ipynb) · [13e](GameTheory-13e-Revision-Croyances-Adversaire-Python.ipynb) · [13f](GameTheory-13f-Ataraxos-Patron-Python.ipynb) · [13g](GameTheory-13g-Ataraxos-Organe-Natif-Python.ipynb) · [13h](GameTheory-13h-Ataraxos-DynamicDamping-Python.ipynb) |
| 14 | Jeux différentiels — [Python](GameTheory-14-DifferentialGames-Python.ipynb) · [C#](GameTheory-14-DifferentialGames-CSharp.ipynb) · [Rust](GameTheory-14-DifferentialGames-Rust.ipynb) | Jeux en temps continu, boucle ouverte et fermée, Stackelberg, poursuite-évasion | Licence | [14b](GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-Python.ipynb) · [14c](GameTheory-14c-Jeux-Spatiaux-Cooperation-Python.ipynb) · [14c C#](GameTheory-14c-Jeux-Spatiaux-Cooperation-CSharp.ipynb) · [14c Rust](GameTheory-14c-Jeux-Spatiaux-Cooperation-Rust.ipynb) |
| 15 | Jeux coopératifs — [Python](GameTheory-15-CooperativeGames-Python.ipynb) · [C#](GameTheory-15-CooperativeGames-CSharp.ipynb) · [Rust](GameTheory-15-CooperativeGames-Rust.ipynb) | Valeur de Shapley, Core, condition de Bondareva-Shapley | Licence | [15b](GameTheory-15b-Lean-CooperativeGames-Lean.ipynb) · [Coalitions-07](Coalitions/Coalitions-07-Core-LP-Nucleole-Python.ipynb) · [15d](GameTheory-15d-Shapley-Groupes-Python.ipynb) · [15d Rust](GameTheory-15d-Shapley-Groupes-Rust.ipynb) · [15f](GameTheory-15f-CoalitionGauche2024-Python.ipynb) · [jumeau Rust](GameTheory-15f-CoalitionGauche2024-Rust.ipynb) · [SC-06b](SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb) · [capstone 15g](GameTheory-15g-Capstone-Coalitions-Python.ipynb) · sous-série [Coalitions](Coalitions/README.md) |
| 16 | Conception de mécanismes — [Python](GameTheory-16-MechanismDesign-Python.ipynb) · [C#](GameTheory-16-MechanismDesign-CSharp.ipynb) · [Rust](GameTheory-16-MechanismDesign-Rust.ipynb) | Principe de révélation, VCG et la non-monotonie de son revenu, appariement stable de Gale-Shapley | Licence | [16b](GameTheory-16b-Automated-Mechanism-Design-Python.ipynb) · [16b C#](GameTheory-16b-Automated-Mechanism-Design-CSharp.ipynb) · [16b Rust](GameTheory-16b-Automated-Mechanism-Design-Rust.ipynb) · [16c](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb) · [16c C#](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-CSharp.ipynb) · [16c Rust](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Rust.ipynb) · [16d](GameTheory-16d-LLM-Players-Othman-Sandholm-Python.ipynb) · [16h](GameTheory-16h-Cooperation-LLM-Python.ipynb) · [16h C#](GameTheory-16h-Cooperation-LLM-CSharp.ipynb) · [16h Rust](GameTheory-16h-Cooperation-LLM-Rust.ipynb) · [16j](GameTheory-16j-Screening-Loyer-Information-Python.ipynb) · [16j C#](GameTheory-16j-Screening-Loyer-Information-CSharp.ipynb) · [16j Rust](GameTheory-16j-Screening-Loyer-Information-Rust.ipynb) · [capstone 16l](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) · sous-série [SocialChoice](SocialChoice/README.md) · sous-série [Coalitions](Coalitions/README.md) |
| 17 | Apprentissage multi-agent — [Python (WSL)](GameTheory-17-MultiAgent-RL-Python.ipynb) · [C#](GameTheory-17-MultiAgent-RL-CSharp.ipynb) · [Rust](GameTheory-17-MultiAgent-RL-Rust.ipynb) | Self-play, fictitious play, NFSP, PSRO, introduction à AlphaZero | Licence | sous-série [MultiAgentRL](MultiAgentRL/README.md) — [MultiAgentRL-01](MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb) · [jumeau C#](MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-CSharp.ipynb) · [MultiAgentRL-02](MultiAgentRL/MultiAgentRL-02-Lean-Lemons-Certificat-Lean.ipynb) · [MultiAgentRL-03](MultiAgentRL/MultiAgentRL-03-Lean-Screening-Signaling-Lean.ipynb) · [MultiAgentRL-04](MultiAgentRL/MultiAgentRL-04-Bayesian-Persuasion-Python.ipynb) · [MultiAgentRL-05](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb) · [jumeau C#](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-CSharp.ipynb) · [MultiAgentRL-06](MultiAgentRL/MultiAgentRL-06-SelfPlay-Tabulaire-vers-PettingZoo-Python.ipynb) |
| 03c | Capstone métajeux — [Python](GameTheory-03c-Capstone-Metajeux-Python.ipynb) · [C#](GameTheory-03c-Capstone-Metajeux-CSharp.ipynb) | Ce qui survit au changement de représentation : composer, abstraire, témoigner — les six protocoles mesurés de la sous-série Metajeux, rejoués devant le lecteur | Licence | sous-série [Metajeux](Metajeux/README.md) · [18c](GameTheory-18c-Humour-Banc-Python.ipynb) |
| 15g | Capstone coalitions — [Python](GameTheory-15g-Capstone-Coalitions-Python.ipynb) · [C#](GameTheory-15g-Capstone-Coalitions-CSharp.ipynb) | La sous-série Coalitions depuis la série mère : l'échelle des garanties du pouvoir calculé (Banzhaf) à la preuve formelle (lake `assignment_lean`, 0 sorry), en passant par l'institution réelle de l'échange de reins et l'optimum dual certifié de Munkres | Licence | sous-série [Coalitions](Coalitions/README.md) |
| 16l | Capstone choix social — [Python](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) · [C#](GameTheory-16l-Capstone-Choix-Social-CSharp.ipynb) · [Rust](GameTheory-16l-Capstone-Choix-Social-Rust.ipynb) | La sous-série SocialChoice depuis la série mère : témoins d'Arrow et cycle de Condorcet par le code, Gale-Shapley vérifié, lecture mesurée du lake | Licence | sous-série [SocialChoice](SocialChoice/README.md) |

Les [travaux de synthèse](#approfondissements) permettent de poursuivre par les métajeux, les coalitions ou le choix social. Chacun reprend le jeu étudié au palier correspondant et fait varier une hypothèse sur sa représentation ou sur les règles de décision.

Le palier 16 est l'un des cas réels mesurés par le [critère de frontière utilitaire-de-série / exposition MCP](../../docs/reference/ict-mcp-frontier-criterion.md) — verdict : rien dû, le palier reste notebook.

Dans la même famille d'exposition, le palier 13 est aussi un service : sa section 11 expose la résolution CFR du carnet 13 en microservice REST (`POST /gametheory/cfr`, Jupyter Kernel Gateway, pli 0 de l'Epic #19571 / issue #21104). Le coeur et l'endpoint vivent dans le carnet lui-même ; le dossier [gateway/](gateway/README.md) ne garde que le lancement.

Les trois figures suivantes échantillonnent cette phase : l'apprentissage d'un équilibre en information imparfaite, la stabilité coopérative, la convergence d'agents en auto-apprentissage.

![CFR sur le poker de Kuhn : à gauche la moyenne mobile de l'utilité espérée oscille autour du Nash −0,0556 sans s'y stabiliser, à droite les probabilités de mise apprises (J ≈ 0,22 ; Q = 0 ; K ≈ 0,67) forment un équilibre voisin de celui marqué par les étoiles (J = 0,33 ; K = 1,0).](assets/readme/gt13-cfr.png)

*`GameTheory-13-ImperfectInfo-CFR-Python` — le Counterfactual Regret Minimization sur le poker de Kuhn. À gauche, la moyenne mobile (rouge) de l'utilité de J1 oscille autour de la valeur de Nash du jeu (−0,0556, pointillé vert) sans s'y stabiliser, le bruit par itération restant visible sur toute la plage. À droite, les probabilités de mise apprises pour chaque carte (J/Q/K) sont plus basses que les étoiles (J : 0,22 contre 0,33 ; K : 0,67 contre 1,0), et c'est pourtant un équilibre : le jeu en a toute une famille, où l'on mise trois fois plus souvent avec un roi qu'avec un valet, et les étoiles n'en montrent qu'un. CFR a trouvé seul ce rapport entre bluff et mise de valeur ; un adversaire parfait ne gagnerait presque rien contre lui (exploitabilité 0,0015).*

![Simplexe des allocations d'un jeu coopératif à 3 firmes (v(N) = 9) : le Core en vert, la valeur de Shapley marquée d'une étoile rouge au centre.](assets/readme/gt15-shapley.png)

*`GameTheory-15-CooperativeGames-Python` — la répartition d'une valeur commune v(N) = 9 entre trois firmes A, B, C. Chaque point du triangle est un partage ; les points verts forment le **Core** (les partages qu'aucune coalition ne peut contester), et l'étoile rouge est la **valeur de Shapley**, ici à l'intérieur du Core, donc stable.*

![Apprentissage multi-agent sur Pierre-Feuille-Ciseaux : à gauche l'exploitabilité (le self-play naïf oscille, le fictitious play décroît), à droite les fréquences convergent vers le Nash uniforme.](assets/readme/gt17-marl.png)

*`GameTheory-17-MultiAgent-RL-Python` — deux dynamiques d'apprentissage sur Pierre-Feuille-Ciseaux. À gauche (échelle log), le self-play naïf reste exploitable en oscillant, tandis que le fictitious play voit son exploitabilité décroître régulièrement. À droite, les fréquences du fictitious play convergent vers le Nash uniforme (1/3, 1/3, 1/3) : la convergence de Robinson (1951) en action.*

### Concepts clés du parcours

| Concept | Description | Palier |
|---------|-------------|--------|
| **Équilibre de Nash** | Profil de stratégies où aucun joueur ne gagne à dévier unilatéralement | 04 |
| **Minimax** | Stratégie qui minimise la perte maximale, en jeu à somme nulle | 05 |
| **Processus de Moran** | Dynamique stochastique en population finie : la dérive peut fixer une stratégie sous-optimale, ce que la dynamique du réplicateur, déterministe, ne fait pas | 06 |
| **Positions P/N** | Positions perdantes (*Previous*) et gagnantes (*Next*) d'un jeu combinatoire | 08 |
| **Sprague-Grundy** | Théorème qui ramène tout jeu combinatoire impartial à un tas de Nim | 08 |
| **SPE** | Équilibre parfait en sous-jeux : un Nash crédible dans chaque sous-jeu | 09-10 |
| **CFR** | Counterfactual Regret Minimization : convergence vers Nash en information imparfaite | 13 |
| **Valeur de Shapley** | Répartition équitable des gains d'un jeu coopératif | 15 |
| **Core** | Ensemble des allocations qu'aucune coalition ne peut contester | 15 |
| **VCG** | Mécanisme où dire la vérité est une stratégie dominante | 16 |
| **Théorème d'Arrow** | Impossibilité d'une agrégation parfaite des préférences | SocialChoice |
| **Information asymétrique** | Un agent connaît son type mieux que l'autre : contre-sélection, signal coûteux, screening | MultiAgentRL 01 |
| **Méta-action tarifée** | Réécrire ses propres préférences déclarées au prix d'échelons de rang : changer les règles a un coût, un seuil de migration et ses propres équilibres | 03e |

## Approfondissements

Une lettre creuse le palier dont elle porte le numéro. On l'ouvre pour aller plus loin sur ce palier, pas pour avancer dans la série : chaque table ci-dessous suppose le notebook du palier déjà lu, et signale les prérequis en plus quand il y en a. Les paliers 01, 07, 10 et 12 n’en portent pas.

**Trois travaux de synthèse.** Pour les métajeux, comparez deux représentations d’un jeu. Pour les coalitions, distinguez ce qu’un groupe peut obtenir de ce que chacun de ses membres peut imposer. En choix social, partez de préférences individuelles cohérentes et cherchez comment le vote peut produire un cycle.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 03c | Capstone métajeux — [Python](GameTheory-03c-Capstone-Metajeux-Python.ipynb) · [C#](GameTheory-03c-Capstone-Metajeux-CSharp.ipynb) | Ce qui survit au changement de représentation : composer, abstraire, témoigner — les six protocoles mesurés de la sous-série Metajeux, rejoués devant le lecteur | Licence | sous-série [Metajeux](Metajeux/README.md) · [18c](GameTheory-18c-Humour-Banc-Python.ipynb) |
| 15g | Capstone coalitions — [Python](GameTheory-15g-Capstone-Coalitions-Python.ipynb) · [C#](GameTheory-15g-Capstone-Coalitions-CSharp.ipynb) | La sous-série Coalitions depuis la série mère : l'échelle des garanties du pouvoir calculé (Banzhaf) à la preuve formelle (lake `assignment_lean`, 0 sorry), en passant par l'institution réelle de l'échange de reins et l'optimum dual certifié de Munkres | Licence | sous-série [Coalitions](Coalitions/README.md) |
| 16l | Capstone choix social — [Python](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) · [C#](GameTheory-16l-Capstone-Choix-Social-CSharp.ipynb) · [Rust](GameTheory-16l-Capstone-Choix-Social-Rust.ipynb) | La sous-série SocialChoice depuis la série mère : témoins d'Arrow et cycle de Condorcet par le code, Gale-Shapley vérifié, lecture mesurée du lake | Licence | sous-série [SocialChoice](SocialChoice/README.md) |

### Passer de la matrice à la preuve

Dans le [socle des définitions](lean_game_defs/README.md), une stratégie par joueur donne un profil. Modifier une seule coordonnée permet d’écrire le test de Nash. Pour une matrice donnée, un seul écart profitable réfute la candidature. Prouver l’existence d’au moins un équilibre requiert un argument qui porte sur l’espace entier des stratégies. Le [parcours de formalisation](game_theory_lean/README.md) apprend à repérer cette différence dans l’énoncé même.

Le [minimax](minimax_lean/README.md) illustre ce changement d’échelle dans les jeux à somme nulle. Le calcul numérique produit des mélanges, le théorème relie la meilleure garantie de chaque camp à une valeur commune. En passant aux [jeux combinatoires](conway_cgt_lean/README.md), on décrit une position par les options laissées à chaque joueur. Essayez d’ajouter une même position à deux jeux que vous pensiez équivalents. Le critère de comparaison doit survivre à cette opération.

Les [métajeux](Metajeux/README.md) reprennent la question pour des transformations de jeux entiers. Après une réduction, ramenez la stratégie au jeu d’origine. Une déviation rentable peut se trouver précisément parmi les actions que la réduction avait écartées.

### Autour de 02 — forme normale

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 02b | [Définitions en Lean](GameTheory-02b-Lean-Definitions-Lean.ipynb) | Formaliser un jeu 2×2, les stratégies mixtes et la définition de Nash en Lean 4 | Lean | Licence |
| 02c | Dilemme du voyageur — [Python](GameTheory-02c-Travelers-Dilemma-Python.ipynb) · [C#](GameTheory-02c-Travelers-Dilemma-CSharp.ipynb) · [Rust](GameTheory-02c-Travelers-Dilemma-Rust.ipynb) | Basu (1994) : l'élimination itérée des stratégies dominées mène à (2, 2), que contredit le comportement humain ; le bonus r* = 1 où le paradoxe se dissout | Python · C# · Rust | Licence |
| 02d | [Annexe épistémique — connaissance commune et croyances](GameTheory-02d-Epistemique-Connaissance-Commune-Python.ipynb) · [C#](GameTheory-02d-Epistemique-Connaissance-Commune-CSharp.ipynb) · [Rust](GameTheory-02d-Epistemique-Connaissance-Commune-Rust.ipynb) | Ce qu'un joueur *sait*, plutôt que ce qu'il joue : modèle à partitions et opérateur `K_i(E)`, vérification des axiomes S5, `CK(E)` comme plus grand point fixe, théorème d'Aumann (1976) sur l'accord impossible vérifié par énumération exhaustive, et l'élimination itérée relue comme conséquence de la connaissance commune de la rationalité | Python · C# · Rust | Licence |
| 02e | IESDS et rationalisabilité — [Python](GameTheory-02e-IESDS-Rationalisation-Python.ipynb) · [C#](GameTheory-02e-IESDS-Rationalisation-CSharp.ipynb) · [Rust](GameTheory-02e-IESDS-Rationalisation-Rust.ipynb) | L'élimination itérée des stratégies dominées : indépendance à l'ordre (mesurée sur 4096 jeux), contre-exemple en dominance faible, admissibilité et rationalisabilité ; le jumeau C# réimplémente les mêmes algorithmes from scratch, dont un simplex à deux phases qui remplace `scipy.linprog` ; le portage Rust, en bibliothèque standard seule, reprend ce simplexe et chiffre en plus les profils survivants de l'IESDS (21138 sur la famille) | Python · C# · Rust | Licence |
| 02f | [Lecture d'une formalisation publiée — Apt et Zvesper](GameTheory-02f-Lean-Apt-Zvesper-Formalisation-Publiee-Lean.ipynb) | Le théorème 1 d'Apt et Zvesper (arXiv:1010.5595) lu dans sa formalisation Lean 4 publiée (paquet `arxiv-1010-5595` de *formal-papers*) : le pont entre l'élimination itérée (02e) et la connaissance commune de la rationalité (02d), et un cas limite où le papier et sa traduction divergent — deux contre-exemples prouvés, énoncé gardé | Lean | Licence |

Le carnet 02d existe aussi en [C#](GameTheory-02d-Epistemique-Connaissance-Commune-CSharp.ipynb) et en [Rust](GameTheory-02d-Epistemique-Connaissance-Commune-Rust.ipynb) : les trois versions énumèrent les partitions, vérifient les propriétés S5 et explorent les priors communs ou distincts. Le portage Rust garde `std` seul : les événements sont des masques binaires et les posteriors du monde à six états sont comparés en rationnels exacts.

### Autour de 03 — géométrie ordinale des jeux

Ces lettres prolongent la table périodique du 03 en une géométrie de l'espace des jeux : murs, distances, déformations, méta-actions. Lire 03c avant 03b et 03f, qui s'appuient sur ses murs ; 03e fait la synthèse.

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 03b | [Chambres, murs et chemins](GameTheory-03b-Chambres-Murs-Chemins-Lean-Python.ipynb) · [C#](GameTheory-03b-Chambres-Murs-Chemins-Lean-CSharp.ipynb) · [Rust](GameTheory-03b-Chambres-Murs-Chemins-Lean-Rust.ipynb) | Les jeux stricts comme chambres d'un arrangement, les égalités comme murs, et la distance de swap qui sépare deux chambres : incidence mur/chambre, graphe des chambres, longueurs de Coxeter, puis parcours en largeur, théorème de décomposition et certificat Lean indépendant du plus court chemin | Python · C# · Rust | Recherche |
| 03d | [Deux espèces de flèches](GameTheory-03d-Deux-Especes-de-Fleches-Python.ipynb) · [Rust](GameTheory-03d-Deux-Especes-de-Fleches-Rust.ipynb) | Le théorème fini du chemin minimal : quand un swap traverse un mur ; la conjecture naïve réfutée, la condition exacte vérifiée | Python · Rust | Recherche |
| 03e | [Méta-actions tarifées](GameTheory-03e-Meta-Actions-Tarifees-Python.ipynb) · [version C#](GameTheory-03e-Meta-Actions-Tarifees-CSharp.ipynb) · [Rust](GameTheory-03e-Meta-Actions-Tarifees-Rust.ipynb) | Changer les règles comme action payante : coût en échelons de rang, seuil de migration, méta-jeu ; puis le parcours complet, du jeu nommé au coût de la méta-action | Python · C# · Rust | Recherche |

Le carnet 03d existe aussi en [C#](GameTheory-03d-Deux-Especes-de-Fleches-CSharp.ipynb) et en [Rust](GameTheory-03d-Deux-Especes-de-Fleches-Rust.ipynb) : les trois versions énumèrent les jeux et comparent les swaps adjacents et la préservation des équilibres purs.

Le carnet 03e existe aussi en [version C#](GameTheory-03e-Meta-Actions-Tarifees-CSharp.ipynb) : le portage tient au BCL seul et rejoue les mêmes mesures, cellule par cellule — les sorties des cellules de code sont identiques à celles du carnet Python, à la fin de ligne près. L'aléa de la section 3.2 y est reproduit par un port du MT19937 de CPython (initialisation par tableau, tempérage, rejet de `_randbelow`), `System.Random` ne suivant pas cet algorithme.

### Autour de 04 — existence et nature de l'équilibre

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 04b | [Existence de Nash en Lean](GameTheory-04b-Lean-NashExistence-Lean.ipynb) | Le cadre de la preuve d'existence formalisé en Lean 4 : simplexe, convexité, point fixe de Brouwer ; quelques étapes d'arithmétique flottante y restent admises | Lean | Licence |
| 04c | Point fixe discriminant — [Python](GameTheory-04c-NashExistence-Python.ipynb) · [C#](GameTheory-04c-NashExistence-CSharp.ipynb) · [Rust](GameTheory-04c-NashExistence-Rust.ipynb) | Brouwer rendu testable : la carte `perturbed_br` déplace un profil non équilibré et laisse fixe l'équilibre (voir [Pour aller plus loin](#pour-aller-plus-loin)) | Python · C# · Rust | Licence |
| 04d | Marchandage asymétrique — [Python](GameTheory-04d-Marchandage-Asymetrique-Python.ipynb) · [C#](GameTheory-04d-Marchandage-Asymetrique-CSharp.ipynb) · [Rust](GameTheory-04d-Marchandage-Asymetrique-Rust.ipynb) | Point de désaccord, faisceau de dépendance et contre-exemple stylisé à une lecture du moindre intérêt par le seul désir | Python · C# · Rust | Licence |
| 04e | [Oracles réflexifs](GameTheory-04e-Reflective-Oracles-Python.ipynb) · [C#](GameTheory-04e-Reflective-Oracles-CSharp.ipynb) · [Rust](GameTheory-04e-Reflective-Oracles-Rust.ipynb) | Fallenstein, Taylor et Christiano (2015) : un agent qui raisonne sur un modèle de lui-même, l'écart CDT/EDT, un Nash réflexivement cohérent | Python · C# · Rust | Recherche |
| 04f → Decision Theory | [Théories de la décision face à un prédicteur](../Probas/DecisionTheory/ReglesDeDecision-01b-Theories-Decision-Predicteur-Python.ipynb) — *descendu vers l'arc décision de Probas ([Decision Theory](../Probas/DecisionTheory/README.md), hors sous-série DecInfer) : EDT, CDT et UDT sont des théories de la décision, non des équilibres* | EDT, CDT et UDT sur Newcomb, la lésion de Fisher et d'autres problèmes dans un seul cadre générique ; 2TDT-1CDT ; inattention rationnelle | Python | Recherche |
| 04g | Supermodularité et treillis des équilibres — [Python](GameTheory-04g-Supermodularite-Python.ipynb) · [C#](GameTheory-04g-Supermodularite-CSharp.ipynb) · [Rust](GameTheory-04g-Supermodularite-Rust.ipynb) | Complémentarité stratégique : tests de supermodularité et de différences croissantes sur un treillis produit, meilleure réponse monotone, ensemble des équilibres purs de Nash comme treillis complet (Topkis, Milgrom-Roberts, Zhou), comparaison monotone et bande d'hystérésis ; ce que ce treillis doit aux gains et non aux préférences | Python · C# · Rust | Licence |
| 04h | Jeux de routage & price of anarchy — [Python](GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb) · [C#](GameTheory-04h-Routing-PriceOfAnarchy-CSharp.ipynb) · [Lean](GameTheory-04h-Routing-PriceOfAnarchy-Lean.ipynb) · [Rust](GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb) | Le price of anarchy **mesuré** en Python et en C# (BCL) : équilibre de Wardrop vs optimum social sur l'instance de Pigou (PoA = 4/3), la borne 4/3 de Roughgarden–Tardos pour les latences linéaires, et la frontière de validité du chiffre ; **vérifié** côté Lean : la borne atomique 2× par le potentiel de Rosenthal entier (chaîne C ≤ Φ′ ≤ 2C, module lake `CongestionGames`), témoin exact 2 et contre-exemple 15/7 | Python · C# · Lean · Rust | Recherche |
| 04i | Utilité espérée et aversion au risque — [Python](GameTheory-04i-Utilite-Esperee-Risque-Python.ipynb) · [C#](GameTheory-04i-Utilite-Esperee-Risque-CSharp.ipynb) · [Rust](GameTheory-04i-Utilite-Esperee-Risque-Rust.ipynb) | Le chaînon manquant des paiements du 04 : théorème de représentation vNM, élicitation par équivalence de probabilité, équivalent certain et prime de risque, puis mesure de ce que l'aversion au risque fait aux jeux mêmes du palier 04 — équilibres purs invariants, équilibres mixtes déplacés (Bonanno ch. 4) | Python · C# · Rust | Licence |
| 04j | Rationalisabilité — [Python](GameTheory-04j-Rationalisabilite-Python.ipynb) · [C#](GameTheory-04j-Rationalisabilite-CSharp.ipynb) · [Rust](GameTheory-04j-Rationalisabilite-Rust.ipynb) | Ce que la seule rationalité délie, sans l'hypothèse d'équilibre : dominance par une stratégie mixte (Table 5.8 de Bonanno), théorème de Pearce vérifié par programmation linéaire dans les deux sens, IDSDS cardinal rejoué sur la Figure 5.9, et l'inclusion stricte rationalisables ⊃ équilibres mesurée sur les jeux du palier 04 | Python · C# · Rust | Licence |
| 04k | Équilibre corrélé (Aumann 1974) — [Python](GameTheory-04k-Equilibre-Correle-Python.ipynb) · [C#](GameTheory-04k-Equilibre-Correle-CSharp.ipynb) · [Rust](GameTheory-04k-Equilibre-Correle-Rust.ipynb) | L'équilibre corrélé comme **polytope LP** (`scipy.linprog`) : le médiateur coordonné amène Battle of the Sexes à (2;2), strictement au-dessus du Nash mixte (0,75;0,75), les Nash purs et le Nash mixte en sommets du polytope (tout Nash est un CE), et la frontière mesurée : la distribution uniforme est corrélée mais n'est pas un CE | Python · C# · Rust | Licence |
| 04l | Complexité du calcul d'un équilibre de Nash : PPAD, END-OF-LINE et la factorisation — [Python](GameTheory-04l-Complexite-PPAD-Python.ipynb) · [Rust](GameTheory-04l-Complexite-PPAD-Rust.ipynb) · [accrétion from scratch C#](GameTheory-04l-Complexite-PPAD-From-Scratch-CSharp.ipynb) | La classe **PPAD** et le modèle **END-OF-LINE** définis proprement (argument de parité sur les degrés) ; lecture comme texte des deux énoncés de Zampetakis (preprint déposé le 23 décembre 2026, `hexagon:2612.06298v1`, CC BY 4.0 lue sur la page Hexagon, sans relecture par les pairs) annonçant que la factorisation appartient à PPAD ; équilibres mixtes 2×2 et vérification d'équilibre en arithmétique exacte (fractions), avec contrôle négatif rejeté ; pourquoi l'approximation (CFR, joueurs LLM) est une conséquence de complexité, pas un raffinement d'ingénierie | Python · C# · Rust | Recherche |

#### Routage et prix de l’anarchie — GameTheory-04h

Le [carnet Python](GameTheory-04h-Routing-PriceOfAnarchy-Python.ipynb) et son [jumeau C#](GameTheory-04h-Routing-PriceOfAnarchy-CSharp.ipynb) calculent l’équilibre de Wardrop, l’optimum social et le prix de l’anarchie sur l’instance de Pigou. Les deux implémentations sont analytiques et sans solveur externe ; C# utilise la bibliothèque standard .NET. Le [compagnon Lean](GameTheory-04h-Routing-PriceOfAnarchy-Lean.ipynb) vérifie un résultat atomique distinct : une borne 2× pour un équilibre minimisant le potentiel, avec un autre équilibre de Nash à 15/7 de l’optimum ; il ne formalise pas la borne non atomique 4/3. Le C# fournit en plus un balayage de grille indépendant pour contrôler l’optimum ; les sorties stochastiques ou machine-dépendantes ne sont pas concernées.

### Autour de 05 — minimax

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 05b | [Minimax en Lean](GameTheory-05b-Lean-Minimax-Lean.ipynb) | Le théorème de von Neumann prouvé sans `sorry` dans le lake `minimax_lean` (via Sion), vérifié dans le noyau Lean | Lean | Licence |
| 05c | [Conditions KKT : la dualité lagrangienne](GameTheory-05c-KKT-Dualite-Lagrangienne-Python.ipynb) · [Rust](GameTheory-05c-KKT-Dualite-Lagrangienne-Rust.ipynb) | Le lagrangien et les quatre conditions de Karush-Kuhn-Tucker : marginales d'un LP relues comme stratégie adverse, prix d'ombre d'une allocation convexe, nécessaire contre suffisante (ancrage `assignment_lean/Duality.lean`, sources Kuhn-Tucker 1951 et Slater 1950 archivées) | Python · Rust | Licence |

### Autour de 06 — jeux répétés, agents transparents et bornés

06c est le prolongement naturel du 06. Les lettres 06e à 06h forment un chantier sur les agents dont le programme est lisible ou le calcul borné, à lire dans l'ordre. Les lettres 06f et 06g sont chacune portées par deux notebooks ; la passe de renommage leur donnera des lettres distinctes. Le 06k prolonge le chantier côté formel : le vrai FairBot du lake `game_theory_lean` — coopération mutuelle par le théorème de Löb, là où les `_toy` du 06e restaient des heuristiques déclarées et où le 06g (agents bornés) s'arrête explicitement avant Löb. Le **06l** en est le capstone : la porte par laquelle la série mère entre dans l'escalier Dynamics.

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 06c | Folk Theorem — [Python](Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb) · [C#](Dynamics/Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) | Horizon fini et effondrement par induction arrière, horizon infini et grim trigger, condition δ ≥ (T−R)/(T−P), Folk Theorem | Python · C# | Licence |
| 06b | [Jeux répétés en Lean](Dynamics/Dynamics-02-Jeux-Repetes-Lean-Python.ipynb) | Compagnon formel du 06c : les modules du lake `Dynamics/dynamics_lean/RepeatedGames` lus et exécutés, dont `grim_trigger_sustains_iff` prouvé sans `sorry` | Python, lit Lean | Licence |
| 06d | [Sympathie contre engagement](Dynamics/Dynamics-03-Sympathie-vs-Engagement-Python.ipynb) | Séparer empiriquement sympathie et engagement par statique comparative sur les gains d'autrui (prérequis en plus : 06c) | Python | Recherche |
| 06e | [Open-source game theory](Dynamics/Dynamics-04-Open-Source-Game-Theory-Python.ipynb) | Des programmes lisibles l'un par l'autre : l'engagement vérifiable change l'équilibre du dilemme | Python | Recherche |
| 06f | [Agents bornés](Dynamics/Dynamics-05-Agents-Bornes-Python.ipynb) | Agents-programmes à budget de calcul explicite : ce que le plafond fait aux équilibres atteignables | Python | Recherche |
| 06f bis | [Preuves bornées](Dynamics/Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python.ipynb) | À borne de calcul donnée, quelles propriétés restent prouvables : le coût du raisonnement comme paramètre du jeu | Python | Recherche |
| 06g | [Agents bornés en Lean](Dynamics/Dynamics-05-Agents-Bornes-Lean.ipynb) | La borne de raisonnement formalisée et exécutée en Lean | Lean | Recherche |
| 06g bis | [Équilibres par simulation](Dynamics/Dynamics-07-Equilibres-par-Simulation-Python.ipynb) | Équilibres de programmes qui se simulent mutuellement | Python | Recherche |
| 06h | [Institutions transparentes](Dynamics/Dynamics-08-Institutions-Transparentes-Python.ipynb) | La transparence du code comme mécanisme d'engagement institutionnel | Python | Recherche |
| 06k | [FairBot par Löb](Dynamics/Dynamics-04b-FairBot-Loeb-Lean.ipynb) | Le module `ProgramGames.FairBot` du lake exécuté : coopération mutuelle FairBot × FairBot par le théorème de Löb, inexploitabilité sous fiabilité, le contraste L1/L2 avec `probeBot` | Lean | Recherche |
| 06l | [Capstone Dynamics](GameTheory-06l-Capstone-Dynamics-Python.ipynb) · [C#](GameTheory-06l-Capstone-Dynamics-CSharp.ipynb) | La synthèse de l'escalier Dynamics en une heure : l'effondrement par induction à rebours et son remède (seuil δ* mesuré, celui que `Discounting.lean` énonce), la coopération one-shot par preuve mutuelle prouvée (Löb) contre la preuve de surface sondable, le budget de raisonnement comme paramètre du jeu — inventaire mesuré du lake [`dynamics_lean`](Dynamics/dynamics_lean/README.md) | Python · C# | Licence |

### Autour de 08 — jeux combinatoires

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 08b | [Jeux combinatoires en Lean](GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb) | Jeux combinatoires formels, Nim et Sprague-Grundy en Lean | Lean | Licence |
| 08c | Variantes — [Python](GameTheory-08c-CombinatorialGames-Python.ipynb) · [C#](GameTheory-08c-CombinatorialGames-CSharp.ipynb) · [Rust](GameTheory-08c-CombinatorialGames-Rust.ipynb) | Périodicité des valeurs de Grundy, Wythoff, jeux composites, Chomp | Python · C# · Rust | Licence |
| 08d | [Bibliothèque canonique en Lean](GameTheory-08d-Lean-CGT-Lean.ipynb) | La même théorie exécutée depuis `vihdzp/combinatorial-games` (lake `conway_cgt_lean`) : jeux, surréels, nimbers | Lean | Recherche |

### Autour de 09 — engagement et Stackelberg

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 09b | [Engagement et Stackelberg](GameTheory-09b-Commitment-Stackelberg-Python.ipynb) · [C#](GameTheory-09b-Commitment-Stackelberg-CSharp.ipynb) · [Rust](GameTheory-09b-Commitment-Stackelberg-Rust.ipynb) | L'engagement contraignant qui transforme la meilleure réponse d'autrui, l'annonce révocable dissoute par induction arrière, le seuil de crédibilité | Python · C# · Rust | Licence |
| 09c | Security game — [Python](GameTheory-09c-Stackelberg-SecurityGame-Python.ipynb) · [C#](GameTheory-09c-Stackelberg-SecurityGame-CSharp.ipynb) · [Rust](GameTheory-09c-Stackelberg-SecurityGame-Rust.ipynb) | Patrouille engagée observable, capteur imparfait et départage SSE ; énumération exacte des allocations | Python · C# · Rust | Licence |
| 09d | [Stackelberg PPO et co-design](GameTheory-09d-Stackelberg-PPO-Co-Design-Python.ipynb) · [Rust](GameTheory-09d-Stackelberg-PPO-Co-Design-Rust.ipynb) | Le concepteur anticipe l'adaptation du contrôleur : gradient implicite de Stackelberg, théorème 1 de Dai et al. (ICLR 2026) vérifié, PPO ordinaire piégé dans un équilibre de Nash | Python · Rust | Recherche |

### Autour de 11 — jeux bayésiens

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 11b | [Vickrey en Lean](GameTheory-11b-Lean-BayesianGamesExt-Lean.ipynb) | Le théorème de Vickrey (enchère au second prix : dire la vérité est dominant) prouvé sans `sorry` dans le lake `lean_game_defs_ext` | Lean | Licence |
| 11c | [Jeux globaux, sélection d'équilibre](GameTheory-11c-Global-Games-Python.ipynb) · [C#](GameTheory-11c-Global-Games-CSharp.ipynb) · [Rust](GameTheory-11c-Global-Games-Rust.ipynb) | Le tremble privé (signal bruité de l'état commun) rend l'équilibre bayésien **unique** (sous un tremble critique) et le **sélectionne**, par dominance, vers l'issue fondamentale quand il s'amenuise : la mécanique de Bayes du 11 déportée d'un type discret à un état continu | Python · C# · Rust | Recherche |
| 11d | Raffinements séquentiels — [Python](GameTheory-11d-Raffinements-Sequentiels-Python.ipynb) · [C#](GameTheory-11d-Raffinements-Sequentiels-CSharp.ipynb) · [Rust](GameTheory-11d-Raffinements-Sequentiels-Rust.ipynb) | Un moteur Python calcule les trois notions sur un même arbre à information imparfaite : l'équilibre séquentiel faible accepte un assessment que l'équilibre séquentiel rejette (croyance inatteignable), et l'équilibre bayésien parfait le rejette pour une autre raison — un cycle de plausibilité, non une limite | Python · C# · Rust | Licence |
| 11e | [Jeux globaux — sélection efficace](GameTheory-11e-Global-Games-Python.ipynb) · [C#](GameTheory-11e-Global-Games-CSharp.ipynb) · [Rust](GameTheory-11e-Global-Games-Rust.ipynb) | Un signal bruité d'un fondamental commun dans un jeu de coordination 2×2 : le **plus petit seuil d'équilibre** (mesuré en forme close) fait jouer l'issue efficace dès que le fondamental dépasse le coût d'agir seul, quand le bruit s'éteint ; « toujours L » reste pourtant un équilibre à tout niveau de bruit, et retenir le plus petit seuil est un critère ajouté au modèle — jumeau de 11c, autre angle (Carlsson–van Damme 1993 ; Morris–Shin 1998) | Python · C# · Rust | Licence |
| 11f | [Jeux globaux — sélection d'équilibre](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-Python.ipynb) · [C#](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-CSharp.ipynb) · [Rust](GameTheory-11f-Jeux-Globaux-Selection-Equilibre-Rust.ipynb) | Un jeu de coordination à deux joueurs admet **deux** équilibres sur une bande de largeur γ ; un état commun observé par des signaux **privés** bruités le rend **unique**, et la coupure converge, le bruit s'éteignant, vers l'équilibre **risque-dominant** — mesuré à 7e-05 du seuil de Harsanyi-Selten, et non vers le Pareto-dominant avec lequel il entre en conflit sur la moitié basse de la bande. Une sélection par la croyance, là où l'induction en avant (10) sélectionne le long de l'arbre | Python · C# · Rust | Licence |
| 11g | [Microstructure : ordres informés et bruités](GameTheory-11g-Microstructure-Ordres-Informes-Python.ipynb) · [jumeau Rust](GameTheory-11g-Microstructure-Ordres-Informes-Rust.ipynb) | Modèle à deux valeurs : Bayes transforme le sens de l'ordre en quotes conditionnelles et donne le spread théorique $\alpha(v_H-v_L)$ ; une simulation à deux graines mesure l'incertitude Monte-Carlo. Le carnet isole la sélection adverse, sans lui attribuer le risque d'inventaire ni une prévision de marché | Python · Rust | Licence |
| 11h | [Carnet d'ordres discret prix-temps](GameTheory-11h-Carnet-Ordres-Prix-Temps-Python.ipynb) | Pli 2 de #32589 : un carnet discret à niveaux de prix et files FIFO, construit et vérifié pas à pas contre une trace calculée à la main — priorité prix-temps, exécution partielle, annulation, conservation et absence de croisement à chaque pas, mutant LIFO détecté par l'identité des contreparties | Python | Licence |

### Autour de 13 — information imparfaite

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 13b | [Résolution sûre de sous-jeux](GameTheory-13b-Safe-Subgame-Solving-Python.ipynb) | Recoller un sous-jeu résolu à part : un mauvais recollement produit un témoin adversarial explicite | Python | Recherche |
| 13b | [Résolution sûre, jumeau C#](GameTheory-13b-Safe-Subgame-Solving-CSharp.ipynb) | Jumeau C# du 13b : reproduction, audit des poids de chemin, meilleure réponse énumérée ; la loi survit, les valeurs absolues non | C# | Recherche |
| 13d | [CFR optimiste](GameTheory-13d-Optimistic-CFR-Python.ipynb) · [C#](GameTheory-13d-Optimistic-CFR-CSharp.ipynb) · [Rust](GameTheory-13d-Optimistic-CFR-Rust.ipynb) | Variante pédagogique optimiste : prédiction et mesure de l’exploitabilité | Python · C# · Rust | Recherche |
| 13e | [Réviser un modèle d'adversaire](GameTheory-13e-Revision-Croyances-Adversaire-Python.ipynb) · [C#](GameTheory-13e-Revision-Croyances-Adversaire-CSharp.ipynb) · [Rust](GameTheory-13e-Revision-Croyances-Adversaire-Rust.ipynb) | Révision à noyaux d'une base de croyances sur l'adversaire : Z3 décide la consistance, l'enracinement est mesuré, et le coût du refus d'évidence est payé en gain cumulé | Python · C# · Rust | Recherche |
| 13f | [Ataraxos, le patron en trois briques](GameTheory-13f-Ataraxos-Patron-Python.ipynb) · [C#](GameTheory-13f-Ataraxos-Patron-CSharp.ipynb) · [Rust](GameTheory-13f-Ataraxos-Patron-Rust.ipynb) | Distillation du patron de conception Ataraxos (apprendre par auto-jeu, chercher au temps de test) exécutée de bout en bout sur Kuhn Poker : les trois briques du moteur, en Python autonome et en portage C# BCL | Python · C# · Rust | Recherche |
| 13g | [Ataraxos, l'organe natif à budget réduit](GameTheory-13g-Ataraxos-Organe-Natif-Python.ipynb) | L'organe réel `AtaraxosAI/doudizhu` (nanopokerlib C++20, MARVEL, Yomi, Kagami) installé, entraîné 2 itérations et invoqué à budget réduit : la non-monotonie mesurée défait le récit « plus de budget = mieux » | Python | Recherche |
| 13h | Coordination dans le temps — [Python](GameTheory-13h-Ataraxos-DynamicDamping-Python.ipynb) · [C#](GameTheory-13h-Ataraxos-DynamicDamping-CSharp.ipynb) · [Rust](GameTheory-13h-Ataraxos-DynamicDamping-Rust.ipynb) | Ablation tabulaire inspirée de la coordination temporelle d'Ataraxos (correction de regrets et pondération des moyennes), mesurée par exploitabilité exacte sur Kuhn (64 stratégies pures, valeur `-1/18`) : la pondération des itérations récentes gagne de 27 à 30 %, alors que le schéma planifié mène très tôt puis perd en fin de budget — le résultat négatif est mesuré, pas contourné | Python · C# · Rust | Recherche |

### Autour de 14 — jeux répétés et tournoi

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 14b | Jeux répétés : le tournoi — [Python](GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-Python.ipynb) · [C#](GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-CSharp.ipynb) · [Rust](GameTheory-14b-Jeux-Repetes-Tournoi-Axelrod-Rust.ipynb) | Le mécanisme d'équilibre isolé et mesuré : récursion arrière qui dénoue la coopération sur horizon fini, seuil de patience δ* = (T−R)/(T−P) calculé puis vérifié numériquement, tournoi round-robin autonome NumPy / BCL .NET (huit stratégies), et l'effondrement mesuré de Tit-for-Tat sous bruit d'exécution multi-graine — le versant évolutionnaire vit au palier 06 | Python · C# · Rust | Licence |
| 14c | Jeux spatiaux — [Python](GameTheory-14c-Jeux-Spatiaux-Cooperation-Python.ipynb) · [C#](GameTheory-14c-Jeux-Spatiaux-Cooperation-CSharp.ipynb) · [Rust](GameTheory-14c-Jeux-Spatiaux-Cooperation-Rust.ipynb) | Reprendre le dilemme du prisonnier du palier 06 et étudier comment le voisinage modifie les chances de coopération. | Python, C#, Rust | Licence |
| 14d | Le dilemme itéré avec le moteur Axelrod — [Python](GameTheory-14d-Dilemme-Iteres-Axelrod-Python.ipynb) | La bibliothèque de recherche `axelrod` comme objet d'étude : conventions lues à la source (gains, répétition, bruit d'exécution, graines), tournoi sans bruit puis avec bruit, transformations de stratégies, processus de Moran (fixation mesurée sur 20 graines) et dynamique de réplicateur, deux figures tirées des sorties | Python | Licence |
| 14e | Empreintes de stratégies dans le dilemme itéré — [Python](GameTheory-14e-Analyse-Axelrod-Python.ipynb) | L'empreinte d'Ashlock (`AshlockFingerprint`) comme objet d'étude : une sonde est un adversaire paramétré par un couple de coordonnées, une carte de scores se lit sous une échelle commune, et la moyenne sur la grille dépend du choix des sondes ; la carte décrit le protocole (durée, répétitions, graine), pas une propriété universelle de la stratégie | Python | Licence |
| 14f | L'écosystème Axelrod : reproduction, approximation et transformateurs — [Python](GameTheory-14f-Ecosystem-Axelrod-Python.ipynb) | Qualification des capacités amont restantes en Axelrod 4.14.0 épinglé : reproduction d'écosystème depuis un tournoi joué (fitness déclarée), processus de Moran approché depuis un cache de distributions mesurées, catalogue de six transformateurs mesuré au score réel, figures `axelrod.plot` tirées des résultats, et relevé mesuré des capacités absentes (métriques de moralité) | Python | Licence |

### Autour de 15 — coalitions et pouvoir

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 15b | [Jeux coopératifs en Lean](GameTheory-15b-Lean-CooperativeGames-Lean.ipynb) | Axiomes de Shapley, Core et Bondareva-Shapley formels (lake `game_theory_lean/CooperativeGames`) | Lean | Licence |
| 15d | Shapley de groupe — [Python](GameTheory-15d-Shapley-Groupes-Python.ipynb) · [C#](GameTheory-15d-Shapley-Groupes-CSharp.ipynb) · [Rust](GameTheory-15d-Shapley-Groupes-Rust.ipynb) | Évaluer une équipe comme une unité : le meilleur binôme n'est pas celui des deux meilleurs individus | Python · C# · Rust | Recherche |
| 15f | Coalition de gauche aux législatives de 2024 — [Python](GameTheory-15f-CoalitionGauche2024-Python.ipynb) · [C#](GameTheory-15f-CoalitionGauche2024-CSharp.ipynb) | Construire la fonction caractéristique d’une coalition et comparer les hypothèses du modèle aux résultats électoraux publiés. | Python, C# | Licence |

15c, 15e et 15g ont rejoint la [sous-série Coalitions](Coalitions/README.md), où ils sont les carnets 07, 01 et 02 : le core et le nucleole par LP, le pouvoir coalitionnel borné SMT et les jeux d'assistance s'y lisent après GT-15.
15d a rejoint la [sous-série SocialChoice](SocialChoice/README.md) comme carnet SC-06b : la décomposition de Möbius sur le treillis des coalitions, volet Lean.

### Autour de 16 — mécanismes

| Lettre | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| 16c | [Extraction de revenu](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb) · [C#](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-CSharp.ipynb) · [Rust](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Rust.ipynb) | Le revenu sous contraintes d'incitation (DSIC) et de participation (IR) : ce que VCG laisse sur la table | Python · C# · Rust | Licence |
| 16b | [Conception automatique de mécanismes](GameTheory-16b-Automated-Mechanism-Design-Python.ipynb) · [C#](GameTheory-16b-Automated-Mechanism-Design-CSharp.ipynb) · [Rust](GameTheory-16b-Automated-Mechanism-Design-Rust.ipynb) | Synthétiser un mécanisme sous contraintes, puis vérifier ses propriétés | Python · C# · Rust | Recherche |
| 16d | [Joueurs LLM](GameTheory-16d-LLM-Players-Othman-Sandholm-Python.ipynb) | Pilote : des agents de langage hétérogènes joueurs d'un mécanisme d'Othman-Sandholm | Python | Recherche |
| 16e | [Populations Othman-Sandholm](GameTheory-16e-Populations-Othman-Sandholm-Python.ipynb) · [jumeau C#](GameTheory-16e-Populations-Othman-Sandholm-CSharp.ipynb) · [jumeau Rust](GameTheory-16e-Populations-Othman-Sandholm-Rust.ipynb) | Généralisation du pilote 16d : un échantillon de N paires (row, col) tirées d'une distribution sur les politiques, quatre populations scriptées, multi-seed, modèle nul | Python | Recherche |
| 16h | [Coopération LLM](GameTheory-16h-Cooperation-LLM-Python.ipynb) · [C#](GameTheory-16h-Cooperation-LLM-CSharp.ipynb) · [Rust](GameTheory-16h-Cooperation-LLM-Rust.ipynb) | Populations hétérogènes d'agents de langage au dilemme du prisonnier itéré : protocole multi-seed pré-enregistré (5 graines), politiques TFT scriptées, modèle nul uniforme, contrôle négatif `always_defect`, verdict H0/H1 par hétérogénéité (Vallinder–Hughes 2024, Payne–Alloui–Cros 2025) | Python / C# / Rust | Recherche |
| 16k | [Théorie des enchères](GameTheory-16k-Theorie-des-Encheres-Myerson-Python.ipynb) · [jumeau Rust](GameTheory-16k-Theorie-des-Encheres-Myerson-Rust.ipynb) | Le prix mesuré de l'information : vrais-facité de Vickrey, réserve optimale de Myerson, saut de revenu et équivalence de revenu | Python · Rust | Recherche |

**Parité de 16c — dimension paiement** : [Python](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-Python.ipynb) · [C#](GameTheory-16c-Extraction-de-Revenu-DSIC-IR-CSharp.ipynb). Énumération native des 4 096 mécanismes et comparaison des contraintes locales explicites, sans solveur externe.

16d a rejoint la [sous-série Coalitions](Coalitions/README.md) (carnet 03) : l'échange de reins est un mécanisme d'appariement — de la famille de Kuhn-Munkres, carnets 04 et 05 — et non un mécanisme de révélation.

16m a rejoint la [sous-série SocialChoice](SocialChoice/README.md) (carnet ChoixSocial-13) : l'acceptation différée **avec quotas** de Gale-Shapley est de la famille de l'appariement stable (carnet ChoixSocial-02), c'est la sous-série qui en porte le capstone 21 qui l'accueille.

16i a rejoint la [sous-série SocialChoice](SocialChoice/README.md) (carnet ChoixSocial-14) : la manipulation stratégique de l'appariement stable est de la famille de l'appariement (carnet ChoixSocial-02) — l'appariement stable y est enseigné avant la question du mensonge.

**Parité de 16k — enchères** : [Python](GameTheory-16k-Theorie-des-Encheres-Myerson-Python.ipynb) · [C#](GameTheory-16k-Theorie-des-Encheres-Myerson-CSharp.ipynb). Les simulations NumPy et BCL .NET conservent les mêmes budgets ; leurs générateurs pseudo-aléatoires et trajectoires diffèrent.

L'agrégation des préférences (Arrow, vote, manipulation) se poursuit dans la [sous-série SocialChoice](#sous-série-socialchoice).

#### Parité du carnet de screening 16j

[Screening et loyer d’information — Python](GameTheory-16j-Screening-Loyer-Information-Python.ipynb) · [C#](GameTheory-16j-Screening-Loyer-Information-CSharp.ipynb) · [Rust](GameTheory-16j-Screening-Loyer-Information-Rust.ipynb) : mêmes contrats et décomposition numérique, NumPy et BCL .NET respectivement.

17b à 17g ont rejoint la [sous-série MultiAgentRL](MultiAgentRL/README.md) (carnets 01 à 06) : l'information asymétrique (01 à 05) et le self-play sur PettingZoo (06) prolongent le capstone 17, chacun dans le dossier qui porte son propre parcours — voir [Sous-série MultiAgentRL](#sous-série-multiagentrl).

### Escalier Dynamics — biens publics et dilemmes N-personnes

Palier extrait de la série 3 (accretion `03e-Plan-de-deformation` d'avant la renumérotation) : la table périodique de Robinson-Goforth reste l'épigraphe, mais le passage à N agents et à des fonctions de bénéfice non-linéaires constitue un objet mathématique distinct — il ne varie plus la géométrie de l'espace des jeux 2×2, il en sort.

| Carnet | Notebook | Ce qu'il ajoute | Noyau | Public |
|--------|----------|-----------------|-------|--------|
| Dynamics-09 | [Biens publics non-linéaires](Dynamics/Dynamics-09-Biens-Publics-N-Personnes-Python.ipynb) | Archetti-Scheuring 2012 (JTB 299 : 9-20) : sans assortiment, un équilibre polymorphe stable coexiste ; les 78 profils 2×2 de Rapoport-Guyer servent de carte d'entrée, le plan `(k, s)` de déformation porte la dynamique N-personnes. | Python | Licence |
| Dynamics-10 | [Le joueur LLM](Dynamics/Dynamics-10-Joueur-LLM-Python.ipynb) | Un modèle de langage placé dans la table périodique et confronté à ses transformations ordinales | Python | Licence |

### De l’information privée aux gains observés

Au [poker de Kuhn](GameTheory-13-ImperfectInfo-CFR-Python.ipynb), deux histoires de jeu que le joueur ne peut distinguer doivent conduire à la même distribution d’actions. C’est à l’échelle de cet ensemble d’information que CFR compare ce qu’une autre action aurait rapporté. La sortie Python affiche une utilité finale de **−0,0334** pour le premier joueur. Le calcul exact donne **−1/18**. La dernière itération est bruitée. Pour étudier la convergence, suivez la stratégie moyenne et ce qu’un adversaire pourrait encore gagner à s’y adapter.

Le jeu possède une valeur unique et une famille de stratégies d’équilibre. Dans les versions [C#](GameTheory-13-ImperfectInfo-CFR-CSharp.ipynb) et [Rust](GameTheory-13-ImperfectInfo-CFR-Rust.ipynb), commencez donc par identifier le joueur, le signe du gain et la stratégie évaluée avant de rapprocher deux fréquences de bluff.

Dans [Du marché au bilan](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb), c’est l’assuré qui connaît mieux son risque. Modifier la prime change les personnes qui souscrivent et donc le coût moyen des sinistres à venir. Comparez les versions [C#](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-CSharp.ipynb) et [Rust](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Rust.ipynb), puis reprenez [la valeur d’un examen en assurance](../Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb). À portefeuille fixé, le test améliore éventuellement une décision. Si les assurés peuvent choisir le contrat, la décision de participer change aussi le portefeuille.

## Parcours transverses

Quatre itinéraires qui traversent paliers et lettres pour un public précis.

**Formalisation Lean** (~4h) — pour qui vient de la série [SymbolicAI/Lean](../SymbolicAI/Lean/README.md). Familiarité avec Lean 4 supposée (tactiques de base, types inductifs) ; les notebooks Python correspondants donnent l'intuition sans être des prérequis.

1. **02b** : jeu 2×2, stratégies mixtes, Nash
2. **04b** : Brouwer et le cadre de l'existence de Nash
3. **05b** : von Neumann par Sion, sans `sorry`
4. **08b**, puis **08d** : jeux combinatoires, puis la bibliothèque canonique
5. **15b** : axiomes de Shapley, Core
6. **SocialChoice 01b** : Arrow, Sen, électeur médian
7. **02f** : lire une formalisation publiée — Apt et Zvesper, le théorème qui relie l'élimination itérée et la connaissance commune de la rationalité

**Applications** (~6h) — pour qui préfère les cas d'usage aux fondements.

1. **05** : programmation linéaire, dualité
2. **06** : émergence de la coopération
3. **13** : poker, minimisation du regret
4. **16** : enchères VCG, allocation, et le piège de la non-monotonie du revenu
5. **SocialChoice 03** : Condorcet, Borda, modèles électoraux

**Information asymétrique et assurance** (~4h30) — pour l'assurance, la banque ou la régulation : un agent en sait plus que l'autre (le client sur son risque, l'emprunteur sur sa solvabilité, le vendeur sur sa qualité).

1. **11** : types privés, croyances, équilibre bayésien
2. **12** : signaling, cheap talk
3. **16** : principe de révélation, contrat sous contrainte d'incitation
4. **MultiAgentRL 01** : Akerlof, Spence, Rothschild-Stiglitz, Wilson-Miyazaki
5. **MultiAgentRL 02** puis **MultiAgentRL 03** : les mêmes modèles certifiés dans le lake `asymmetric_information_lean`

**Informatique théorique** (~5h) — pour l'algorithmique et la complexité.

1. **02** : matrices de gains, dominance
2. **04** : Lemke-Howson, PPAD-complétude
3. **08** : Sprague-Grundy, nimbers
4. **13** : regret contrefactuel, convergence
5. **SocialChoice 04** : théorèmes encodés en SAT, preuves d'insatisfiabilité

## Sous-série SocialChoice

Le dossier [SocialChoice/](SocialChoice/README.md) traite l'agrégation des préférences : Arrow, Sen, méthodes de vote, encodage SAT/Z3, manipulation, comités. Son README porte son propre parcours et ses propres approfondissements.

Depuis le parcours principal, on y entre après le palier 16 : le [capstone 16l](GameTheory-16l-Capstone-Choix-Social-Python.ipynb) présente la sous-série depuis la série mère — témoins d'Arrow et cycle de Condorcet par le code, appariement stable de Gale-Shapley vérifié, lecture mesurée du lake. Ses formalisations vivent pour l'instant dans le lake autonome `SocialChoice/social_choice_core_lean` (descendu au sein de la sous-série, #24183 T3) et le lake de référence `SocialChoice/social_choice_lean_peters` (descendu au sein de la sous-série, #4362).

| # | Notebook | Ce qu'on y apprend | Noyau | Public |
|---|----------|--------------------|-------|--------|
| 01 | Théorème d'Arrow — [Python](SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-Python.ipynb) · [C#](SocialChoice/ChoixSocial-01-Arrow-Impossibility-Theorem-CSharp.ipynb) | L'impossibilité d'Arrow, par la preuve et par la simulation | Python · C# | Licence |
| 03 | Méthodes de vote — [Python](SocialChoice/ChoixSocial-03-Voting-Methods-Python.ipynb) · [C#](SocialChoice/ChoixSocial-03-Voting-Methods-CSharp.ipynb) | Condorcet, Borda, Copeland, modèle de Downs, paradoxes électoraux | Python · C# | Découverte |
| 04 | Agrégation par SAT et Z3 — [Python (WSL)](SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-Python.ipynb) · [C#](SocialChoice/ChoixSocial-04-Computational-Aggregation-SAT-Z3-CSharp.ipynb) | Arrow encodé en SAT, preuve d'insatisfiabilité, relaxations | Python · C# | Licence |
| 05 | [Gibbard-Satterthwaite](SocialChoice/ChoixSocial-05-Gibbard-Satterthwaite-Python.ipynb) | La manipulation comme témoin : la manipulabilité exhibée par le code, pas postulée | Python | Licence |
| 06 | [Möbius, pouvoir et manipulation](SocialChoice/ChoixSocial-06-Mobius-Aggregation-Pouvoir-Manipulation-Python.ipynb) | Dividendes de Harsanyi, poids contre pouvoir, manipulation pondérée | Python | Recherche |
| 07 | [Comités et Core](SocialChoice/ChoixSocial-07-Committees-Core-Python.ipynb) | Élections de comité par approbation : core, quotas, certificats de paiement | Python | Recherche |

L'approfondissement [01b — choix social formel en Lean](SocialChoice/ChoixSocial-01b-Lean-SocialChoice-Formal-Lean.ipynb) (Arrow, Sen, électeur médian, visite du lake de référence de D. Peters, niveau Recherche) creuse le palier 01 ; il ne fait pas avancer le parcours.

## Sous-série Coalitions

Le dossier [Coalitions/](Coalitions/README.md) traite la valeur d'un groupe : pouvoir d'une
coalition dans un vote, assistance entre un humain et un agent, appariement d'agents sur un
marché sans prix. Son README porte son propre parcours et son ordre de lecture.

Depuis le parcours principal, on y entre par le [capstone 15g](GameTheory-15g-Capstone-Coalitions-Python.ipynb),
qui présente la sous-série depuis la série mère — l'échelle des garanties du pouvoir calculé à la
preuve formelle. Les deux paliers dont elle dépend restent [GT-15](GameTheory-15-CooperativeGames-Python.ipynb)
pour la valeur de Shapley et le Core, [GT-16](GameTheory-16-MechanismDesign-Python.ipynb) pour
le vocabulaire des mécanismes. L'organe Python de la famille reste
[`cooperative_games/`](cooperative_games/) à la racine ; les carnets l'invoquent, et le carnet 05
change de substrat en lisant le lake [`assignment_lean/`](assignment_lean/).

| # | Notebook | Noyau | Public |
|---|----------|-------|--------|
| 01 | [Pouvoir coalitionnel et SMT](Coalitions/Coalitions-01-Pouvoir-Coalitionnel-SMT-Python.ipynb) | Python | Recherche |
| 02 | [Assistance Games (résultat 2026)](Coalitions/Coalitions-02-Assistance-Games-Python.ipynb) · [C#](Coalitions/Coalitions-02-Assistance-Games-CSharp.ipynb) | Python · C# | Recherche |
| 03 | [Échange de reins](Coalitions/Coalitions-03-Echange-de-Reins-Lean-Python.ipynb) | Python | Licence |
| 04 | [Affectation de Kuhn-Munkres — Python](Coalitions/Coalitions-04-Munkres-Affectation-Python.ipynb) · [C#](Coalitions/Coalitions-04-Munkres-Affectation-CSharp.ipynb) | Python · C# | Licence |
| 05 | [Affectation en Lean](Coalitions/Coalitions-05-Lean-Affectation-Lean.ipynb) | Lean | Recherche |
| 07 | [Core et nucleole par LP](Coalitions/Coalitions-07-Core-LP-Nucleole-Python.ipynb) · [C#](Coalitions/Coalitions-07-Core-LP-Nucleole-CSharp.ipynb) | Python · C# | Recherche |

## Sous-série MultiAgentRL

Le dossier [MultiAgentRL/](MultiAgentRL/README.md) prolonge le capstone 17 sur deux arcs : l'information asymétrique — les modèles fondateurs (Akerlof, Spence, Rothschild–Stiglitz, Wilson–Miyazaki), leurs certificats Lean, la persuasion bayésienne, puis la lecture du marché comme bilan d'espérances — et le self-play ramené au framework PettingZoo. Son README porte son propre parcours et ses prérequis.

Depuis le parcours principal, on y entre par le [palier 17](GameTheory-17-MultiAgent-RL-Python.ipynb). L'arc information asymétrique (01 à 05) demande, en plus du 17, le palier 11 (types privés) ; l'arc self-play (06) ne demande que le capstone 17.

| # | Notebook | Ce qu'on y apprend | Noyau | Public |
|---|----------|--------------------|-------|--------|
| 01 | [Information asymétrique](MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb) | Les modèles fondateurs : Akerlof (marché des citrons), Spence (signal coûteux), Rothschild-Stiglitz (screening), Wilson-Miyazaki | Python | Licence |
| 02 | [Certificat d'Akerlof en Lean](MultiAgentRL/MultiAgentRL-02-Lean-Lemons-Certificat-Lean.ipynb) | Le certificat du lake `asymmetric_information_lean` exécuté : seuil de pooling exact, monotonie, spirale de prix | Lean | Recherche |
| 03 | [Screening et signaling en Lean](MultiAgentRL/MultiAgentRL-03-Lean-Screening-Signaling-Lean.ipynb) | Les autres modules du même lake : non-existence de Rothschild-Stiglitz, intervalle séparateur de Spence et minimalité de Riley, Wilson-Miyazaki, pont bayésien | Lean | Recherche |
| 04 | [Persuasion bayésienne](MultiAgentRL/MultiAgentRL-04-Bayesian-Persuasion-Python.ipynb) · [C#](MultiAgentRL/MultiAgentRL-04-Bayesian-Persuasion-CSharp.ipynb) | La concavification évaluée par deux méthodes indépendantes (programme linéaire et enveloppe concave) dont l'accord est vérifié, avec un contrôle négatif | Python · C# | Recherche |
| 05 | [Du marché au bilan](MultiAgentRL/MultiAgentRL-05-Market-to-Balance-Sheet-Python.ipynb) | L'équilibre de marché lu comme un bilan d'espérances : le pont vers la théorie de la décision | Python | Licence |
| 06 | [Self-play vers PettingZoo](MultiAgentRL/MultiAgentRL-06-SelfPlay-Tabulaire-vers-PettingZoo-Python.ipynb) | Le self-play tabulaire du dilemme du prisonnier (convergence vers Nash (D,D), falsifiable) porté sur PettingZoo (`ParallelEnv`), l'organe multi-agent de la série RL (#27119) | Python | Recherche |

**05 est le capstone de l'arc information asymétrique** : il relit l'équilibre de marché comme un bilan d'espérances et ouvre sur la théorie de la décision. **06** prolonge, lui, l'arc self-play du capstone 17.

## Escaliers

Les extensions autonomes de la série vivent dans des **escaliers** : des sous-dossiers à parcours propre, dont le README porte l'ordre de lecture, les anciennes lettres et les compagnons formels. On y entre par les paliers du parcours principal, jamais à leur place.

| Escalier | Vocation | Porte |
|---|---|---|
| [SocialChoice/](SocialChoice/README.md) | L'agrégation des préférences : Arrow, vote, appariement | [capstone 16l](GameTheory-16l-Capstone-Choix-Social-Python.ipynb), depuis la série mère |
| [Dynamics/](Dynamics/README.md) | De la répétition aux institutions | [GT-06](GameTheory-06-EvolutionTrust-Python.ipynb) ; [capstone 06l](GameTheory-06l-Capstone-Dynamics-Python.ipynb), depuis la série mère |
| [Coalitions/](Coalitions/README.md) | La valeur d'un groupe | [capstone 15g](GameTheory-15g-Capstone-Coalitions-Python.ipynb), depuis la série mère |
| [Metajeux/](Metajeux/README.md) | Modifier l'espace des jeux plutôt qu'y jouer — composer, abstraire, témoigner | après le parcours principal, voisin d'amont [GT-17](GameTheory-17-MultiAgent-RL-Python.ipynb) |
| [MultiAgentRL/](MultiAgentRL/README.md) | Information asymétrique et self-play multi-agent | [GT-17](GameTheory-17-MultiAgent-RL-Python.ipynb), depuis la série mère |

Le dossier [Metajeux/](Metajeux/README.md) descend des extensions 18-20c de la racine (tranche T6 de la restructuration #20316) : open games et lentilles (ex-18), casser la composition (ex-18b), abstraction à dette (ex-19), chemin minimal Robinson-Goforth (ex-20), témoins d'impossibilité (ex-20b) et chemin minimal 3×2 (ex-20c) y forment les marches `Metajeux-01` à `Metajeux-06` ; la marche 03 consomme le lake `Abstraction`. Le co-design bilevel (ex-`19b`) les rejoint comme [`Metajeux-03b`](Metajeux/Metajeux-03b-Bilevel-PPO-Python.ipynb), extension de la marche 03 : sa cellule 0 le place entre l'abstraction à dette et le chemin minimal, et son numéro nu mentait sur ce rang (décision du coordinateur c.6901721968).

**Descentes vers d'autres séries** : des extensions nées ici ont rejoint leur série d'organe — [ReglesDeDecision-01b](../Probas/DecisionTheory/ReglesDeDecision-01b-Theories-Decision-Predicteur-Python.ipynb) (ex-04f, théories de la décision, série Probas), [SC-06b](SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb) (ex-15d, décomposition de Möbius, sous-série SocialChoice) et [GOL-08 / GOL-09](../SciencesCalcul/Informatique/Automata/README.md) (ex-20d/20e, sous-série GOL de la série Lean, réorg #20204).

### Extensions restées en racine

Leur numéro nu reste un héritage de leur livraison, pas une étape du parcours. Leur gradation passe désormais par les blocs « Prérequis » et les liens de navigation — sans permutation ni renommage de fichiers (décision du coordinateur, #15615) ; les tranches posent ces blocs carnet par carnet (18c et 11f par cette passe).

| # | Notebook | Ce qu'on y apprend | Noyau | Public |
|---|----------|--------------------|-------|--------|
| 22 | [Jeux stochastiques](GameTheory-22-Jeux-Stochastiques-Shapley-Python.ipynb) · [C#](GameTheory-22-Jeux-Stochastiques-Shapley-CSharp.ipynb) · [Rust](GameTheory-22-Jeux-Stochastiques-Shapley-Rust.ipynb) | La valeur d'un jeu à états, calculée par itération de valeur (théorème de Shapley, 1953) : l'écart entre valeur statique et valeur dynamique vaut 2γ sans mesurer à lui seul un gain de planification, et l'adversaire qui conteste la transition l'annule (ex-26, renum #14944) | Python · C# · Rust | Recherche |
| 23 | [Failles légales](GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb) | Les règles fiscales comme jeu formel (distillation de l'article Lexifina, 11/2026) : un BFS borné retrouve le backdoor Roth sans qu'on le lui décrive, et le compagnon Lean `LegalLoophole/Toy` du lake de la série prouve le plafond à toute profondeur et l'optimalité du témoin sans taxe — chaque coup du plan est légal, la faille est dans les règles (#25686) | Python | Recherche |
| 06i | [Ensembles limites](GameTheory-06i-Ensembles-Limites-Poincare-Bendixson-Python.ipynb) · [jumeau C#](GameTheory-06i-Ensembles-Limites-Poincare-Bendixson-CSharp.ipynb) · [jumeau Rust](GameTheory-06i-Ensembles-Limites-Poincare-Bendixson-Rust.ipynb) | Poincaré-Bendixson en dimension 2 : point fixe, orbite périodique ou cycle hétérocline, classés mécaniquement, et l'échec du théorème au-delà du plan | Python · C# · Rust | Recherche |
| 18c | [Banc humour](GameTheory-18c-Humour-Banc-Python.ipynb) | Banc de calibration (forme partagée contre stimulus, matrice de confusion) puis passage à l'échelle consolidé : corpus Argumentum 120 instances, comparaison LLM, circularité, paires minimales (#14032) | Python | Recherche |

## Installation

Le noyau de chaque notebook figure dans la colonne **Noyau** des tables et dans ses métadonnées.

### Python natif (la plupart des notebooks)

```bash
pip install -r MyIA.AI.Notebooks/GameTheory/requirements.txt
# open_spiel échoue sous Windows : c'est attendu, seuls les notebooks marqués WSL en ont besoin
```

### Python sous WSL (OpenSpiel : notebooks 13 et 17)

OpenSpiel ne compile pas nativement sous Windows. Les notebooks marqués **WSL** utilisent le kernel `Python (GameTheory WSL + OpenSpiel)` :

```bash
# 1. Dans WSL Ubuntu
cd /mnt/d/CoursIA/MyIA.AI.Notebooks/GameTheory/scripts
bash setup_wsl_openspiel.sh
```

```powershell
# 2. Côté Windows (PowerShell)
cd D:\CoursIA\MyIA.AI.Notebooks\GameTheory\scripts
.\setup_wsl_kernel.ps1
```

### Lean 4 (notebooks marqués Lean)

Les notebooks marqués **Lean** utilisent le kernel `Lean 4 (WSL)` :

```bash
# 1. Dans WSL Ubuntu
cd /mnt/d/CoursIA/MyIA.AI.Notebooks/GameTheory/scripts
bash setup_wsl_lean4.sh    # installe elan, Lean 4, le REPL et lean4_jupyter
```

```powershell
# 2. Côté Windows (PowerShell)
cd D:\CoursIA\MyIA.AI.Notebooks\GameTheory\scripts
.\setup_lean4_kernel.ps1   # enregistre le kernel lean4-wsl
```

### C# (jumeaux .NET)

Les jumeaux C# s'exécutent avec .NET Interactive (.NET 9) :

```bash
dotnet tool install --global Microsoft.dotnet-interactive --version 1.0.712001
dotnet interactive jupyter install
```

#### Parité des jeux stochastiques (22)

Le carnet [GameTheory-22 en Python](GameTheory-22-Jeux-Stochastiques-Shapley-Python.ipynb) possède un [jumeau C#](GameTheory-22-Jeux-Stochastiques-Shapley-CSharp.ipynb) et un [jumeau Rust](GameTheory-22-Jeux-Stochastiques-Shapley-Rust.ipynb). Les expériences à deux états gardent les mêmes gains, transitions et budgets : l’écart entre valeur statique et valeur dynamique vaut analytiquement 2γ à l’état 0 du modèle, et zéro à l’état absorbant ; évalués sur la même partie, les deux départages du joueur myope obtiennent 2 (il reste) et 3,8 (il saute). NumPy/Matplotlib deviennent des tableaux BCL et un SVG statique ; les exercices C# ajoutent des contrôles sur les appels et traces réellement observés. Les valeurs itérées restent des approximations numériques.

Le portage Rust garde la même instance, les mêmes formules et les mêmes index de cellules, ce qui rend la comparaison cellule à cellule possible. Deux crates suffisent — `ndarray` pour les tableaux `G` et `P`, `plotters` pour la figure SVG ; le noyau `rust` (evcxr) ne conservant pas les fonctions d’une cellule à l’autre, chaque cellule de code redéfinit les helpers qu’elle consomme (`valeur_statique_mat`, `operateur_bellman`, `valeur_iteration`).

### Vérification et configuration

```bash
jupyter kernelspec list
# doit montrer python3, et selon vos besoins gametheory-wsl, lean4-wsl, .net-csharp
```

Détails et dépannage : [install_wsl_kernel.md](install_wsl_kernel.md). Les clés d'API sont optionnelles (`cp .env.example .env`, puis compléter).

### Premier lancement

```bash
pip install -r MyIA.AI.Notebooks/GameTheory/requirements.txt
jupyter notebook MyIA.AI.Notebooks/GameTheory/GameTheory-01-Setup-Python.ipynb
# puis GameTheory-02-NormalForm-Python, et la suite du parcours principal
```

## FAQ et dépannage

### J'ai un Windows, puis-je suivre toute la série ?

Oui. Tout le Python tourne nativement sous Windows (Nashpy, NumPy, SciPy, Matplotlib, Z3), sauf les notebooks marqués WSL, qui demandent OpenSpiel. Les notebooks Lean demandent aussi WSL, pour le kernel `lean4-wsl`. Les scripts d'installation sont dans `scripts/` (voir [Installation](#installation)).

### Quel est le prérequis mathématique minimum ?

Algèbre linéaire de base (produit matrice-vecteur) et probabilités (espérance, loi uniforme). Les concepts de théorie des jeux sont introduits depuis zéro.

### Faut-il faire les notebooks Lean ?

Non. Ce sont des approfondissements, jamais des prérequis du parcours principal. Ils s'adressent à qui veut comprendre ce que « prouver » veut dire dans un assistant de preuve. Si vous n'avez jamais touché à Lean, commencez par la série [SymbolicAI/Lean](../SymbolicAI/Lean/README.md).

### Quelle différence entre Nash pur et Nash mixte ?

Un équilibre **pur** est un choix déterministe : chaque joueur choisit une seule stratégie. Un équilibre **mixte** autorise les probabilités : chaque joueur randomise entre plusieurs stratégies. Le notebook 04 couvre les deux et montre que tout jeu fini a au moins un équilibre mixte (Nash, 1951).

### Je suis bloqué sur un exercice Lean

Vérifiez d'abord votre environnement avec [Lean-01-Setup-Lean-Python](../SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb). La référence est [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/). Les exercices de cette série n'exigent que les tactiques introduites dans les notebooks, pas une connaissance détaillée de Mathlib.

### open_spiel échoue à l'installation sous Windows

C'est attendu : seuls les notebooks 13 et 17 en ont besoin. Pour tous les autres, installez les dépendances de `requirements.txt` ; le sous-ensemble minimal courant est :

```bash
pip install nashpy z3-solver matplotlib numpy
```

### Le kernel lean4-wsl ne démarre pas

Le premier démarrage via WSL peut prendre de 30 à 60 secondes. Si le kernel échoue :

1. Vérifiez que WSL répond : `wsl -d Ubuntu -- echo OK`
2. Vérifiez le wrapper : `wsl -d Ubuntu -- test -f ~/.lean4-kernel-wrapper.py && echo OK`
3. Relancez le kernel. Si l'échec persiste, voir [wsl-kernels.md](../../.claude/rules/wsl-kernels.md).

### Nashpy retourne plusieurs équilibres

C'est normal : un jeu peut avoir plusieurs équilibres, purs ou mixtes, et Nashpy les retourne tous. Le notebook 04 explique comment les interpréter et les départager.

### Les calculs d'équilibres sont lents

La complexité croît vite avec le nombre de stratégies. Pour les petits jeux, `nashpy` avec `method="support-enumeration"` suffit ; pour les grands, le notebook 13 approche l'équilibre par itération (CFR). Vérifiez aussi que les lignes et les colonnes de la matrice de gains ne sont pas inversées.

### Z3 retourne UNSAT trop vite

Si l'encodage SAT d'Arrow (SocialChoice 04) semble trivial, vérifiez le nombre de votants et d'alternatives : l'impossibilité apparaît à partir de 3 alternatives et 2 votants. En dessous, le solveur trouve une règle satisfaisante.

### Un lake Lean ne se construit pas

Chaque lake du dossier est un projet Lake indépendant, avec sa propre toolchain (`lean-toolchain`). Pour construire le module SocialChoice, allez dans son lake — `SocialChoice/social_choice_core_lean/` depuis la descente T3 de #24183, le site d'un lake suivant ses carnets consommateurs :

```bash
cd MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_core_lean
lake build SocialChoice
```

Vérifiez que `lean --version` correspond à la toolchain du lake ; si les dépendances échouent, lancez `lake exe cache get` puis `lake build`. Les lakes actifs sont listés dans [Formalisations Lean](#formalisations-lean).

## Après la série

- **Approfondir la formalisation** : la série [SymbolicAI/Lean](../SymbolicAI/Lean/README.md) prolonge les approfondissements Lean. Elle développe les compétences de preuve (tactiques, types inductifs, Mathlib) qui sous-tendent `Arrow.lean`, `Shapley.lean` et les preuves d'existence d'équilibres.
- **Apprendre plutôt que calculer** : la série [RL](../ML/ApprentissageParRenforcement/README.md) reprend la théorie des jeux sous l'angle de l'apprentissage, où les stratégies d'équilibre ne sont plus calculées mais apprises par interaction. La série [Search](../Search/README.md) partage les arbres de jeu, le minimax et l'induction arrière.
- **Concevoir des règles** : la [sous-série SocialChoice](SocialChoice/README.md) et le palier 16 ouvrent sur la conception de mécanismes, c'est-à-dire concevoir des règles qui poussent des agents égoïstes vers un résultat collectivement souhaitable. La série [SmartContracts](../SymbolicAI/SmartContracts/README.md) prolonge ces mécanismes en gouvernance on-chain.
- **Une tension à méditer** : reprenez le notebook 06 et le tournoi d'Axelrod, où la coopération *émerge* de l'égoïsme ; puis confrontez-le au théorème d'Arrow, qui montre que certaines agrégations parfaites sont *impossibles*. L'émergence optimiste face à l'impossibilité démontrée : c'est la tension vivante de la série.

La théorie des jeux déplace la question de la décision : non plus « quelle est la meilleure action ? », mais **« quelle est la meilleure action, sachant que les autres, aussi rationnels que moi, raisonnent de même ? »**. La série donne le formalisme (formes normale et extensive, Nash, SPE, minimax, Shapley), la double validation (simulation numérique et preuve formelle) et le sens des applications (enchères, appariement, poker, vote).

## Pour aller plus loin

Cette partie réunit la matière de niveau **Recherche** : notes techniques sur des résultats précis du parcours, formalisations Lean, liens avec les autres séries, organisation du dossier.

### Activités associées

Les activités [Bataille des Sexes](../GenAI/activites/Activites-Vulgarisation.md#9-théorie-des-jeux--bataille-des-sexes), [Évolution de la confiance](../GenAI/activites/Activites-Vulgarisation.md#10-évolution-de-la-confiance) et [Scrutin de Condorcet](../GenAI/activites/Activites-Vulgarisation.md#11-théorie-du-choix-social--le-scrutin-de-condorcet-et-lélection-présidentielle-française) exercent en jeu d'équipe les équilibres, jeux répétés et choix social enseignés ici.

### Processus de Moran : la population finie (palier 06)

Le round-robin déterministe du notebook 06 donne une hiérarchie stable où TitForTwoTats en tête (522,62 sans bruit, 443,69 sous 5 % de bruit) devance TitForTat et Grudger. La **dynamique de Moran** (librairie [`axelrod`](https://github.com/Axelrod-Python/Axelrod), Knight et al., *JORS* 2016) modélise un autre régime : une population **finie** où chaque étape copie un joueur proportionnellement à son fitness puis en élimine un uniformément au hasard. Le §7bis du notebook exécute cette dynamique sur 25 graines :

| Stratégie | Fixations sur 25 graines |
|---|---|
| **Defector** | **7/25 (28 %)** |
| **Grudger** | 6/25 (24 %) |
| Win-Stay Lose-Shift | 4/25 (16 %) |
| Random (p = 0,5) | 3/25 (12 %) |
| **Tit For Tat** | **3/25 (12 %)** |
| Cooperator | 2/25 (8 %) |

TitForTat, dominant au tableau du round-robin, ne se fixe que dans 12 % des trajectoires. Le processus de Moran est **stochastique** : la **dérive** peut fixer une stratégie sous-optimale par simple fluctuation d'échantillonnage, indépendamment de son fitness. C'est la distinction canonique entre dynamique du réplicateur **en champ moyen, déterministe** (§5) et processus de Moran **fini, stochastique** (§7bis).

1. **Population finie n'est pas champ moyen.** Quand $N \to \infty$, le processus de Moran converge vers la dynamique du réplicateur ; à $N$ fini, le bruit d'échantillonnage domine dès que $|f_A - f_B| \lesssim 1/N$.
2. **Lire la sortie, pas l'intuition.** Ce que le tableau du round-robin annonce, la trajectoire stochastique le dément.
3. **Lecture écologique.** Le processus de Moran est l'outil de référence de la théorie évolutionnaire des jeux (Nowak, *Evolutionary Dynamics*, 2006).

### Point fixe discriminant : pourquoi `regret = 0` définit l'équilibre (approfondissement 04c)

La carte `perturbed_br` du notebook 04c illustre le point fixe de Brouwer sur Matching Pennies : un point fixe de `perturbed_br` est un profil où le vecteur de **regret** est nul. Tester cette propriété **seulement** à l'équilibre `(0.5, 0.5)` serait tautologique : le regret y est nul par définition, la perturbation ne fait rien, et « `(0.5, 0.5)` est point fixe » est vrai par construction.

Le notebook lève la tautologie par un contraste à deux points de départ :

| Départ | Vecteur de regret | `perturbed_br` renvoie | Point fixe ? |
|---|---|---|---|
| `(0.8, 0.2)` (non équilibre) | `[0.24, 0]` | `[0.8047, 0.1953]` ≠ départ | **Non** : la carte déplace le point |
| `(0.5, 0.5)` (équilibre de Nash) | `[0, 0]` | `(0.5, 0.5)` = départ | **Oui** |

1. **Regret nul équivaut à point fixe** (apprentissage sans regret, Hart et Mas-Colell 2000) : appliqué à `perturbed_br`, Brouwer n'a rien de magique, c'est le critère qui définit la convergence vers Nash.
2. **Anti-tautologie.** Tout test de point fixe, d'optimalité ou de convergence exige au moins un point de départ non équilibré, qui doit être déplacé.
3. **Lien avec le 04b.** Le notebook Lean 04b pose le cadre formel de l'existence (simplexe, convexité, point fixe) ; le 04c l'illustre numériquement. Preuve et simulation se complètent sans se substituer.

### Formalisations Lean

La série aligne simulation numérique et preuve formelle : les notebooks motivent (Lemke-Howson, Axelrod, Gale-Shapley), les lakes prouvent. L'inventaire complet (toolchains, statut de build, `sorry` résiduels) est tenu dans [LEAN_INVENTORY.md](LEAN_INVENTORY.md). La table ci-dessous donne, pour chaque lake, ce qu'il prouve, les carnets qui l'enseignent ou le consomment, et **la raison de sa séparation** : depuis la doctrine R1-R4 de [#4362](https://github.com/jsboige/CoursIA/issues/4362), un lake ne se fusionne plus pour gagner du disque ni des jobs de CI, il se sépare pour une raison qu'on peut lire. La colonne « Carnets » est régénérée par [`scripts/lean/lean_gametheory_lakes.py`](../../scripts/lean/lean_gametheory_lakes.py) : il y inscrit les carnets dont une cellule de code importe le lake ou le nomme, commentaires compris (avec son module pour un lake découpé) ; pour un carnet à kernel Lean, une mention en prose compte aussi. Il conserve un renvoi en prose déjà inscrit tant que le carnet cite encore le lake, et ajoute la ligne d'un lake encore absent. Les trois autres colonnes sont rédigées à la main.

| Lake | Ce qu'il prouve | Carnets | Pourquoi il est séparé |
|------|-----------------|---------|------------------------|
| `SocialChoice/social_choice_core_lean` (module SocialChoice) | Impossibilité d'Arrow, caractérisation de Sen | 16b, 16d, 16l, Dynamics 02, SocialChoice 01b | **R1** — le site suit les carnets : son consommateur est la sous-série `SocialChoice/`, où il a descendu (T3 de #24183, 2026-11-08) |
| `game_theory_lean` (module CooperativeGames) | Bondareva-Shapley sans `sorry` (#3954), Core non vide sous équilibrage | 15, 15b, Coalitions 03, Dynamics 02, SocialChoice 06b | Mathlib (`Finset`, cône dual) ; tous ses carnets vivent à la racine de la série, aucune sous-série ne le réclame |
| `game_theory_lean` (module StableMarriage) | Gale-Shapley : existence et optimalité côté proposant | 15b, SocialChoice 02 | Mathlib ; consommé depuis la racine **et** depuis `SocialChoice/02`, aucun site unique ne s'impose |
| `Dynamics/dynamics_lean` (module RepeatedGames) | Grim trigger certifié sans `sorry` (#4880) ; le Folk Theorem complet reste ouvert (`Folk.lean`) | 06l, Dynamics 02 | couplage d'import : `ProgramGames` importe `RepeatedGames.Stage`, les deux modules restent dans le même lake |
| `Dynamics/dynamics_lean` (module ProgramGames) | Équilibre en programmes bornés (L1), puis FairBot par le théorème de Löb (L2) | 06l, Dynamics 04b, 05 | même couplage d'import vers `RepeatedGames.Stage` |
| `game_theory_lean` (module Swaps) | Certificat du plus court chemin de swaps | 03b | sans Mathlib (calcul fini) : `lake build Swaps` ne compile aucune dépendance |
| `game_theory_lean` (module Abstraction) | Contre-exemple certifié au « raffiner ne peut qu'améliorer » : la dette retransportée augmente | 03e, Metajeux 03 | sans Mathlib ; Metajeux 03 l'importe et fait élaborer `raffinement_aggrave_la_dette` par le compilateur, 03e en lit la source et la mire en Python — le module n'est plus orphelin (#20380, clos) |
| `game_theory_lean` (module StackelbergBilevel) | Forme close du duopole de Stackelberg et best-response du suiveur, adossés aux valeurs pytest | — | dernière cohorte `lean_lib` du package, Mathlib ; aucun carnet ne le consomme encore — c'est le seul lake de la carte qu'aucun carnet n'enseigne ; le package l'importe (`GameTheory.lean:25`) et le declare en `lean_lib`, mais rien ne l'execute |
| `game_theory_lean` (module LegalLoophole) | Règles fiscales jouet : `wealth_conservation`, plafond `roth_ceiling` à toute profondeur, témoin backdoor optimal sans taxe (`backdoor_exists`/`backdoor_optimal`) | 23 | sans Mathlib (zéro dépendance, compilable en secondes) ; 10ᵉ cohorte `lean_lib` du package, copie pédagogique déclarée du modèle CC0 lexifina/global-law (#25686) |
| `game_theory_lean` (module CongestionGames) | Borne 2 du prix de l'anarchie pour l'équilibre qui minimise le potentiel de Rosenthal, en congestion atomique linéaire (`cost_minPotential_le_two`), avec deux témoins décidés par `decide` (#24423) | 04h | Mathlib ; 9ᵉ cohorte `lean_lib` du package ; compagnon Lean de la série 04h sur le routage, dont le carnet Python mesure la version non atomique |
| `minimax_lean` | Théorème minimax de von Neumann, via Sion | 05b, 11b | tenu hors du hub par la clause anti-god-lake de #4365 ; Mathlib (Sion) |
| `lean_game_defs`, `lean_game_defs_ext` | Types de jeux partagés ; Vickrey sans `sorry` | 02b, 08b, 11b, MultiAgentRL 03, SocialChoice 01b | couche introductive sans Mathlib et extension de preuve auto-contenue, mesurées disjointes (T2 de #24183) |
| `conway_cgt_lean` | Visite de la théorie des jeux combinatoires de Conway (`vihdzp/combinatorial-games`) | 08d | toolchain divergente (`v4.33.0-rc1`) et amont vendorisé — INTRINSIC |
| `assignment_lean` | Dualité faible et optimalité à gap nul de Kuhn-Munkres (#12598) | 15g, Coalitions 04, 05 | né après la clôture de #4365 ; Mathlib |
| `asymmetric_information_lean` | Akerlof (seuil de pooling exact), Spence, Rothschild-Stiglitz, Wilson-Miyazaki | 02b, MultiAgentRL 01, 02, 03 | sans Mathlib ; consomme `lean_game_defs_ext` |
| `SocialChoice/social_choice_lean_peters` | Lake de référence externe (D. Peters, MIT) : Gibbard-Satterthwaite, Split Cycle et d'autres règles | SocialChoice 01b, 07 | toolchain divergente (`v4.32.1`) et amont externe — INTRINSIC (#7081) |

Les anciens lakes autonomes du choix social, des jeux coopératifs, du mariage stable et des jeux répétés ont été absorbés dans `game_theory_lean` (#4365) ; les jeux répétés et les jeux de programmes en sont ensuite sortis vers [`Dynamics/dynamics_lean`](Dynamics/dynamics_lean/README.md), à côté des carnets qui les consomment (#24183). `repeated_games_lean/` a été retirée du disque (coquille sans module, #4362) ; `social_choice_lean/` a été retirée du disque le 2026-12-14 (#24183, résidu T3) après consolidation de ses trois documents dans leurs cibles (README canonique, README peters, curriculum, instantané historique dans [LEAN_INVENTORY §3](LEAN_INVENTORY.md)). Au niveau du dépôt, voir le [hub SymbolicAI/Lean](../SymbolicAI/Lean/README.md) et la feuille de route Lean ([#4038](https://github.com/jsboige/CoursIA/issues/4038)).

### Liens avec les autres séries

| Cette série | Série liée | Pont |
|-------------|------------|------|
| Lakes Lean (Arrow, Sen, Shapley, Vickrey) | [SymbolicAI/Lean](../SymbolicAI/Lean/README.md) | Même toolchain WSL, Mathlib partagée |
| Apprentissage multi-agent (NFSP, PSRO) | [RL](../ML/ApprentissageParRenforcement/README.md) | Stratégies d'équilibre apprises par interaction plutôt que calculées |
| Arbres de jeu, induction arrière, minimax | [Search](../Search/README.md) | Même structure d'arbre, du minimax à MCTS |
| Mécanismes VCG, appariement de Gale-Shapley | [SymbolicAI/SmartContracts](../SymbolicAI/SmartContracts/README.md) | La conception de mécanismes se prolonge en gouvernance on-chain |
| Encodage SAT/Z3 d'Arrow | [SymbolicAI/SolveursSMT](../SymbolicAI/SolveursSMT/README.md) | Même solveur Z3 |

### Organisation du dossier

```
GameTheory/
├── GameTheory-*.ipynb             # parcours principal, approfondissements, extensions
├── SocialChoice/                  # sous-série Choix social (son propre README ; lakes social_choice_core_lean/ et social_choice_lean_peters/)
├── assets/readme/                 # figures du README et leur MANIFEST
├── game_theory_utils.py           # utilitaires partagés
├── limit_sets.py                  # détecteur d'ensembles limites (extension 22)
├── cooperative_games/             # Shapley, Core, valeur de groupe, exemples
├── trust_simulation/              # stratégies, tournoi d'Axelrod, visualisation
├── examples/                      # scripts autonomes (dilemme, CFR sur Kuhn, VCG, Stackelberg...)
├── tests/                         # tests unitaires des modules Python
├── scripts/                       # installation des kernels WSL (OpenSpiel, Lean)
├── game_theory_lean/              # lake multi-module (voir Formalisations Lean)
├── Dynamics/dynamics_lean/        # jeux répétés et jeux de programmes (voir Formalisations Lean)
├── minimax_lean/  assignment_lean/  asymmetric_information_lean/  conway_cgt_lean/
├── lean_game_defs/  lean_game_defs_ext/
├── LEAN_INVENTORY.md              # inventaire des lakes
├── install_wsl_kernel.md          # installation des kernels WSL
└── requirements.txt
```

Les tests unitaires des modules Python :

```bash
cd MyIA.AI.Notebooks/GameTheory
python -m pytest tests/ -v
python examples/prisoners_dilemma.py
```

Pour valider ou exécuter un notebook : `python scripts/notebook_tools/notebook_tools.py validate <chemin>` et `... execute <chemin>`, depuis la racine du dépôt.

### Comptes et maturité

Le bloc `CATALOG-STATUS` en tête de ce fichier fait foi pour le nombre de notebooks et leur maturité. Il est régénéré automatiquement sur `main` ; le [catalogue](../../COURSE_CATALOG.generated.md) donne le détail notebook par notebook.

## Engagement et retenue locale — jumeaux 09b

[Python](GameTheory-09b-Commitment-Stackelberg-Python.ipynb) · [C#](GameTheory-09b-Commitment-Stackelberg-CSharp.ipynb). Énumération et arbres BCL correspondent aux calculs standard du source : mêmes matrices, grilles de 21 probabilités et 9 cautions, horizon 10, trois exercices ouverts. Les égalités sont des correspondances de meilleures réponses ; la sélection du leader et celle de la promesse sont explicites. Le certificat de retenue lit les actions et sépare gain immédiat et cumulé. Aucun moteur externe ni figure requis par cette expérience tabulaire.

## Ressources

### Références académiques

| Référence | Couverture |
|-----------|------------|
| Osborne & Rubinstein, *A Course in Game Theory* (1994) | Manuel de référence, paliers 01 à 12 |
| Bonanno, *Game Theory* (2015, arXiv 1512.06808, CC BY-NC-ND 4.0) | Manuel pédagogique en complément, 165 exercices résolus (chiffre de l'éditeur) — couvre les jeux ordinaux et cardinalistes (ch. 1-6), les jeux bayésiens (ch. 13-15), et deux pans que les carnets citent sans leur consacrer de palier : connaissance commune et croyances (ch. 7-9), raffinements de l'équilibre — séquentiel faible, séquentiel, parfait bayésien (ch. 10-12). Ne couvre ni les jeux coopératifs (palier 15), ni les jeux répétés (palier 06), ni les jeux combinatoires (palier 08) |
| Osborne, *An Introduction to Game Theory* (2004) | Manuel alternatif |
| Russell & Norvig, *AIMA*, 4e éd., ch. 17-18 | Cadre général des jeux et des mécanismes |
| Nash, « Non-Cooperative Games » (1951) | Palier 04 |
| von Neumann, « Zur Theorie der Gesellschaftsspiele » (1928) | Palier 05 |
| Axelrod, *The Evolution of Cooperation* (1984) | Palier 06 |
| Conway, Berlekamp & Guy, *Winning Ways* (1982) | Palier 08 |
| Shapley, « A Value for n-Person Games » (1953) | Palier 15, `Shapley.lean` |
| Roth (dir.), *The Shapley Value* (1988) | Jeux coopératifs |
| Geanakoplos, « Three Brief Proofs of Arrow's Impossibility Theorem » (2005) | SocialChoice 01, `Arrow.lean` |
| Sen, *Collective Choice and Social Welfare* (1970) | SocialChoice 01b, `Sen.lean` |

### Mapping carnet ↔ manuel (BOOK_MAPPING)

Chaque carnet du parcours principal porte, dans sa cellule de références, l'ancrage chapitre vérifié sur les PDF du gisement ; le jumeau C# reprend l'ancre de son carnet Python. La table en donne la carte d'ensemble, et le carnet reste la source : c'est lui qui cite la page quand il la connaît.

Abréviations : **OR94** Osborne & Rubinstein, *A Course in Game Theory* (1994) · **LBS** Leyton-Brown & Shoham, *Essentials of Game Theory* (2008) · **SLB** Shoham & Leyton-Brown, *Multiagent Systems* (2009) · **Brandt et al.** *Handbook of Computational Social Choice* (2016).

| Palier | Carnet | Manuel et chapitre |
|--------|--------|--------------------|
| 01 | [Setup](GameTheory-01-Setup-Python.ipynb) | OR94 ch. 1 « Introduction » (§1.4 *Rational Behavior*) ; LBS ch. 1 « Games in Normal Form » |
| 02 | [NormalForm](GameTheory-02-NormalForm-Python.ipynb) | OR94 ch. 2 §2.1-2.2 et §2.4, ch. 3 §3.1 ; LBS ch. 1-3 ; SLB ch. 3-4 |
| 03 | [Topology2x2](GameTheory-03-Topology2x2-Python.ipynb) | OR94 ch. 2 §2.1-2.3 ; LBS ch. 1 §1.3 et ch. 2 |
| 04 | [NashEquilibrium](GameTheory-04-NashEquilibrium-Python.ipynb) | OR94 ch. 2 §2.1 (p. 11), §2.2, §2.4 et §2.5 ; LBS ch. 2 |
| 05 | [ZeroSum-Minimax](GameTheory-05-ZeroSum-Minimax-Python.ipynb) | OR94 ch. 2 §2.5 (p. 21-23) ; LBS §1.3.3 (p. 5) et ch. 3 §3.1 (p. 15) |
| 06 | [EvolutionTrust](GameTheory-06-EvolutionTrust-Python.ipynb) | OR94 §3.4 « Evolutionary Equilibrium » ; LBS §3.8 « Evolutionarily Stable Strategies » |
| 07 | [ExtensiveForm](GameTheory-07-ExtensiveForm-Python.ipynb) | OR94 ch. 6 « Extensive Games with Perfect Information » ; LBS ch. 4 |
| 08 | [CombinatorialGames](GameTheory-08-CombinatorialGames-Python.ipynb) | aucun chapitre : la théorie des jeux combinatoires n'est traitée par aucun des manuels archivés ; le carnet s'appuie sur ses références propres (Bouton 1902, Sprague 1935, Grundy 1939, Berlekamp-Conway-Guy 1982) |
| 09 | [BackwardInduction](GameTheory-09-BackwardInduction-Python.ipynb) | OR94 §6.1 ; LBS ch. 4 |
| 10 | [ForwardInduction-SPE](GameTheory-10-ForwardInduction-SPE-Python.ipynb) | OR94 §6.2 « Subgame Perfect Equilibrium », puis ch. 6 (pp. 110-114) ; LBS ch. 4 |
| 11 | [BayesianGames](GameTheory-11-BayesianGames-Python.ipynb) | OR94 §2.6 et ch. 12 §12.3 ; LBS ch. 7 (§7.1.3 *Epistemic Types*) ; SLB ch. 6 |
| 12 | [ReputationGames](GameTheory-12-ReputationGames-Python.ipynb) | OR94 ch. 12 « Sequential Equilibrium » §12.3.2 « Modeling Reputation » (p. 238-243), socle ch. 8 §8.5 « Trigger Strategies: Nash Folk Theorems » (p. 143) ; LBS ch. 6 « Repeated and Stochastic Games » (§6.1 p. 49, §6.2 p. 50, §6.3 p. 53) et ch. 7 ; SLB ch. 6 |
| 13 | [ImperfectInfo-CFR](GameTheory-13-ImperfectInfo-CFR-Python.ipynb) | OR94 ch. 11-12 ; SLB ch. 5 |
| 14 | [DifferentialGames](GameTheory-14-DifferentialGames-Python.ipynb) | aucun chapitre des trois manuels généraux (OR94, LBS, SLB) ; le gisement porte un rayon dédié dont deux cours couvrent le sujet : Bressan (2010) §4.1-4.2 (p. 25, 29), §5.2 (p. 39) et §6 (p. 41) ; Cardaliaguet (2010) ch. 3 §3.1.3 (p. 29). Œuvre fondatrice non déposée au gisement : Isaacs (1965) |
| 15 | [CooperativeGames](GameTheory-15-CooperativeGames-Python.ipynb) | OR94 ch. 13 « The Core » et ch. 14 ; Brandt et al. ch. 16 ; SLB ch. 12 |
| 16 | [MechanismDesign](GameTheory-16-MechanismDesign-Python.ipynb) | SLB ch. 10-11 ; Brandt et al. ch. 14 |
| 17 | [MultiAgent-RL](GameTheory-17-MultiAgent-RL-Python.ipynb) | SLB ch. 7 « Learning and Teaching » |

Les paliers à variantes (approfondissements `0Nb`, `0Nc`, jumeaux Rust, formalisations Lean) se rattachent au chapitre du palier dont ils dépendent.

### En ligne

- [Game Theory (Stanford Encyclopedia of Philosophy)](https://plato.stanford.edu/entries/game-theory/)
- [The Evolution of Trust (Nicky Case)](https://ncase.me/trust/)
- [Robinson & Goforth, Topology of 2x2 Games](https://www.mdpi.com/2073-4336/6/4/495)
- [Sprague-Grundy Theorem (Wikipedia)](https://en.wikipedia.org/wiki/Sprague%E2%80%93Grundy_theorem)
- [Lessons in Play (Albert, Nowakowski, Wolfe)](https://www.routledge.com/Lessons-in-Play/Albert-Nowakowski-Wolfe/p/book/9781568812779)

### Bibliothèques

- [Nashpy](https://nashpy.readthedocs.io/)
- [OpenSpiel](https://openspiel.readthedocs.io/) et [ses algorithmes](https://openspiel.readthedocs.io/en/latest/algorithms.html)

### Formalisations Lean externes

- [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer) : existence de Nash
- [MixedMatched/formalizing-game-theory](https://github.com/MixedMatched/formalizing-game-theory)
- [mathlib4, jeux combinatoires](https://leanprover-community.github.io/mathlib4_docs/Mathlib/SetTheory/PGame/Basic.html)
- [asouther4/lean-social-choice](https://github.com/asouther4/lean-social-choice) : Arrow (Lean 3, source originale)
- [DominikPeters/SocialChoiceLean](https://github.com/DominikPeters/SocialChoiceLean) : Gibbard-Satterthwaite, Split Cycle (Lean 4, MIT)


## Licence

Voir la licence du dépôt principal.

---

*Version 1.5.2 — Octobre 2026 (2026-10-22) — licence et couverture Bonanno corrigées sur mesure (#19461, volet 3). L'entrée 1.5.1 annonçait « CC BY 4.0 » et une couverture « Phase 1 (paliers 02-06) + coopératif (palier 15) ». La page de copyright du PDF archivé porte **CC BY-NC-ND 4.0** — la métadonnée arXiv annonce CC BY 4.0, la page du document prime — et la table des matières du manuel ne comporte ni chapitre de jeux coopératifs, ni chapitre de jeux répétés ou combinatoires. La ligne de la table « Références académiques » donne désormais les chapitres réellement présents. Les carnets citaient déjà la licence exacte depuis le 2026-10-18 ; le README était la seule surface restée en retard.*

*Version 1.5.1 — Octobre 2026 (2026-10-15) — référencement Bonanno (#19461) : ajout de la référence Bonanno, *Game Theory* (2015, arXiv 1512.06808, CC BY 4.0) à la table « Références académiques » comme manuel pédagogique en complément, 165 exercices résolus couvrant Phase 1 + jeux bayésiens + coopératif. La note d'angle-mort reste sur le ticket (#19461, mémo du 2026-10-06) ; les PRs de citation R2 (4 carnets Phase 1 sans référence académique en cellule) restent à mener en cycles ultérieurs.*

*Version 1.5.0 — Septembre 2026 (2026-09-25) — réorganisation en parcours à plusieurs vitesses (#3973) : parcours principal à numéros nus, approfondissements présentés palier par palier, sous-série SocialChoice et extensions 18-25 séparées du parcours, grammaire des noms de fichiers expliquée au lecteur, formalisations Lean réunies en une section. Les sections de statut et de statistiques renvoient désormais au catalogue.*

*Version 1.4.3 — Septembre 2026 (2026-09-22) — déchronologisation du parcours (tranche D2 #14442 : les résultats restent, les récits de livraison partent) et re-synchronisation des tables sur le disque.*

*Version 1.4.2 — Août 2026 (2026-08-26) — réconciliation de l'inventaire Lean #13138 : toolchains effectives, statuts des coquilles `repeated_games_lean` (#6146) et `social_choice_lean` (#6058), ajout des lakes `assignment_lean` (#12598) et `asymmetric_information_lean` (Epic #12844).*

*Version 1.4.1 — Juillet 2026 (2026-07-16) — réconciliation EPIC #4365 : retrait des lakes supprimés `cooperative_games_lean` et `stable_marriage_lean`, absorbés dans `game_theory_lean`.*

*Version 1.4.0 — Juillet 2026 (2026-07-07) — passe ascendante feuilles vers hub : intégration du marathon de parité C# #4956, comptes délégués au marqueur CATALOG-STATUS.*
