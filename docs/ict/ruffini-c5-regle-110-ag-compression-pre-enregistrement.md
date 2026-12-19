# Pré-enregistrement — C5 de #30657 : la compression par AG sur la règle 110 (l'« ADN » de 100 à 150 bits)

> **Grade C explicite.** Ce document **scelle** le protocole de la revendication **C5** de l'issue [#30657](https://github.com/jsboige/CoursIA/issues/30657) **avant l'écriture du carnet de mesure**. Il suit la discipline de la veille de la série ICT : source primaire lue et archivée, pré-enregistrement commité avant l'implémentation, seuils et critères de réfutation fixés d'avance, verdict borné.
>
> **Cycle du 2026-12-06**, lane `myia-po-2027:CoursIA`. Carnet porteur : `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity/Complexity-08g-Regle110AG-Compression-Python.ipynb`.

## 1. Source primaire et archivage

**Source** : Giulio Ruffini, *Information, complexity, brains and reality (Kolmogorov Manifesto)*, Starlab Technical Note TN00054, 9 avril 2007, [arXiv:0704.1147](https://arxiv.org/abs/0704.1147), 68 pages.

**Copie archivée** (bibliography-hygiene) : `G:\Mon Drive\MyIA\IA\Bibliographie IA\InformationTheory\2007 - Ruffini - Information, complexity, brains and reality (Kolmogorov Manifesto) (arXiv 0704.1147, Starlab TN00054).pdf` — 612 174 octets, SHA-256 `ff47303e5ba445b116f74832b3f28d82f85b0542f6a34fed9dcd8c12d4552e72`, vérifié le 2026-12-06. **Même copie que C1 (PR #30664), C2 (PR #30778) et C4 (PR #30781)** : un seul dépôt.

**Passage pivot (§1.6, p. 24-26), relu firsthand sur la copie archivée** (G.1 — rien n'est attribué depuis un résumé) :

> « Here we discuss an approach to the generic compression problem--finding a program to effectively compress a dataset. [...] I consider here a Cellular Automaton (CA). [...] If we focus on only nearest neighbor rules, and a binary valued system, there are only 256 rules [...]. [...] the idea that based on the fact that the CA using Rule 110 (see Wolfram NKS) is a Universal Turing machine. That is, give the right inputs, it will emulate any Turing machine (computer and program). So we have a computer (a CA running rule 110), and a rather simple description of the programming language space (the initial condition). »
>
> « Now, CA programming is rather amenable to a search based on Genetic Algorithm (GA) implementation. [...] The array describing the solution candidates is used as DNA in evolution. Coding is the hardest part, because it should be done to best exploit the GA searching procedure. What I have implemented is a GA to evolve the right initial conditions (the program) to have rule 110 emulate a set of data. [...] I would like to use Taitin's problem (discussed below) as a test case. So far, I can show basic results using rather simple patterns [...] The results are encouraging but also illustrative of the fact that searching in the space of programs is not trivial! »

**Légendes des figures** (même source, p. 25 (figure 3) et p. 26 (figure 4)) :

> Figure 3 : « Test solution with a box fit to target (top middle). The solution DNA is composed of 100 variables. The first 8 define the CA rule, while the rest provide the initial conditions. Top left, with any CA rule, and on the right with a fix for rule 110. »
>
> Figure 4 : « Test solution with a line fit (time series) to target (top middle). The target is a repetition of the basic pattern [1 1 0 0 0 0 0 1 1 0 ]. The solution DNA is composed of 150 variables. The first 8 define the CA rule, while the rest provide the initial conditions. Top left, with any CA rule (112 is selected), and on the right with a fix for rule 110. »

Ruffini y publie une courbe de fitness (« Best: 0.31, Mean: 0.36318 », axe des générations 10 → 100) : **l'auteur lui-même n'atteint pas un ajustement parfait**. Ce chiffre est un fait de la source, pas un résultat de ce banc ; il fixe le niveau d'exigence réaliste.

## 2. Question falsifiable

Sur un **programme** écrit dans le langage de la règle 110 (l'état initial d'un automate, plus la règle), un **algorithme génétique** peut-il trouver une condition initiale qui reproduise une **cible** donnée, et la longueur de ce programme est-elle alors **plus courte que le code LZ de la cible** ?

Autrement dit : l'esquisse de §1.6 donne-t-elle une **description plus courte** du motif cible que la compression LZ de ce même motif ? La réponse n'a de sens que si deux conditions sont réunies : (i) l'AG **réussit** l'ajustement, (ii) la comparaison de longueurs est faite à un horizon où les deux descriptions sont comparables. Ce protocole scelle les deux conditions, l'ordre des vérifications, et le verdict de chaque combinaison.

**Clause de réfutation, écrite dans l'issue et reprise telle quelle** : « ADN plus long que LZ sur tous les motifs — alors l'esquisse ne donne pas de borne plus serrée, et le carnet le dit. »

## 3. Substrat (scellé)

**Automate** : automate cellulaire 1-D de Wolfram, voisinage à trois cellules, **bords périodiques** (convention de l'organe `ict.wolfram_step.wolfram_step`, qui est l'implémentation **unique** de l'automate dans le dépôt — aucune réimplémentation locale n'est écrite).

**Règle** : **110**, épinglée. Les 8 bits de règle sont **portés dans l'ADN** (comptage de Ruffini), mais **constants** dans chaque génôme : on mesure la colonne « fix for rule 110 » de ses figures, pas la colonne « any CA rule ». La règle 110 est l'universelle de Cook — l'universalité est une propriété de la **famille** des configurations initiales, pas d'une trajectoire ; ce banc ne la teste pas et ne prétend pas la tester.

**ADN** : vecteur binaire de longueur `L`, dont les **8 premiers bits** sont la règle (épinglés à 110) et les **`M = L − 8` bits suivants** l'état initial sur un anneau de `M` cellules. Deux tailles sont scellées, celles des deux figures de la source : **`L = 150`** (figure 4, *ligne*, **primaire**) et **`L = 100`** (figure 3, *boîte*, secondaire).

**Site de lecture** : `site = 0` (la série temporelle lue est celle du site 0 de l'anneau).

**Horizons** : `T_ajustement = 210` pas (l'ajustement et le verdict se font là) ; `T_recherche = 70` pas (préfixe proxy utilisé **pendant** la recherche, pour tenir le coût ; le fitness retenu pour le classement final est **toujours** mesuré sur `T_ajustement`). Les deux horizons sont multiples de 7 et de 10, donc les deux périodes de référence se répètent exactement.

**Graines** : `graine(cible i, taille j) = 20261206 + 1000·i + j`, avec `i` l'index de cible (0 → 3) et `j = 0` pour `L = 150`, `j = 1` pour `L = 100`.

## 4. Cibles (scellées)

| Cible | Construction | Rôle |
|---|---|---|
| **`motif-10`** | répétition de `[1 1 0 0 0 0 0 1 1 0]` (le motif exact de la figure 4), 21 fois → 210 bits | **la revendication** |
| **`motif-ether`** | série du site 0 d'une configuration de référence `X` sous la règle 110 : état initial aléatoire (graine `20261207`) sur `M` cellules, **1 000 pas de chauffe**, puis 210 pas lus | contrôle de **compatibilité** avec la règle |
| **`motif-simple`** | série du site 0 de la configuration de référence `S` = « un seul 1, en site 0, sur fond de 0 » | contrôle **positif de recherche** |
| **`motif-alea`** | 210 bits pseudo-aléatoires (graine `20261208`) | contrôle **nul** |

**Critère de non-dégénérescence (scellé)** : une cible de référence est valide si sa série contient à la fois 0 et 1 et n'est pas constante. `motif-10` et `motif-alea` sont valides par construction. `motif-ether` et `motif-simple` sont **vérifiés avant le commit** de ce document : `motif-ether` est 7-périodique (0 décalage sur 203 comparaisons à un décalage de 7) et contient 90 bits à 1 sur 210 ; la configuration de repli de `motif-simple` — **la configuration alternée `0101…`** — s'éteint (1 bit à 1 sur 210) et est donc **rejetée** par le critère, d'où le repli **pré-enregistré** sur `S` (194 bits à 1 sur 210, non constante). Ce choix est fixé **avant** toute mesure de résultat.

**Pourquoi ce jeu de cibles** : la figure 4 de Ruffini ne montre qu'un motif périodique ; on ne peut pas distinguer « l'AG n'y arrive pas » de « l'AG n'y arrive pas parce que cette cible est incompatible avec la règle ». Les quatre cibles forment un carré à deux axes — **structurée / incompressible** × **compatible / incompatible avec la règle 110** — et chaque axe a un témoin.

## 5. Algorithme génétique (scellé)

| Paramètre | Valeur |
|---|---|
| Population | 100 |
| Générations | 100 |
| Élites conservées | 5 (inchangées, remplacent les plus mauvais) |
| Sélection | tournoi de 3 sur le fitness proxy |
| Croisement | **uniforme**, chaque bit pris chez le parent A ou B avec probabilité 1/2 |
| Mutation | bascule de chaque bit avec probabilité `1/L` |
| Génome | `L` bits ; les 8 premiers (règle) sont **réécrits à 110** après chaque opération |
| Population initiale | bits uniformes aléatoires (graine scellée) |
| Fitness (recherche) | accord sur `T_recherche = 70` pas |
| Fitness (retained) | accord sur `T_ajustement = 210` pas, calculé pour **chaque élite** à chaque génération (500 évaluations pleines par course) |

**Coût** : 10 000 évaluations proxy + 500 évaluations pleines par course, 9 courses : 8 courses d'ajustement de courbe (4 cibles x 2 tailles) et 1 course d'ajustement de boite.

## 6. Instruments (scellés)

**Ajustement de courbe** (figure 4, *line fit*) : le score est le **taux d'accord** entre la série binaire lue au site 0 et la cible, sur 210 pas. C'est l'instrument principal, celui qui pilote l'AG.

**Ajustement de boîte** (figure 3, *box fit*) : le score est la **fraction des pas où la densité du CA tombe dans la boîte** `[d(t) − δ, d(t) + δ]` ouverte autour de la série de densité de la configuration de référence, avec **`δ = 0,05`**. Une course d'AG dédiée est lancée sur `motif-ether` en `L = 100` (la configuration de la figure 3). L'instrument **n'est pas défini** pour `motif-10` et `motif-alea`, qui n'admettent aucune configuration de référence : le carnet le dira, il ne lui substituera pas une boîte inventée.

**Longueurs** :

- `L_ADN_Ruffini = 8 + M` — le compte de Ruffini (« the first 8 define the CA rule, while the rest provide the initial conditions ») ;
- `L_ADN_strict = 8 + M + ⌈log₂ M⌉ + ⌈log₂ T_ajustement⌉` — tout ce qu'il faut pour **rejouer** le programme : la règle, l'état initial, **le site** et **l'horizon**. C'est la mesure **retenue** pour le verdict, car elle est la plus défavorable au programme ;
- `L_LZ(T) = 8 × compressed_length(cible, level=9)` — la longueur, **en bits**, du code concret que l'organe `ict.compression.compressed_length` produit sur la cible.

**Précision de vocabulaire, scellée** : `compressed_length` est un **estimateur de K** — le zlib (DEFLATE, famille LZ77 + Huffman) sur la série canonique. Ce n'est **pas** une borne inférieure de la complexité de Kolmogorov mais la longueur d'un **code concret**. La comparaison « ADN contre borne LZ » de l'issue est donc une **comparaison de deux descriptions concrètes** — c'est exactement la question posée (« l'esquisse donne-t-elle une description plus courte ? »), et c'est ainsi que le carnet la lira. Le mot « borne » est employé ici au sens de « borne de description atteignable par ce code », jamais au sens de Kolmogorov.

**Portée dans l'échelle (scellée)** : `L_LZ` est mesurée pour `T ∈ {70, 210, 2100, 21000}` (même motif répété). Une description de longueur **fixe** (150 bits) face à un code LZ qui croît comme `log T` ne peut gagner qu'au-delà d'un certain horizon : le carnet publie donc aussi le **seuil de croisement** `T*` (le plus petit `T` mesuré où `L_ADN_Ruffini < L_LZ(T)`). Le verdict principal se prononce à `T = 210` (l'horizon d'ajustement) ; le seuil est publié comme **portée** du verdict, jamais comme sa substitution.

## 7. Prédictions scellées

- **G0 (calibration)** — pour chaque cible de référence, la fitness de la configuration de référence vaut **exactement 1,000**. C'est un contrôle de l'instrument (le programme qui a produit la cible la reproduit), pas un résultat.
- **P1 (nul)** — sur `motif-alea`, la meilleure fitness est `≤ 0,60`.
- **P2 (témoin de recherche)** — sur `motif-simple`, la meilleure fitness est `≥ 0,90`.
- **P3 (compatibilité)** — `meilleure(motif-ether) − meilleure(motif-10) ≥ 0,10`.
- **P4 (la revendication)** — sur `motif-10`, la meilleure fitness est `≥ 0,95`.
- **P5 (la borne)** — pour la cible où P4 tient, `L_ADN_strict < L_LZ(cible, T = 210)`.
- **P6 (portée)** — il existe `T ∈ {70, 210, 2100, 21000}` tel que `L_ADN_Ruffini < L_LZ(cible, T)`.

## 8. Verdict (décidé avant mesure)

| Situation observée | Verdict porté sur C5 |
|---|---|
| G0 échoue | **non concluant** : l'instrument est en défaut, aucun verdict n'est porté |
| P1 échoue | **non concluant** : le contrôle nul n'est pas nul, l'instrument est en défaut |
| P2 échoue | **non concluant sur la borne** : le goulot est la recherche, pas la cible ; le plateau mesuré est publié et attribué à la recherche |
| P4 échoue | **réfutée quant à la réalisation** : l'esquisse, telle qu'implémentée et sous ce budget, ne produit pas de programme reproduisant la cible. Le carnet publie le plateau mesuré — à comparer au 0,31 que Ruffini lui-même publie — et **dit** que l'échec ne prouve pas la non-existence (2^142 configurations ne sont pas énumérables) |
| P4 tient et P5 tient | **confirmée** : l'esquisse donne un programme strictement plus court que le code LZ de la cible |
| P4 tient et P5 échoue | **réfutée** : clause de l'issue — « ADN plus long que LZ sur tous les motifs — l'esquisse ne donne pas de borne plus serrée ». Le carnet publie l'écart et le seuil de croisement P6 |

Le carnet publie la **matrice complète** (4 cibles × 2 tailles), les courbes de fitness, les longueurs, les seuils et les six verdicts — y compris quand ils contredisent la lecture attendue.

## 9. Ce que ce banc ne teste pas

- Il ne teste **pas l'universalité** de la règle 110 : Cook a établi l'universalité de la *famille* de configurations, pas d'une trajectoire. Aucun théorème n'est ici vérifié.
- Il ne mesure **pas** la complexité de Kolmogorov : `compressed_length` est un estimateur de K, et la comparaison porte sur deux **descriptions concrètes**.
- Il ne prouve **pas** la non-existence d'une condition initiale reproduisant `motif-10` : l'espace de recherche (`2^142`) n'est pas énumérable, et l'échec de l'AG est un fait sur **ce budget de recherche**, pas sur l'espace.
- Il ne mesure **pas** Taitin : le cas-test que l'auteur se propose dans le passage n'est pas traité ici (le corpus de Taitin est hors périmètre de l'issue).
- Il ne teste **pas** l'ARN/ADN biologique : la mention « DNA » de la source est un emprunt de vocabulaire pour le vecteur de bits du génome.
- Les **8 bits de règle** sont portés dans l'ADN mais **épinglés** : l'AG ne cherche pas la règle. La colonne « any CA rule » des figures de la source n'est pas couverte.

## 10. Angle mort déclaré

Un test de fumigation a été joué **avant le commit** de ce document : il vérifie que l'organe `ict.compression` est importable depuis l'arbre de travail, que la construction de l'ADN et des cibles fonctionne, que la calibration G0 donne exactement 1,000, qu'une évaluation coûte 13,4 ms (d'où le choix des horizons), et qu'une micro-AG sur le **seul contrôle nul** plafonne à 0,54 — c'est-à-dire au niveau du hasard, comme attendu. Les deux propriétés de substrat énoncées plus haut (§4) (périodicité 7 de l'éther, extinction de la configuration alternée) ont été mesurées de la même manière, **avant** le commit, et sont consignées comme des faits de protocole.

Aucune des neuf courses de mesure n'a été lancée avant le commit de ce fichier. Un lecteur peut vérifier dans l'historique git que le commit de ce pré-enregistrement **précède** le commit du carnet exécuté.

Si l'implémentation du carnet révèle un défaut de ce protocole (convention de fitness inapplicable, cible dégénérée, coût hors budget), l'amendement se fait par un commit **séparé et daté**, cité dans le corps de la PR, jamais par une réécriture silencieuse.
