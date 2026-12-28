# Carnet de numérotation — série Complexity

**Statut** : curriculum arrêté par décision ai-01 du 2026-09-23, EPIC [#17063](https://github.com/jsboige/CoursIA/issues/17063). Ce carnet est la **vue formelle** du chemin principal et des accrétions, à consulter avant d'ajouter un notebook à la série.

## Chemin principal (positions 01-07, numéros nus)

| Pos. | Notebook principal | Public | Notion introduite |
|---|---|---|---|
| 01 | Compter des pas | Découverte | Taille d'entrée, croissances ($n \log n$, $n^2$, $2^n$), machine de Turing pas-à-pas |
| 02 | Vérifier ou trouver : P, NP, certificat, réduction | Découverte | Définitions P/NP, une réduction exécutée (subset-sum, backtracking Sudoku-15) |
| 03 | Plus de temps, plus de problèmes | Licence | Hiérarchie en temps, diagonalisation, limite d'une simulation bornée |
| 04 | Décider sans connaître la suite | Licence | Algorithmes en ligne, analyse compétitive (skis, pagination, secrétaire 1/e) |
| 05 | Compter est plus dur que vérifier | Licence | Classe #P, déterminant vs permanente, frontière quantique |
| 06 | Simuler un circuit quantique classiquement | Licence | Coût de la simulation classique : barrière $O(2^n)$ sur $n$ qubits, simulation **Clifford** en $O(n^2)$ (Gottesman–Knill), échantillonner $\neq$ calculer la distribution exacte, inclusion BQP ⊆ PP ⊆ P#P au niveau **Cité** |
| 07 | Complexité de Kolmogorov bornée : séquences à mémoire limitée | Recherche | $K(x)$ opérationnalisée à **mémoire bornée** (Strannegård, Nizamani, Sjöberg & Engström, AGI 2013) — arrivée de `Search/Applications` (ex-App-26), renumérotée 07 |

> **État mesuré au 2026-10-10.** Les deux positions du chemin principal qui portaient « (à venir) » sont renseignées : la **06** est livrée (PR #19771, `Complexity-06-Simuler-Circuit-Quantique-Classiquement-Python.ipynb`) et la **07** est occupée par *Complexité de Kolmogorov bornée*, déjà livrée et documentée comme « renumérotée 07 » par le README de série.
>
> Le sujet initialement annoncé pour 07, **« La chaîne des inclusions : L ⊆ NL ⊆ P ⊆ NP »**, n'est **pas livré** et n'a plus de position sur le chemin principal — l'historique est conservé ci-dessus plutôt que réécrit. Lui rendre une position (un **08**, ou une accrétion **`07b`**) est un **arbitrage de curriculum** : il appartient à ai-01 au titre de l'EPIC [#17063](https://github.com/jsboige/CoursIA/issues/17063), au même titre que la mention « Licence » de cette même ligne, qui ne décrit plus la position réellement occupée.

## Accrétions (`b` par défaut, `c`/`d` si le palier en compte déjà un)

| Position de base | Accrétion | Hommage fondateur | Matière |
|---|---|---|---|
| 02 | **02b** — Le seuil du 3-SAT, mesuré contre la densité | Cheeseman, Kanefsky & Taylor (*Where the really hard problems are*, IJCAI-91) ; Mitchell, Selman & Levesque (*Hard and easy distributions of SAT problems*, AAAI-92) | Balayage `m/n` à `n` fixe : `P(satisfaisable)` et coût DPLL, oracle d'énumération exhaustive, contrôle 2-SAT, affûtage avec `n` |
| 02 | **02c** — Seuil sans mur, systèmes GF(2) | Mezard, Zecchina & Weisz (seuil des systèmes d'équations aléatoires sur GF(2)) | Transition de satisfaisabilité à $m/n = 1$ **sans** décollage de coût (Gauss $O(n^3)$ lisse), contrôle face au 3-SAT (coût DPLL qui décolle) |
| 03 | **03b** — Hartmanis–Stearns 1965 | Juris Hartmanis & Richard Stearns (prix Turing 1993) | Théorème de hiérarchie en temps $\mathrm{TIME}(f) \subsetneq \mathrm{TIME}(f \log f)$, diagonalisation |
| 03 | **03c** — Zoo et oracles | Scott Aaronson (fondateur Complexity Zoo 2004), Baker–Gill–Solovay 1975 | Navigation dans le Zoo, barrière de relativisation |
| 03 | **03d** — La réfutation annoncée de l'ETH | Russell Impagliazzo & Ramamohan Paturi (ETH, 2001) ; les deux annonces d'octobre 2026 (OpenAI 25/10, Anthropic 26/10) | Trois surfaces Lean lues à la source, cinq limites citées, mur d'énumération et budget mesurés à $C = 1$ |
| 03 | **03e** — Barrières d'exposants, word RAM | Josh Alman & Virginia Vassilevska Williams (*Truly Subquadratic 3SUM and Truly Subcubic APSP*, arXiv 2610.06783, 10/2026) ; formalisation anthropics/formal-math · 3sum-apsp | Les cinq claims (Exact Triangle n^2.9983, 3SUM n^1.9992, (min,+)/APSP n^2.99942, k-Clique de poids nul), machine word RAM de 9 instructions réimplémentée et validée par témoin fermé (compte à la main 7/6/7 pas), contrôle quadratique pente 2,030, facteur n^0,0008 ≈ 1,007 calculé |
| 03 | **03f** — La chaîne des réductions, du 3SUM au triangle lopsided | Josh Alman & Virginia Vassilevska Williams (même papier, arXiv 2610.06783 — copie archivée au gisement `Automata/Complexity Theory and Hardness`) ; réductions citées : Pǎtraşcu 2010, VW 2010/2018, KPP16, VX20 | La toile des trois hypothèses en carte mermaid avec le renversement d'octobre 2026 ; mur quadratique mesuré (0,951 × n²/2) ; réduction 3SUM → Triangle Exact par formes linéaires vérifiée sur corpus (40/40, 0 fantôme) ; pont coloriage 2/9 (0,890 mesuré vs 0,715 théorie, écart expliqué) ; barrière m^4/3 rejoignant le mur sur instances de réduction ; moteur lopsided en produit fin à trois régimes (gain constant au jouet, polynomial en théorie) ; dix verdicts (6 réfutées, SETH/OV/modèles restreints intacts) |
| 03 | **03g** — Les trois barrières : pourquoi P ≠ NP résiste, et ce qu'une borne de circuit peut encore dire | Baker–Gill–Solovay 1975 (rappelée, traitée en 03/03c) ; Razborov & Rudich, *Natural Proofs* (STOC '94 ; version journal JCSS 55(1), 1997) ; Aaronson & Wigderson, *Algebrization: A New Barrier in Complexity Theory* (STOC 2008 ; version étendue TOCT 1(1), 2009) ; le registre public `pequalnp.com` (relevé daté archivé) | Les trois barrières attribuées en un tableau ; **densités exactes** sur la population **complète** des 65 536 fonctions booléennes à 4 variables (parité, degrés, sensibilité) et **coût du décideur** (la constructibilité, mesurée) ; une famille pseudo-aléatoire (SHA-256) **indistinguable** de la population sur les tests naturels ; le **degré de l'extension multilinéaire dépend du corps** (PARITY_7 : 1 sur GF(2), 7 sur GF(3)) et **ne borne pas** le nombre de portes ; plan de Fano et graphe de Heawood **recalculés** (14 sommets, 21 arêtes, 3-régulier, pas de 4-cycle, τ = 7, 21 + 7 − 1 = 27, rang 4 sur GF(2)) ; **témoin négatif** `K_{2,2}` ; deux petits cas (P4 → 4, C6 → 8) recalculés et **marqués provisoires** ; le registre **relu par sa note de doctrine versionnée** (fenêtre et règles du protocole) sans qu'aucun de ses énoncés soit repris |
| 03 | **03i** — L'exposant logarithmique de la transformée de Fourier | OpenAI (*The logarithmic exponent of finite Fourier transforms*, 24/11/2026 — copie archivée au gisement `Automata/Complexity Theory and Hardness`) ; James Cooley & John Tukey (1965), Jacques Morgenstern (1973), cités d'après le préprint — originaux non lus | Modèle de circuit linéaire lu verbatim (seules les portes binaires sont facturées) ; réseau radix-2 compté porte par porte, $N\log_2 N$ exactement ; argument de volume de Morgenstern rejoué en exact puis cassé par des scalaires libres ; écart $\sqrt{\log N}$ et croisement calculés, constante $C$ non donnée par le préprint ; statut Lean relevé au README du dossier du préprint |
| 03 | **03j** — Deux messages suffisent : le sum-check compressé | Yupan Liu (*Two messages suffice for quantum interactive proof systems*, arXiv 2611.31236v1, 23/11/2026 — preprint, auteur unique, non évalué, copie archivée) ; Jain, Ji, Upadhyay & Watrous (*QIP = PSPACE*, JACM 58(6), 2011, copie archivée) ; Bravyi, Bessen & Terhal (*Merlin-Arthur Games and Stoquastic Complexity*, 2006, copie archivée) | Sum-check de Shamir rejoué dans $\mathbb{F}_5$ (borne $2T/q$ atteinte à $T = 1$ pour $q \ge 3$, jamais à $T = 3$), protocole parallélisé de trois messages à deux (moitiés de paires EPR, SWAP lu en base de Hadamard) et prix en cohérence mesuré ($1 \to 0{,}718750$), « stoquastique » dans ses deux sens et coût de la contrainte chiffré ($1/2$ contre $3/4$) ; deux statuts séparés : $QIP(3) = QIP = PSPACE$ établi, $QIP(2) = PSPACE$ annoncé |
| 03 | **03k** — L'arbre couvrant de poids minimal en temps linéaire déterministe | Sanjeev Khanna, Aaron Putterman & Junkai Song (*A Deterministic Linear Time Algorithm for Minimum Spanning Tree*, ECCC TR26-339, 23 novembre 2026 — preprint non évalué) ; cités : Chazelle (2000), Pettie–Ramachandran (2002), Karger–Klein–Tarjan (1995) | Comparaisons de poids comme seule ressource mesurée : pire cas exact du tri fusion (`C(1000) = 8977`), Kruskal, Prim et Borůvka comptés par arête (`9,29 → 14,30`, `18,84 → 29,87`, `5,22 → 7,91`), `T*(H)` exact par minimax sur neuf topologies (décision contre algorithme), `alpha(m,n)` exacte (`alpha ≤ 4` pour `m ≥ n` et `n ≤ 2^65533`), Union-find comptée pour séparer la borne de la structure du problème, filtre F-lourde / F-légère et lemme d'échantillonnage mesurés, déterministe contre randomisé montré par l'expérience, jouet Borůvka + échantillon + filtre tracé de l'intérieur |
| 04 | **04b** — Conjectures online 2026 | Sahil Singla, Christian Coester, Elias Koutsoupias, Marek Zbysiński | Secrétaire matroïdal, conjecture k-server |
| 04 | **04c** — k-server, work function | Manasse, McGeoch & Sleator ; Coester, Koutsoupias, Zbysiński | Work Function Algorithm (DP exact), duel WFA vs LRU/FIFO |
| 04 | **04d** — Secrétaire matroïdal | Sahil Singla (conjecture 2007) | Banc P[accept \| e ∈ OPT], garantie 1/4 |
| 05 | **05b** — La permanente, frontière quantique | Scott Aaronson & Alex Arkhipov (2011) | BosonSampling, TV vs loi $\lvert\mathrm{perm}\rvert^2$ |
| 05 | **05c** — VP ≠ VNP : la permanente en circuits arithmétiques | Leslie Valiant (classes VP et VNP, complétude de la permanente, 1979/1982) ; Herbert Ryser (formule de la permanente, 1963) | Circuits Ryser et déterminant construits et comptés (200 et 240 essais, 0 échec), croisement à $m = 4$, borne annoncée comparée au circuit sur toute la fenêtre balayée (au-dessus jusqu'à $m = 125$ pour $c = 10$, ces rangs étant exclus de la zone d'application de l'énoncé, puis compatible), permanente = déterminant modulo 2 seulement, forme VNP vérifiée 40/40 par anneau, `Statement.lean` lu au commit épinglé, aucun `lake build` |
| 06 | **06b** — Aaronson–Gottesman 2004 | Scott Aaronson & Daniel Gottesman (*Improved Simulation of Stabilizer Circuits*) | Formalisme stabilisateur, port CHP, banc discriminant Clifford |
| 06 | **06c** — Classical at heart | Dakshita Khurana (« Classical at heart », 8/10/2026) ; avec Scott Aaronson & Greg Kuperberg, Lombardi-Ma-Wright, Nehoran-Yuen, Huang-Ramkumar-Wright | Synthèse unitaire par oracle classique (préparer un état vs implémenter une unitaire), solution OpenAI revendiquée en cours de vérification, jouet stabilisateur : préparation triviale, synthèse qui exige la structure |
| 06 | **06d** — Aaronson–Ambainis, la variable influente | Scott Aaronson & Andris Ambainis (*The Need for Structure in Quantum Speedups*, 2014) ; David Turturean / Physical Superintelligence (preuve formalisée en Lean 4, 2026) | Influences, degré $2T$ des probabilités d'acceptation, rangées minimales par programmation linéaire, chaîne en 4 maillons mesurée en ombres, algorithme C |
| 07 | **07b** — Le tour des grands nombres | Tibor Radó (le castor affairé, 1962) ; avec Ackermann, Knuth, Conway, Graham, Kruskal/Friedman, Rayo | Hiérarchie à croissance rapide : Ackermann-Péter exécutée, flèches de Knuth et chaînes de Conway (descripteurs mesurés), arbres de Kruskal en jouet déclaré, castor affairé simulé ($n = 2, 3, 4$) |
| 07 | **07c** — Le bilan mathocalypse | Scott Aaronson (« The Mathocalypse », Shtetl-Optimized, 7/10/2026) | Bilan de la vague OpenAI du 6/10/2026 (372 résultats), mini-zoo par code, barrières d'exposants cassées (produit matriciel, multiplication d'entiers), contrepoint Williams–Alman, crossover mesuré |
| 07 | **07d** — Programmation linéaire fortement polynomiale, le neuvième problème de Smale | OpenAI (*Strongly polynomial linear programming*, prépublication du 24/11/2026) ; avec Steve Smale (problème 9, 1998), Klee & Minty (1972) et le papier compagnon *Superpolynomial graph diameter of simple polytopes* (24/11/2026) | Théorème 1 confronté à sa formalisation Lean ; simplexe exact sur le cube de Klee–Minty cumulé ($2^d - 1$ sous Dantzig, suite de Fibonacci sous Bland, mesuré jusqu'à $d = 16$) ; ellipsoïde à coupes exact puis flottant (pentes 2.676 et 5.083 contre 2.649 et 5.299) ; certificats de Farkas exhaustifs sur 19683 systèmes ; invariance du déséquilibre de circuits par échelonnage ; diamètres des familles du papier compagnon |

## Règles de fabrication

1. **Chaque notebook principal ne suppose que ce qui le précède.** Étiquette `Public` (Découverte / Licence / Recherche) sur la première cellule.
2. **Aucun résultat de recherche sur le chemin principal.** Preprints, conjectures et chronologies historiques vont en `b` (ou `c`/`d`).
3. **Chaque accrétion s'ouvre** sur un lien vers sa base, et pose les prérequis qu'elle ajoute.
4. **Rien de validé n'est retiré.** Bancs et croisements migrent en `b` avec sorties re-exécutées (C.2).
5. **Trois exercices par notebook principal** (C.1 : stubs non bloquants).
6. **README de série** : la gradation reste visible (colonnes Public + Accrétion + Hommage).

## Renumérotations en cours

| Date | Geste | PR |
|---|---|---|
| 2026-10-07 | `Complexity-06-Aaronson-Dequantification-Stabilizer.ipynb` → **`Complexity-06b-AaronsonGottesman-Dequantification-Python.ipynb`** | [#19691](https://github.com/jsboige/CoursIA/pull/19691) |

Ancien nom à éviter dans les nouveaux liens : `Complexity-06-Aaronson-Dequantification-Stabilizer`. Nouveau nom canonique : `Complexity-06b-AaronsonGottesman-Dequantification-Python`.

## Voir aussi

- EPIC [#17063](https://github.com/jsboige/CoursIA/issues/17063) — décision ai-01 et proposition fondatrice
- `.claude/rules/notebook-accretion-numbering.md` — règle formelle d'accrétion
- README de la série — la table de navigation à jour

