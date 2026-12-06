# Pré-enregistrement — C2 de #30657 : la flèche du temps relue en compression (MDL de l'état contre MDL du résidu)

> **Grade C explicite.** Ce document **scelle** le protocole de la revendication **C2** de l'issue [#30657](https://github.com/jsboige/CoursIA/issues/30657) **avant l'écriture du carnet de mesure**. Il suit la discipline de la veille de la série ICT : source primaire lue et archivée, pré-enregistrement commité avant l'implémentation, seuils et critères de réfutation fixés d'avance, verdict borné (tranches Assembly Theory, Metzinger, Butlin, Cech).
>
> **Cycle du 2026-12-06**, lane `myia-po-2027:CoursIA`. Claim : commentaire [7456603803](https://github.com/jsboige/CoursIA/issues/30657#issuecomment-7456603803). Carnet porteur : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-18c-FlecheCompression-MDL-Python.ipynb`.

## 1. Source primaire et archivage

**Source** : Giulio Ruffini, *Information, complexity, brains and reality (Kolmogorov Manifesto)*, Starlab Technical Note TN00054, 9 avril 2007, [arXiv:0704.1147](https://arxiv.org/abs/0704.1147), 68 pages.

**Copie archivée** (bibliography-hygiene) : `G:\Mon Drive\MyIA\IA\Bibliographie IA\InformationTheory\2007 - Ruffini - Information, complexity, brains and reality (Kolmogorov Manifesto) (arXiv 0704.1147, Starlab TN00054).pdf` — 612 174 octets, SHA-256 `ff47303e5ba445b116f74832b3f28d82f85b0542f6a34fed9dcd8c12d4552e72`, vérifié le 2026-12-06. Même copie que celle citée par le carnet Compression-10 (C1 de la même issue, PR #30664) : un seul dépôt, aucune duplication.

**Passages pivots, relus firsthand sur la copie archivée** (G.1 — rien n'est attribué depuis un résumé) :

- **§4.7, p. 56** — la définition algorithmique de l'entropie, qui donne son nom aux deux grandeurs mesurées :
  > « Let L be the length of the program required to fully specify a microstate S. The entropy of a macrostate is E = L − M, where M is the number of bits used to describe the macrostate. »

  `M` est exactement le **modèle** d'un code à deux parties, et `E` son **résidu** : la quantité mesurée ici n'est pas une analogie, c'est la même décomposition.
- **p. 44-45** — le temps comme décompression :
  > « Once you have the limit program, you have frozen Time. Time is related to the data stream, but once the Program has been found, time is just a crutch that falls off. [...] Time is part of the “unfolding”, or decompression of the universe model. »
- **§4.4, p. 55** — la question de la flèche, posée dans le vocabulaire de la complexité de Kolmogorov, avec la réponse de l'auteur :
  > « Is this a problem related to the Kolmogorov Complexity of the Past and of the Future? It is certainly not a property of the data itself. »

**Conséquence pour ce banc.** Ruffini énonce lui-même que l'asymétrie passé/futur **n'est pas une propriété de la donnée**. Le banc de C2 doit donc pouvoir distinguer deux lectures : (i) la lecture **naïve** — la trajectoire réelle se comprime mieux que son inversée, et c'est cela, la flèche ; (ii) la lecture **de Ruffini** — la flèche n'est pas dans la compressibilité de la donnée, elle est dans la **dynamique** qui l'a produite. Le protocole est construit pour que l'une des deux puisse être réfutée.

## 2. Question falsifiable

Sur la trajectoire d'un système **hors d'équilibre** — un tableau auto-triant, objet déjà porté par la série (ICT-03) — la **flèche du temps** est-elle lisible dans :

1. le **MDL total** d'un code à deux parties de la trajectoire (`L` de Ruffini, comparé entre le sens réel et le sens inversé) ?
2. le **profil temporel du résidu** (où le modèle courant « paie » l'imprévu le long de la trajectoire) ?
3. ou seulement dans l'**excès de description** d'une trajectoire réelle sur son **jumeau réversibilisé** — la part de `L` qu'aucune donnée détaillé-équilibrée ne peut expliquer ?

La clause de réfutation de C2, écrite dans l'issue, est reprise telle quelle : la revendication tombe si les deux grandeurs **ne sont pas monotones** le long de la trajectoire réelle, **ou** si elles **ne distinguent pas** la trajectoire réelle de son inversée.

## 3. Substrat (scellé)

**Système** : `ict.self_sorting.SelfSortingArray` (organe existant, réimplémentation pédagogique déclarée de Zhang, Goldstein & Levin 2025 — voir la docstring du module ; ce banc **consomme** l'organe, il n'en réimplémente aucune règle).

- `n = 12` cellules, valeurs `11, 10, …, 0` (ordre décroissant = pire cas, 66 inversions).
- Algotypes **chimériques** : indices pairs `bubble`, indices impairs `insertion` (les deux règles poussent vers l'ordre croissant, comme dans ICT-03).
- Graine du planificateur : `4242`.

**Deux régimes, deux trajectoires** :

| Régime | Construction | Ce qu'il isole |
|---|---|---|
| **A — transitoire** | `run()` jusqu'au point fixe | la flèche d'une **organisation qui se construit** |
| **B — entraîné** | 40 cycles de 40 pas, chacun suivi de `perturb(n_swaps=2)` | un **régime stationnaire hors d'équilibre**, sans transitoire : c'est le régime où « la donnée seule » devrait, selon §4.4, ne plus rien porter |

La trajectoire est la suite des configurations enregistrées par `Probe` (un état par pas d'activation, **stutters compris** : un pas qui n'échange rien re-enregistre la même configuration — c'est ce que fait le système, on ne le lisse pas).

## 4. Instrument (scellé, aucun seuil recalibré après mesure)

**Alphabet fixe.** L'alphabet d'états est l'ensemble des configurations **visitées par la trajectoire réelle** (et donc, par construction, par son inversée). Il est injecté dans les deux directions (`states_to_index`), ce qui supprime les échappements du code et rend les deux sens comparables à alphabet égal. Aucune des deux directions ne reçoit un alphabet plus favorable que l'autre.

**Grandeur 1 — MDL total `L`** : `ict.mdl.two_part_code(trajectoire, states_to_index=alphabet)` → `total_bits` = bits du modèle (KT, `M` de Ruffini) + bits du résidu tenu à l'écart (`E` de Ruffini). Calculé pour la trajectoire **réelle**, son **inversée**, et le **jumeau réversibilisé**.

**Grandeur 2 — profil du résidu** : code **préfixe** d'ordre 1 à prior KT (même famille de prior que `two_part_code`, écrit dans le carnet en dix lignes et documenté comme tel) : à chaque pas `t`, coût `−log2 P̂_{t−1}(s_t | s_{t−1})` sous les comptes accumulés jusqu'à `t−1`, alphabet fixe. La quantité retenue est la **part du résidu total tombant dans la première moitié** de la trajectoire.

**Grandeur 3 — témoins de la flèche** : `ict.time_arrow.compare_real_reversed_reversibilized(trajectoire)` → `sigma_real`, `db_error_real`, `sigma_reversibilized`, `db_error_reversibilized`.

**Jumeau réversibilisé** : `P = transition_matrix(encode_states(trajectoire))`, `pi = stationary_distribution(P)`, `P_rev = reversibilize(P, pi)` ; une trajectoire de **même longueur** est **échantillonnée** dans `P_rev` par inverse-CDF, graine fixe. L'échantillonneur (3 lignes) est déclaré dans le carnet : la matrice vient de l'organe, seul le tirage est local.

**Plancher de bruit** : deux tirages **indépendants** du jumeau (graines `2026` et `2027`) ; `plancher = |L(z1) − L(z2)| / min(L(z1), L(z2))`. C'est la variabilité du code entre deux échantillons de la **même** loi : une asymétrie réelle/ inversée **inférieure à ce plancher n'est pas mesurable**, et sera rapportée comme telle, jamais comme un effet.

**Contrôle de l'instrument (déjà passé, hors instance du carnet)** : les fonctions `two_part_code`, `transition_matrix`, `stationary_distribution`, `reversibilize`, `compare_*` ont été exercées sur des instances `n = 5, 8, 10` (graines 3, 11, 2026) avant l'écriture de ce document ; le jumeau réversibilisé y rend `sigma ≤ 1e−14` et `db_error ≤ 1e−8`, c'est-à-dire un détaillé-équilibre numériquement exact. Ce contrôle porte sur l'**instrument**, pas sur l'instance : l'évaluation des hypothèses se fait sur `n = 12`, graine `4242`, que ces instances ne contiennent pas.

## 5. Prédictions scellées

### H1 — le sens naturel est le sens le moins coûteux à décrire (régime A)

`L(inversée) − L(réelle) ≥ 0,10 × L(réelle)`, **et** cette asymétrie relative est `≥ 2 ×` le plancher de bruit mesuré sur l'instance.

**Réfutée** si l'une des deux conditions manque.

### H1′ — même énoncé, régime entraîné (B)

Mêmes seuils. Ce régime n'a **aucun transitoire** : si la flèche est un artefact de l'exploration initiale, H1 peut tenir en A et H1′ doit échouer.

**Réfutée** aux mêmes conditions.

### H2 — le résidu se concentre dans le transitoire (régime A)

Part du résidu dans la première moitié : **réelle `≥ 0,60`** et **inversée `≤ 0,40`**.

**Réfutée** si l'une des deux bornes est franchie dans le mauvais sens, ou si `|part(réelle) − 0,5| < 0,10` (résidu étalé = pas de concentration).

### H3 — la flèche est dans l'excès, pas dans l'asymétrie (régime B)

Quatre conditions, toutes requises :

1. `L(réelle) ≥ 1,30 × L(jumeau)` ;
2. `sigma_real ≥ 0,5` bit **et** `sigma_reversibilized ≤ 1e−6` ;
3. `db_error_real ≥ 0,05` **et** `db_error_reversibilized ≤ 1e−6` ;
4. l'asymétrie `L(réelle)` vs `L(réelle inversée)` du point 1 de H1′ ne doit **pas** être nécessaire : H3 est évaluée même si H1′ est réfutée.

**Réfutée** si une seule des conditions 1-3 manque.

## 6. Verdict de C2 sur #30657 (décidé avant mesure)

| Combinaison observée | Verdict porté sur C2 |
|---|---|
| H1 (ou H1′) **et** H2 | **confirmée** : la flèche se lit dans les deux grandeurs de compression |
| H1, H1′ **et** H2 toutes réfutées, **H3** confirme | **partiellement réfutée** : les deux grandeurs nommées par l'issue ne portent pas la flèche ; une grandeur MDL en porte une (l'excès sur le jumeau réversibilisé), ce qui corrobore §4.4 (« it is certainly not a property of the data itself ») |
| H1 ou H1′ confirme, H2 réfutée (ou l'inverse) | **partiellement confirmée** : une grandeur porte la flèche, l'autre non — le tableau des deux grandeurs est publié tel quel |
| tout réfuté | **réfutée** |

Le carnet publie les **six nombres** (deux régimes × trois trajectoires) et les trois verdicts, y compris quand ils contredisent la lecture naïve.

## 7. Ce que ce banc ne teste pas

- Il ne mesure **aucune conscience** et ne fait intervenir **aucun organe IIT** (ni PyPhi ni Φ) : c'est une mesure de théorie de l'information sur une trajectoire, rien de plus.
- Il ne tranche pas la thèse de Barbour (§4.1-4.2 de Ruffini) sur la disparition du temps : il mesure une asymétrie d'ordre 1 sur une chaîne de Markov finie, pas une cosmologie.
- Il ne dit rien du **cerveau** ni du vivant ; le tableau auto-triant est un jouet de morphogenèse, choisi parce que son régime hors d'équilibre est contrôlable et reproductible.
- Il ne compare pas `two_part_code` à des compresseurs génériques (LZ, zstd) : le code à deux parties est le seul instrument ici, et son plancher de bruit est mesuré, pas supposé.

## 8. Angle mort déclaré : l'ordre des gestes

Les instances du contrôle d'instrument (§4) ont été tirées **avant** l'écriture de ce document, et leurs valeurs indiquent déjà la direction probable des trois verdicts. Ce document ne prétend donc pas être un pré-enregistrement « aveugle » : il est **scellé sur l'instance qui compte** (`n = 12`, graine `4242`, jamais exécutée avant le commit de ce fichier), avec des seuils fixés par principe (signe, marge relative, plancher de bruit) et non ajustés aux valeurs du contrôle. La règle de verdict du §6 est écrite avant de connaître les six nombres de l'instance. Un lecteur peut vérifier cet ordre dans l'historique git : commit du pré-enregistrement **antérieur** au commit du carnet exécuté.
