# Chantier 1 — tranche A17 : loi V — la seconde attestation (jeu coopératif)

**Épic** : #12204 · **Voie** : table des opérations · **Tranche** : A16 → A17 · **Date** : 2026-12-12

## 1. La question

Le témoin 1 (ICT-46, cellule `1df2880c`) mesure la loi V sur le modèle ontologique : quand deux
coups ouvrent la **même** action, le premier poseur capture la coordonnée (paiement de proposeur
1.0) et l'autre devient simple tiers (0.5) — et **défaire l'ordre ne défait pas cette capture**.

La tranche A16 (#31709) a montré qu'un substrat **sans gains divisibles** — l'argumentation — ne peut
pas porter la loi : le labeling `grounded` est le plus petit point fixe de la fonction
caractéristique de Dung, donc une fonction du graphe seul ; la capture du premier poseur est
**effacée** au point fixe et il ne subsiste qu'une trace transitoire. De là une **condition de
rétrogradation** proposée, falsifiable en une question :

> la loi suppose une ressource **divisible** et un ordre de pose qui **laisse sa trace dans l'état
> final**.

Cette tranche demande si la condition **discrimine** : elle est satisfaite par le témoin 1,
refusée par le substrat d'argumentation. Il faut un troisième cas, où la ressource **est**
divisible et où la trace **persiste** — sur un substrat qui ne soit pas construit pour la loi.

## 2. Protocole

Même forme que le témoin 1 : deux poses qui ouvrent la **même** action, un **témoin négatif** à
ressources disjointes, et les mêmes axes (structure / action / gains / conflits). Ici :

| Axe du témoin 1 | Ici | Lecture |
|---|---|---|
| lexique + actions (union) | la fonction caractéristique `v(S)` du jeu | la **structure** : `v(N)` est-il invariant ? |
| paiements | l'allocation **séquentielle** (chaque joueur prend sa contribution marginale `v(S ∪ {i}) − v(S)`) | les **gains** : l'allocation finale dépend-elle de l'ordre ? |
| conflits de paiement | l'écart entre l'ordre réalisé et l'allocation **symétrique** (valeur de Shapley = moyenne sur les permutations) | l'invariant classique porte le mot « structure » |
| — | le **cœur** du jeu (non vide ssi `v(A) + v(B) ≤ v(AB)` pour deux joueurs) | **pourquoi** le second devient tiers |

Trois jeux :

| Jeu | Origine | `v(A)`, `v(B)`, `v(AB)` | Statut |
|---|---|---|---|
| chevauchement | **construit** ici, pour porter les nombres de la loi | 1.0, 1.0, **1.5** (< 2 : ressource partagée) | cas décisif |
| trésor | **cité** : `ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb`, cellule « Code 2.1 » | 0, 0, 4 (`v(ABC) = 12`) | cas **non construit** |
| additif | **cité** : le témoin négatif de la même série | 1, 2, 3 (= 3 : ressources disjointes) | témoin négatif |

Pré-enregistrement (six prédictions, écrites dans le carnet **avant** l'exécution) : P1 structure
commute · P2 les gains ne commutent pas et le premier poseur emporte 1.0 pendant que le second se
réduit à 0.5 · P3 l'allocation de Shapley est invariante et distincte de chaque ordre réalisé ·
P4 le témoin négatif additif ne laisse **aucune** trace · P5 le jeu du trésor (non construit)
dépend de l'ordre · P6 le cœur du jeu à chevauchement est **vide**, celui du jeu additif ne l'est pas.

## 3. Mesures

Cellule `699c7324` (section 10 du carnet ICT-46), exécutée seule sur le noyau `python3`.

| Axe | Ordre (A, B) | Ordre (B, A) | Commute ? |
|---|---|---|---|
| structure — total `v(N)` | 1.5 | 1.5 | **oui** |
| gains — allocation finale | A = **1.0**, B = **0.5** | A = **0.5**, B = **1.0** | **non** |
| allocation symétrique (Shapley) | A = 0.75, B = 0.75 | A = 0.75, B = 0.75 | **oui** |
| coefficient de Möbius de la paire | `m({A,B}) = −0.5` | idem | négatif : ressource partagée |
| cœur du jeu | **vide** (`1 + 1 = 2 > 1.5`) | idem | — |

Jeu du trésor (non construit), allocations par ordre : (A,B,C) → 0.0 / 4.0 / 8.0 · (A,C,B) →
0.0 / 12.0 / 0.0 · (B,A,C) → 4.0 / 0.0 / 8.0 · (B,C,A) → 8.0 / 0.0 / 4.0 · (C,A,B) → 0.0 / 12.0 /
0.0 · (C,B,A) → 8.0 / 4.0 / 0.0. **Total toujours 12.0.** Shapley : A = 3.33, B = 5.33, C = 3.33.

Jeu additif (témoin négatif) : (1.0, 2.0, 3.0) dans les deux ordres, `m({A,B}) = 0.0` — **aucune
trace**.

Les six assertions exécutables de la cellule sont vertes.

## 4. Verdict

La loi V reçoit sa **seconde attestation**, sur un substrat à gains divisibles et **non construit**
pour elle (le jeu du trésor) : la structure commute (total 12.0 quel que soit l'ordre), les gains
ne commutent pas (B vaut 12.0, 4.0 ou 0.0 selon l'ordre). Sur le jeu construit, les **nombres de la
loi** tombent sans être posés — 1.0 puis 0.5 — parce que `v({A,B}) = 1.5` vaut moins que la somme
des valeurs individuelles.

Le **cœur vide** (P6) donne la raison du « second devient tiers » : un jeu à deux joueurs n'admet de
partage efficace invariant que si `v(A) + v(B) ≤ v(AB)` ; ici `2 > 1.5`. **Le chevauchement ne
laisse pas la place à un partage invariant** — il faut que quelqu'un soit réduit. L'allocation
symétrique (0.75, 0.75) est efficace mais **n'est pas dans le cœur** (0.75 < 1) : aucune lecture
invariante n'est un partage acceptable. Sur le jeu additif, le cœur n'est pas vide et l'allocation
séquentielle **est** l'unique partage efficace — plus aucune trace.

La condition de rétrogradation est donc **discriminante** : satisfaite par les deux attestations
(témoin 1, et celle-ci), refusée par les deux contrôles (A16 : capture effacée au point fixe ; ici :
ressources disjointes, `m({A,B}) = 0`).

## 5. Ce que cette tranche ne fait pas

- Elle ne **confirme pas** la loi au sens d'une preuve générale : le jeu à chevauchement est
  **construit** pour porter les nombres de la loi (le code le dit), et le seul cas non construit est
  le jeu du trésor, dont la trace est plus grossière mais réelle. Le parallèle est une
  **réification** (la loi prend la forme d'un résultat classique), pas une explication causale.
- Elle ne modifie **pas** la série `GameTheory/SocialChoice` : les valeurs du jeu du trésor et le
  témoin négatif additif sont **cités**, pas réécrits.
- Elle ne touche ni ICT-46 aux autres sections, ni la série « lentille » (36c/36d/36e/36f/36g/36h),
  ni l'argumentation (A16).
- La question d admitting du **cœur à plus de deux joueurs** n'est pas traitée ici (le critère
  utilisé est le cas à deux joueurs, suffisant pour la démonstration) : c'est un prolongement, pas
  une omission.

## 6. Suite nommée

La condition de rétrogradation est désormais testée sur deux cas positifs et deux contrôles. Le
prochain candidat utile n'est plus un autre substrat mais **la condition elle-même, rendue
exécutable** : un organe qui, sur un couple de transformations, affiche « partage invariant
possible / impossible » au sens du cœur, pour que la loi V cesse d'être une assertion et devienne
une **vérification**. C'est un grain d'outillage (hors périmètre de cette tranche).

## 7. Traçabilité

| Élément | Emplacement |
|---|---|
| Témoin 1 (cellule d'origine) | `ICT-46-Strate7-FreeCoordinates-Python.ipynb`, cellule `1df2880c` |
| Pré-enregistrement (A17) | même carnet, cellule `3f776540` |
| Mesure A17 | même carnet, cellule `699c7324` (exécutée, `execution_count` 9) |
| Lecture A17 | même carnet, cellule `886c3fef` |
| Tranche A16 (témoin de contrôle) | `12204-ict-chantier-1-a16.md`, PR #31709 |
| Organe du premier témoin | `ict/free_coordinates.py`, `compose_ontology` (264), `composition_report` (275) |
| Organe du substrat de contrôle | `ict/argumentation.py`, `grounded_labeling` (112), `preferred_extensions` (185), `belief_trajectory` (226) |
| Valeurs citées (trésor, additif) | `GameTheory/SocialChoice/ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb`, cellules « Code 1.1 » et « Code 2.1 » |
