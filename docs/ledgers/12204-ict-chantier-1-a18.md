# Chantier 1 — tranche A18 : loi V — l'ordre et le sort du second sont deux énoncés

**Épic** : #12204 · **Voie** : table des opérations · **Tranche** : A17 → A18 · **Date** : 2026-12-22

**Cadre** : l'Epic [#32077](https://github.com/jsboige/CoursIA/issues/32077) relie les questions de
partage entre séries ; cette tranche reste dans le chantier 1 et ne tranche rien pour lui.

## 1. La question

La tranche A17 donne à la loi V une seconde attestation, sur deux jeux coopératifs : un jeu à
chevauchement, construit pour porter les nombres de la loi, et le jeu du trésor, repris de la série
`GameTheory/SocialChoice`. Elle demande en conclusion que la condition devienne une **vérification
exécutable**.

En l'écrivant, on trouve que les deux jeux n'attestent pas la même chose. Au chevauchement, le
second touche moins (1.0 puis 0.5). Au trésor, il touche plus : B reçoit 0 en premier, 4 en
deuxième, 12 en dernier. La loi V réunissait deux énoncés sous un seul nom :

- **ordre** : l'allocation finale dépend de l'ordre d'entrée ;
- **réduction** : entrer second fait perdre.

Cette tranche les sépare, mesure ce qui les relie, et cherche un témoin de la réduction dont les
nombres ne sont pas choisis pour la loi.

À deux joueurs, la relecture du 14/12 sur l'Epic avait posé la distinction par le coefficient de
Möbius de la paire : non nul, les gains ne commutent pas ; négatif, le second est réduit. Elle
demandait le contrôle manquant (coefficient positif) et un critère qui vaille à tout nombre de
joueurs.

## 2. Protocole

L'observable est la **différence seconde** du jeu, pour deux joueurs `i`, `j` et une coalition `S`
déjà formée sans eux :

```text
Delta_ij v(S) = v(S + i + j) − v(S + i) − v(S + j) + v(S)
```

**Lemme d'échange** : si `i` et `j` entrent l'un après l'autre à partir de `S`, entrer second plutôt
que premier change le gain de chacun d'exactement `Delta_ij v(S)`, et ne change celui de personne
d'autre. Le signe donne donc le sort du second, contexte par contexte.

| Étape | Substrat | Rôle |
|---|---|---|
| Contrôle du lemme | trois jeux à deux joueurs, `v(A) = v(B) = 1`, paire à 1.5, 2.0 et 3.0 | un cas par signe |
| Relecture | jeu du trésor | attestation non construite d'A17 |
| Recensement | tous les jeux à 2 joueurs (valeurs entières de 0 à 5) et à 3 joueurs (de 0 à 2) | le cœur vide est-il un diagnostic de la réduction ? |
| Témoin | Assemblée nationale 2024, `create_voting_game_assembly` de `GameTheory/cooperative_games` | des poids non choisis pour la loi |

À deux joueurs, avec `S` vide, `Delta_AB v` **est** ce coefficient de Möbius. Au-delà, c'est la somme
des coefficients `m(T + i + j)` pour toutes les parties `T` de `S`. Quatre formes du même fait en
découlent, rejouées par les tests de deux à quatre joueurs : toutes les différences secondes sont nulles,
tous les ordres donnent la même allocation, le jeu est additif, tous les coefficients de Möbius
d'ordre 2 et plus sont nuls. La récursion est celle de `ChoixSocial-06b`, cité et non modifié.

**Sans pré-enregistrement** : les attendus sont déduits du lemme, et les mesures ont été explorées
avant la rédaction. Le carnet le dit.

**Organes** : le jeu, la valeur de Shapley et le critère du cœur viennent de
`GameTheory/cooperative_games`. Le module neuf `ict/order_interaction.py` n'ajoute que la différence
seconde et son signe. L'organe natif `GroupValueTable.complementarity` publie une **moyenne** de ces
différences, qui efface justement l'information cherchée ici.

## 3. Mesures

Carnet ICT-46, section 11, cellules « Code 11.1 » et « Code 11.2 », carnet ré-exécuté en entier.

| Jeu | Différences secondes | Le second | Cœur |
|---|---|---|---|
| Paire à 1.5 | −0.5 | perd toujours | vide |
| Paire à 2.0 | 0 | indifférent (jeu additif) | non vide |
| Paire à 3.0 | +1.0 | gagne toujours | non vide |
| Trésor | de 0 à +8 | ne perd **jamais** | non vide |
| Trois joueurs, paires à 1, total à 1.5 | +1 et −0.5 | perd dans 3 contextes | **non vide** |
| Assemblée 2024 (80 contextes) | −1 dans 12, +1 dans 12 | perd ou gagne selon le contexte | vide |

Recensement, en nombre de jeux :

| Le second | 2 joueurs, cœur vide | 2 joueurs, non vide | 3 joueurs, cœur vide | 3 joueurs, non vide |
|---|---|---|---|---|
| indifférent (additif) | 0 | 21 | 0 | 10 |
| ne perd jamais | 0 | 35 | 0 | 27 |
| ne gagne jamais | 160 | 0 | 420 | 0 |
| perd ou gagne selon le contexte | 0 | 0 | 1610 | **120** |

À l'Assemblée, les 120 ordres d'entrée ne donnent que trois allocations : le bloc décisif est NFP,
Ensemble ou RN, 40 fois chacun, jamais LR ni Autres. Pour la paire NFP et Ensemble, le second gagne
si RN est absent et perd si RN est déjà là.

## 4. Verdict

La loi V tient en deux lignes, chacune avec son critère :

1. **Ordre** — les gains ne dépendent pas de l'ordre **si et seulement si** toutes les différences
   secondes sont nulles, c'est-à-dire si le jeu est additif. Attestée par le témoin 1, le
   chevauchement, le trésor et l'Assemblée.
2. **Réduction** — à partir de `S`, le second est réduit **si et seulement si**
   `Delta_ij v(S) < 0`. Attestée par le témoin 1, le chevauchement et l'Assemblée. **Le trésor ne
   l'atteste pas.** C'est une propriété de la paire et du contexte, pas du jeu entier.

**Ce qui corrige A17.** La condition écrite en A16 (ressource divisible, ordre qui laisse sa trace
dans l'état final) sépare bien les jeux où l'ordre se voit des autres. Elle ne prédit pas la
réduction, donc « satisfaite par les deux attestations » ne vaut que pour la première ligne. Le cœur
vide, présenté comme la raison du « second devient tiers », est un diagnostic exact à **deux**
joueurs seulement.

**Ce qui reste vrai à tout nombre de joueurs**, démontré dans le carnet : si le second ne perd
jamais, le cœur n'est pas vide ; s'il ne gagne jamais et que le jeu n'est pas additif, le cœur est
vide. Entre les deux, le cœur se calcule.

**Condition de rétrogradation de la ligne « réduction »** (exécutable) : un jeu fini où
`order_verdict` rend une différence seconde négative alors que le second, à partir du même `S`, ne
touche pas moins que le premier. Le lemme l'exclut ; `test_order_interaction.py` le rejoue sur des
jeux tirés au hasard, de deux à cinq joueurs.

## 5. Ce que cette tranche ne fait pas

- Elle ne **statue pas** sur la table des opérations : elle réécrit une loi et ses témoins.
- Elle ne modifie ni les cellules de la section 10, ni la série `GameTheory/SocialChoice`, ni les
  carnets 36c à 36h.
- Le jeu de l'Assemblée est un modèle de **vote** : cinq blocs indivisibles, majorité absolue,
  aucune affinité. Il ne décrit pas une négociation.
- Les proportions du recensement à trois joueurs dépendent de la grille de valeurs. Seuls les zéros
  du tableau sont démontrés.
- Les faits sur le cœur sont **redémontrés** dans le carnet et non attribués : les sources
  historiques ne sont pas dans la bibliographie partagée.

## 6. Suite nommée

L'énoncé « tous les vecteurs marginaux coïncident si et seulement si le jeu est additif » est court et
candidat à une preuve Lean, appuyée sur `ChoixSocial-06b-Mobius-Coalitions-Lean-Python.ipynb`. Il
n'est démontré ici que dans le texte du carnet et vérifié par les tests.

La promotion de la loi V et l'opération `institutionnaliser` restent à statuer : l'Epic reste ouverte.

Le modèle ontologique du témoin 1 n'est pas un jeu coopératif : sa réduction (1.0 puis 0.5) est lue
sur `composition_report`, pas sur une différence seconde. Le relier demande d'écrire quel jeu
coopératif une suite de coups ontologiques définit. Tant que ce pont manque, les deux substrats
partagent la même forme de loi, pas le même organe.

## 7. Traçabilité

| Élément | Emplacement |
|---|---|
| Section 11 | `ICT-46-Strate7-FreeCoordinates-Python.ipynb`, entre la lecture d'A17 (`886c3fef`) et l'encart Mathlib (`24e71991`) |
| Organe | `ICT-Series/ict/order_interaction.py` : `pair_interactions`, `mobius_coefficients`, `marginal_vectors`, `order_verdict` |
| Tests | `ICT-Series/ict/tests/test_order_interaction.py` (26 tests) |
| Jeu, Shapley, cœur | `GameTheory/cooperative_games` : `CoalitionGame`, `shapley_value_exact`, `bondareva_shapley_condition` |
| Assemblée 2024 | `GameTheory/cooperative_games/french_politics.py`, `create_voting_game_assembly` |
| Tranche précédente | [`12204-ict-chantier-1-a17.md`](12204-ict-chantier-1-a17.md), PR #31711 |
