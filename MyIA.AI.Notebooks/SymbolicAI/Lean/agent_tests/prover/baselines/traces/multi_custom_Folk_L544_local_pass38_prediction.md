[INFO] lane myia-po-2026:CoursIA -- #1453, passe 38 : prédiction écrite avant le lancement

Écrit le 29/12 entre 18:55Z et 19:05Z, avant le lancement. La passe n'est pas partie : #35676 restait à fusionner (lue à 18:58:50Z : OPEN, APPROVED, BLOCKED).

## Réglages

- Cible inchangée : `RepeatedGames/Folk.lean:544`, `folk_theorem_discounted`. Mode `multi`, 10 itérations, les cinq rôles sur `local`, `--wall-seconds 3600`. Code du harnais : `main` après fusion de #35676 (garde commentaire, sonde d'environnement, mur du lanceur).
- Un réglage en plus : `LEAN_EXEC_JOBS=1`. 14,9 Gio de mémoire libre à 18:54Z ; l'engagement du 29/12 demande un seul `lean.exe` sous 20 Gio. Coût mesuré nul : le rebat est une chaîne linéaire (`Folk` 64 s, puis `Perfect` 35 s, puis la racine 22 s, build de référence du 29/12).
- Avant lancement : build de référence vert (18:37:23Z, `sorry` sur `folk_theorem_discounted` dans `Folk.lean` et `Folk_en.lean`), façade locale joignable (18:39:59Z).

## Ce que la passe 37 a réellement fait (trace archivée)

- 23 appels au modèle (673 s), 5 insertions (259 s, builds compris), 0 lemme ajouté à l'environnement.
- Première insertion après la ligne 513, entre la docstring et le théorème : 11 erreurs, annulée.
- Les quatre suivantes (lignes 511, 573, 592, 661) : toutes dans la docstring (lignes 482 à 513). Jamais compilées ; le build « passed ».

## Mesures hors harnais (29/12, vérifié avec Lean)

J'ai placé les quatre blocs de la passe 37 après la ligne 481, là où la garde enverra désormais l'insertion. Fichier hors du lac, élaboré par `lake env lean`, rien écrit dans le lac.

1. 18:55Z, tel quel : le build échoue, 6 erreurs.
   - `folkStepWeights_sum` : `positivity` ne prouve pas `d ≠ 0` à partir de `0 ≤ d`. L'énoncé est faux en `d = 0` (poids `(1, 0, 0, 0)` : la somme après l'étape vaut 0).
   - `folkStepWeights_nonneg` : faux pour `d < 3/4` (contre-exemple : `d = 1/2`, quatre poids de `1/4`, le quatrième poids devient `-1/2`). Deux erreurs de preuve en plus.
   - `folkStep_pivot_row`, `folkStep_pivot_col` : la preuve de `0 < d` laisse un but `False`.
   - `folkStates_invariants` : le `show` n'est pas définitionnel.
2. 19:04:20Z, avec des corrections ciblées : 0 erreur. Les 11 noms déclarés sont trouvés par `#check` ; un seul `sorry` reste, celui de la cible. Corrections portées : énoncés renforcés (`0 < d` partout, `3/4 ≤ d` et la somme pour `folkStepWeights_nonneg`), une dizaine de lignes de preuve retouchées.
3. Les deux contre-exemples ci-dessus sont prouvés par `norm_num`.

Lecture : le plan de la passe 37 n'était pas loin d'être correct, mais aucune de ses lignes n'avait été vue par le compilateur.

## Prédiction (supposé, déduite de la trace 37 et des mesures ci-dessus)

Valable si le modèle suit le même plan qu'en passe 37 (même modèle, même énoncé, mêmes rôles).

1. Au moins un refus de la garde : l'insertion après la ligne 511 sera refusée, avec « Insert after line 481 instead ». Estimation : 4 sur 5.
2. La première insertion acceptée par la garde échoue au build sur une vraie erreur du compilateur. La plus probable : `d ≠ 0` non prouvable dans `folkStepWeights_sum`. Estimation : 4 sur 5.
3. Quel lemme avance : `folkStepWeights_sum` (l'étape de poids garde la somme 1), avec les six définitions de son bloc (`FolkWeights`, `folkDotRow`, `folkDotCol`, `folkStepWeights`, `folkStepAction`, `folkStates`). C'est le premier lemme du plan et il demande un seul changement d'hypothèse. Probabilité qu'il soit réellement dans l'environnement à l'arrêt : 1 sur 2.
4. Ensuite `folkStepWeights_nonneg`, puis les deux identités de pivot, qui compilent dès que l'hypothèse est `0 < d`. Probabilité qu'au moins l'un de ces trois lemmes soit présent : 1 sur 3.
5. Au moins un nom déclaré réellement présent à l'arrêt : 3 sur 5.
6. Ce qui n'avance pas : la cible. `folk_theorem_discounted` garde son `sorry` (1 vers 1). Estimation : 9 sur 10.
7. Appels au modèle à l'arrêt : entre 40 et 90. Modèle servi : `qwen4-35b-a3b`, bien que `qwen3.6-35b-a3b` soit demandé.

## Ce qui me donnerait tort

- Aucun nom déclaré présent à l'arrêt : les points 3, 4 et 5 tombent.
- La cible fermée, ou une preuve de la cible proposée : j'aurais sous-estimé le harnais. Toute preuve de la cible sera vérifiée hors harnais (build, puis `#print axioms`) avant d'être annoncée.
- Aucun refus `comment_guard` dans la trace, ou une première insertion acceptée dont le build passe du premier coup.
- Moins de 40 ou plus de 90 appels au modèle, ou un autre modèle servi.

## Ce que je relèverai à la fin

Trois nombres, lus dans la trace : le nombre de noms déclarés réellement présents (sondes `environment_check` à `present`), le nombre de refus `comment_guard`, le nombre de builds ayant échoué après une insertion acceptée. Si aucun nom n'est présent, le point de décrochage se lira dans les erreurs montrées au modèle après ces builds.

Fichiers de mesure (hors dépôt, joins aux traces à la fin de la passe) : `.tmp/reprise_16636e09/p36t/a7_p1453/p38_scratch/`, `Folk_probe.lean` tel quel et `Folk_probe4.lean` corrigé, sorties `probe*.out`.
