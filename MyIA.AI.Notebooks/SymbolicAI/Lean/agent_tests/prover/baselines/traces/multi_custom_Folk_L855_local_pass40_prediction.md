[INFO] lane myia-po-2026:CoursIA -- #1453, passe 40 : prédiction écrite avant le lancement

Écrite le 30/12 après 07:30Z, avant le lancement. La passe n'est pas partie. L'heure et l'empreinte de ce fichier sont dans le commentaire de lancement.

## Réglages (mesurés dans le worktree de la passe)

- Départ : le fichier à l'arrêt de la passe 39, pas `main`. `RepeatedGames/Folk.lean`, 867 lignes, 46 367 octets, sha256 `53ac8baafaa807fba0d7a801e00f94ac8adbd9890115c709433c67bb35b38a7c`. Contre le départ de la passe 39 : un seul hunk `732a733,790` (+58 lignes, sha256 `bbe2fc3f…` au départ) — `summable_pickMax` (L733), `residual_tendsto_zero` (L747), `limit_identity` (L765), insérés par la seule mutation acceptée de la passe 39. 37 déclarations (comptage des lignes `theorem|lemma|def|noncomputable def` en tête de ligne). Un seul `sorry` nu dans le code, ligne 855, dans `folk_theorem_discounted` (déclaration à la ligne 825) ; `find_real_sorry_lines` rend `[855]`.
- Cible : ligne 855 de ce fichier. Mode `multi`, **25 itérations**, les cinq rôles sur `local`, `--wall-seconds 7200` (même mur que la passe 39), `LEAN_EXEC_JOBS=1`.
- Code du harnais : branche `feature/1453-passe39-folk-discounted`, tête `2f363e0a41` = `ce3a880092` + les deux commits de PR #35859 (`156a3efda1` = `e1691e3f6a`, `2f363e0a41` = `c355a5967d`) : ancre du trou recalée après insertion acceptée, P5 sur `find_real_sorry_lines`, veto `LOST_PROGRESS` qui compile une preuve complète avant de la rejeter, `try_constructive_existential` sans `IndexError`, détecteur de boucle sur arguments complets. Les 26 tests de la PR passent dans ce worktree (1,75 s).
- Back-end Lean : `native`, épinglé (dry-run : `epingle=native`).
- Mémoire libre : 16 709 Mio à 08:30Z, sous les 20 Gio de l'engagement du 29/12 : un seul `lean.exe` à la fois ; 0 `lean.exe` au contrôle. Façade locale HTTP 200 en 0,11 s, 4 modèles annoncés, modèle demandé `qwen3.6-35b-a3b`. Le fichier de départ est celui qui a été élaboré hors harnais à la fin de la passe 39 (rc 0) ; non recompilé.

## Ce que le modèle reçoit, et ce qu'il ne reçoit pas

Le modèle reçoit le fichier de départ, la ligne cible, les prompts du harnais, puis les réponses du compilateur et de ses propres outils. Rien d'autre.

- L'historique de cette cible et les traces de la passe 39 ont été sortis du worktree avant le lancement (`.prover_history` ne contient aucune entrée `Folk` : 0 ; `prover/traces/` et le `.spans.jsonl` de la passe 39 sont dans le scratch hors dépôt, déjà archivés sur `bg/1453-forensic-po2026`, commit `9d92c11b45`).
- Le contrefactuel d'opérateur de la passe 39 (`rw [mul_comm (|f 0| + |f 1| + |f 2| + |f 3|) (d ^ n)]`) n'est pas dans le fichier : recherche du texte dans `Folk.lean` → absente. Aucun texte de la passe 39 (preuves écartées par le veto, rejeux d'ancre) n'est dans le worktree.
- Le prompt ne porte aucun indice sur l'ordre de la multiplication : le harnais ne modifie pas ses prompts, seule l'erreur de compilation doit l'indiquer.

Moi, j'ai lu le commentaire 8209061855 (résultat de la passe 39) avant d'écrire cette prédiction : elle n'est donc pas aveugle. Ce qu'il décrit n'est recopié ni dans le worktree ni dans le prompt.

## Ce que la passe 39 a réellement fait (trace archivée, relevée par moi)

- 02:03:28Z à 03:00:37Z, rc 0 : arrêt sur le **plafond d'itérations** (10/10, `SearchAgent [iteration_cap]: iter 11 > max 10` à t+2944,2 s), pas sur le mur. `result_kind: no_progress`, sorry 1 → 1, `elapsed_s: 3425.2`, `total_s: 2944.2`, attempts 2, `structural_edits: 1`, `verified_tactic_count: 0`.
- 80 appels de chat (2 427,5 s cumulés), 91 appels d'outil, modèle servi `qwen4-35b-a3b`.
- 6 mutations : **1 acceptée** (`file_replace_lines` L733, t+1880,6 s, 58 lignes, `build_check: passed`) ; 3 en échec et réversées (`file_replace_lines` L797, t+893,1 s ; `file_insert_lines` après L732, t+1533,8 s et t+1679,8 s) ; 2 bloquées LOOP_DETECTED.
- Après l'insertion acceptée, le harnais est resté sur l'ancre 797 : `file_replace_sorry(875)` puis `file_replace_sorry(855)` ×2 → `BLOCKED: line 855 is too far from target sorry at line 797` ; les 2 `submit_tactic` ont rendu `implicit_sorry` (P5 retenait la prose ligne 812, le vrai `sorry` était 855).
- 3 vetos `LOST_PROGRESS` (t+566,7 s, t+688,9 s, t+926,2 s) : textes compilés à la ligne 797 alors juste, 4, 4 puis 2 erreurs. Le troisième, recompilé hors harnais à la vraie ligne 855 : **1 seule erreur** (`mul_le_mul_of_nonneg_left`), et le contrefactuel opérateur (un `rw [mul_comm …]`) compile rc 0, axiomes `[propext, Classical.choice, Quot.sound]` sans `sorryAx`.
- `try_constructive_existential` : un span ERROR isolé (`IndexError`, tools.py:3277).

## Prédiction (supposée, déduite de la trace 39 et des quatre réparations)

Même modèle demandé, même énoncé, mêmes rôles. Différences : le harnais réparé (PR #35859), le départ qui contient les trois lemmes acceptés, 25 itérations au lieu de 10, même mur 7200 s.

1. Première mutation acceptée avant t+1200 s. Estimation : 4 sur 5. (Passe 39 : première tentative à t+893 s, première acceptation à t+1880,6 s ; l'ancre suit maintenant l'insertion.)
2. Mutations acceptées à l'arrêt : entre 1 et 5. Estimation : 3 sur 5. (Passe 39 : 1 en 10 itérations.)
3. La cible : `folk_theorem_discounted` fermée avant le mur, `sorry` de 1 à 0 dans le fichier d'arrêt. Estimation : 3 sur 5.
   - Pourquoi je monte (2 sur 5 en passe 39) : le texte écarté par le veto en passe 39 était à une commutation près d'une preuve complète ; `_keep_complete_proof` compile désormais une preuve complète au lieu de la jeter, et un échec de sonde rend ses erreurs au modèle ; P5 ne vise plus la prose 812 ; l'ancre n'est plus périmée après une insertion acceptée ; 25 itérations au lieu de 10.
   - Pourquoi pas plus : le modèle repart sans mémoire et doit réécrire l'assemblage complet ; en passe 39 il lui a fallu 2 `submit_tactic` et 3 textes vetoés pour approcher la preuve ; le plafond d'itérations était atteint en 2944 s avant le mur.
4. Fichier d'arrêt qui compile hors harnais (rc 0), sans `sorry` autre que celui de la cible si elle n'est pas fermée. Estimation : 17 sur 20.
5. Appels au modèle à l'arrêt : entre 150 et 300. Modèle servi : `qwen4-35b-a3b`, bien que `qwen3.6-35b-a3b` soit demandé. (Passe 39 : 80 appels en 10 itérations sur 2944 s.)

## Ce qui me donnerait tort

- La cible fermée (point 3) : j'aurai sous-estimé la capacité du harnais réparé à finir seul. Toute preuve de la cible sera vérifiée hors harnais (build, puis `#print axioms`) avant d'être annoncée.
- Aucune mutation acceptée en 7200 s, ou moins de 1 : le point 1 tombe.
- Un fichier d'arrêt qui ne compile plus, ou un `sorry` neuf ailleurs que dans la cible : le point 4 tombe. Un `sorry` déplacé ou une conclusion affaiblie n'est pas un progrès.
- Moins de 150 ou plus de 300 appels, ou un autre modèle servi.
- Si la passe n'accepte aucune insertion nouvelle : on arrête sur ce trou et on en choisit un plus petit (critère du coordinateur).

## Ce que je relèverai à la fin

- `run_rc`, heures de début et de fin ; `result_kind`, `final_sorry`, `final_state_verified` du `result.json` du harnais.
- La liste des mutations (acceptées, échouées, bloquées) et son horodatage ; le nombre de vetos `LOST_PROGRESS`, de `complete_proof_kept`, de relocalisations P5.
- Le fichier d'arrêt : lignes, déclarations, lignes `sorry` ; `count_code_sorry.py --json` (`distinct_code_sorry`) ; build hors harnais du fichier d'arrêt.
- Appels au modèle, temps de chat, temps d'outils (spans) ; modèle servi, lu dans la trace.

Fichiers de mesure (hors dépôt) : `.tmp/reprise_16636e09/p36t/a7_p1453/` (`p40_prediction.md`, `p40_run.out`, `p40_run.rc`, `p40_scratch/`), joints aux traces à la fin de la passe.
