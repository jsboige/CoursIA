[INFO] lane myia-po-2026:CoursIA -- #1453, passe 39 : prédiction écrite avant le lancement

Écrit le 30/12 après 01:59Z, avant le lancement. La passe n'est pas partie. L'heure et l'empreinte de ce fichier sont dans le commentaire de lancement.

## Réglages (mesurés dans le worktree de la passe)

- Départ : le fichier à l'arrêt de la passe 38, pas `main`. `RepeatedGames/Folk.lean`, 809 lignes, 43 149 octets, sha256 `bbe2fc3f1c6c24ff3625d4a48ac061db6712b3ae44af6ce3bd2b40e8595b7084`. Contre `main` : 253 lignes ajoutées, 0 retirée ; 34 déclarations (13 sur `main`, 21 apportées par la passe 38). Un seul `sorry` nu dans le code, ligne 797, dans `folk_theorem_discounted` (déclaration à la ligne 767).
- Cible : ligne 797 de ce fichier. Mode `multi`, 10 itérations, les cinq rôles sur `local`, `--wall-seconds 7200` (le double de la passe 38), `LEAN_EXEC_JOBS=1` (mesuré : 5 jobs par défaut, 1 avec la variable).
- Code du harnais : `ce3a880092`, postérieur à `520c7876dc` (fusion de #35711). Worktree `D:/Dev/CoursIA-1453-passe39`, branche `feature/1453-passe39-folk-discounted`.
- Back-end Lean : `native`, épinglé (dry-run : `epingle=native`).
- Mémoire libre : 15 530 Mio à 01:51Z, sous les 20 Gio de l'engagement du 29/12 : un seul `lean.exe` à la fois.
- Avant lancement : build de référence vert (01:39:24Z à 01:49:17Z, 593 s, 3020 jobs, rc 0 ; un seul avertissement « declaration uses sorry », `Folk.lean:767`). Façade locale joignable (HTTP 200), modèle demandé `qwen3.6-35b-a3b`.

## Ce que le modèle reçoit, et ce qu'il ne reçoit pas

Le modèle reçoit le fichier de départ, la ligne cible, les prompts du harnais, puis les réponses du compilateur et de ses propres outils. Rien d'autre : le worktree est neuf, son `.prover_history` ne contient aucune entrée `Folk`, aucune trace `Folk` n'y est suivie, et `Folk.lean` est le seul fichier suivi qui contienne les noms des 21 déclarations de la passe 38.

Moi, j'ai lu le commentaire 8205731748 (verdict de la passe 38 et réglages) avant d'écrire cette prédiction : elle n'est donc pas aveugle. Les morceaux de preuve qu'il décrit n'y sont pas recopiés, ne sont écrits nulle part dans le worktree et ne seront donnés au modèle à aucun moment de cette passe.

## Ce que la passe 38 a réellement fait (trace archivée, relevée par moi dans `6a19fca5d2`)

- Mur d'horloge atteint : `run_rc=124`, 21:44:29Z à 22:44:39Z, état final non vérifié par le harnais à l'arrêt.
- 17 mutations, de t+696 s à t+2812 s : 5 acceptées, 9 échouées puis annulées, 3 bloquées par la garde de boucle. Une tentative toutes les 132 s en moyenne. Aucune tentative entre t+2812 s et le mur (788 s).
- Les 5 acceptées : t+1123 s, 6 déclarations (`pickMax` à `weightSeq_sum`) ; t+1479 s, `weightSeq_nonneg` ; t+1642 s, `residual_identity`, `residual_formula` ; t+2522 s, 10 déclarations (`actionOf` à `finite_identity_row`) ; t+2812 s, `finite_identity`, `residual_bound`.
- Hors harnais : le fichier d'arrêt a été élaboré le 29/12 (rc 0) et recompilé ce jour dans le worktree de la passe 39 (`lake build -Kjobs=1 RepeatedGames`, rc 0, 593 s). Ses 21 déclarations sont dans l'environnement.
- Modèle servi en passe 38 : `qwen4-35b-a3b`, 47 appels sur 47.

## Prédiction (supposée, déduite de la trace 38)

Même modèle demandé, même énoncé, mêmes rôles. Deux différences : le mur (7200 s au lieu de 3600 s) et le point de départ, qui contient déjà les 21 déclarations.

1. Première mutation acceptée avant t+1800 s. Estimation : 17 sur 20. (Passe 38 : première tentative à t+696 s, première acceptation à t+1123 s.)
2. Mutations acceptées à l'arrêt : entre 5 et 12. Estimation : 3 sur 5. (Passe 38 : 5 en 2117 s, 5 sur 17 tentatives.)
3. La cible : `folk_theorem_discounted` fermée avant le mur, `sorry` de 1 à 0 dans le fichier d'arrêt. Estimation : 2 sur 5. En passe 38, j'avais estimé à 9 sur 10 qu'elle garde son `sorry`, et c'est ce qui s'est produit.
   - Pourquoi je monte : le départ contient 21 déclarations que le compilateur a déjà vues, le temps double, et la trace 38 s'arrête sur une réponse du TacticAgent qui annonce le remplacement du `sorry` par la construction et le passage à la limite.
   - Pourquoi je ne monte pas plus : 9 tentatives sur 17 ont échoué en passe 38, la garde de boucle a bloqué 3 fois, et le modèle repart sans mémoire : il doit relire le fichier et retrouver seul les morceaux restants, dont le plus long est l'assemblage final.
4. Fichier d'arrêt qui compile hors harnais (rc 0), sans `sorry` autre que celui de la cible si elle n'est pas fermée. Estimation : 17 sur 20.
5. Appels au modèle à l'arrêt : entre 80 et 150. (Passe 38 : 47 en 3600 s.) Modèle servi : `qwen4-35b-a3b`, bien que `qwen3.6-35b-a3b` soit demandé, comme en passe 38.

## Ce qui me donnerait tort

- La cible fermée (point 3) : j'aurai sous-estimé la capacité du harnais à finir seul. Toute preuve de la cible sera vérifiée hors harnais (build, puis `#print axioms`) avant d'être annoncée, et la PR de preuve suivra les conditions du commentaire 8205731748.
- Aucune mutation acceptée en 7200 s, ou moins de 5 : les points 1 et 2 tombent.
- Un fichier d'arrêt qui ne compile plus, ou un `sorry` neuf ailleurs que dans la cible : le point 4 tombe. Un `sorry` déplacé ou une conclusion affaiblie n'est pas un progrès et je le compterai comme tel.
- Moins de 80 ou plus de 150 appels, ou un autre modèle servi.

## Ce que je relèverai à la fin

- `run_rc`, heures de début et de fin ; `result_kind`, `final_sorry`, `final_state_verified` du `result.json` du harnais.
- La liste des mutations (acceptées, échouées, bloquées) et son horodatage.
- Le fichier d'arrêt : lignes, déclarations, lignes `sorry` ; `count_code_sorry.py --json` (`distinct_code_sorry`) ; build hors harnais du fichier d'arrêt.
- Appels au modèle, temps de chat, temps d'outils (spans) ; modèle servi, lu dans la trace.

Fichiers de mesure (hors dépôt) : `.tmp/reprise_16636e09/p36t/a7_p1453/` (`p39_prediction.md`, `p39_run.out`, `p39_run.rc`, `p39_scratch/`), joints aux traces à la fin de la passe.
