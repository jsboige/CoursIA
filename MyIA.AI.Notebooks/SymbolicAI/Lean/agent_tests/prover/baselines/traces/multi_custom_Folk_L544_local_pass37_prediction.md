# Passe 37 (#1453) — prediction ecrite avant le lancement

Lane : myia-po-2026:CoursIA · ecrit le 2026-12-28T18:07Z (horloge lue) · DM ai-01 `ai01-20261228T1730-passe37` (reglages approuves, inchanges).

## Cible

`MyIA.AI.Notebooks/GameTheory/Dynamics/dynamics_lean/RepeatedGames/Folk.lean:544` — `folk_theorem_discounted` (dernier `sorry` du lac dynamics apres #35160 ; jumeau `Folk_en.lean`).
Portee declaree STRETCH dans le lac (lakefile.lean l.15, README) : existence d'une trajectoire d'actions conjointes realisant le vecteur de paiement cible comme paiement moyen actualise, pour tout d assez proche de 1 (Fudenberg–Maskin 1986). Le commentaire du source annonce « preuve de plusieurs pages, pas une seule tactique ».

## Reglages (une seule passe)

- Mode multi, cinq roles locaux (coordonnateur, recherche, tactique, critique, + diagnostic selon harnais), provider `local`.
- 10 iterations, 1 200 s de mur (`--workflow-timeout 1200`).
- Arbre : worktree clairseme `D:/Dev/CoursIA-35195-ceilings`, branche `feature/1453-passe37-folk-discounted` depuis `origin/main` `8666d85a96`.
- Paquets Lean : copie privee (robocopy) du depot natif WSL `/home/jesse/HopfProblem/.lake/packages` (toolchain v4.33.0, Mathlib `db584cd6d46c`, 9/9 revisions du manifeste, 8 322 oleans Mathlib) ; aucune jonction vers un cache partage. 3 liens symboliques non copies (2 scripts de bench Mathlib, 1 README Batteries), sans effet sur le build.
- Backend `native` epingle par l'organe `lean_exec.py` pour ce lac (premier ecrivain), build de reference `lake build RepeatedGames` borne avant le lancement.

## Prediction (attendu honnete)

Niveau de croyance : SUPPOSE, par analogie avec les passes precedentes sur des cibles STRETCH — aucune mesure sur cette cible.

1. Mur probable : aucune preuve complete dans le budget. Resultat attendu le plus frequent : `no_progress` (`sorry 1 -> 1`), ou une preuve refusee par une garde (bare `sorry`, mutation d'enonce).
2. Si une preuve est proposee : elle passera par `file_replace_sorry` ou `file_insert_lines` plus que par `submit-tactic`, comme a la passe 36 ; verifier hors harnais (build reel du module + `#print axioms`) avant toute conclusion, dans les deux sens.
3. Modele servi : noter le modele reellement servi par la facade (a la passe 36 : demande `qwen3.6-35b-a3b`, servi `qwen4-35b-a3b`), pas le seul modele demande.
4. Aucune comparaison directe avec la passe 36 : cible differente (Panel.lean:88, ancre declaree) ; les chiffres ne se rangent pas dans la meme serie.

## Ce qui compte comme resultat

- Une preuve qui compile sur le module reel (0 `sorry` sur la declaration, axiomes limites a `propext, Classical.choice, Quot.sound`), livree en PR FR + `_en`, comptee par `count_code_sorry.py`.
- Sinon : le chemin de la trace sur #1453, meme en cas d'echec (attendu d'ai-01 : « j'arbitre sur la trace, pas sur le resume »).

## Projection de suivi (ajoutee au lancement, horloge lue 18:31Z)

- Duree : 1 200 s de mur au plus, imposee par `timeout 1200` autour du lanceur (le lanceur `prover/run_prover_bg.py` n'a pas d'option de mur ; la ligne « `--workflow-timeout 1200` » ci-dessus decrit donc le reglage, pas une option passee). Provenance : DM ai-01 `ai01-20261228T1730-passe37`, « 10 iterations, 1 200 s ».
- Unite de progres reel : les spans de chat dans `prover/baselines/traces/multi_custom_Folk_L544_local_<horodatage>.spans.jsonl` (worktree de la passe), et le verdict `multi_custom_Folk_L544_local_result.json`. Un run termine par le mur (sortie 124) garde ses spans.
- Ritme : aucune lecture pendant le run ; la notification de fin de tache est le seul observateur. Sorties : `p37_run.out`, `p37_run.rc`.
- Avant le lancement, mesure : build de reference `lake build RepeatedGames` reussi (3 020 taches, 497,2 s, `sorry` attendu signale a `Folk.lean:514` et `Folk_en.lean:531`) ; facade locale HTTP 200, modele demande `qwen3.6-35b-a3b` present dans la liste des 4 modeles servis.
