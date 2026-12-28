# Lean axiom coverage — proof-integrity gate triage (per #8738 step 3)

> REFERENCE — vivante — dernière révision 2026-12-28

**Issue de référence** : [#8738](https://github.com/jsboige/CoursIA/issues/8738) (proof-integrity gate multiline parse, parser fix livré via PR #8740 c.947 MERGED 2026-07-28).
**Cycle-id de production** : c.948 (worker po-2023, lane `myia-po-2023:CoursIA-2`).
**Mesure** : `git grep -E` sur le commit `35e1258df` (origin/main HEAD), 2026-07-29.

Ce doc est la **preuve d'acceptance step 3** du ticket #8738 (« Les 10 lakes cables re-mesures ; chaque rouge soit corrige, soit whitelist avec issue nommee »). État constaté : **1 lake câblé** (knot_lean), **22 lakes** sur disque (cf `find MyIA.AI.Notebooks -name "lakefile.lean"` filtré des vendored `.lake/packages/`). Le présent triage classe chaque lake par exposition aux axiomes que la proof-integrity gate traite comme `forbidden` après la livraison de #8740.

## 0. Mesure vivante — `axiom_coverage.py` (#18038)

Depuis la migration matrice (#13751 et suivantes), la couverture du gate se lit dans le manifeste `scripts/lean/ci_lakes.json` : un lake y est **câblé** s'il porte `axiom-target-modules` (le step `Proof integrity` de `lean-build.yml` ne tourne que pour lui). La commande unique, réexécutable par un reviewer pour trancher B.3 sans enquête :

```bash
python scripts/lean/axiom_coverage.py            # table + verdicts (WIRED / WIRED-DEAD / BARE / NOT-APPLICABLE)
python scripts/lean/axiom_coverage.py --json     # pour dossier/CI
```

Elle vérifie de surcroît que chaque module **explicitement** nommé existe sur disque (notation pointée du manifeste ↔ chemin `.lean`) — un `WIRED-DEAD` dénonce un vert hors-cible (cas #8782). L'état vivant est celui de la commande (le compte des wired/bare dérive à chaque câblage, il ne se recopie pas en prose — #9377) ; au 2026-09-27 il était de **2 wired** (`gametheory` à liste explicite vérifiée sur disque, `serre100` passe-partout `*`) et **18 bare** — gap de naissance constaté par #17097, câblage progressif suivi par #18038. Le triage statique §2-3 ci-dessous date de la pré-matrice (22 lakes sur disque, grep-firsthand) et reste valable comme exposition *par lake* ; la colonne « câblé » qu'il portait est supplantée par la commande.

**Le quatrième verdict — `NOT-APPLICABLE` (#24092, 2026-11-02).** La tranche #22519 a laissé deux lakes **sans gate par décision écrite** (§4.1) parce qu'ils ne déclarent rien d'énumérable. Le census les comptait pourtant `BARE`, c'est-à-dire « à câbler » — et la première lane qui a suivi ce verdict a produit une jambe rouge permanente (`axiom-target-modules: "*"` sur `conway_cgt_lean` : `FAIL: lake-level non-vacuity -- all module(s) enumerated zero declarations`, job `125031198506`). Le census distingue désormais les deux états **avec l'énumérateur du gate lui-même** (`lean_server._enumerate_module_declarations` / `_classify_empty_enumeration`, chargé par le même chemin que `axiom_check_step.py` — jamais un second lexique de mots-clés, qui dériverait du premier : la première version comptait les `example` et rendait `mathlib_examples` « câblable »). `NOT-APPLICABLE` exige `declaration_free_module` sur **tous** les modules : un `source_not_found` (checkout partiel) ou un `all_private_declarations` reste `BARE`, à instruire. **Ce classement suit le contenu du module, il ne l'exonère pas d'un contrôle de code réel** : un module dont le code passerait massivement en commentaire lirait `NOT-APPLICABLE` au lieu de `BARE`, et le gate ne tourne pas sur ces lakes par construction — c'est pourquoi §4.1 les nomme un par un, et pourquoi une entrée nouvelle dans cette classe demande une lecture, pas un classement automatique. État mesuré sur `origin/main` au 2026-11-02 : **31 wired, 0 wired-dead, 0 bare, 2 sans déclaration** — le zéro de `BARE` n'est pas une case vide, c'est la vérification que la décision de §4.1 est complète. Ce zéro a cédé le 2026-11-08 : la marche Axler (#24871) a donné des déclarations nommées à `mathlib_examples`, que le census a rendu `BARE` ; #25154 l'a recâblé, et la mesure de ce jour est de **34 wired, 0 bare, 1 sans déclaration** (`conway_cgt_lean`).

**La clé `axiom-declarations` — les commandes `#print axioms` exécutées (#29362).** L'énumération ne voit que ce qu'un module **déclare** : une commande `#print axioms <nom>` vivante n'est ni une déclaration ni un `sorry`, donc la porte ne l'a jamais exécutée. Un fichier témoin (des imports et des commandes) énumère à zéro, et la porte le décrit au lieu de l'interroger ; une commande qui nomme un théorème importé reste tout aussi non exécutée dans un module qui déclare. Un lake qui porte `axiom-declarations` (noms qualifiés, séparés par des virgules) fait transmettre la liste à **chaque** module cible par la matrice, l'action composite et le workflow réutilisable (`AXIOM_DECLARATIONS` → `LeanVerifier.check_axioms(..., witness_declarations=...)`). Un module ne sonde que les noms que **sa propre source** nomme par une commande vivante, **en plus** de son énumération et jamais à sa place : une liste fermée ferait perdre l'audit des déclarations d'un lake mixte, et échouerait sur tout module n'important pas le nom épinglé. Trois fermetures : un nom porté qui ne résout pas rougit ; une pin qu'aucun module cible ne porte rougit (configuration morte) ; sans la clé, le comportement est inchangé. Le verdict d'une commande exécutée se lit comme celui de toute déclaration : un axiome hors liste blanche se corrige, ou s'inscrit dans `axiom-allow-axioms` avec sa raison écrite. Le résidu des lakes sans clé est compté par `scripts/lean/tests/test_axiom_declarations_manifest.py` (instantané daté : une commande nouvelle rougit jusqu'à ce qu'on l'épingle ou qu'on mette l'instantané à jour) ; suivi : #29546.

**Le reliquat épinglé (#29546, 2026-12-09).** Les cinq lakes qui portaient le résidu mesuré le 2026-12-03 portent désormais leur clé : `compression` (27 commandes), `sensitivity` (7), `kls` (5), `busybeaver` (4), `covering` (2). Trois d'entre eux écrivent leurs commandes en forme courte sous un `open` : la pin y est donc qualifiée, seule forme qui résout après le `import <module>` nu de la sonde (`compression` → `CompressionLean.*`). L'instantané du census est vide, et la couverture de ces cinq lakes est vérifiée dans le même test par la relation de nommage du step — chaque commande nommée par exactement une pin, chaque pin résolvant à une déclaration unique du lake (`test_les_lacs_epingles_couvrent_toutes_leurs_commandes`).

**Un fichier témoin hors des globs s'exécute comme fichier.** `kls` et `sensitivity` portent leurs commandes dans un `Check.lean` que leurs lakefiles laissent volontairement hors des globs de la lib — le carnet l'exécute tel quel (`lake env lean Check.lean`). Un tel module n'a pas d'olean, donc la sonde `import <module>` ne résout pas : mesuré en CI le 2026-12-09 sur les deux jambes, dès que leurs commandes ont été épinglées (`<stdin>:1:0: error: unknown module prefix 'Check'`, `build_failed_returncode_1`), alors que la même jambe était verte avant les pins parce qu'une énumération vide sortait sans sonde. Pour un module sans olean qui porte des pins, la sonde exécute donc **le fichier** ; le log nomme le fichier exécuté. Un module construit garde la sonde historique. **Deux gardes ferment le mode fichier** (revue NanoClaw du 2026-12-09) : un module qui **déclare** le refuse — l'absence d'olean est une inférence (un lac partiellement construit, un `buildDir` personnalisé, donneraient la même absence), et un module qui déclare garde la sonde `import`, qui échoue bruyamment si le module n'est pas construit ; et une pin portée mais **non mesurée** rougit — le fichier tourne tel quel, une commande que l'analyseur textuel compte mais que Lean n'exécute pas (un `#exit` au-dessus : mesuré firsthand sur Lean 4.32.1, `warning: using 'exit' to interrupt Lean`, rc 0, aucune ligne de verdict) serait portée sans verdict ; chaque pin portée doit avoir une ligne de verdict saine dans la capture, reconnue par son nom (la liste d'axiomes repliée sur plusieurs lignes est tolérée — c'est la forme saine mesurée #8738). Les deux fichiers témoins actuels déclarent zéro déclaration, donc aucun vert ne change.


### 0.1 Câblage tranche par tranche (critère 2 de #18038)

Une PR par lake. Chaque tranche rend le verdict **de son** lake ; un lake laissé nu doit porter une décision écrite (§critère 3).

**`finiteness_lean` — câblé.** Le lake porte quatre fichiers `.lean` (`Finiteness.lean` + `Finiteness/`, plus le frère `.en`) ; mesure grep-firsthand sur `origin/main` : **0 `native_decide`, 0 `sorry`, 0 mention `Classical.choice`**. Verdict : **vert sans whitelist ni `allow-axioms`**, lu sur la PR de câblage.

**Où le verdict se lit — et l'endroit où on le cherche en vain.** Sur un lake **matriciel**, la passe d'axiomes n'est pas un check-run : c'est une **étape** du job `lean-matrix / Lean CI (<lake>)` (`lean-build.yml`, composite `lean-axiom`, gardée par `if: matrix.axiom-target-modules != ''`). Chercher un check-run nommé `Proof integrity` ne rend rien et laisse croire à un gate absent. Le dernier workflow mono-lake restant (`lean-conway.yml` après les migrations #13751 — knot était le dernier autre, migré depuis) a lui un vrai job `proof-integrity` ; les deux formes coexistent, et c'est le nom du lake dans le manifeste qui décide laquelle s'applique.

Un rouge éventuel part en **issue nommée** plutôt qu'en whitelist.

### 0.2 Le census complémentaire — les modules compilés que le gate ne regarde pas (#8782)

`axiom_coverage.py` mesure **un bord** : un module *nommé* par le manifeste qui n'existe pas sur disque (`WIRED-DEAD`). L'autre bord — un module *compilé* par le lake que le manifeste ne nomme pas — n'était mesuré par aucun organe : c'est la classe « un vert qui ne mesure rien » (un gate vert sur une fraction du lake qui s'amincit, sans que rien ne rougisse).

```bash
python scripts/lean/check_manifest_target_gap.py            # table par lake
python scripts/lean/check_manifest_target_gap.py --json     # sortie machine
```

L'organe lit les **globs du lakefile** (la seule source de vérité sur ce que le lake compile — un `.lean` sur disque hors glob n'est pas un module), en déduit les modules réellement compilés, et les compare à `axiom-target-modules`. Il distingue trois états de sens opposés, jamais confondus dans un chiffre : liste bornée (écart mesuré), `"*"` (liste dérivée à l'exécution — couverture totale), liste vide (aucun gate : ce n'est pas un écart de liste mais une absence de gate, que `axiom_coverage.py` classe `NOT-APPLICABLE`). Pour chaque module hors liste il donne le compte de `sorry` canonique (`count_code_sorry.scan_file`) et un prescreen des trois classes `forbidden` (`native_decide`, `sorryAx`, `Classical.choice`) — le prescreen signale, il ne dispense pas : le verdict reste au job.

**La sémantique des globs est celle de Lake, lue dans sa source** (`Lake/Config/Glob.lean`) : `X.*` est un `Glob.andSubmodules` et **inclut** la racine `X.lean` (« including itself »), seul `X.+` — ou la forme `.submodules `X`` — l'exclut. Un census qui traiterait `X.*` comme `X.+` compterait comme non compilées des racines que le lake compile : l'écart affiché serait faux dans les deux sens. Cette sémantique est verrouillée par deux cas de test (un glob `X.*`, un glob `X.+`) dans `scripts/lean/tests/test_check_manifest_target_gap.py`.

**Les racines de lib sont des cibles, pas des angles morts.** Une racine `X.lean` est un agrégateur d'imports : l'instrument du gate (`agent_tests/lean_server.py`) la classe `declaration_free_module`, donc NOTE non fatale — elle ne peut ni faire rougir la jambe ni masquer un `sorry` (un fichier porteur de `sorry` est routé vers `sorry_without_declaration`, qui est fatal). Les racines sont donc des cibles explicites de `axiom-target-modules`, comme les trois qui y étaient déjà (`Abstraction`, `RepeatedGames_en`, `StableMarriage_en`) : les laisser hors liste faisait paraître l'écart du recensement comme un manque de couverture alors qu'il n'y avait rien à auditer.

État mesuré au 2026-11-11 sur `origin/main` : les lakes à liste bornée sont `gametheory` et `formal_logic` — les autres portent `"*"` (couverture totale par dérivation), et `conway_cgt_lean` est sans gate par décision écrite (§4.1). Mesure sur le lake à liste bornée qui suit `main`, avant et après la tranche :

| | compilés par le lake | cibles du gate | compilés hors liste |
|---|---|---|---|
| `main` | 66 | 23 | 43 |
| après la tranche | 66 | 61 | 5 |

Les cinq qui restent hors liste sont les seuls qui portent quelque chose à auditer : `RepeatedGames.Folk`, `RepeatedGames.Folk_en`, `RepeatedGames.Panel` et `RepeatedGames.Panel_en` portent un `sorry` de code réel, `StackelbergBilevel.StackelbergBilevel` porte quatre `native_decide`. Aucun n'entre dans la liste sans faire rougir la jambe (`axiom-fail-on-sorry: true`, et `native_decide` est une classe `forbidden`).

**Ces nombres sont une mesure datée, pas un état du dépôt** : l'organe les recalcule à chaque invocation, et c'est sa sortie qui fait foi.

## 1. Portée et méthode

**Axiomes cibles** (ce que `LeanVerifier.check_axioms` flagge désormais comme `forbidden` après le fix parser multiline #8740) :

- `native_decide.*` — réduit au kernel natif sans preuve, vide le gate. Note: la **whitelist** sur `conway_lean` liste les **19 noms explicites** (cliquet, pas wildcard) — voir §3.1 ci-dessous et PR #8746 (c.951).
- `sorryAx` (et `*._root_.sorryAx`) — proof elision, capté déjà en transitif
- `Classical.choice` (et `*._root_.Classical.choice`) — base axiomatique non-constructive

**Méthode de comptage** : `git grep -cE` regex anchored `\b<axiom>\b` sur les fichiers `*.lean` non-`.en.lean` du lake (les `.en.lean` sont les frères bilingues, byte-identiques hors commentaires). Pour `native_decide`, on distingue dans la suite « tactic uses » (lignes où `native_decide` apparaît comme token de tactique, pas comme référence dans une `/- -/`) des « docstring mentions » (références textuelles dans la prose).

**Pas un audit formel** : ce triage ne **lance pas** `lake env lean` + `#print axioms` sur chaque lake (matière à ~6h de build pour les 22 lakes sans Lean compilé en local). Le triage **grep-firsthand** identifie les lacs qui *utiliseraient* `native_decide`/`Classical.choice` une fois le gate branché dessus ; il donne la liste des reds à traiter au cas par cas.

### 1.1. Limite structurelle de la colonne `Classical.choice` (issue #8941)

La colonne `Classical.choice` compte des **mentions textuelles du token**, pas des dépendances axiomatiques — et les deux sont **anti-corrélées** à ce qu'on veut savoir.

La raison est mécanique : `Classical.choice` n'est **pas un token qu'on écrit** dans du source Lean. C'est un axiome que le **noyau attribue** ; il n'apparaît que dans la **sortie de `#print axioms`**, jamais dans le texte source. Un lake l'introduit typiquement via `noncomputable def` (qui force le recours au choix classique) ou `Classical.byContradiction` — sans jamais écrire la chaîne `Classical.choice`. La colonne vaut donc `0` pour à peu près tous les lacs, **non parce qu'ils ne l'utilisent pas, mais parce que la question n'est pas posée là où la réponse se trouve**.

Ce que la colonne mesure réellement, c'est le nombre de **mentions en prose** (docstrings/commentaires qui *parlent* de l'axiome). Les trois lacs non nuls le confirment par leur propre texte — `sudoku_lean` (`ExactCover.lean:69,154`, commentaires « repose sur l'axiome `Classical.choice` »), `learning_theory_lean` (`PacFiniteBound.lean:215,376`, commentaires sur le non-`defeq` de `Classical.choice`) : ce sont des docstrings qui documentent le recours, pas des dépendances. Corollaire : un lake qui documente honnêtement son recours au choix classique **remonte** dans la colonne ; un lake qui l'utilise sans le dire reste à `0`. `decision_theory_lean` (listé à `1`) l'illustre au lieu de le nuancer : `Coherence.lean:33` est une docstring de module qui nomme `[propext, Classical.choice, Quot.sound]` — exactement le genre de mention en prose que cette colonne compte. La table a donc raison avec son `1`.

Le même défaut vaut, en plus grave, pour `sorryAx` (transitif, invisible au grep par construction — le doc le note déjà « capte déjà en transitif »). **`native_decide`, en revanche, est un vrai token source : sa colonne est fiable.**

### 1.2. GREEN-par-grep ≠ GREEN-par-gate

Tous les verdicts de la table ci-dessous sont **GREEN-par-grep** / **RED-par-grep** (issus de `git grep`, §1) **sauf** ceux explicitement marqués **« mesuré »** (issus de `#print axioms` via `LeanVerifier.check_axioms`). Les deux affirmations sont différentes : un lake GREEN-par-grep n'a aucun `native_decide` en source, mais peut très bien porter `Classical.choice` dans sa clôture axiomatique (cf §1.1). Câbler le gate `lean-axiom.yml` (`Classical.choice` est `forbidden` par défaut) sur un lake GREEN-par-grep peut donc recevoir un **rouge inattendu** — précisément le scénario de `grothendieck_lean`, première ligne **mesurée** de la table (cf §3.5).

## 2. Triage des 22 lacs Lean (hors vendored `.lake/packages/`)

État au commit `35e1258df` (2026-07-29), `git ls-files <lake> | grep "\.lean$" | grep -v ".en.lean"` :

| Lake | Lean files | native_decide (raw) | native_decide (tactic) | Classical.choice | sorryAx | Verdict |
|---|---:|---:|---:|---:|---:|---|
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean` | 28 | 153 | **113** | 0 | 0 | **RED** (à traiter) |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/knot_lean` | 8 | 4 | 0 | 1 | 0 | **GREEN** (post-#8725) |
| `MyIA.AI.Notebooks/Sudoku/sudoku_lean` | 5 | 0 | 0 | 4 | 0 | borderline (acceptable : sudoku_lean `Classical.choice` = lemmes de complétude sur les colourings finis, classique assumé) |
| `MyIA.AI.Notebooks/ML/learning_theory_lean` | 19 | 0 | 0 | 2 | 0 | borderline (2 occurrences : VC-dim classiques) |
| `MyIA.AI.Notebooks/Probas/decision_theory_lean` | 13 | 0 | 0 | 1 | 0 | borderline (1 occurrence : lottery axioms) |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/sensitivity_lean` | 6 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/mathlib_examples` | 3 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean` | 33 | 0 | 0 | 0† | 0 | **GREEN-par-grep** (⚠️ mesuré : `Classical.choice` PRÉSENT en clôture — cf §1.1, §3.5) |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/finiteness_lean` | 3 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/calibration_lean` | 5 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/Search/search_lean` | 6 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean` | 4 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_lean_peters` | 2 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/social_choice_lean` | 1 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/minimax_lean` | 5 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/game_theory_lean` | 25 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/conway_cgt_lean` | 2 | 0 | 0 | 0 | 0 | GREEN |
| `MyIA.AI.Notebooks/GameTheory/asymmetric_information_lean` | 6 | 0 | 0 | 0 | 0 | **GREEN mesuré** (hors périmètre de la mesure initiale du 2026-07-29 — lake ajouté après coup ; mesuré firsthand 2026-08-26 au câblage CI #13139 : `real sorry` = 0 sur les 6 modules non-`_en`, clôture `#print axioms` = `propext`+`Quot.sound` sur les 51 déclarations) |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation/percolation_lean` | 6 | 0 | 0 | 0 | 0 | **GREEN** (mesuré 2026-09-06 au câblage CI #14904 : `distinct_code_sorry = 0` sur 13 fichiers, 0 `native_decide`, clôture `#print axioms` = `[propext, Classical.choice, Quot.sound]` — cf. #14896/#14897/#14907) |

## 3. Lecture par verdict

### 3.1. RED — `conway_lean` (153 raw / 113 tactic uses)

**Le seul vrai RED** du triage. `native_decide` est utilisé comme tactique dans 113 endroits à travers 14 fichiers, principalement sur :

- `Conway/Life/HashlifeCorrectness.lean` (33 occurrences) — preuves de cohérence du simulateur sur petites instances
- `Conway/Life/Computation.lean` (19) — génération de patterns (RLE, oscillateurs, pillars)
- `Conway/CollatzLike.lean` (8), `Conway/Nim.lean` (7), `Conway/DoomsdayLemmas.lean` (4), `Conway/Angel.lean` (4) — calibrations sur des instances bornées

**Profil d'usage** : `native_decide` est **délibéré et justifié** sur ce lake (cf. `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/README.md` § « Conception de Conway.Life », qui pose `native_decide` comme le mode qui fonctionne, et `LEAN_INVENTORY.md` § « conway_lean — PEDAGOGIQUE »). Le retirer serait une régression pédagogique : la substantifique moelle des notebooks `Conway/Life/Hashlife*` est précisément la vérification *native* que la simulation est cohérente sur N steps.

**Recommandation** : **whitelist avec issue nommée** + des noms explicites dans la liste `allow-axioms` (pattern « cliquet » : tout nouveau `native_decide` produit un nom absent de la liste → le gate rougit). Le mécanisme whitelist existe déjà dans le job CI (`lean-axiom.yml` input `allow-axioms`) — il faut juste le déclarer explicitement avec justification écrite. La recommandation a été appliquée : la liste vit dans `scripts/lean/allow_axioms_conway.txt` (une entrée par ligne, sans joker), lue par l'entrée `conway` de `scripts/lean/ci_lakes.json` (`axiom-allow-axioms`) ; le workflow dédié `lean-conway.yml`, qui la portait, a été supprimé au passage du lake dans la matrice (#25256).

**Issue fille** : `See #8749` (triage THEOREME PAR THEOREME des 19 axiomes `native_decide` sur `conway_lean`, lots de 3-5, decide-noyau schema #8731 vs whitelist justifiée ; justif de la whitelist : « micro-preuves bornées sur instances closes du simulateur », contrats pédagogiques explicites dans `LEAN_INVENTORY.md` § « conway_lean — PEDAGOGIQUE » et dans le README du lake, § « Conception de Conway.Life »).

**Les 19 noms de la whitelist au commit `84eef8c76`** (PR #8746, tranche 2 `Conway.KochenSpecker + Conway.FreeWillTheorem` ; names pré-bakés pour la tranche 3 `Conway.Life.*`) — la liste a depuis grandi et vit dans `scripts/lean/allow_axioms_conway.txt` ; elle se lit à la source, elle n'est pas recopiée ici :

```
Conway.Life.hashlife_beacon_2._native.native_decide.ax_1_1
Conway.Life.hashlife_blinker_2._native.native_decide.ax_1_1
Conway.Life.block_macrocell_roundtrip._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_block_4._native.native_decide.ax_1_1
Conway.Life.glider_3periods._native.native_decide.ax_1_1
Conway.Life.hashlife_block_4._native.native_decide.ax_1_1
Conway.Life.eater1_macrocell_roundtrip._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_glider_4._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_glider_8._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_toad_2._native.native_decide.ax_1_1
Conway.Life.eater1_still_life._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_beacon_2._native.native_decide.ax_1_1
Conway.Life.hashlife_glider_8._native.native_decide.ax_1_1
Conway.Life.hashlife_block_1._native.native_decide.ax_1_1
Conway.Life.glider_macrocell_roundtrip._native.native_decide.ax_1_1
Conway.Life.hashlife_toad_2._native.native_decide.ax_1_1
Conway.Life.hashlife_glider_4._native.native_decide.ax_1_1
Conway.Life.hashlife_fast_blinker_2._native.native_decide.ax_1_1
Conway.Life.glider_2periods._native.native_decide.ax_1_1
```

### 3.1.a. Refactor attempt — `Grid = List (Nat × Nat)` (issue #8869, c.954)

**Issue de référence** : [#8869](https://github.com/jsboige/CoursIA/issues/8869) (successeur de #8749, ouvert par ai-01 au moment de fermer ce dernier pour ne pas perdre l'objectif de fond).
**Cycle-id de production** : c.954 (worker po-2023, lane `myia-po-2023:CoursIA-2`).
**Statut au cycle c.954** : **critère #1 livré** (commentaire GitHub sur #8869, https://github.com/jsboige/CoursIA/issues/8869#issuecomment-5122261512, 2026-07-29T18:58:51Z). Critères #2-#5 différés (nécessitent env `lake build` fonctionnel sur `conway_lean`, corrompu au moment du diagnostic c.949).

**Cause racine (mesurée po-2026, dossier #8749)** : `Grid = List (Int × Int)`. `Int` ne se réduit pas sous `decide` ; `Nat` si. Le noyau reste bloqué avant d'atteindre `isTrue`/`isFalse`, `maxRecDepth` explose. Deux mesures versées au dossier :
- `hashlife_block_1` + `decide` + `maxRecDepth 100000` → >14 min sans terminer
- membre droit remplacé par constante littérale → échec en ~18s (« reduction got stuck »)

La seconde localise l'obstruction : ce n'est pas la taille du calcul, c'est que `evolveHashlife 1 block` ne se réduit pas en constructeur de liste sous le noyau, alors que la compilation native le calcule sans peine.

**Trois options du ticket** + une quatrième :

| Option | Résumé | Blast radius | Verdict c.954 |
|---|---|---|---|
| **1 — Origine décalée** | `Grid = List (Nat × Nat)` + convention d'origine + `shift` modulo bounding-box | Tout `Conway.Life.MacroCell` + Section 3 (périodicité) | **REJET** (portée des énoncés silencieusement restreinte : glider qui franchit l'origine, `glider_2periods : evolve 8 glider = shift (2, -2) glider` perd sa représentation en `Nat × Nat`) |
| **2 — Type dédié + `DecidableEq` manuelle** | Garder `Grid = List (Int × Int)`, ajouter instance `DecidableEq (Int × Int)` écrite à la main, scopée au namespace `Conway.Life` | 1 instance locale + 6 occurrences `native_decide` → `decide` | **RECOMMANDÉ** (signatures byte-identiques, énoncés byte-identiques, blast radius confiné à `Conway.Life.Computation`) |
| **3 — Translation-invariant** | Réécrire les 19 énoncés avec relation `~` modulo translation | 19 théorèmes à re-prouver + refonte de `MacroCell` | **REJET** (chantier, pas une issue ; violerait [anti-regression.md](../../.claude/rules/anti-regression.md) — énoncés VRAIS et PROUVÉS, on ne les reformule pas) |
| **4 — Option 2 + lemmes de fold sur `sortDedup`** | Conjoint à Option 2 : lemmes explicites `sortDedup [a,b,c] = ...` pour les arités 2-9 des motifs Conway | Phase 1 + 5-10 lemmes | **PLAN B** (si Phase 1 ne suffit pas — `sortDedup` non-réductible même après `DecidableEq` manuelle) |

**Recommandation c.954 (livrée par commentaire #8869, 2026-07-29)** : Phase 1 = Option 2 (instance `DecidableEq` manuelle, blast radius minimal, énoncés préservés verbatim). Phase 2 = Option 4 si `lake build` échoue sur `sortDedup` non-réductible.

> **MISE À JOUR c.786/c.795 — Option 2 mesurée INEFFICACE, Option 4 (insertionSort) retenue.**
>
> La sonde par-cible-isolée `decide` menée par po-2026 au c.786 a invalidé la
> premise de la recommandation c.954 : le blocage n'est **ni** le type de
> coordonnée (`Int` vs `Nat` — `mergeSort` reste stuck pour les DEUX), **ni**
> l'absence d'instance `DecidableEq` manuelle (le prédicat `beq` sous-jacent
> est `Bool.beq`, donc `DecidableEq` n'est jamais invoqué par le chemin de
> réduction). La cause racine est **l'algorithme de tri lui-même** :
> `List.mergeSort` ne se réduit pas sous le kernel `decide` (son `merge`
> imbriqué est opaque), tandis que `List.insertionSort` se réduit (POC
> vérifié sur le motif `eater1` 7-cellules, le cas classé INTRINSIC en #8749).
>
> En conséquence :
> - **Option 2 (ligne RECOMMANDÉ ci-dessus) : SUPERSEDÉE** — mesurée sans
>   effet. Noter que **#8872 est docs-only** (cette section 3.1.a) : aucune
>   instance `DecidableEq` manuelle n'a jamais été committée en code. Il n'y
>   a donc rien à retirer du code source ; cette annotation documente
>   l'inopérance constatée, comme l'exige l'acceptance du dispatch c.58
>   (« retire-la, ou annote en place pourquoi elle est inoperante »).
> - **Option 4 (insertionSort swap) : GREENLIT ai-01 c.794/c.795** (DM
>   `msg-20260729T220506-0zjzog`), implémentée dans la PR #8869 : swap
>   `mergeSort lexLe` → `insertionSort lexLe` dans `Conway.Life.sortDedup`,
>   recâblage de `Conway.Life.GridCanonical.canonical_sortDedup` via
>   `List.pairwise_insertionSort` (instances `[Std.Total]`/`[IsTrans]`
>   déchargées localement depuis `lexLe_total`/`lexLe_trans`). Coordonnées
>   `Int × Int` conservées — aucun énoncé glider/origine/périodicité altéré.

**Critère #5 (sortie INTRINSIC assumée)** : si `lake build` échoue après Option 2 + Option 4 combinées, la whitelist de 19 reste INTRINSIC (assumée, pas dette latente). Issue #8869 se ferme alors avec verdict mesuré, et la whitelist devient un plafond documenté plutôt qu'un objectif de réduction.

**Statut whitelist après c.954** : inchangée. Les 19 noms explicites du commit `84eef8c76` (PR #8746 v2, c.951 MERGED) couvrent toujours les 19 occurrences actuelles. Une baisse éventuelle se fera par sous-grains successifs (1 nom retiré à la fois, après mesure `lake build` SUCCESS + `proof-integrity` vert sur le retrait), pas en une seule PR composite.

### 3.2. GREEN — `knot_lean` (post-#8725)

Le gate `proof-integrity` est **câblé** sur `knot_lean` — **porté par la matrice `ci_lakes.json`** (`knot.axiom-target-modules`, migré depuis #13751 qui a supprimé le wrapper `lean-knot.yml` ; cf. ligne `knot_lean` du §4). Le câblage historique (po-2026, #8725) se faisait via le wrapper. Les 4 occurrences de `native_decide` sont toutes des **mentions docstring** dans `Knots/Invariant.lean` (lignes 92, 1046, 1051, 1053) — l'avertissement pédagogique « ne pas utiliser `native_decide` ici » qui a remplacé l'ancien usage par la preuve constructive `by decide` sur la fonction caractéristique `#is_tricolorable`. Le retrait a été livré via PR #8725 (po-2026), MERGED `2127f8c36` (cf. [#8738](https://github.com/jsboige/CoursIA/issues/8738) §« Mesure firsthand (ai-01, c.37) »).

Le 1 hit `Classical.choice` dans `knot_lean` reste à investiguer (probablement un `Classical.byContradiction` dans la preuve `figureEight_not_tricolorable`, classique assumé sur les colorings finis). **Pas bloquant** : `Classical.choice` n'est pas dans la liste `forbidden` par défaut du job.

### 3.3. borderline — `sudoku_lean`, `learning_theory_lean`, `decision_theory_lean`

Ces lacs utilisent `Classical.choice` (4/2/1 occurrences respectivement). Comme `knot_lean`, ils ne sont **pas câblés** sur `lean-axiom.yml` actuellement — donc le gate ne les voit pas. Au moment où ils seront câblés :

- **`sudoku_lean`** (4 `Classical.choice`) : lemmes d'existence (coloring d'une grille par contradiction sur l'ensemble des colorings) — choix classique assumé sur un domaine fini. Justifiable comme `allow-axioms: "Classical.choice"`.
- **`learning_theory_lean`** (2 `Classical.choice`) : VC-dimension, lemmes de compacité. Choix classique assumé.
- **`decision_theory_lean`** (1 `Classical.choice`) : existence de lotteries sur des espaces finis. Choix classique assumé.

**Recommandation** : whitelist `Classical.choice` au cas par cas avec issue nommée pour chaque lake au moment du câblage. Pas de PR batch ici — la décision « whitelist `Classical.choice` sur un lake pédagogique » mérite une justification écrite par lake.

### 3.4. GREEN — 14 lacs

Aucune occurrence de `native_decide`, `sorryAx`, `Classical.choice` dans le code (hors docstring). Câblage futur sans coût : juste créer le `lean-<lake>.yml` qui appelle `lean-axiom.yml` avec `target-modules` listant les modules principaux du lake.

### 3.5. `grothendieck_lean` — première ligne MESURÉE (audit réel #8941)

`grothendieck_lean` est la **première ligne de la table issue d'une mesure `#print axioms` réelle** (vs grep). C'est le cas-test qui a révélé la limite §1.1 : la table lui donnait `Classical.choice = 0` et verdict GREEN, alors que l'axiome est **présent dans la clôture axiomatique de ses modules**.

**Mesure** (issue #8941, `LeanVerifier.check_axioms` = `#print axioms` par déclaration sur les 33 modules FR de `grothendieck_lean`, 2026-07-30) :

```
modules ok      : 30/33
declarations    : 164
modules w/ sorry: 0
axioms union    : ['Classical.choice', 'Quot.sound', 'propext']
forbidden union : []
```

**Corroboration grep-firsthand (po-203, c.982, commit `950958485`)** : le mécanisme §1.1 se vérifie directement — `git grep -l noncomputable` sur les fichiers **FR** de `grothendieck_lean` (pathspec incluant la racine, ex. `<lake>/*.lean` + `<lake>/**/*.lean` — le glob `<lake>/**/*.lean` seul perd les agrégateurs racine) renvoie **16 fichiers sur 35** (`Adjunction`, `Conservative`, `ConstantSheaf`, `Equivalences`, `KanExtensions`, `LeftExact`, `Limits`, `MayerVietorisSquare`, `MonoidalCategories`, `SchemesTour`, `SheafCohomology/Basic`, …). Chaque `noncomputable def` force le recours à `Classical.choice`, sans jamais écrire le token — d'où le `0` de la colonne grep. Les 3 modules non-énumérables (le `30/33` de la mesure `#print axioms` ci-dessus, 35 fichiers − 2 agrégateurs racine non-énumérables) sont un faux rouge distinct, traité par #8940 (hors sujet ici).

**Implication de câblage** : `Classical.choice` est `forbidden` par défaut dans `check_axioms`. Câbler `lean-grothendieck.yml` → `lean-axiom.yml` exigera donc `allow-axioms: "Classical.choice"` **explicite et nommé** (jamais en wildcard — cliquet §B.3 [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md)), avec justification écrite : la théorie des catégories/sheaves de Grothendieck est intrinsèquement non-constructive, le choix classique y est l'attente pédagogique (et non un défaut). Le lake n'a **aucun** `native_decide` et **aucun** `sorry` : son seul contenu axiomatique non-trivial est ce choix classique structurel.

## 4. État du câblage CI

| Lake | Où vit sa CI (workflow `lean-*.yml` dédié, ou entrée du manifeste matriciel `ci_lakes.json`) | Appelle le gate d'axiomes ? | Verdict au gate |
|---|---|---|---|
| `formal_logic_lean` | matrice `ci_lakes.json` (`formal_logic.axiom-target-modules`, migré depuis `lean-formal-logic.yml` **supprimé** — #13751) | OUI (câblé #19290/#19296 le 2026-10-05, état 3 R3 ; **porté par la matrice depuis #13751**) | GREEN (footprint = axiomes standard Mathlib uniquement — `propext`, `funext`, `Quot.*`, `Classical.choice` ; 0 `native_decide`, 0 `sorryAx`, profil re-vérifié 2026-10-05 dans le wrapper). **Contrairement aux migrations sœurs : `axiom-target-modules` = énumération explicite des 6 sous-modules** (`FormalLogic.{Bridge,FolBridge,GLBridge,ModalBridge,FairBotLoeb,ModalZoo}`) — anti-dérive #10889 délibérée, pas `"*"` ; `allow-axioms` vide, `fail-on-sorry: true`. `distinct_code_sorry = 0` re-mesuré au commit de migration (`count_code_sorry.py`, `naive 0` aussi) : la baseline 0 du manifeste est vraie |
| `knot_lean` | matrice `ci_lakes.json` (`knot.axiom-target-modules`, migré depuis `lean-knot.yml` **supprimé** — #13751) | OUI (pilote, c.948 ; **porté par la matrice depuis #13751**) | GREEN post-#8725. Paramètres exacts du wrapper reportés au manifeste : `target-modules: "*"` + `fail-on-sorry: false` (les 8 sorries reconnus sont rapportés `has_sorry`, non gates — `sorry-baseline: "8"` = `distinct_code_sorry` re-mesuré au commit de migration via `count_code_sorry.py`) + `include-i18n-siblings: "true"` (#22453 : les 24 jumeaux `_en` et leurs 751 declarations restent dans la cible). La jambe advisory `target-coverage` du wrapper n'est pas portee : la cible est `"*"`, l'ecart compile-vs-cible etait nul par construction |
| `mimo_lean` | matrice `ci_lakes.json` (`mimo.axiom-target-modules`, migré depuis `lean-mimo.yml` **supprimé** — #13751) | OUI (tranche 1, PR #11699 c.367 ; **porté par la matrice depuis #13751**) | GREEN par défaut (2 `noncomputable def` ⇒ `Classical.choice`, whitelist par défaut du composite ; `native_decide`/`sorryAx` absents — mesurés firsthand 2026-08-19 sur commit `1ac8a40e6`). **Paramètre reporté au manifeste** : `axiom-include-i18n-siblings: "true"` (le wrapper le portait ; les jumelles `_en` restent dans la cible) |
| `conway_lean` | matrice `ci_lakes.json` (entrée `conway`, `axiom-target-modules`, migré depuis `lean-conway.yml` **supprimé** — #13751, dernier per-lake #25256) | OUI (c.951, post-#8746 ; **porté par la matrice depuis #25256**) | GREEN (whitelist `native_decide` sans joker, lue dans `scripts/lean/allow_axioms_conway.txt`, `target-modules: "*"` runtime derivation #10889, `fail-on-sorry: false` audit job pour les 8 sorries p4) |
| `galois_lean` | matrice `ci_lakes.json` (`galois.axiom-target-modules`, migré depuis `lean-galois.yml` **supprimé** — #13751, 28ᵉ lake #23011) | OUI (c.1039 ; **porté par la matrice depuis #13751**) | GREEN (footprint mesuré = whitelist par défaut : `[propext, Classical.choice, Quot.sound]`) |
| `grothendieck_lean` | matrice `ci_lakes.json` (`grothendieck.axiom-target-modules`, migré depuis `lean-grothendieck.yml` **supprimé** — #13751) | OUI (post-#8941 ; **porté par la matrice depuis #13751**) | GREEN avec `Classical.choice` whitelisté explicitement (théorie intrinsèquement non-constructive, §3.5) — la matrice préserve le profil exact du wrapper : `axiom-target-modules: "*"` (dérivation runtime #10889) et `allow-axioms` vide = ensemble standard de l'action composite (`propext`, `funext`, `Classical.choice`, `Quot.*`) ; `distinct_code_sorry = 0` re-mesuré au commit de migration (`count_code_sorry.py --lake MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean --json`, `naive_sorry = 156` tous en prose) : la baseline 0 du manifeste est vraie |
| `sensitivity_lean` | matrice `ci_lakes.json` (`sensitivity.axiom-target-modules`, migré depuis `lean-sensitivity.yml` **supprimé** — #13751) | OUI (c.101 ; **porté par la matrice depuis #13751**) | GREEN (0 `native_decide`, `Classical.choice` whitelist par défaut) |
| `asymmetric_information_lean` | matrice `ci_lakes.json` (`asymmetricinformation.axiom-target-modules`, migré depuis `lean-asymmetric-information.yml` **supprimé** — #13751) | OUI (#13139, 2026-08-26 ; **porté par la matrice depuis #13751**, 2026-10-30) | **GREEN mesuré** (exécution locale du step exact du gate, 2026-08-26 : clôture axiomatique = `propext` + `Quot.sound` seulement, 0 `sorryAx`, 0 `native_decide`, 0 `Classical.choice`) ; `target-modules: "*"` + `fail-on-sorry: true` cohérent avec baseline 0 — paramètres reportés à l'identique dans l'entrée du manifeste. **Premier lake du dépôt avec un `[[require]]` cross-lake par chemin** (`../lean_game_defs_ext`) — le caller déclenchait aussi sur les sources de la dépendance ; watch retiré par le trancher #17374 (double build avec la jambe matricielle de gamedefsext : la matrice est le dispatcheur unique, le coût documenté est que les PR ne touchant QUE la dépendance ne rejouent plus ces preuves). `lake build` local WSL SUCCESS (28 jobs, toolchain v4.32.1). `distinct_code_sorry = 0` re-mesuré au commit de migration (`count_code_sorry.py --json`) : la baseline 0 du manifeste est vraie |
| `percolation_lean` | matrice `ci_lakes.json` (`percolation.axiom-target-modules`, migré depuis `lean-percolation.yml` **supprimé** — #13751/#18996) | OUI (#14904, 2026-09-06 ; **porté par la matrice depuis #18996**, 2026-10-04) | **GREEN re-mesuré 2026-10-09 sur le chemin matriciel** — `distinct_code_sorry = 0` (`count_code_sorry.py --json`), 0 `native_decide` (grep FR). Exécution locale du step exact du gate (`scripts/lean/axiom_check_step.py`, paramètres du manifeste : `target-modules: "*"`, `allow-axioms` vide, `fail-on-sorry: true`) : les modules FR du lake sont énumérés (`Percolation`, agrégateur déclaration-free, puis `Basic`, `Boundary`, `Components`, `Connectivity`, `Examples`), clôture `[propext, Classical.choice, Quot.sound]` (défauts — aucune entrée `allow-axioms` requise), 0 `sorryAx`, **RC=0**. `_en` exclus par défaut (défaut matriciel #10889 ; les paires FR/EN du lake sont des miroirs). **Contrôle négatif exécuté sur le chemin matriciel (2026-10-09)** : `sorry` injecté dans un module cible puis lake reconstruit → `axioms: [propext, sorryAx, Classical.choice, Quot.sound]`, `has_sorry: True`, **RC=1** ; source restaurée (md5 identique, `git status` vide) → **RC=0**. **Piège mesuré** : l'organe **ne reconstruit pas** le lake (il lit les oleans) — une mutation de source **seule** rougit par `build_failed_returncode` (`Unknown constant`), **pas** par `sorryAx` ; un contrôle fidèle exige un `lake build` entre la mutation et le run |
| `planning_lean` | matrice `ci_lakes.json` (`planning.axiom-target-modules`, migré depuis `lean-planning.yml` **supprimé** — #13751) | OUI (#15305, 2026-09-09 ; **porté par la matrice depuis #13751**) | **GREEN — re-mesuré à la source lors de la migration** : `count_code_sorry.py --lake MyIA.AI.Notebooks/SymbolicAI/Planners/planning_lean --json` → `distinct_code_sorry = 0` (`naive_sorry` non nul : tous en commentaire/docstring, pas du code). 0 `native_decide` (token fiable §1.1), 0 `noncomputable` (aucune inférence `Classical.choice`) — mesures héritées de la ligne précédente, **non rejouées ici** : re-mesurer la clôture `#print axioms` exige un `lake build` WSL. `target-modules: "*"` (dérivation runtime #10889, `_en` exclus par défaut → `Planning.Strips`/`Relaxation`/`Admissibility`) + `fail-on-sorry: true` cohérent baseline `0`. **Advisory `target-coverage` : disparu avec le wrapper** — sans perte de couverture, `*` inspecte tout module compilé par construction (le rôle de l'advisory #8782 était de rendre l'écart lisible ; ici l'écart est nul par construction) |
| `game_theory_lean` | matrice `ci_lakes.json` (`gametheory.axiom-target-modules`, migré depuis `lean-social-choice.yml` supprimé — #17374) | OUI — partiel (subtree, #12330 ; étendu ProgramGames 2026-09-10, PR B.3 #15221 follow-up ; cibles portées par le manifeste matriciel depuis #17374) | GREEN sur les cibles câblées : SocialChoice.* (modules FR+EN, pinning `SocialChoice/CERTIFIED.txt`) + `Abstraction`/`Abstraction.Basic` + `ProgramGames.Basic`/`ProgramGames.Basic_en` (L1 noyau borné #15176/#15221) + `ProgramGames.Bounded`/`ProgramGames.Bounded_en` (module atterri **après** la rédaction du scope, #15395 — ajouté sur demande du digest de review #15379) : 0 sorry, 0 `native_decide` — grep FR/EN firsthand ; `fail-on-sorry: true`, companions épinglés par `test_workflow_targets_match_manifest`. **Hors cible délibérée** : `RepeatedGames.Folk` (stretch sorry #4880), racines agrégateurs (`SocialChoice.lean`, `ProgramGames.lean`, sans decls). Reste du lake (StableMarriage, CooperativeGames, RepeatedGames, Swaps) non ciblé — candidat aux tranches #11699 |
| **Lacs du manifeste historiquement non cables** | matrice `ci_lakes.json`, cable `axiom-target-modules` par la tranche **#22519** sauf deux (decision par lake : §4.1 ci-dessous), puis `mathlib_examples` recable par **#25154** (2026-11-08) | OUI, sauf `conway_cgt_lean`, decide **sans gate** | Le gate les atteint depuis #22519 ; leur verdict d'execution se lit sur le premier run matriciel qui les couvre, jamais d'avance. `decisiontheory` porte en outre `axiom-fail-on-sorry: "false"` (2 `sorry` declares, §4.1). `conway_cgt_lean` reste **sans gate** : il ne declare aucune declaration nommable, donc le gate n'aurait rien a inspecter (§4.1). `mathlib_examples`, decide sans gate le 2026-10-27 pour la meme raison, ne l'est plus depuis la marche Axler (#24871) : il est recable `"*"` (§4.1) |

Le câblage du gate sur les lacs non-pilotes a longtemps été un travail séparé, hors du scope #8738 (chaque workflow lake était un livrable à part avec son `target-modules` adapté). Ce n'est plus une roadmap : la tranche #22519 a câblé les derniers lacs matriciels **qui peuvent l'être**, et **un lake reste sans gate par décision écrite** (`conway_cgt_lean`, §4.1 ; `mathlib_examples`, décidé sans gate le 2026-10-27, est recâblé depuis le 2026-11-08 par #25154). Ce qui subsiste n'est pas une liste de lakes à câbler mais une règle : un lake ajouté demain à la matrice doit être câblé ou porter sa décision écrite ici, et `check_axiom_gate_coverage.py --check --strict` refuse le silence (§4.1). La consolidation des **wrappers per-lake** (workflow dédié remplacé par la matrice, #13751) reste, elle, une roadmap ouverte : re-mesuré le 2026-11-01, **2 workflows restent sur disque** (`conway`, `knot` — `planning` et `formal-groups` migrés par #23467/#23463, `asymmetric-information` par #23552, `grothendieck` par #23758, `formal-logic` par #23761, `galois` par #23011, `mimo` par cette PR #23579) — voir #11699.

### 4.1. Décision par lake — tranche #22519 (2026-10-27)

L'issue #22519 demandait **une décision écrite par lake**, pas un câblage
uniforme. La mesure qui tranche est `native_decide` en **position de tactique** :
c'est le seul axiome que la liste `forbidden` refuse sans whitelist (le jeu
standard du composite — `propext`, `funext`, `Classical.choice`, `Quot.*` — est
accepté par défaut, donc `noncomputable`/choix classique ne fait pas rougir).
Les `sorry` sont déjà tenus par le contrat bidirectionnel `sorry-baseline` du
build : le gate d'axiomes les **rapporte**, il ne les compte pas deux fois.

Mesure firsthand sur `origin/main` (2026-10-27), fichiers `.lean` hors `_en` :
les seules occurrences de `native_decide` dans ces lakes sont des **docstrings**
(« Aucun `sorry`, aucun `native_decide` » dans `social_choice_lean_peters`,
mention pédagogique dans `Bayesian/InformationNoisy.lean`) — **0 usage en
tactique** sur les treize. D'où une décision uniforme : `"*"` (dérivation
runtime des modules, `_en` exclus par défaut) sur **onze** lakes, plus **deux**
lakes où la mesure révèle qu'il n'y a **rien à inspecter** — une quatrième
classe, découverte par le garde de non-vacuité au premier run matriciel.

**Une troisième classe manquait à cette mesure, et le gate l'a trouvée le
premier.** `native_decide` et `sorry` ne sont pas les seuls ports d'entrée d'un
axiome : une déclaration `axiom` écrite à la main apparaît elle aussi dans le
`#print axioms` de toute déclaration qui l'utilise. Le premier run matriciel de
la PR de câblage a rougi sur `Proof integrity (lean_game_defs)` pour
`arrow_impossibility`, déclaré `axiom` dans `SocialChoice.lean` (commentaire du
fichier : « la preuve complète nécessite une machinerie importante ; nous
l'énonçons comme axiome »). L'axiome est **nommé** dans
`axiom-allow-axioms` — jamais un wildcard : le cliquet garde toute sa valeur,
puisque tout axiome **nouveau** rougit immédiatement. L'écart de preuve lui-même
reste ouvert et suivi par **#23022** : le whitelist nommé le rend visible
dans le manifeste, il ne le résout pas.

**Une quatrième classe existe : le lake qui ne déclare rien.** Au 2026-10-27,
deux des treize lakes rougissaient au câblage sur `FAIL: lake-level non-vacuity -- all N module(s)
enumerated zero declarations`, et ce verdict est **correct** : c'est le garde qui
empêche un gate vert d'avoir inspecté zéro déclaration. Les deux causes sont
distinctes et aucune n'est un défaut de configuration :

- `conway_cgt_lean` — `CGTTour.lean` est une visite guidée : ses `structure`,
  `def` et `theorem` vivent dans des blocs `/-! … -/` qui les *citent*, et le
  fichier n'exécute que des `#check` sur les déclarations de la dépendance
  `CombinatorialGames`. Commentaires retirés, il ne reste que des `import`, un
  `namespace` et des `#check` ;
- `mathlib_examples` — `MathLibExamples.lean` est un agrégateur d'une ligne et
  `MathLibExamples/Basic.lean` n'énumère que des `example`, **anonymes** et donc
  exclus par construction de l'énumération.

Ces deux lakes ont donc été **décidés sans gate** le 2026-10-27, avec leur
justification dans la table ci-dessous — la branche « décision écrite » que #22519 prévoit
explicitement. Câbler un gate sur une surface déclarative nulle ne rend pas la
preuve plus sûre : il rend l'organe rouge sur une mesure honnête, et le réflexe
suivant serait de baisser le garde. La mesure locale qui tranche, reproductible
sans Lean : `_enumerate_module_declarations` rend `[]` et
`_classify_empty_enumeration` rend `declaration_free_module` sur chacun des trois
modules concernés.

**Mise à jour du 2026-11-08 (#25154) : la décision sur `mathlib_examples` est
tombée.** La marche Axler (#24871) a ajouté au lake une quarantaine de
déclarations nommées : il n'est plus déclaratif-nul, le census le rendait `BARE`,
et le test du manifeste rougissait sur `main` nu (#25138). #25154 l'a recâblé
(`axiom-target-modules: "*"`, `axiom-include-i18n-siblings: "true"`, jumeaux
`_en` compris). Une décision « sans gate » se relit donc à chaque fois que le lake gagne
des déclarations : la mesure de non-vacuité du 2026-10-27 vaut pour le contenu de
ce jour-là, pas pour le lake. `conway_cgt_lean` reste le seul lake de cette
classe.

| Lake | Décision | Justification |
|---|---|---|
| `MyIA.AI.Notebooks/GameTheory/SocialChoice/social_choice_lean_peters` | `"*"` | 0 `native_decide` en tactique (2 mentions en docstring), `distinct_code_sorry = 0` |
| `MyIA.AI.Notebooks/GameTheory/conway_cgt_lean` | **sans gate** (décision écrite) | Le lake ne **déclare rien** : `CGTTour.lean` est une visite guidée faite de blocs `/-! … -/` qui *citent* du code et de lignes `#check` sur les déclarations de la dépendance `CombinatorialGames`. Une fois les commentaires retirés (`_enumerate_module_declarations`), il ne reste que des `import`, un `namespace` et des `#check` : **0 déclaration**, donc rien que `#print axioms` puisse interroger. Câblé, le gate rougit sur la non-vacuité de lake — à raison : il n'inspecte rien. Mesuré localement le 2026-10-27 (`_enumerate_module_declarations` → `[]`, `_classify_empty_enumeration` → `declaration_free_module`) |
| `MyIA.AI.Notebooks/GameTheory/lean_game_defs` | `"*"` (whitelist vide) | 0 `native_decide`, 0 `sorry`. L'axiome `arrow_impossibility` est **tombé** le 2026-10-28 : c'est un `theorem` prouvé (mesure §4.1.1), et son nom a quitté `axiom-allow-axioms` du manifeste. Le gate reste actif sur tout axiome **nouveau**, sans nom **supplémentaire** : la whitelist standard accepte `propext`, `funext`, `Quot.*` et `Classical.choice` sans qu'on les nomme, et un axiome caché derrière cette classe passerait (§4.1.1, limite structurelle nommée en #8941) |
| `MyIA.AI.Notebooks/GameTheory/lean_game_defs_ext` | `"*"` | 0 `native_decide` en tactique (1 mention en docstring), `distinct_code_sorry = 0` |
| `MyIA.AI.Notebooks/IIT/iit_lean` | `"*"` | 0 `native_decide`, 0 `sorry` |
| `MyIA.AI.Notebooks/ML/learning_theory_lean` | `"*"` | 0 `native_decide` en tactique, `distinct_code_sorry = 0` (les occurrences de la prose sont des docstrings sur `Classical.choice`, accepté par défaut) |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/decision_theory_lean` | `"*"` + `axiom-fail-on-sorry: "false"` | `sorry-baseline = 2` : le gate voit et **rapporte** les `sorryAx` sans échouer, le ratchet restant tenu par le build. Rouge immédiat sur tout `native_decide` introduit |
| `MyIA.AI.Notebooks/Search/discrepancy_lean` | `"*"` | 0 `native_decide`, `distinct_code_sorry = 0` |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/calibration_lean` | `"*"` | 0 `native_decide`, `distinct_code_sorry = 0` |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/mathlib_examples` | `"*"` depuis le 2026-11-08 (#25154) ; **sans gate** (décision écrite) du 2026-10-27 au 2026-11-08 | **Recâblé** : la marche Axler (#24871) a ajouté une quarantaine de déclarations nommées, la décision ci-après est caduque (voir la mise à jour au-dessus de cette table). Décision d'origine, conservée pour l'historique : le lake ne **déclarait rien de nommable** : `MathLibExamples.lean` est un agrégateur d'une ligne (`import MathLibExamples.Basic`) et `Basic.lean` n'énumère que des `example` — des déclarations **anonymes**, exclues par construction de l'énumération (`_enumerate_module_declarations`). **0 déclaration** sur les deux modules, donc aucun `#print axioms` à émettre. Mesuré localement le 2026-10-27 : les deux modules rendent `[]` / `declaration_free_module`, et le gate câblé rougit sur la non-vacuité de lake — verdict correct, pas un défaut de configuration. Un gate qui n'inspecte rien ne doit pas être vert ; il ne doit pas non plus être câblé |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/tegmark_muh_lean` | `"*"` | 0 `native_decide`, 0 `sorry` |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/erc20_lean` | `"*"` | 0 `native_decide`, 0 `sorry` |
| `MyIA.AI.Notebooks/SymbolicAI/Tweety/argumentation_lean` | `"*"` | 0 `native_decide`, `distinct_code_sorry = 0` |

**Pourquoi une seule PR pour onze lakes, alors que §0.1 dit « une PR par
lake ».** La règle de §0.1 protège un lake dont le verdict est *incertain* :
câbler, mesurer, corriger un rouge. Ici la mesure est faite **avant** le
câblage et ne laisse aucune incertitude (aucun `native_decide` en tactique,
sorries déjà sous contrat) : la décision est uniforme, et la séparer en onze
PRs produirait onze fois le même run de matrice complet pour la même
conclusion. Le grain qui reste séparé est celui où un rouge apparaîtrait.

**Ce qui rend la decision verifiable.** `check_axiom_gate_coverage.py` porte
désormais `ungated_without_justification` : un lake du manifeste sans clé
`axiom-target-modules` **et** sans ligne « sans gate » dans ce document est
listé, et `--check --strict` en fait un exit 1. Le silence n'est plus un état
représentable : un lake ajouté demain à la matrice doit être câblé ou justifié.

### 4.2. `gamedefs` — sortie retenue pour la preuve d'Arrow (#23022, 2026-10-28)

Depuis la tranche #22519 (§4.1), `gamedefs` n'est plus un lac sans gate : il est câblé `"*"`. À l'époque du câblage, l'axiome encore déclaré `arrow_impossibility` était **nommé** dans `axiom-allow-axioms` pour que le gate reste actif sur tout axiome nouveau ; depuis sa chute (2026-10-28, §4.1.1), la whitelist du manifeste est **vide** — le gate reste actif sur tout axiome nouveau, sans nom **supplémentaire** : la whitelist standard continue d'accepter `propext`, `funext`, `Quot.*` et `Classical.choice` sans qu'on les nomme, et `arrow_impossibility` dépend justement de `Classical.choice` (§4.1.1).

Le port de sa preuve s'est fait **par étages**, et l'axiome est resté déclaré tant que la réduction n'était pas achevée : le renommer ou le retirer avant sa preuve aurait été un blanchiment, pas un progrès. Ce paragraphe décrit cet état antérieur ; il ne le porte plus. L'issue en est la disparition de l'axiome (2026-10-28, §4.1.1), qui **satisfait** le critère « l'axiome a disparu » de #23022 — la section le raconte au passé, le manifeste ne le déclare plus.

**Étages 1 à 3 livrés — neuf déclarations** en Lean core pur, le lac restant **sans dépendance** (donc sans `Finset`/`Fintype`, ce qui ferme l'argument combinatoire classique tel quel, et impose de construire les profils auxiliaires autrement) :

| Déclaration | Étage | Contenu |
|---|---|---|
| `Decisive` | 1 | la notion d'Arrow : `D` décisive sur `(x, y)` si ses membres unanimes pour `x` l'emportent face à des non-membres unanimes pour `y` |
| `rank3`, `prefOfUtility` | 1 | les profils auxiliaires, construits par **utilités entières** (toute fonction `A → Int` définit une préférence valide) — c'est ce qui rend les constructions disponibles sans bibliothèque |
| `decisive_unanimous` | 1 | Pareto faible ⇒ la coalition de tous les agents est décisive sur toute paire |
| `decisive_expand_right` | 1 | décisive sur `(x, y)` ⇒ décisive sur `(x, z)` (axe des alternatives) |
| `decisive_expand_left` | 1 | décisive sur `(x, y)` ⇒ décisive sur `(z, y)` (axe des agents) |
| `decisive_swap` | 2 | décisive sur `(x, y)` ⇒ décisive sur la paire renversée `(y, x)` — non gratuit : `IIA` porte sur la paire **ordonnée**, donc la preuve traverse `(x,y) → (x,z) → (y,z) → (y,x)` |
| `decisive_field` | 2 | **fermeture du champ** : sur trois alternatives distinctes, la décisivité sur une paire vaut pour les six paires ordonnées — l'hypothèse dont la contraction a besoin pour lire une décision sur n'importe quelle paire |
| `decisive_split` | 3 | **contraction** : toute partition `D = D₁ ⊎ D₂` d'une coalition décisive sur `(x, y)` rend l'une des deux décisive (`D₁` sur `(x, z)` ou `D₂` sur `(z, y)`), via le profil `x≻y≻z` / `z≻x≻y` / `y≻z≻x` |

**Mesures des étages 1-3** : `lake build` du lac entier SUCCESS (14 jobs, WSL, toolchain `leanprover/lean4:v4.33.0`) ; `count_code_sorry.py` → `distinct_code_sorry = 0` (inchangé — l'axiome n'est pas un `sorry`) ; `check_i18n_siblings.py --all` → `0 drift | 0 orphan` sur la paire FR/EN, corps byte-identiques ; aucune classe d'axiome interdite en contrebande (`native_decide`, `sorryAx`, `Classical.choice`).

**Ce qui reste** : la **récupération** — en itérant `decisive_split` sur un ensemble fini d'agents on obtient une coalition décisive minimale, dont la minimalité force un dictateur, et c'est cet assemblage final qui retirera `arrow_impossibility`. Les trois étages livrés fournissent les deux hypothèses qu'il consomme (décision lisible sur toute paire, coalitions strictement décroissantes) ; la marche restante est l'itération jusqu'au point fixe sur `Finset`, c'est-à-dire précisément la dépendance que ce lac évite encore. **Quand** l'axiome tombera, la whitelist `axiom-allow-axioms` de ce lac se videra ; tant qu'il est là, c'est son nom explicite dans le manifeste (#22519, §4.1) qui l'autorise à passer le gate — jamais un wildcard.

**Où la preuve d'Arrow est déjà complète** : `SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean` (`0` `sorry`, `CERTIFIED.txt`) porte la chaîne achevée `pivot_exists` → `pivot_is_dictator_except_b` → `partial_dictator_is_full_dictator`. Les deux lacs sont **distincts par construction** — celui-ci est zéro-dépendance (`Int`-utilitaires, aucune bibliothèque), l'autre s'appuie sur `Finset` — et ce port ne prétend pas le remplacer : il construit la même preuve dans le fragment de Lean qui n'a aucune dépendance. Ce renvoi est ici pour que le lecteur du registre sache que la preuve complète existe à côté, plutôt que de conclure d'un axiome encore en place que le dépôt n'a rien.

#### 4.1.1. L'axiome est tombé — mesure du 2026-10-28

L'énoncé ci-dessus est conservé comme état daté. Depuis, `axiom arrow_impossibility` **n'existe plus** : c'est un `theorem` prouvé, sur les deux siblings FR/EN.

| Étage | Contenu | Livraison |
|---|---|---|
| 1 | `Decisive`, `decisive_unanimous`, `decisive_expand_right`/`_left` | PR #23030 |
| 3 (2 fusionné) | `decisive_swap`, `decisive_field`, `decisive_split` | PR #23030 |
| 4a | `zLast`, `empty_not_decisive`, `decisive_global`, `decisive_singleton_dictator` | PR #23074 |
| 4b | `Dictator`, `decisive_congr`, `tailCoal`, `exists_third`, `exists_dictator_of_decisive`, `theorem arrow_impossibility` | PR de l'étage 4b |

**Le choix de conception de l'étage 4b** : pas de minimum sur les coalitions décisives (il faudrait les compter, donc `Finset`, donc Mathlib). La preuve **induit sur une famille explicite**, les queues `tailCoal m = {i | m ≤ i}`, et sur la mesure `nI - m` : à chaque cran `decisive_split` détache l'agent `m` ; soit `{m}` est décisif sur `(x₀, w)` et devient dictateur, soit la queue `m + 1` est décisive sur `(w, y₀)` et la descente continue. La queue vide est exclue par `empty_not_decisive`, donc la descente ne peut pas s'éteindre sans dictateur.

**Mesures (2026-10-28, worktree de l'étage 4b)** :

- `lake build` du lac entier : **14 jobs SUCCESS**, 0 erreur, 0 warning (les deux siblings compilent).
- `count_code_sorry.py` sur `lean_game_defs` : `distinct_code_sorry = 0` (inchangé — ce n'était pas un `sorry`).
- `check_i18n_siblings.py <lac>` : **6/6 paires byte-identiques**, 0 drift, 0 orphan.
- `#print axioms arrow_impossibility` (FR) et `#print axioms SocialChoiceEn.arrow_impossibility` (EN) : `propext`, `Quot.sound`, **`Classical.choice`**.

**Ce que la mesure change pour le câblage du gate** — et c'est la partie qu'on ne peut pas anticiper : la whitelist **vide** annoncée ci-dessus ne suffit **pas**. `Classical.choice` vient de **deux sources indépendantes**. (1) `decisive_split`, qui tranche `(swf.aggregate P).R z x` par `by_cases` sur une proposition arbitraire : `Preference.R` n'a aucune instance de décidabilité, donc `by_cases` tire `Classical.propDecidable`. (2) `zLast`, dont les preuves d'ordre (`complete`, `antisymm`) tranchent des égalités sur `A` par `by_cases` sans instance `DecidableEq` — et qui se propage via `decisive_singleton_dictator` (re-mesure complète au head de l'étage 4b : `zLast`, `decisive_singleton_dictator`, `decisive_split`, `arrow_impossibility` portent `Classical.choice` ; `decisive_unanimous` sans axiome, `decisive_expand_*`/`decisive_swap`/`decisive_field`/`empty_not_decisive`/`decisive_global`/`decisive_congr`/`exists_third` à `propext`+`Quot.sound`). Deux sorties, à trancher au câblage : nommer `Classical.choice` (précédents assumés : `learningtheory`, `decisiontheory`, `mimo`), ou **purger les deux sources** — purger la seule `decisive_split` ne retirerait pas l'axiome de `arrow_impossibility`, il faudrait aussi une décidabilité sur les égalités de `zLast`. Le câblage reste un **livrable séparé** (§4, roadmap #11699) ; il n'est pas fait ici. La PR qui retire `arrow_impossibility` de `axiom-allow-axioms` ne le tranche pas davantage : elle retire du manifeste un nom qu'aucun module ne déclare plus, ce qui est un **effet** de l'étage 4b et non la décision de câblage — celle-ci reste ouverte, avec les deux sorties ci-dessus.

## 5. Acceptance step 3 — verdict

- [x] **knot_lean re-mesuré** : GREEN post-#8725 (cf. [#8738](https://github.com/jsboige/CoursIA/issues/8738) body §« Mesure firsthand »)
- [x] **conway_lean re-mesuré** : RED initial — whitelist `native_decide.*` (19 noms explicites) recommandée avec issue nommée `#8749` (triage THEOREME PAR THEOREME) ; GREEN post-câblage (PR #8746 + follow-ups)
- [x] **mimo_lean câblé (PR #11699 tranche 1)** : GREEN par défaut — `native_decide`/`sorryAx` absents du source, 2 `noncomputable def` ⇒ `Classical.choice` couvert par la whitelist par défaut de `lean-axiom.yml`. `target-modules: "*"` (issue #10889) + `include-i18n-siblings: "true"` énumèrent les 12 modules (Bridge, Converse, Descent, Lmmse, NormTails, Objective + 6 `_en`). Premier lac câblé à layout plat (pas de sous-dossier `Mimo/`, namespace racine `Mimo` par fichier).
- [x] **3 lacs borderline** identifiés : whitelist `Classical.choice` recommandée au câblage futur avec issue nommée par lake (`sudoku_lean`, `learning_theory_lean`, `decision_theory_lean`)
- [x] **14 lacs GREEN** : câblage futur sans coût

**Recommendation pour le coordinateur (ai-01)** : la whitelist `native_decide.*` a été déclarée (PR #8746 MERGED, commit `84eef8c76`) puis déplacée hors du workflow dans `scripts/lean/allow_axioms_conway.txt` (#21905) ; le workflow `lean-conway.yml` qui la portait a été supprimé au passage du lake dans la matrice (#25256), et la liste est désormais lue par l'entrée `conway` de `scripts/lean/ci_lakes.json` (`axiom-allow-axioms`). Le triage THEOREME PAR THEOREME de ces 19 axiomes est suivi sous #8749 (lots 3-5, schema #8731 vs whitelist justifiée, runtime mesuré). Le câblage tranche-par-tranche était suivi sous [#11699](https://github.com/jsboige/CoursIA/issues/11699) : il est **terminé** depuis #22519 ; un lake du manifeste reste sans gate, **par décision écrite** (§4.1 : `conway_cgt_lean`). `mathlib_examples`, décidé sans gate à la même date, est recâblé depuis le 2026-11-08 (#25154).

## 6. Acceptance step 4 — note sur §B.3 pr-review-discipline.md

Le gate `proof-integrity` couvre désormais `native_decide` (post-#8740). La règle `.claude/rules/pr-review-discipline.md` §B.3 mentionnait `sorryAx` (transitif) mais restait ambiguë sur `native_decide` (la classe d'axiomes la plus dangereuse). **Note de scope** : la mise à jour §B.3 du fichier de règles est **gélée pour cette PR** (user sign-off requis, PR #8744 attend déjà cette signature avec le user en déplacement). Le présent triage doc harmonise la **substance** avec le gate (`native_decide` couvert, 19 noms déclarés), ce qui rend la règle §B.3 **désambiguïsée par convergence** côté doc — l'edit de la règle elle-même viendra dans une PR distincte post-sign-off. Cf. PR #8744 c.948.

## 7. Voir aussi

- [#8738](https://github.com/jsboige/CoursIA/issues/8738) — ticket de référence (parser fix #8740, triage c.948)
- [#8941](https://github.com/jsboige/CoursIA/issues/8941) — limite structurelle de la colonne `Classical.choice` (grep vs `#print axioms`) + première ligne mesurée (`grothendieck_lean`, §3.5)
- PR [#8740](https://github.com/jsboige/CoursIA/pull/8740) — `fix(lean-tooling,#8738): proof-integrity gate reads multi-line axiom lists` (c.947, MERGED 2026-07-28)
- PR [#8746](https://github.com/jsboige/CoursIA/pull/8746) — `ci(lean,#8677): proof-integrity gate v2 — KochenSpecker+FreeWillTheorem + 19 explicit native_decide names` (c.951, MERGED 2026-07-29)
- PR [#8725](https://github.com/jsboige/CoursIA/pull/8725) — `Knots/Invariant.lean` retire `native_decide` tactic (po-2026, MERGED 2026-07-27)
- [#8749](https://github.com/jsboige/CoursIA/issues/8749) — triage THEOREME PAR THEOREME des 19 axiomes `native_decide` sur `conway_lean` (par lots 3-5, schema #8731 vs whitelist)
- `.github/workflows/lean-axiom.yml` — job réutilisable proof-integrity (5 inputs : `project-path`, `display-name`, `target-modules`, `allow-axioms`, `fail-on-sorry`, plus `include-i18n-siblings` depuis #10889)
- `scripts/lean/ci_lakes.json` (entrée `conway`) — le lake `conway_lean` vit dans la matrice `lean-ci-matrix.yml` depuis #25256 ; son workflow dédié `lean-conway.yml`, dernier lake câblé directement sur `lean-axiom.yml`, a été supprimé à cette occasion (2026-11-09). Tous les autres lakes câblés (`mimo_lean`, `knot_lean`, `galois_lean`, `grothendieck_lean`, `formal_logic_lean`, …) portent la même jambe B.3 par leur entrée du même manifeste (#13751)
- `scripts/lean/allow_axioms_conway.txt` — la liste `allow-axioms` du lake (une entrée par ligne, sans joker), source de vérité déplacée hors du workflow par #21905 et lue par l'entrée `conway` du manifeste
- `.claude/rules/pr-review-discipline.md` §B.3 — règle de review Lean PRs (mise à jour c.948 gélée pour sign-off user)
- `MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/lean_server.py` — `LeanVerifier._extract_axioms` (parser multiline fixé par c.947)
- `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/README.md` § « Conception de Conway.Life » + `LEAN_INVENTORY.md` § « conway_lean — PEDAGOGIQUE » — justification pédagogique de `native_decide` sur conway_lean