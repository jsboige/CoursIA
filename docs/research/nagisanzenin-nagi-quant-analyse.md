# nagisanzenin/nagi-quant — rejeu indépendant des piliers Lean (issue #35632)

| | |
|---|---|
| Dépôt audité | `nagisanzenin/nagi-quant`, HEAD `702c1c15c2b60c1e2d377e93810d152e8c5e498e` (clone superficiel, en lecture seule) |
| Date du rejeu | 2027-01-02 |
| Périmètre | le volet formel (`formal/`) ; les résultats empiriques (quantification 2 bits, scores de référence) ne sont pas mesurés ici |
| Organe | [`scripts/research/nagi_quant_lean_replay.py`](../../scripts/research/nagi_quant_lean_replay.py), testé par [`scripts/tests/test_nagi_quant_lean_replay.py`](../../scripts/tests/test_nagi_quant_lean_replay.py) |
| Statuts employés | **Vérifié** : mesuré ici, sur ce poste. **Rapporté** : lu dans le dépôt amont, non mesuré. **Supposé** : non établi. |

## Résumé

Les 24 piliers Lean du dépôt compilent ici un par un, sous Lean 4.37.1 épinglé — le commit de Lean des receipts amont, sur une autre plateforme. Les 318 commandes `#print axioms` rendent chacune une déclaration : 107 ne dépendent d'aucun axiome, 211 ne dépendent que des trois axiomes standard du noyau (`propext`, `Quot.sound`, `Classical.choice`). Aucune erreur de compilation, aucun `sorry`, aucun axiome déclaré. Déclaration par déclaration, le rejeu reproduit les 24 receipts amont sans écart.

Les chiffres mis en avant par le dépôt — 24 piliers, 318 audits, 3 333 déclarations, zéro `Classical.choice` dans les piliers XVIII à XXIV — sont reproduits. Les deux réserves ouvertes dans l'issue tiennent encore à ce HEAD : le script de vérification amont n'épingle pas sa version de Lean et n'écrit pas le code de sortie qu'il prétend mesurer, et son résumé JSON décrit une série ancienne de 18 piliers, sur une autre machine.

Ce que ces preuves établissent : des identités et des inégalités exactes sur des objets que chaque pilier définit lui-même. Ce qu'elles n'établissent pas : que ces objets modélisent fidèlement l'algorithme de quantification implanté, ni les résultats empiriques annoncés.

## 1. Ce que le dépôt annonce (rapporté)

| Affirmation | Source dans le dépôt |
|---|---|
| « [318 axiom checks](https://github.com/nagisanzenin/nagi-quant/tree/702c1c15c2b60c1e2d377e93810d152e8c5e498e/formal/receipts) » | `README.md:26` |
| « With Lean 4.37.1 installed, recompile … and refresh the logs for 318 axiom checks. » | `README.md:175` |
| « Total (24/24 Pillars) — Pure Lean 4.37.1 core — 318 — `0 sorry`, `0` custom axioms (`0 Classical.choice` in Pillars XVIII–XXIV; `3,333` declarations) » | `formal/README.md:37` |
| « 24 self-contained Lean 4.37.1 files — 318 — … (`3,333` declarations) » | `theory/00_UNIFIED_THEORY.md:366` |

## 2. Pourquoi recompiler

L'audit du 29 décembre, consigné dans les commentaires de l'issue, a mesuré le dépôt par lecture, sans le compiler : il ne pouvait rien affirmer des axiomes effectivement atteints. Trois faits rendent la recompilation nécessaire.

- **Aucune version épinglée.** `formal/verify_all.sh:5` lance `LEAN_BIN="${LEAN_BIN:-lean}"`. Ni `lean-toolchain`, ni `lakefile`, ni `.github/` n'existent à la racine du dépôt ou sous `formal/` (vérifié).
- **Le code de sortie n'est pas mesuré.** `formal/verify_all.sh:57` écrit `echo "=== EXIT CODE: 0 ==="` : une chaîne constante. La variable `$?` n'apparaît nulle part dans le script. La seule protection contre un échec de compilation est `set -euo pipefail` (ligne 2), qui interrompt le script.
- **Le HEAD a bougé depuis les mesures précédentes.** L'issue compte 22 piliers et 282 théorèmes ; l'audit du 29 décembre, 23 piliers et 302 audits ; ce HEAD en porte 24 et 318.

Ce poste dispose du toolchain `leanprover/lean4:v4.37.1` : `Lean (version 4.37.1, x86_64-w64-windows-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`. Les 24 receipts amont portent en ligne 2 le même commit de Lean, sur `arm64-apple-darwin24.6.0`. Le rejeu élabore donc les mêmes sources sous le même noyau, sur une autre plateforme.

## 3. Méthode (vérifié)

1. **Clone superficiel à HEAD, en lecture seule.** Le corpus est hors du dépôt et n'est pas recopié.
2. **Écran statique avant toute compilation.** Élaborer un fichier Lean exécute le code d'élaboration qu'il contient ; les 24 sources ont donc été lues d'abord comme du texte, commentaires retirés.

   | Motif recherché dans le code | Occurrences |
   |---|---|
   | `import` en tête de ligne | 0 |
   | déclaration `axiom` | 0 |
   | `sorry` ou `admit` en position de code | 0 |
   | `native_decide`, `#eval`, `run_cmd` | 0 |
   | `elab`, `elab_rules`, `syntax`, `macro`, `macro_rules` | 0 |
   | `unsafe`, `implemented_by`, `extern`, `partial` | 0 |
   | `notation` (définitions de notation) | 42 |
   | `set_option` | 8, tous `linter.unusedVariables true` |
   | `open` | 14 : `Classical` × 12, `OrderedField` × 2 |
   | `decide` | 629 |
   | `theorem` ou `lemma` | 2 388 |
   | déclarations, tous mots-clés confondus | 3 333 |

   Le mot `sorry` apparaît 20 fois dans les sources, uniquement dans les commentaires d'en-tête (« zero `sorry`, zero custom axioms »).
3. **Rejeu par l'organe.** Il écrit `lean-toolchain` dans son répertoire de sortie, lit la version de Lean réellement utilisée et refuse de continuer si elle diffère. Chaque pilier est compilé seul (`lean <fichier>`), comme le fait le script amont, quatre compilations en parallèle, bornées à quatre fils d'élaboration chacune (`LEAN_NUM_THREADS=4`) ; le code de sortie réel et la durée sont consignés.
4. **Lecture de la sortie.** Chaque commande `#print axioms` du source doit donner exactement une déclaration lue : une sortie tronquée est un échec, même sous un code de sortie nul.
5. **Confrontation aux receipts.** Pour chaque pilier, les noms des déclarations et leurs ensembles d'axiomes sont comparés à ceux du receipt amont. L'organe compte les receipts effectivement lus : un pilier dont le receipt manque est nommé dans la sortie et le code de sortie est 3, parce qu'une confrontation qui n'a pas eu lieu ne se lit pas comme une absence d'écart.

## 4. Résultat du rejeu (vérifié)

Code de sortie de l'organe : 0 — aucun pilier en échec, aucun écart avec les receipts. Sa sortie compte les confrontations : `receipts   : 24 compare(s) sur 24 pilier(s), 0 absent(s)`.

| P | Fichier | rc | `#print axioms` | Sans axiome | `propext` | `Quot.sound` | `Classical.choice` |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `Pillar1_RateDistortion_LUT.lean` | 0 | 30 | 3 | 27 | 18 | 18 |
| 2 | `Pillar2_Calibration_EBMoE.lean` | 0 | 16 | 4 | 12 | 3 | 3 |
| 3 | `Pillar3_PostRCO_Horizon_Gauge.lean` | 0 | 15 | 6 | 9 | 4 | 1 |
| 4 | `Pillar4_SOTA_Breakthrough_T1_T4.lean` | 0 | 11 | 2 | 9 | 3 | 3 |
| 5 | `Pillar5_Polyak_Discrete_Descent.lean` | 0 | 8 | 2 | 6 | 2 | 2 |
| 6 | `Pillar6_NagiApex_QEP_KKT.lean` | 0 | 9 | 1 | 8 | 3 | 3 |
| 7 | `Pillar7_ParetoSOTA_Dominance.lean` | 0 | 10 | 1 | 9 | 5 | 5 |
| 8 | `Pillar8_JinjaControlShift_Sprint.lean` | 0 | 8 | 1 | 7 | 3 | 3 |
| 9 | `Pillar9_Nullspace_ForwardKL_Shrinkage.lean` | 0 | 7 | 1 | 6 | 1 | 1 |
| 10 | `Pillar10_CalibrationSupport_DonorTradeoff.lean` | 0 | 7 | 1 | 6 | 1 | 1 |
| 11 | `Pillar11_InversionFree_CDQuant_DualOracle.lean` | 0 | 7 | 3 | 4 | 1 | 1 |
| 12 | `Pillar12_MasterKL_Saturation_EIV.lean` | 0 | 8 | 1 | 7 | 1 | 1 |
| 13 | `Pillar13_SchurCDQ_DeployedOracle_ZeroLeak.lean` | 0 | 8 | 1 | 7 | 4 | 4 |
| 14 | `Pillar14_OODTail_Condorcet_PostNorm.lean` | 0 | 13 | 2 | 11 | 5 | 5 |
| 15 | `Pillar15_ScaleBypass_ExposureBifurcation_Censoring.lean` | 0 | 15 | 1 | 14 | 7 | 7 |
| 16 | `Pillar16_HorizonAntiProxy_AttnQRouting_SaturationLimit.lean` | 0 | 15 | 1 | 14 | 8 | 8 |
| 17 | `Pillar17_GaugeEquivalence_HazardLock_ScaleRLVR_Power99.lean` | 0 | 15 | 2 | 13 | 9 | 9 |
| 18 | `Pillar18_PredictiveBridge_SurrogateIdentifiability.lean` | 0 | 17 | 11 | 6 | 6 | 0 |
| 19 | `Pillar19_WreathMonomial_MarginHessian_EIVFreeQEP_MinimaxRD.lean` | 0 | 17 | 11 | 6 | 6 | 0 |
| 20 | `Pillar20_TrueStockGGUFLimit_ResidualPerm_HessianRayCDQ_QATBarrier.lean` | 0 | 17 | 11 | 6 | 6 | 0 |
| 21 | `Pillar21_SBDWR_VarianceDecomposition_BiasAbsorption_TailSafety.lean` | 0 | 16 | 10 | 6 | 6 | 0 |
| 22 | `Pillar22_SBDWR_ShermanMorrison_BlockSchur_InPlace_Quant.lean` | 0 | 13 | 8 | 5 | 5 | 0 |
| 23 | `Pillar23_NagiMoE_RouterNullspace_RowCoupledCDQ.lean` | 0 | 20 | 13 | 7 | 7 | 0 |
| 24 | `Pillar24_ImatrixAnchored_CorrelationTransport_KKTAllocation.lean` | 0 | 16 | 10 | 6 | 6 | 0 |
| | **Total** | | **318** | **107** | **211** | **120** | **75** |

Lectures de la table :

- chaque pilier se termine par un code de sortie nul, sans ligne d'erreur et sans avertissement `declaration uses 'sorry'` ;
- les 318 commandes `#print axioms` des sources donnent 318 déclarations lues ;
- les trois dernières colonnes comptent les déclarations qui **dépendent** de l'axiome : une déclaration peut en compter plusieurs, une déclaration « sans axiome » n'en compte aucun ;
- `propext` apparaît dans toutes les déclarations qui ne sont pas sans axiome (107 + 211 = 318) ;
- le vocabulaire des axiomes se limite aux trois axiomes standard : aucun `sorryAx`, aucun axiome de `native_decide`, aucun axiome déclaré par le dépôt ;
- la compilation cumulée des 24 piliers est de 202 s (de 5,1 s à 16,5 s par pilier), durée mesurée sur ce poste.

## 5. Confrontation aux chiffres annoncés

| Grandeur | Annoncé (rapporté) | Mesuré ici (vérifié) | Verdict |
|---|---:|---:|---|
| Modules Lean compilables sous 4.37.1 | 24 | 24, code de sortie nul | reproduit |
| Audits `#print axioms` | 318 | 318 commandes, 318 déclarations lues | reproduit |
| Déclarations | 3 333 | 3 333 déclarations, comptées par leur mot-clé en tête de ligne, commentaires retirés | reproduit |
| `sorry` | 0 | 0 en code, 0 avertissement à la compilation | reproduit |
| Axiomes déclarés | 0 | 0 | reproduit |
| `Classical.choice` dans les piliers XVIII à XXIV | 0 | 0 (piliers 18 à 24) | reproduit |
| Receipts | un par pilier | 24 receipts, 24 comparés, 0 écart sur les noms et les ensembles d'axiomes | reproduit |

Deux nuances. D'une part les 318 déclarations auditées sont les seules que le dépôt soumette à `#print axioms` : les 2 388 énoncés de théorème ou de lemme ne le sont pas tous. L'absence de `sorry` sur l'ensemble des déclarations ne vient donc pas de `#print axioms`, mais de l'avertissement que Lean émet pour toute déclaration qui l'utilise — et qu'aucune compilation ici n'a produit. D'autre part l'absence d'axiome déclaré vaut pour le code lu : aucune ligne `axiom` hors commentaires.

## 6. Les deux réserves de l'issue, relues à ce HEAD (vérifié)

1. **`formal/verify_all.sh` ne mesure pas ce qu'il affiche.** Ligne 5 : `LEAN_BIN="${LEAN_BIN:-lean}"`, aucune version épinglée. Ligne 57 : `echo "=== EXIT CODE: 0 ==="`, chaîne constante ; `$?` n'est jamais lu. Un receipt se termine donc toujours par le même code, que la compilation ait réussi ou non ; en cas d'échec, c'est l'interruption du script par `set -euo pipefail` qui s'exprime, pas le receipt.
2. **`formal/receipts/lean_audit_summary.json` décrit une autre série.** Il annonce `pillars_checked: 18` et `total_printed_theorems: 202`, avec un `formal_dir` qui est un chemin absolu d'un autre poste. Ses 18 entrées citent des receipts nommés `Pillar1_RateDistortion_LUT_receipt.txt` et suivants : les 18 sont absents du dépôt, dont les receipts s'appellent `Pillar1_receipt.txt` à `Pillar24_receipt.txt`.

Aucun des deux ne contredit les preuves elles-mêmes : les 24 sources compilent et les 24 receipts sont justes. Ils signifient seulement que la confiance qu'on peut accorder aux receipts ne vient pas du script qui les produit.

## 7. Ce que les théorèmes établissent, et ce qu'ils n'établissent pas

**Ce qui est vérifié.** Les 24 piliers sont sans `import` : chacun définit ses propres objets. Les 24 définissent une classe `OrderedField` (par exemple `Pillar1_RateDistortion_LUT.lean:37`, `Pillar24_ImatrixAnchored_CorrelationTransport_KKTAllocation.lean:115`) et une structure `QRaw`, qui porte les rationnels exacts et sert à instancier les énoncés. Les énoncés sont génériques sur cette classe, et non sur celle de Mathlib.

**Un énoncé lu en entier.** `Pillar1_RateDistortion_LUT.lean:539-544` :

```lean
/-- Adding `m` bits halves step size `m` times: Δ_{b+m} = Δ_b / 2^m.
    Exact theorem: MSE(Δ / 2^m) * 4^m = MSE(Δ) — i.e., every extra bit cuts MSE by 4×. -/
theorem theorem1a_bennett_bit_gain (delta : α) (m : Nat) :
    let two : α := ofNatF 2
    let four : α := ofNatF 4
    bennettMSE (delta / powF two m) * powF four m = bennettMSE delta := by
```

Le noyau a vérifié que cette identité est démontrée pour la fonction `bennettMSE` définie dans le même fichier, sur tout type muni de la classe `OrderedField` du fichier. Rien de plus.

**Ce que cela n'établit pas.**

- **La fidélité du modèle.** Rien ne lie `bennettMSE`, `OrderedField` ou les hessiennes de `Pillar24` aux formules du papier ni à l'algorithme implanté dans le code du dépôt : cette correspondance est un objet de lecture, elle n'est pas vérifiée par machine.
- **Les résultats empiriques.** Les scores de référence, les tailles de modèle et les gains mesurés annoncés par le dépôt ne dépendent pas de ces preuves et ne sont pas mesurés ici.
- **La fidélité des en-têtes.** Les commentaires d'en-tête résument chaque théorème en prose (« Over any constructive `OrderedField F` (`0 sqrt`, `0` axioms)… », `Pillar24…:12`). Ces résumés n'ont pas été confrontés aux énoncés, hors l'exemple ci-dessus.

**Portée de cette lecture.** Deux en-têtes (piliers 1 et 24) et un énoncé complet ont été lus. Les 317 autres énoncés audités n'ont pas été relus : leur compilation et leurs axiomes sont vérifiés, leur contenu ne l'est pas.

La même limite a été mesurée sur les dépôts lanyonai : [reference/gorard-lanyonai-etape3.md](../reference/gorard-lanyonai-etape3.md).

## 8. Organe natif : les cinq questions

1. **Quelle série possède déjà la sémantique ?** La lecture d'une sortie `#print axioms` et la confrontation à une liste blanche appartiennent aux organes Lean du dépôt : `scripts/lean/audit_nf185_axioms.py` (parseur `parse_print_axioms`, classification `audit_declarations`), adossé au gate `proof-integrity`.
2. **Peut-on les invoquer ?** Oui, et l'organe de rejeu les invoque au lieu de les réécrire. Le parseur natif lit la liste d'axioms étalée sur plusieurs lignes, forme que Lean produit dès que la liste dépasse sa largeur d'écriture et que portent la plupart des receipts de ce dépôt : un parseur « une ligne, une déclaration » perdrait `Classical.choice` et `Quot.sound` sur ces déclarations. La normalisation des noms d'axiomes est celle du gate (`normalize_axiom_name`), chargée par le même organe.
3. **Que faut-il exporter ou refactorer ?** Rien : le parseur et la classification sont déjà appelables sans lake. `scripts/lean/axiom_check_step.py` n'a pas pu servir directement : son contrat d'environnement (`MODULES`, `PROJECT_PATH`, `lake env lean`) suppose un lake, et ce corpus n'en a pas.
4. **Quel témoin négatif ?** Les tests de l'organe vérifient qu'un axiome hors liste blanche, un `sorryAx`, une erreur de compilation, un code de sortie non nul, une commande `#print axioms` sans déclaration lue et un receipt absent sont chacun signalés, et que le parseur rend les trois axiomes d'une liste multi-lignes.
5. **Quelle vérification indépendante ?** Les receipts amont, produits sur une autre plateforme par un autre script : leur accord déclaration par déclaration avec le rejeu est la référence disjointe du claim.

L'organe est un outil de rejeu, pas un gate : il n'est branché sur aucun workflow et n'ouvre aucune issue.

## 9. Reproduire la mesure

```bash
git clone --depth 1 https://github.com/nagisanzenin/nagi-quant <dossier du corpus, hors dépôt>
git -C <dossier du corpus> rev-parse HEAD        # attendu : 702c1c15c2b60c1e2d377e93810d152e8c5e498e

LEAN_NUM_THREADS=4 python scripts/research/nagi_quant_lean_replay.py \
    --formal-dir <dossier du corpus>/formal \
    --out-dir <dossier de sortie> \
    --receipts-dir <dossier du corpus>/formal/receipts \
    --corpus-ref 702c1c15c2b60c1e2d377e93810d152e8c5e498e \
    --json <dossier de sortie>/replay.json
```

Prérequis : `elan` et le toolchain `leanprover/lean4:v4.37.1` installés sur le poste (`elan toolchain install leanprover/lean4:v4.37.1`). Sans eux, l'organe s'arrête avant toute mesure.

Témoin du code 3 : avec un `--receipts-dir` vide, le même rejeu rend `receipts   : 0 compare(s) sur 24 pilier(s), 24 absent(s)` et le code 3 ; les codes de sortie et les déclarations lues sont ceux du rejeu propre, seule la colonne `rec` passe à `NON`.

Codes de sortie : `0` rejeu propre, sans écart ; `1` au moins un pilier en échec ou un axiome hors liste blanche ; `2` lecture impossible, aucune mesure produite ; `3` rejeu propre mais différent des receipts, ou `--receipts-dir` fourni alors qu'au moins un pilier n'a pas son receipt.

Pour relire des journaux de compilation déjà produits, sans recompiler : ajouter `--parse-only`.
