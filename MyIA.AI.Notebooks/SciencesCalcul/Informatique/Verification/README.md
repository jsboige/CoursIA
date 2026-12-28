# VERIF — Vérification formelle (invariants, cohérence, limites)

Sous-série de la série [Lean](../../../SymbolicAI/Lean/README.md) — **îlots de vérification formelle** de la gradation #17545 : les carnets qui ne se contentent pas de **déclarer** une propriété, mais l'**exhibent** — un invariant de conservation mesuré sur un état concret, un témoin de Dutch book qui certifie l'absence de livre, des limites de calculabilité certifiées au noyau — en lecture statique Python et en exécution **native** (kernel `lean4-wsl`, `#check` / `#eval` / `#print axioms`). Le fil rouge : **la preuve est un témoin, pas une assertion** — qu'un énoncé *type-checke* n'est pas la même chose qu'il soit *résolu*, et un axiome se compte, il ne se suppose pas.

Les anciens identifiants (ex. `Lean-23` → `VERIF-02`, `Lean-34b` → `VERIF-07`) sont consignés dans `docs/reference/rename-ledger.tsv`.

## Parcours principal

| Carnet | Ce qu'on y apprend | Durée |
|---|---|---|
| [VERIF-01-Confiance-Preuves-Lean](VERIF-01-Confiance-Preuves-Lean.ipynb) | La fiabilité d'un certificat formel, piste Dougherty/von Hippel 2026 (*Lies, Damned Lies, and Proofs*) : une mis-définition rendant la preuve trivialement vraie, les axiomes de secours mesurés par `#print axioms` (`sorryAx` transitif, `native_decide`, `Classical.choice` whitelisté par nom), l'implosion depuis `False` (0 axiome) — kernel `lean4-wsl`, lake `mathlib_examples`, 3 exercices ; approfondissement : [VERIF-01b](#autour-de-01) | 30 min |
| [VERIF-02-ERC20-Invariant-Lean-Python](VERIF-02-ERC20-Invariant-Lean-Python.ipynb) | L'invariant de conservation d'un jeton ERC-20 (`Σ balances = totalSupply`) : traces jouets en Python, lectures statiques des 17 déclarations du lake `erc20_lean`, propreté axiomatique par absence de `sorry`, Monte-Carlo sur la tolérance numérique (#11710) — kernel `python3` | 40 min |
| [VERIF-03-ERC20-Invariant-Lean](VERIF-03-ERC20-Invariant-Lean.ipynb) | Le même invariant, mais **résolu par le kernel** : les 17 déclarations du lake `erc20_lean` interrogées (`#check`), l'invariant et les transitions `mint`/`burn`/`transfer` **évalués** sur un état concret (`by decide`), `#print axioms` natif sur les 5 théorèmes phares, la pyramide op → trace `Reachable` → invariant type-checkée avec ses gardes (#11721) | 30 min |
| [VERIF-04-Calibration-Lean](VERIF-04-Calibration-Lean.ipynb) | Les cibles de calibration du prouveur multi-agents (Epic #1453, P1-P5) importées et exécutées : chaque définition/théorème interrogé par `#check`/`#eval`/`#print axioms`, sorties du compilateur Lean | 35 min |
| [VERIF-05-Coherence-et-Temoin-Python](VERIF-05-Coherence-et-Temoin-Python.ipynb) · [jumeau Rust](VERIF-05-Coherence-et-Temoin-Rust.ipynb) | La cohérence de de Finetti et son témoin (Dutch book) : un livret qui encaisse l'écart d'inclusion-exclusion uniformément dans les 4 états, un balayage borné exhaustif (390,625 combinaisons, sorties du carnet : `{combis:,}` sur `[-12,12]^4`) qui certifie l'absence de livre sur le système réparé, la stabilité affine vNM mesurée — kernel `python3` | 40 min |
| [VERIF-06-Calculabilite-et-Limites-Lean-Python](VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb) | **Tranche E** de l'Epic #15066 : calculabilité, diagonalisation et limites — témoins exécutables (diagonale de l'arrêt bornée, point fixe diagonal) puis certification au noyau via le lake `formal_logic_lean` : Church, arrêt→incomplétude, Gödel I/II, Rosser, Tarski et Löb, `#check`/`#print axioms` audités — kernel `python3`, 3 exercices ; approfondissement : [VERIF-07](#autour-de-06) | 45 min |

## Comment lire ce README

**Entrée** : les carnets de la série parente [Lean](../../../SymbolicAI/Lean/README.md) qui ont déjà posé la distinction *type-checker* vs *résolvant* et le rôle du `sorry` comme marqueur de dette.

**Sortie** : [Lean-26-Munkres-Tribute-Lean](../../../SymbolicAI/Lean/Lean-26-Munkres-Tribute-Lean.ipynb) et au-delà, ou les autres îlots de la gradation #17545 (GALOIS, Langlands, GROTH, ANALYSE).

**Prérequis d'entrée** : les deux compagnons ERC-20 (VERIF-02 puis VERIF-03) forment le cœur et suffisent à la première lecture ; VERIF-05/06/07 reprennent le vocabulaire de la logique formelle (théorème, axiome, témoin) sans l'avoir formalisé. VERIF-08 est autonome : il demande seulement de savoir lire une fonction Python et une sortie de solveur SMT.

Le plus court chemin qui montre tout le geste : VERIF-02 (l'invariant en Python) → VERIF-03 (le même invariant évalué au noyau) → VERIF-01 (comment on compte les axiomes qui ont rendu les deux crédibles). Les carnets de logique (05, 06) forment une autre porte, indépendante, et le carnet de calibration (04) s'adresse au prouveur multi-agents plutôt qu'au lecteur de proofs.

## Approfondissements

### Autour de 01

| Extension | Notebook | Ce qu'elle ajoute | Prérequis en plus | Outil |
|-----------|----------|------------------|-------------------|-------|
| VERIF-01b | [VERIF-01b-Vero-Banc-Depots-Verifies-Lean-Python](VERIF-01b-Vero-Banc-Depots-Verifies-Lean-Python.ipynb) | La liste de confiance exercée sur un banc réel, Vero (Ye et al., 2026) : une instance épinglée et compilée, les deux modes de l'agent (preuve seule, code et preuve) exécutés avec leur coût, l'audit d'axiomes poussé jusqu'au refus (`sorryAx`, axiome hors liste, déclaration qui trivialise un énoncé), un témoin négatif vérifié par le noyau, l'écart entre le taux de spécifications passées et le taux de dépôts résolus — kernel `python3-lean`, pilotage de `lake` sous WSL, 3 exercices | [VERIF-01](VERIF-01-Confiance-Preuves-Lean.ipynb) : lire `#print axioms` et connaître le rôle de `sorryAx` ; les réglages du modèle local de la série | `python3-lean` |
| VERIF-01c | [VERIF-01c-Verisoftbench-Banc-Depots-Reels-Lean-Python](VERIF-01c-Verisoftbench-Banc-Depots-Reels-Lean-Python.ipynb) | VeriSoftBench (Xin et al., 2026), du code qu'on n'a pas écrit : le banc recompté dans son enregistrement épinglé (500 tâches, 23 dépôts, 5 domaines) et confronté à son article, un sous-ensemble écrit par une règle déclarée (6 tâches d'un dépôt sans Mathlib), l'organe du banc emprunté (`PromptBuilder`, `verify_one`, `LeanREPL`) par une seule couture, treize candidats qui montrent que le verdict est un code de sortie — trois fraudes passent, `#print axioms` en voit deux sur `sorryAx` et deux sur un axiome déclaré — puis un modèle à budget fixé, ses échecs classés, et la contradiction mesurée entre la consigne du banc et son assembleur — kernel `python3-lean`, WSL avec `elan`, 3 exercices | [VERIF-01](VERIF-01-Confiance-Preuves-Lean.ipynb) : `#print axioms` et `sorryAx` ; [VERIF-01b](VERIF-01b-Vero-Banc-Depots-Verifies-Lean-Python.ipynb) : pilotage de `lake` depuis Python | `python3-lean` |

### Autour de 06

| Extension | Notebook | Ce qu'elle ajoute | Prérequis en plus | Outil |
|-----------|----------|------------------|-------------------|-------|
| VERIF-07 | [VERIF-07-FairBot-Loeb-Lean-Python](VERIF-07-FairBot-Loeb-Lean-Python.ipynb) | FairBot par le théorème de Löb : le dilemme du prisonnier résolu en un coup (Barasz et al. 2014), sur trois niveaux — témoin syntaxique, interface modale L2, module L3 `FormalLogic.FairBotLoeb` — coopération, inexploitabilité, défection vraie mais non prouvable | [VERIF-06](VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb) : la logique formelle (Church, Gödel, Rosser, Tarski, Löb) et ses témoins exécutables | `python3` |
| VERIF-08 | [VERIF-08-Contrat-Ambigu-Z3-Python](VERIF-08-Contrat-Ambigu-Z3-Python.ipynb) | Deux contrats possibles d'une consigne de recherche, contre-exemples Z3 rejoués contre les fonctions Python, distinction mesurée entre programme fautif et règle ambiguë, puis vérification exhaustive bornée et 5000 tests aléatoires | Savoir lire une fonction Python et une sortie de solveur SMT | `python3` + `z3-solver` |

## Statut

Carnets **exécutés** : les cellules code tournent sans erreur (les trois compagnons natifs exigent le kernel `lean4-wsl` et le lake correspondant). VERIF-01b demande en plus WSL avec `elan` et `lake`, et le modèle local de la série pour les cellules qui mesurent les deux modes : sans lui, ces cellules montrent des appels sans réponse, et le carnet s'exécute quand même. VERIF-01c demande WSL avec `elan` et le réseau : il clone le banc et le dépôt du sous-ensemble à leurs révisions épinglées. Sa section 6 lit dans l'environnement un point d'accès OpenAI-compatible (`COURSIA_VERIF_LLM_URL`, ou les en-têtes de la passerelle de la flotte) : sans clé locale, la sonde locale affiche « non mesuré » ; sans accès à un service, le carnet s'arrête à la section 6. Le décompte des cellules figure au catalogue (`COURSE_CATALOG.generated.json`).
