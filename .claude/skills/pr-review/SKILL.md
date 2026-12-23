---
name: pr-review
description: Règles de revue de PR du dépôt CoursIA — émission du verdict et marqueurs, taxonomie [ACTION]/[DIAG]/[ASK], lecture des checks à la source, critères CHANGES_REQUESTED A à I, exceptions PRs étudiantes et contributions publiques. À charger avant toute review, approbation, demande de changements ou merge.
---

# PR Review Discipline — anti-complaisance

S'applique à **tous les reviewers**, humains et bots (clusterManager-Myia, jsboige self-bot, ai-01 coordinateur).

**Exception — PRs de TP étudiantes (mandat user 2026-05-20).** Les critères A-H ci-dessous visent les PRs **internes/contributeurs**. Les PRs **étudiantes** suivent [student-pr-reviews.md](student-pr-reviews.md) : review **bienveillante**, bypass template + CI, **pas de CHANGES_REQUESTED** sur scaffolding. Ne PAS appliquer A-H à un TP étudiant.

**Contributeurs publics.** Les critères de fond A-H restent applicables à une PR publique ordinaire, mais le triage, le ton et l'escalade suivent [public-contribution-triage.md](../../rules/public-contribution-triage.md) : aider à qualifier et corriger, jamais opposer un verdict abrupt ou impersonnel. Une correction volontaire d'exercice suit en plus [exercise-example-labeling.md](../../rules/exercise-example-labeling.md).

**Texte intégral de chaque section** (justifications, mesures, instances fondatrices), contexte, incidents fondateurs, workflow ai-01 et anti-patterns détaillés : [pr-review-context.md](../../../docs/reference/pr-review-context.md#slim-29600-review-tranche5b) — une ancre `slim-29600-review-<section>` par section, index à l'ancre.

## Critères CHANGES_REQUESTED obligatoires (HARD)

Un reviewer **DOIT** poster `state: CHANGES_REQUESTED` (pas COMMENTED, pas APPROVED) si **un seul** point est violé. APPROVED malgré violation = **complicité de complaisance**.

### A. Composites trop larges (split obligatoire)

| Métrique | Seuil « split required » |
|---|---|
| `additions + deletions` | > 3000 lignes hors notebooks |
| `changedFiles` | > 15 fichiers (hors `_output.ipynb` et données) |
| Features distinctes dans `## Summary` | > 4 |
| Domaines différents (ML + Lean + GenAI mêlés) | > 1 domaine |

**Fournée homogène : exemptée des seuils (décision user 2026-11-03, Q162 a).** Une PR qui applique **une seule classe de correction**, produite par un fixer déterministe et vérifiée par l'organe de cette classe, a pour plafond **une série entière**. Le body nomme le fixer, l'organe et la sortie de l'organe avant et après. Si la PR ajoute une deuxième classe ou une retouche à la main, l'exemption tombe et les seuils s'appliquent.

### A bis. PR de campagne : une livraison substantielle, pas carnet par carnet (mandat du mainteneur du 30/11)

Un geste de campagne (même geste, même issue) se livre en **fournée d'une sous-série ou d'une classe entière**, jamais carnet par carnet ; le carnet touché est traité **en entier, une fois**. Le critère est la **substance du geste** rapportée à l'objectif de l'issue, pas un seuil de lignes. Restent légitimes le correctif bloquant (dont un correctif réel de deux lignes), le bump de sous-module et la PR dont l'issue est elle-même le sujet. La garde advisory `campaign-thin` (≥ 3 PRs ouvertes de faible volume, même lane et issue) nomme le motif répété ; elle ne bloque ni une PR isolée ni un petit correctif réel. Règle complète, exceptions et recette de suivi : §L120 du contexte.

### B. Lean : preuve de progrès vérifiable

Toute PR touchant `*.lean` ou `agent_tests/prover/` **DOIT** inclure dans le body :

1. Compte de `sorry` **réel** avant/après — `python scripts/lean/count_code_sorry.py --json`, champ `distinct_code_sorry`. **Pas `grep -c sorry`**.
2. Le body joint le build log complet (le sien ou celui de po-2026), puis ai-01 vérifie par `lake build` local avant le merge (cf [lean-merge-discipline.md](../../rules/lean-merge-discipline.md) §1) — un lien CI seul ne suffit pas, ni un claim dans le body. Sans env Lean local, délégation a po-2026 avec build log complet + compte de `sorry` reel avant/apres.
3. Lien vers `Proof integrity SUCCESS` (job CI `proof-integrity` → `LeanVerifier.check_axioms(module, fail_on_sorry=True)`)
4. Si refactor du prover Python : justifier pourquoi il est nécessaire au claim Lean (sinon split)

**Trois classes d'axiomes sont `forbidden`**, pas seulement le `sorry` : `native_decide.*`, `sorryAx`, `Classical.choice` (souvent légitime — se whiteliste **par nom explicite**, jamais par wildcard).

**Un `proof-integrity SUCCESS` antérieur au 2026-07-28 ne prouve PAS l'absence de `native_decide`**.

**B.3 se lit « non applicable » — et s'ÉCRIT tel quel dans le body** dans deux cas, jamais sauté en silence : job non câblé (#8677), `target-modules` hors cible (#8782). Câblage = **exactement** les workflows appelant `lean-axiom.yml` (`grep -ln 'lean-axiom' .github/workflows/*.yml`, moins le fichier lui-même). Triage : [lean-axiom-coverage.md](../../../docs/reference/lean-axiom-coverage.md).

### C. ML : multi-seed obligatoire

Toute PR claim « BEATS » / « improvement » sur métriques ML/trading **DOIT** inclure : (1) walk-forward 5-fold ; (2) **≥4 seeds** parmi 0/1/7/42/99 ; (3) **la conjonction** edge ≥ 2σ cross-seed **ET** Diebold-Mariano `dm_p_median < 0.05` — les deux, pas σ seul — le DM portant sur une **perte de précision** (`loss_fn="mse"` ou `"mae"`) ; `loss_fn="linear"` est un **contrôle de biais**, jamais la jambe de la conjonction ; (4) comparaison à majority baseline + coûts de transaction (5bps SPY, 10bps crypto) ; (5) **pas de FAANG/Mag7** en training ; (6) verdict honnête « BEATS » / « NO BEATS » / « INCONCLUSIVE » — jamais « promising » ; (7) **rapport de biais par modèle** dans le body (`mean(e)` signé ou biais OOS, modèle ET baseline) — un edge porté par le biais (pas par la précision) se déclare comme tel.

Single-seed ou single-fold = **CHANGES_REQUESTED** sauf flag explicite `[POC]` dans le titre.

### D. Notebooks : preuve d'exécution réelle

1. Sortie de `papermill` ou kernel exec (coller les premières lignes)
2. Vérification 0 erreur volontaire (`grep -nE "raise NotImplementedError|assert False|1/0"`)
3. Cellules code = `execution_count: <int>` ET `outputs: [...]` cohérents (C.2)
4. Le diff ne supprime pas de cellule `# Solution` / `# Exemple résolu` sans issue référencée
4bis. **Enrichissement markdown-only : vérifier de l'œil la POSITION de chaque `### Lecture du résultat` / `### Interprétation`** — elle doit suivre la cellule de code dont l'output porte la valeur citée, jamais un id voisin. Le regard humain est l'organe. [cell-interpretation-ordering.md](../../rules/cell-interpretation-ordering.md) (path-gated notebooks).
4ter. **Prose ajoutée : du contenu, pas un récit de correction** (Epic #20250). Lire ce que la PR **ajoute** en markdown : une section qui raconte la correction (corrigendum, cycle, lane, DM, réserve, horodatage, « cellule N corrigée ») au lieu d'enseigner = `CHANGES_REQUESTED`, la substance part dans le body ou l'issue. Le critère est la **part** du carnet, pas la présence d'un mot (une mention de provenance passe). Instrument : `python scripts/notebook_tools/check_activity_leak.py --diff origin/main...HEAD`.
5. **PR « alignement doc-honesty » (#8052/#3801) : diagnostic C.4 obligatoire** — le body **DOIT** porter la section `## Diagnostic dérive` ([notebook-conventions.md](../../rules/notebook-conventions.md)) : POURQUOI l'output a dérivé (**a** env/kernel · **b** claim antérieure fabriquée · **c** moteur upstream · **d** régression dépendance · **e** stochasticité non-seedée) + verdict `CAUSE_FIXED` / `CAUSE_INTRINSIC` (condition d'entrée de `CAUSE_INTRINSIC` : *l'outil existe-t-il ?*, vérifiée à la source).

**Refus si :** le body **ne contient pas** `## Diagnostic dérive` (citer #8364 en label ne suffit pas) · verdict `CAUSE_INTRINSIC` sans la preuve que l'outil n'existe pas, n'est pas public ou n'est pas installable/invocable (un outil invocable relève de RECOVERABLE-*, [sota-not-workaround.md](../../rules/sota-not-workaround.md)) · la valeur ré-alignée est un **nombre de perf/timing/accuracy/coût** ET le notebook est **re-exécutable localement** (règle F) : elle doit venir d'une **re-exécution fraîche**, jamais d'un byte-surgical markdown-align (#8479). Si une re-exec est **déjà due** : **folder** l'alignement dedans.

6. **PRs notebook : vérifier le verdict du check-run `Output-failure ratchet (base vs PR)`** (organe `scripts/notebook_tools/check_output_failure_text.py` — **bloquant**) — il DOIT être `success`. `TOOL_FAILURE` ou `MACHINE_PATH` qui **augmente** sur la PR = **régression → `CHANGES_REQUESTED`**, même si les points 1-3 passent.
7. **PRs notebook : lire le check-run `Output-collapse ratchet (base vs PR)`** (organe `scripts/notebook_tools/check_output_collapse.py` — **bloquant**). Le verdict est dans le statut du check. Un finding `SIGNATURE` = **re-exécution sans les clés → `CHANGES_REQUESTED`**. Un finding `MAGNITUDE` (perte d'un ordre de grandeur par cellule, hors exemptions automatiques) exige une **justification dans le body** (allègement déclaré) — sans elle : `CHANGES_REQUESTED`.
8. **PRs notebook : lire le check-run ADVISORY `Source-collapse ratchet (base vs PR, advisory)`** (organe `scripts/notebook_tools/check_source_collapse.py`). Un finding `MAGNITUDE` exige une **justification dans le body** (allègement déclaré) — sans elle : `CHANGES_REQUESTED`. Les exemptions automatiques (contenu déplacé vers une AUTRE cellule du **même** notebook, purge de texte de diagnostic type `CS####`/`warning`) blanchissent le signal : leur silence n'est **pas** un acquittement, et un `exempt-moved` qui ne déplace que quelques lignes doit être recontrôlé à l'œil. Mécanisme `STRUCTURE` (`emptied`, `orphan-output`) → **restaurer la source ou retirer la sortie**, sinon `CHANGES_REQUESTED`.

**Advisory `.NET execution_count` ≠ outputs vides autorisés (#5214).** L'advisory autorise à sauter la ré-exécution **CI** seulement : une cellule .NET committée **DOIT** porter `execution_count != null` (`validate_pr_notebooks.py` FAIL sur `.NET` + `null` ; toléré seulement si exécution locale impossible : QC Cloud, Lean). Verdict attendu dans le body : `EXEC_PROVED` vs `STRUCTURAL_ONLY` (refus).

### E. Documentation / Admin : groupement obligatoire

PRs uniquement docs/README/CLAUDE.md/rules : un diff **fin** suit le §A bis. Le refus reste aussi la sortie pour de multiples READMEs sans cohérence entre séries.

**Feuille README — les totaux ne se mettent pas à jour à la main** (arbitrage user 2026-09-24, #17029 revertée). Ces statistiques relèvent de la **régénération du catalogue** (`CATALOG-STATUS`). Une PR de README dont la substance est une mise à jour de totaux = `CHANGES_REQUESTED`. L'organe qui les repère est `python scripts/notebook_tools/check_prose_quantitative_claims.py --diff origin/main...HEAD` : son check-run `prose-counts` est **bloquant sur les lignes ajoutées** — un compte faux en ligne ajoutée rougit la PR ; une ligne de compte fausse se **supprime** au profit du renvoi au catalogue, elle ne se remet pas à jour. Après l'ajout d'un notebook, la PR de README livre le **corps qui le présente** : sa section (ce qu'il démontre, ses outils, sa place dans le fil de la série), ses lignes dans les tables de navigation, les acquis et les parcours — contenu fidèle au notebook, lu avant d'écrire. Une PR qui corrige un passage d'un README ne laisse pas d'incohérence ailleurs dans le fichier (listes, arbres, liens) ; corriger l'intro en laissant une liste obsolète plus bas = `CHANGES_REQUESTED`.

### F. Audit reassessment / « false positive »

DOIT documenter : (1) critère exact violé par l'audit initial (pattern cité) ; (2) méthodologie de vérification (pas « j'ai regardé visuellement ») ; (3) ≥3 cellules-types vérifiées avec preuve. Cf [audit-reassessment.md](../../rules/audit-reassessment.md).

### G. QC : backtest obligatoire

Toute PR touchant `MyIA.AI.Notebooks/QuantConnect/projects/` DOIT inclure : (1) backtest run (`create_compile` + `create_backtest` via MCP) ; (2) Sharpe/CAGR/MaxDD dans le body ; (3) période OOS distincte du training.

### H. Vrai outil SOTA + problème non-trivial

Refus (`CHANGES_REQUESTED`) si :

1. **Workaround dégradé sans verdict SOTA écrit** — sortie de substitution **alors que l'outil réel est installable/invocable/rebranchable**, sans un des 5 verdicts (SOTA-OK / RECOVERABLE-LOCAL / RECOVERABLE-MACHINE / RECOVERABLE-USER-HAND / INTRINSIC) écrit dans le body. **Un verdict `INTRINSIC` ne s'approuve qu'après vérification firsthand de sa prémisse à la source** (l'outil existe-t-il, est-il public, installable ?).
2. **Problème dégénéré** — moteur démontré sur un cas trivial où le SOTA équivaut à une baseline (BFS vs A* sur coût uniforme) → exiger complexification ou problème additionnel.
3. **Sortie de cellule hand-éditée** au lieu de corriger la cause + re-exécuter (Stop & Repair, [secrets-hygiene.md](../../rules/secrets-hygiene.md) règle 6) — hors quantbook QC, `metadata.papermill`, et `probeAddresses` strip post-re-exec .NET.

Détail des 5 verdicts : [sota-not-workaround.md](../../rules/sota-not-workaround.md).

### I. Organe neuf : avec son plan de fournées (décision user 2026-11-03, Q162 d)

Un nouvel organe (détecteur, census, garde) ne se merge qu'avec son **plan de remédiation** écrit dans le body : la lane qui corrige, le nombre de PRs de fournée prévues, l'issue qui les porte. Il doit aussi mesurer une classe de défaut **substantielle**. Un census qui ouvrirait des issues sans lane pour les traiter = `CHANGES_REQUESTED`.

## Émission du verdict — un point qui tient le merge porte un marqueur (HARD, #14682)

Toute review (bot ou humaine) formulant **un point tenant le merge** porte un **marqueur reconnu** : préfixe de verdict (`[Hermes] COMMENT_WITH_CONCERNS`, `CHANGES_REQUESTED`) ou glyphe de sévérité (🟡, 🔴). L'organe B.0 (`scripts/check_unaddressed_nits.py`, `CONCERN_MARKERS`) ne lit **que** ces marqueurs. **Ne pas élargir** le filet à des mots de prose : le contrat est côté émission, pas côté filet.

### Commentaires de diagnostic — taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` (#15511 P1)

Tout commentaire agent **de diagnostic** sur une PR porte, en **première ligne non vide**, l'un des trois tags : `[ACTION]` (le commentaire porte une action — patch, rebase, rerun, fix), `[DIAG]` (diagnostic pur, sans action attachée), `[ASK]` (attente d'une décision tierce). Les commentaires **de protocole**, dont le marqueur occupe déjà la première ligne, la gardent et ne portent aucun des trois tags : dossier `[ADJOINT PREFLIGHT]`, claims et livraisons (`[CLAIMED]`, `[CLAIMED-AMEND]`, `[RELEASED]`, `[DELIVERED]`), levées `[OVERRIDE]`, verdicts `[Hermes]`, rouges hérités de la base (`[BASE-INHERITED]`, #26364). Contrat **côté émission**, comme les marqueurs de verdict. L'organe B.0 bloque la PR à **plus de 3 `[DIAG]` consécutifs sans `[ACTION]` intercalé** (`DIAG-LOOP`). La règle qui lie commentaire et action vit dans [feedback_comment_action_link.md](feedback_comment_action_link.md).

### Répondre à une réserve — la forme sûre (HARD, #17071)

Une réponse d'auteur qui **cite** le token de verdict ou un marqueur de prose reconnu par `CONCERN_MARKERS` (p. ex. `avant merge`) peut elle-même devenir une réserve B.0 : la PR reste bloquée **à fond réparé**. Pour le marqueur de prose, encager **ce marqueur lui-même** avec des backticks ou `« »` (formes mesurées) le neutralise ; un bloc de citation `>` ne le protège pas. Pour le token de verdict, la forme sûre reste de l'encager (backticks, `« »`, apostrophes, bloc de code) ou de le nommer en position de **mention** (`suite à ta réserve`, `verdict X` sans deux-points) — jamais le gras (forme d'**émission**), jamais le token nu, et encager un mot **voisin** ne protège rien.

## Lecture de l'état des checks — à la source, dans les DEUX sens (HARD, #16765)

**Ne jamais refuser un merge sur le premier rouge de la liste**, ni acquitter sur son premier vert : re-lire à la source `commits/<headRefOid>/check-runs` et plier **dernier `started_at` par nom** — `python scripts/check_run_state.py --pr <N>` fait la lecture (fold canonique `pr_gate.py::dedupe_latest`, contrat dossier `checks: latest-wins-green`). Un `latest` vert n'est **pas** une preuve de mergeabilité : le helper rend ces `residual_reds`, le verdict de merge reste `mergeStateStatus`.

## Voir aussi

- [docs/reference/pr-review-context.md](../../../docs/reference/pr-review-context.md) — contexte, incidents, workflow ai-01, anti-patterns, texte intégral des sections
- [student-pr-reviews.md](student-pr-reviews.md) · [feedback_comment_action_link.md](feedback_comment_action_link.md) — règles de review dont le corps vit dans ce skill
- [sota-not-workaround.md](../../rules/sota-not-workaround.md) · [notebook-conventions.md](../../rules/notebook-conventions.md) · [anti-regression.md](../../rules/anti-regression.md)
