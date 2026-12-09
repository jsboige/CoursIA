# Règles du harnais — détail

> REFERENCE — vivante — dernière révision 2026-12-09

Détail des règles [public-contribution-triage.md](../../.claude/rules/public-contribution-triage.md), [harness-hygiene.md](../../.claude/rules/harness-hygiene.md), [organ-first-implementation.md](../../.claude/rules/organ-first-implementation.md) et [coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md).

**Provenance** : campagne d'amincissement du harnais #29600 (mandat user du 09/12). Les passages ci-dessous sont déplacés depuis les règles, à l'identique — seule la cible des liens relatifs change. Ce fichier n'est pas chargé au démarrage : il se lit à la demande, et la règle injectée dit quand. Chaque règle garde dans le fichier injecté les phrases qui portent ses interdictions ; ce qui reste dans la règle est dit en tête de chaque section.

## Contributions publiques

Détail de [public-contribution-triage.md](../../.claude/rules/public-contribution-triage.md). Le périmètre, la règle HARD du ton, la lecture préalable, l'état honnête d'un défaut agentique, l'escalade obligatoire et l'unicité de la réponse publique restent dans la règle.

### La première réponse publique

La première réponse publique :

1. remercie la personne et reformule la demande sans la dénaturer ;
2. indique ce qui a été vérifié firsthand et ce qui reste incertain ;
3. propose une prochaine étape concrète ou l'aide nécessaire ;
4. évite tout jugement sur la personne, toute condescendance et toute réponse abrupte du type « le bot refuse ».

### Identité du flux

En cas de doute sur l'identité du flux :

- agent interne `myia-*` → règles internes ordinaires ;
- élève dans le cadre d'un TP → [student-pr-reviews.md](../../.claude/rules/student-pr-reviews.md), plus le protocole exercice → exemple au moment de l'intégration dans CoursIA ;
- autre auteur externe → présente règle, soit [public-contribution-triage.md](../../.claude/rules/public-contribution-triage.md).

### Deux modes de contribution

- **Issue / contribution classique** : aider à localiser, reproduire et sourcer la demande. Une PR est bienvenue mais facultative. Les critères techniques applicables restent ceux de [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md), formulés avec une aide concrète.
- **Correction volontaire d'un exercice** : ne pas la traiter comme une fuite accidentelle. Appliquer le protocole de conversion, crédit et remplacement de [exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md).

### Voir aussi — contributions publiques

- [CONTRIBUTING.md](../../CONTRIBUTING.md) — promesse publique et deux modes de contribution
- [exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md) — intégration d'une correction comme exemple guidé
- [student-pr-reviews.md](../../.claude/rules/student-pr-reviews.md) — exception scolaire et anti-fuite jury
- [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) — validation de fond

## Harness hygiene

Détail de [harness-hygiene.md](../../.claude/rules/harness-hygiene.md). La table des trois tiers et les anti-patterns interdits restent dans la règle ; se déplacent la citation du mandat, les quatre étapes de la discipline de consolidation et les renvois.

### Source — mandat user 2026-06-01

Source : mandat user 2026-06-01 — « une bonne discipline de consolidation de l'information dans des dispatchs qui n'encombrent pas en permanence le harnais ; le répertoire docs est là pour accueillir la doc pérenne référencée succinctement par les fichiers du harnais ».

### Discipline de consolidation (avant d'ajouter au harnais)

1. **Est-ce durable ?** Non → dashboard. Oui → étape 2.
2. **Est-ce du détail ?** Oui → `docs/<theme>.md` + un pointeur d'une ligne dans le harnais. Non (règle / pointeur bref) → harnais directement.
3. **Le changement est-il normatif et substantiel ?** Si oui → PR + sign-off user avant merge, conformément à CLAUDE.md §A. Un mandat user direct vaut sign-off ; une correction non normative n'en exige pas de supplémentaire, mais passe toujours par PR + review.
4. **Préserver avant de réduire** (cf CLAUDE.md global « Consolider != Archiver ») : merger le contenu durable dans sa cible AVANT de trimmer la source. Citer la cible comme preuve.

### Voir aussi — harness hygiene

- CLAUDE.md global — « Knowledge Preservation » + « Consolider != Archiver »
- [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) — reporting dashboard
- [coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md) — rapports coord = dashboard, pas repo
- [procedures-recurrentes.md](procedures-recurrentes.md) — procédures + leçons cycle merge consolidées

## Organ-first implementation

Détail de [organ-first-implementation.md](../../.claude/rules/organ-first-implementation.md). Le périmètre, les cinq questions, la règle de verdict `CHANGES_REQUESTED`, la porte de sortie et le détecteur restent dans la règle ; se déplacent la justification, l'exemple fondateur et les renvois.

### Justification

C'est le geste de la checklist 6 axes d'`INTRINSIC` ([sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md)) transposé : on n'interdit pas la réimplémentation, on interdit de la faire **sans avoir nommé l'organe qu'on contourne**.

### Le défaut existe partout

Le défaut existe partout (« un notebook Search qui refait du SMT plutôt que d'appeler Z3 »).

### Ce que le détecteur repère

`scripts/audit/detect_organ_duplication.py` repère dans un diff les symboles qui collisionnent avec l'API publique des organes de séries (`grounded_extension`, `sparql_update`, `plan`, `posterior`, …), avec contrôle positif sur le cas Greffe2 et exemption des copies déclarées.

### Voir aussi — organ-first

- #13564 — constat, occurrences, arbitrages, sign-off
- #16776 — l'organe (détecteur) : spec, contrôles, acceptance
- [sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) — checklist 6 axes `INTRINSIC`, dont ce geste est le transposé

## Coordinator discipline

Détail de [coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md), déjà un pointeur vers le skill `/coordinate` et [secrets-and-coord-detail.md §2](secrets-and-coord-detail.md#2-coordinator-discipline-ai-01). L'index des règles (Garde d'identité, R0 à R7) reste dans la règle : ses numéros sont stables et cités par les règles sœurs ; se déplacent les renvois, tous vers des fichiers déjà chargés dans chaque session.

### Voir aussi — coordinator discipline

- [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) — plancher multi-grain, backlog pickup 8 sources, queue profonde
- [git-workflow.md](../../.claude/rules/git-workflow.md) — branches feature/, no force push
- [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) — Critere CHANGES_REQUESTED
- CLAUDE.md section A — ai-01 review et merge, agents ne mergent pas
- CLAUDE.md section H.4 — Merges coord JAMAIS complaisants

## Voir aussi

- [pr-review-context.md](pr-review-context.md) — contexte et prescriptions de revue des PR
- [procedures-recurrentes.md](procedures-recurrentes.md) — procédures récurrentes et leçons des cycles de merge
- [../../CLAUDE.md](../../CLAUDE.md) — règles critiques du dépôt : §A gouvernance des règles, §G vigilance, §H validation
