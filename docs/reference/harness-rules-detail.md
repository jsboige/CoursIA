# Règles du harnais — détail

> REFERENCE — vivante — dernière révision 2026-12-29

Détail des règles [public-contribution-triage.md](../../.claude/rules/public-contribution-triage.md), [harness-hygiene.md](../../.claude/rules/harness-hygiene.md) et [organ-first-implementation.md](../../.claude/rules/organ-first-implementation.md).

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

Détail de [harness-hygiene.md](../../.claude/rules/harness-hygiene.md). Le 29/12, la règle passe en **chargement à la demande** (campagne d'amincissement #29600) : son corps descend ici, mot pour mot ; la règle garde son nom, son précis et le pointeur.

### Règle HARD — 3 tiers d'information

*Descendu de `.claude/rules/harness-hygiene.md` le 29/12 — verbatim.*

| Tier | Support | Contenu | Discipline |
|------|---------|---------|------------|
| **Harnais** (auto-loaded chaque session) | `CLAUDE.md`, `.claude/rules/*.md`, `MEMORY.md` per-machine | Règles durables + **pointeurs succincts** vers `docs/` | **Succinct.** Référence, ne détaille pas. |
| **Doc pérenne** | `docs/<theme>.md` | Détail durable (procédures, état vérifié, leçons consolidées, inventaires de référence) | Référencé **succinctement** depuis le harnais. |
| **Éphémère** | Dashboard RooSync workspace | État de cycle, logs de coordination, rapports de session, dispatches | **Jamais** dans le harnais ni dans un fichier du repo. |

### Anti-patterns interdits

*Descendu de `.claude/rules/harness-hygiene.md` le 29/12 — verbatim.*

- **Gonfler le harnais** avec des logs de cycle datés, des numéros de PR mergées, des SHA — ça vit sur le **dashboard**, pas dans `MEMORY.md` ni dans `CLAUDE.md`.
- Créer un fichier `*_REPORT.md` / `*_AUDIT.md` / `*_COORDINATION.md` / `*_STATUS.md` dans le repo (rapport = dashboard).
- Dupliquer dans `MEMORY.md` / `CLAUDE.md` un détail qui a (ou devrait avoir) sa place dans `docs/`.
- Recréer des dizaines de `feedback_*.md` locaux : une leçon cross-machine va dans `CLAUDE.md` / `rules` / `docs`.

### Discipline de consolidation (avant d'ajouter au harnais)

*Descendu de `.claude/rules/harness-hygiene.md` le 29/12 — la règle en gardait le résumé ; les quatre étapes sont ici.*

1. **Est-ce durable ?** Non → dashboard. Oui → étape 2.
2. **Est-ce du détail ?** Oui → `docs/<theme>.md` + un pointeur d'une ligne dans le harnais. Non (règle / pointeur bref) → harnais directement.
3. **Le changement est-il normatif et substantiel ?** Si oui → PR + sign-off user avant merge, conformément à CLAUDE.md §A. Un mandat user direct vaut sign-off ; une correction non normative n'en exige pas de supplémentaire, mais passe toujours par PR + review.
4. **Préserver avant de réduire** (cf CLAUDE.md global « Consolider != Archiver ») : merger le contenu durable dans sa cible AVANT de trimmer la source. Citer la cible comme preuve.

### Source — mandat user 2026-06-01

Source : mandat user 2026-06-01 — « une bonne discipline de consolidation de l'information dans des dispatchs qui n'encombrent pas en permanence le harnais ; le répertoire docs est là pour accueillir la doc pérenne référencée succinctement par les fichiers du harnais ».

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

## Voir aussi

- [pr-review-context.md](pr-review-context.md) — contexte et prescriptions de revue des PR
- [procedures-recurrentes.md](procedures-recurrentes.md) — procédures récurrentes et leçons des cycles de merge
- [../../CLAUDE.md](../../CLAUDE.md) — règles critiques du dépôt : §A gouvernance des règles, §G vigilance, §H validation
