# Revue de PR — pointeur (corps chargé à la demande)

S'applique à **tous les reviewers**, humains et bots (clusterManager-Myia, jsboige self-bot, ai-01 coordinateur).

**Le corps de cette règle vit dans le skill `/pr-review`** : [`.claude/skills/pr-review/SKILL.md`](../skills/pr-review/SKILL.md) — émission du verdict et marqueurs, taxonomie `[ACTION]`/`[DIAG]`/`[ASK]`, réponse à une réserve, lecture des checks à la source, critères A à I, `Voir aussi`.

**Charger `/pr-review` avant toute review, approbation, demande de changements ou merge.** Les critères, en une ligne : A composites → split · B Lean (comptage `distinct_code_sorry`, build, axiomes) · C ML (multi-seed + Diebold-Mariano) · D notebooks (exécution réelle, ratchets) · E doc/admin · F audit re-vérifié · G QC (backtest) · H vrai outil SOTA · I organe neuf avec son plan de fournées.

**Règle HARD, inchangée** : un reviewer **DOIT** poster `state: CHANGES_REQUESTED` (pas COMMENTED, pas APPROVED) si **un seul** point est violé ; APPROVED malgré violation = **complicité de complaisance**.

Exceptions, avec leur propre règle : [student-pr-reviews.md](student-pr-reviews.md) (PRs étudiantes : review bienveillante, pas de CHANGES_REQUESTED sur scaffolding) et [public-contribution-triage.md](public-contribution-triage.md) (contributeurs publics : ton bienveillant, escalade). Contexte, incidents et provenance : [docs/reference/pr-review-context.md](../../docs/reference/pr-review-context.md).

Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (mandat user du 03/12 10:07Z). Le corps déplacé est identique, hormis le préfixe relatif de ses liens (le skill est un niveau plus profond) ; seule l'injection automatique cesse.
