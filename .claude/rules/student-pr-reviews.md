---
paths: "{.claude/skills/pr-review/**,docs/reference/student-pr-reviews-detail.md}"
---

# Reviews PR étudiantes — pointeur (corps chargé à la demande)

S'applique à **toute review humaine ou bot sur dépôts étudiants** : `jsboigeECE/*`, `jsboigeEpita/*`, `jsboigeEPF/*`, et `jsboige/CoursIA` quand la PR vient d'un étudiant (cas EPITA-IS qui forke). **Le corps de cette règle vit dans le skill `/pr-review`**, fichier frère [`.claude/skills/pr-review/student-pr-reviews.md`](../skills/pr-review/student-pr-reviews.md), à lire avec lui avant toute review d'un TP ; scope, format public, briefings internes, bypass CI, précédents : [student-pr-reviews-detail.md](../../docs/reference/student-pr-reviews-detail.md).

**Règle HARD — pas de fuite jury.** **JAMAIS**, comme commentaire de PR ou de commit sur dépôt étudiant avant l'épreuve : questions de soutenance, grilles d'évaluation ou critères de notation chiffrés, points méthodologiques « à vérifier » ou « manques à justifier », briefing jury en checklist, ni aucune formulation qui donne à l'étudiant un **avantage indu** en lisant le comment avant l'oral. **Test avant `gh pr comment`** : « un étudiant qui lit ce commentaire avant l'épreuve, y gagne-t-il un avantage indu sur ses camarades ? » Si oui, ne pas poster.

**Deux règles HARD, énoncés seulement** (leurs conditions, le format public, le merge admin et la distillation d'une correction après évaluation sont dans le corps) : **review brève et bienveillante** (mandat 2026-05-20), points forts uniquement — NE PAS appliquer les critères CHANGES_REQUESTED A-G de [pr-review-discipline.md](pr-review-discipline.md), CHANGES_REQUESTED réservé aux VRAIS problèmes (code qui ne tourne pas du tout, TP hors-sujet, fichier essentiel manquant) ; **un seul reviewer public** — une seule review publique brève par PR, `@clusterManager-Myia` et `@jsboige self-bot` coordonnent via dashboard workspace CoursIA.
