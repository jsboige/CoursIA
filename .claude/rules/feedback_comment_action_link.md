---
paths: "{.claude/skills/pr-review/**,.github/**}"
---

# Commentaire infra = action ou silence — pointeur (corps chargé à la demande) (P3 de #15511)

S'applique à **tous les agents** du cluster CoursIA (workers `po-*` + coordinateur `ai-01`) qui commentent une PR.

Tout commentaire de diagnostic infra sur une PR **doit** livrer dans le même cycle une action concrète — rebase, fix, rerun de check, amend de body. Sans action à attacher, le commentaire est **interdit** : l'état va sur le dashboard RooSync en `[INFO]` sec, pas sur la PR.

Motif et mesure fondatrice (incident #14821, seuil `DIAG-LOOP`), organe B.0 et taxonomie `[ACTION]` / `[DIAG]` / `[ASK]` : le corps de la règle, dans le skill `/pr-review` — [`.claude/skills/pr-review/feedback_comment_action_link.md`](../skills/pr-review/feedback_comment_action_link.md), à lire avant tout commentaire de diagnostic.
