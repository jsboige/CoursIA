> Corps déporté depuis `.claude/rules/feedback_comment_action_link.md` (amincissement #29600, tranche 5b). Texte fidèle : seuls les chemins relatifs sont ajustés au nouvel emplacement (ce fichier est un niveau plus profond que la règle). La règle garde à son chemin d'origine un pointeur qui porte sa prescription en une phrase, pour que les renvois des règles et documents sœurs continuent de résoudre.

# Commentaire infra = action ou silence (P3 de #15511)

S'applique à **tous les agents** du cluster CoursIA (workers `po-*` + coordinateur `ai-01`) qui commentent une PR.

**Motif et mesure fondatrice** : incident #14821 et justification du seuil `DIAG-LOOP` dans [pr-review-context.md — L17](../../../docs/reference/pr-review-context.md#l17--le-seuil-diag-loop-et-sa-mesure-fondatrice-14821).

## Règle

Tout commentaire de diagnostic infra sur une PR **doit** livrer dans le même cycle une action concrète — rebase, fix, rerun de check, amend de body. Sans action à attacher, le commentaire est **interdit** : l'état va sur le dashboard RooSync en `[INFO]` sec, pas sur la PR.

La taxonomie de première ligne (`[ACTION]` / `[DIAG]` / `[ASK]`) et la détection de boucle sont portées par l'organe B.0 : [`scripts/check_unaddressed_nits.py`](../../../scripts/check_unaddressed_nits.py) — verdict `DIAG-LOOP` à plus de 3 `[DIAG]` consécutifs sans `[ACTION]` intercalé. Détail de l'émission des tags : [pr-review-discipline.md](../../rules/pr-review-discipline.md) §« Commentaires de diagnostic ».

**Source** : issue #15511, préconisation P3 (effort 0 — règle de comportement, vérification par le détecteur P1).
