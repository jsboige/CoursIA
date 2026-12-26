---
paths: "{COURSE_CATALOG.generated.*,_quarto.yml,**/README*.md,.github/workflows/catalog-*.yml,.github/workflows/translation-sync.yml,.github/workflows/quarto-render-list-freshness.yml,scripts/**/catalog*,scripts/ci/regen_quarto_render.py}"
---

# Catalogue & hygiène PR — le catalogue appartient à l'automatisation

S'applique à **tous les agents du cluster CoursIA** qui ouvrent des PR. Détail, contexte et historique déportés verbatim : [catalog-pr-hygiene-detail.md](../../docs/reference/catalog-pr-hygiene-detail.md).

## Règle HARD 1 — NE JAMAIS régénérer le catalogue sur une branche feature

`COURSE_CATALOG.generated.json`, `COURSE_CATALOG.generated.md` et les blocs `<!-- CATALOG-STATUS:START -->…:END -->` dans les README **sont des artefacts générés appartenant à l'automatisation**. Un agent ne les régénère **jamais** à la main sur une branche.

Laisser le catalogue **byte-identique à `main`**. En cas de churn accidentel, restaurer depuis `origin/main` les deux catalogues et les README dont seuls les marqueurs `CATALOG-STATUS` ont bougé. Une nouvelle entrée notebook est créée par le cron (moins de 24 h) ou la CI par-PR, jamais à la main ; si l'inscription immédiate est nécessaire, la confier à la lane catalog-drift (po-2023).

Les branches permanentes `chore/<name>-pending` appartiennent à l'automatisation : ne pas les réutiliser comme base d'une PR de contenu. Pour modifier `catalog-cron.yml` ou `translation-sync.yml`, partir d'une branche `feature/<sujet>` séparée.

## Règle HARD 2 — Rebase frais avant push

Repartir d'un `origin/main` à jour avant de pousser. Le label `base-stale-14d` (workflow `stale-base-warning.yml`) signale une base de plus de 14 jours en retard → re-baser **avant** de demander un merge. Une branche stale = source n°1 du poison catalogue ci-dessus + de conflits inutiles.

## Règle HARD 3 — Un seul livrable par PR (atomique)

Une PR = **un** sujet vérifiable (cf G.4 / one-subject-per-PR). Pas de composite « 4 notebooks + refactor script + docs » : split. Seuils CHANGES_REQUESTED : > 3000 lignes hors notebooks / > 15 fichiers / > 4 features / > 1 domaine ([pr-review-discipline.md](pr-review-discipline.md) §A).

## Règle HARD 4 — `Closes #X` quand la PR résout entièrement l'issue

- **`Closes #X` / `Fixes #X`** dans le body **uniquement** quand UNE PR résout **entièrement** UNE issue → GitHub la ferme automatiquement au merge.
- **`See #X` / `refs #X`** pour une **contribution partielle** à une epic (l'epic reste ouverte). Ne PAS utiliser `Closes` sur une sous-tâche d'epic.

## Règle HARD 5 — `_quarto.yml` (render list) : artefact généré, résolution de conflit = version main

`_quarto.yml` est un artefact généré : ne jamais le régénérer à la main sur une PR de contenu. En cas de churn accidentel, restaurer `origin/main` puis laisser le cron le rafraîchir. En cas de conflit, prendre la version de `main`, pas la régénérer ; le reviewer demande la suppression du regen et le rebase.
