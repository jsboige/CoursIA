# Matrice Lean — cellules qui appellent `gh api`, et ce que chacune fait d'un 403

> REFERENCE — vivante — dernière révision 2026-12-11

Recensement demandé par le point 6 de la fournée n°2 de #27012 : « recenser les cellules de matrice qui appellent `gh api` et ce que chacune fait d'un 403 ». Recensement seul, sans correctif. Mesure faite le 11/12 sur `origin/main` (`d94b3e53f7`).

## Verdict

**Aucune cellule de la matrice Lean n'appelle `gh api`.** Le seul appel `gh` de tout le chemin de la matrice vit dans le job `changes` (`lean-matrix-changes` de `.github/workflows/lean-ci-matrix.yml`), qui n'est pas une cellule : c'est le job qui calcule l'ensemble des lakes à construire, en amont du fan-out. Son comportement sur un 403 est déjà un échec bruyant et classé — le contrat `INCONCLUSIVE` de #26739 — jamais un silence.

Conséquence : un quota d'installation épuisé ne peut pas faire passer une cellule pour un build réussi, et il ne peut pas non plus la faire disparaître en silence. Il rend le job `changes` rouge avec un verdict lisible, et les cellules ne tournent simplement pas.

## Ce qui a été lu

| Fichier | Jobs à matrice | Appels `python3` | Actions composites | `gh api` direct | `gh api` atteint par script ou action |
|---|---|---|---|---|---|
| `.github/workflows/lean-ci-matrix.yml` | non (il appelle le réutilisable) | 2 | 0 | 0 | 1 — `scripts/lean/lean_matrix_changed_files.py` |
| `.github/workflows/lean-build.yml` | oui — `ci-matrix`, une cellule par lake | 2 | 4 | 0 | 0 |
| `.github/workflows/lean-axiom.yml` | non | 3 | 1 | 0 | 0 |
| `.github/workflows/lean-derived-pages-gate.yml` | non | 4 | 0 | 0 | 0 |
| `.github/workflows/lean-i18n-drift.yml` | non | 1 | 0 | 0 | 0 |
| `.github/workflows/lean-visibility-advisory.yml` | non | 1 | 0 | 0 | 0 |

Les actions composites appelées par les cellules (`lean-build`, `lean-axiom`, `lean-elan`) ne contiennent aucun appel `gh` ; le seul script qu'elles lancent (`scripts/lean/axiom_check_step.py`) n'en contient pas non plus. `scripts/lean/lake_matrix_dispatch.py` non plus. Le fan-out lui-même (`lean-ci-matrix.yml`, job `lean-matrix`) est un appel de workflow réutilisable, qui ne peut pas porter de matrice.

## Le seul appel : le job `changes`

Étape « Changed files for this event » de `lean-matrix-changes` :

    python3 scripts/lean/lean_matrix_changed_files.py --event ... --out "$RUNNER_TEMP/changed.txt"

L'organe lit **git d'abord**, l'API en repli seulement :

- `pull_request` : `github.sha` est le commit de fusion de test, dont le premier parent est la base ; le checkout du job est à `fetch-depth: 2`, donc `git diff --name-only HEAD^1 HEAD` répond sans consommer de quota. Repli API (fichiers de la PR) seulement si `HEAD` local n'est pas le `--sha` ou si `HEAD^1` manque.
- `push` : `git diff --name-only <before> <sha>` si les deux objets sont locaux, sinon l'API (compare avant..après).
- `workflow_dispatch` : self-cover, aucun appel.

Sur un échec de l'API (`ApiError`, code de sortie non nul de `gh api`) :

1. **une seule nouvelle tentative**, après 5 s (`collect_with_retry`, `retries=1`, `sleep_s=5.0`) — le 403 de quota d'installation est transitoire ;
2. si elle échoue aussi : **aucun fichier de sortie n'est écrit**, une annotation `::error::INCONCLUSIVE -- lecture API en echec, l'etat des fichiers modifies est INCONNU (pas faux) -- rejouer la jambe apres le reset du quota` est publiée, et le script sort en **3** (`EXIT_MEASURE_FAILED`) ;
3. l'étape est en `set -eu` : le job `changes` est **rouge**, l'étape `dispatch` ne tourne pas, donc `lake-set` n'est pas produit et aucune cellule n'est dispatchée.

Le code 3 est celui que `pr_gate` porte déjà pour ce verdict (`QUOTA_INCONCLUSIVE_CODE`) : la PR n'est pas classée en rouge réparable, le seul geste est de rejouer la jambe. Un `EXIT_USAGE = 1` (événement non géré, `--pr` manquant) reste la famille « défaut à corriger », sans annotation.

## Ce que le 403 ne produit plus

Avant #22065, la lecture était faite en shell avec un repli silencieux (`|| echo -n "" > "$out"`) : un 403 vidait la liste des fichiers modifiés, donc `any=false`, donc le build Lean était `skipped` — et `skipped` se lit comme un vert. Instance #21999 (run 39814286963). Le repli a été retiré : un build qui n'a pas eu lieu ne s'affiche plus comme fait.

## Les cellules : `ci-matrix`

Chaque cellule (une par lake, `strategy.matrix` alimenté par l'input `lake-set`) enchaîne `actions/checkout`, l'action `lean-build`, l'action `lean-axiom` (deux jambes selon `matrix.axiom-*`), un gate textuel de modules certifiés (`scripts/lean/check_certified_sorry.py`) et le cache. Aucun de ces pas n'appelle `gh`, ni directement, ni par script, ni par action composite : **une cellule ne consomme pas de quota d'installation**. Un 403 ne peut donc pas la toucher.

## Hors périmètre Lean

Ces workflows contiennent un appel `gh api` et ne sont pas couverts par ce recensement ; ils sont signalés ici pour une passe séparée :

- `.github/workflows/runner-starvation-advisory.yml` — porte une matrice ; l'appel est dans `scripts/ci/check_runner_starvation.py` ;
- `.github/workflows/always-on-guards.yml` — lecture du body de la PR par `gh api` (étape « Body live ») ; sur échec, repli sur le corps de l'événement, avec un `::warning::` ; il appelle aussi `scripts/ci/advisory_sticky.py`, qui contient des appels `gh api` ;
- `.github/workflows/main-red-legibility.yml` — `gh api` dans un bloc Python inline (lecture puis mise à jour du commentaire rouleau) ; sur refus 401/403/404, `::warning::` et abandon de la publication.