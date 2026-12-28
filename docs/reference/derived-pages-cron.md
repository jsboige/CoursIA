# Pages à propriétaire — régénération sur `main` (`derived-pages-cron`)

> REFERENCE — vivante — dernière révision 2026-11-30

## De quoi parle ce document

Les **pages à propriétaire** sont des fichiers *dérivés* que la CI compare à
leur générateur. Un carnet ou une preuve Lean entre dans l'arbre, le
générateur change, la page ne change pas : la page est alors périmée, et la
jambe de fraîcheur rougit.

Il y a deux familles :

| Famille | Artefacts | Générateur | Garde (détecteur) |
| --- | --- | --- | --- |
| Census Pyodide | `docs/reference/pyodide-eligibilite.md`, `docs/reference/pyodide-refus.tsv` | `scripts/notebook_tools/pyodide_eligibility.py` | `scripts/ci/check_pyodide_census_fresh.py` |
| Pages Lean dérivées | `docs/reference/lean-theorem-duplicates.md`, `docs/reference/lean-material-map.md`, `MyIA.AI.Notebooks/SymbolicAI/Lean/README.md` | `scripts/lean/lean_theorem_duplicates.py`, `scripts/lean/lean_material_map.py`, `scripts/lean/lean_series_maturity.py` | `scripts/lean/check_lean_derived_pages.py` |

Les gardes ci-dessus ne **détectent** que : elles lisent la tête de la PR et
ne voient jamais la fusion. Elles peuvent donc dire *« cette PR a rendu la page
périmée »* — c'est le travail de
[`scripts/ci/freshness_attribution.py`](../../scripts/ci/freshness_attribution.py)
— mais elles ne peuvent pas **garantir** que `main` est à jour.

C'est le role du cron.

## Le modele de livraison

Le cron est un job planifie (`.github/workflows/derived-pages-cron.yml`,
`23 4 * * *` UTC) qui :

1. **mesure** la derive avant de regenerer (la preuve quotee par la PR de
   livraison) ;
2. **regenere** les cinq artefacts ;
3. **verifie** avec les deux organes de detection — la post-condition est que
   les deux rendent exit 0 sur l'arbre regenere. Un arbre regenere que les
   organes refusent fait echouer le job bruyamment, au lieu d'etre installe ;
4. **commite et pousse** sur une branche de longue duree
   `chore/derived-pages-refresh-pending`, puis **ouvre ou met a jour** une PR
   vers `main` ;
5. **referme** la PR de livraison quand `main` est deja canonique : une PR de
   livraison ouverte sans rien a fusionner est du bruit. La run suivante qui
   detecte une derive la rouvre.

### Pourquoi une PR et pas un push sur `main`

Le `PR gate` est un status check **requis** pour tout push sur `main`, et un
declencheur `schedule:` ne le declenche jamais (il n'ecoute que
`pull_request`). Un push direct de `github-actions[bot]` est donc refuse en
GH006 / *« Required status check 'PR gate' is expected »* — premiere mesure :
run `31293765051` du cron du catalogue, 2026-08-09T04:03Z (issue #10136).

La branche de livraison est re-enracinee sur `origin/main` a chaque run : son
HEAD est un **frere** — jamais un descendant — de ce qu'elle portait deja, donc
le push est un `--force-with-lease`. Ce n'est pas un raccourci : un push
ordinaire reussit une fois, puis echoue en non-fast-forward a chaque run
suivant. Le lease est ce qui garde la force honnete (le ref distant est
materialise avant le push).

### Les runs en attente d'approbation

Un push same-repo par `github-actions[bot]` cree les runs `pull_request` de la
PR de livraison et les laisse en `action_required`. Un run **parque** ne
s'execute jamais : le check requis qu'il porte est **ABSENT** a la tete (pas
rouge — absent), et la PR reste `BLOCKED` avec tous les checks visibles au
vert. D'ou l'etape finale, qui appelle
`scripts/ci/release_parked_runs.py --tag DerivedPages` (implementation partagee
avec `qc-research-monitor.yml`).

## Regenerer a la main

```bash
# census Pyodide (hors reseau : le lock et le cache des sondes sont commites)
python scripts/notebook_tools/pyodide_eligibility.py --format md \
  --out docs/reference/pyodide-eligibilite.md \
  --refus-out docs/reference/pyodide-refus.tsv \
  --pyodide-lock docs/reference/pyodide-lock.json \
  --wheel-cache docs/reference/pyodide-wheel-cache.json

# pages Lean derivees
python scripts/lean/lean_theorem_duplicates.py --write
python scripts/lean/lean_material_map.py --write
python scripts/lean/lean_series_maturity.py --write
```

Le geste a executer quand une jambe de fraicheur rougit : **regenerer sur la
branche de la PR**, puis relancer la jambe. Regenere sur `main` est le role du
cron, pas celui d'une lane.

## Les pieges

### Un clone tronque rend le verdict Lean auto-confirmant

`lean_material_map.py` calcule sa colonne « Naissance » avec
`git log -1 --diff-filter=A` par chemin. Sur un clone **shallow**, le garde
`check_lean_derived_pages.py` rend `NON_MESURABLE` : la date de la frontiere
d'historique se deguise en date de naissance, et le verdict local s'auto-confirme.

Le checkout du cron est donc en `fetch-depth: 0`, **sans** clone partiel :
`--diff-filter=A` a besoin des blobs historiques, et un clone partiel
transformerait chaque requete de naissance par fichier en fetch paresseux dans
un budget deja serre (`lean_material_map.py --check` : 397 s, mesure du
2026-11-16 sur ai-01 ; **621,8 s** mesuree firsthand sur cette lane le
2026-11-30, historique complet).

`lean_material_map.py` est le seul des trois generateurs a lire l'historique
(`READS_HISTORY` dans `check_lean_derived_pages.py`) ; les deux autres lisent
l'arbre seul et seraient insensibles a la troncature.

### La duree du job

Le cron interroge les generateurs Lean deux fois (regenerer, puis verifier) :
la partie Lean seule represente ~13 min, au-dela du checkout. Le plafond du
job est de 120 min — meme valeur que celle du cron du catalogue apres que le
run `46262343793` eut ete tue a exactement 50 min **au milieu du checkout**
(la limite porte sur le runner, pas sur la regeneration).

### `lean_series_maturity.py --write` touche un README

La table de maturite des series vit dans
`MyIA.AI.Notebooks/SymbolicAI/Lean/README.md`, un fichier que les humains
editent aussi. C'est la meme exposition que porte deja le cron du catalogue
avec les marqueurs `CATALOG-STATUS` des README : le conflit se resout dans la
PR de livraison, pas dans le workflow.

## Les invariants gardes

`scripts/tests/test_derived_pages_cron_workflow.py` lit le workflow
**structurellement** (YAML) et garde les invariants qui rendent l'automate
verifiable :

| Invariant | Pourquoi il compte |
| --- | --- |
| `fetch-depth: 0`, pas de clone partiel | sans lui, le verdict Lean s'auto-confirme |
| aucun declencheur `push:` | le cron ne rejoue ni sur `main` ni sur lui-meme |
| le push ne vise que la branche de livraison | le `PR gate` requis interdit `main` |
| mesure -> regeneration -> verification, dans cet ordre | la post-condition empeche d'installer une derive de notre propre fabrication |
| les cinq artefacts et les quatre generateurs | le cron regenere bien les pages qu'il annonce |
| fermeture de la PR de livraison quand `main` est canonique | la file reste propre |
| les trois permissions (`contents`, `pull-requests`, `actions`) | le bot ecrit, ouvre la PR, libere les runs |

Le temoin est **falsifiable** : lowered `fetch-depth` a 1 fait echouer
`test_historique_complet_sans_clone_partiel`, et le remet au vert une fois
restaure.

## Voir aussi

- #28841 — les deux voies : le ratchet base/tete (organe
  `scripts/ci/freshness_attribution.py`) et cette regeneration sur `main`.
- `docs/reference/pyodide-eligibilite.md` — le census lui-meme.
- `docs/reference/lean-material-map.md` — la carte du materiel Lean.
