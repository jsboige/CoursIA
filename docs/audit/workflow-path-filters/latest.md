# Audit workflow path-filters

**Generated** : 2026-12-16T13:30:10.972091+00:00
**Workflows dir** : `D:\dev\CoursIA-mimo\.github\workflows`

## Summary

| Metrique | Valeur |
|---|---|
| Total workflows | 194 |
| Avec `pull_request` trigger | 79 |
| **Avec filtre paths/paths-ignore** | **69** |
| Sans filtre | 10 |
| - dont required (gates/advisories) | 6 |
| - dont exemptions documentees | 3 |
| - dont filtre par la base (cible != main) | 1 |
| - dont eligible (a investiguer) | 0 |
| Sans `pull_request` trigger | 115 |

## Sans filtre `paths`/`paths-ignore`

### Required (gates/advisories - non-concerne par l'audit)

- `always-on-commenters.yml`
- `always-on-guards-edited.yml`
- `always-on-guards.yml`
- `perimeter-review-guard.yml`
- `pr-gate.yml`
- `secret-scan.yml`

### Exemptions documentees (decision ecrite, pas un oubli)

- `lane-pr-identity-advisory.yml` — #31403
- `local-path-waiver-guard.yml` — #16780
- `mirror-state-pr-advisory.yml` — #26459/#26465

### Filtre par la base (cible != main, #15165)

- `orphaned-delivery-scan.yml`

## Avec filtre `paths`/`paths-ignore`

| Workflow | paths_count |
|---|---|
| `arxiv-attributions-guard.yml` | 15 |
| `assert-memory-budget.yml` | 5 |
| `bash-syntax-advisory.yml` | 2 |
| `catalog-drift.yml` | 5 |
| `codeql.yml` | 16 |
| `creation-provenance-advisory.yml` | 1 |
| `cycle-time-guard.yml` | 6 |
| `docs-reference-guard.yml` | 3 |
| `docs-transients-guard.yml` | 2 |
| `dotnet-AgentSafetyAnalyzer.yml` | 3 |
| `dotnet-ArgumentAnalysis.yml` | 3 |
| `dotnet-FactorGraphSelection.Tests.yml` | 3 |
| `dotnet-OrphanApps.yml` | 5 |
| `dotnet-Shared.Tests.yml` | 4 |
| `dotnet-trading-backtester-tests.yml` | 6 |
| `dryrun-sizing-control.yml` | 2 |
| `enrich-quality-gate.yml` | 4 |
| `frozen-aggregates-witness.yml` | 3 |
| `gametheory-cs-sibling-gate.yml` | 3 |
| `gametheory-tests.yml` | 2 |
| `genai-helpers-tests.yml` | 2 |
| `genai-texte-tests.yml` | 2 |
| `geometry-tests.yml` | 2 |
| `harness-coauthor-guard.yml` | 7 |
| `hooks-parity.yml` | 4 |
| `ict-tests-profile.yml` | 1 |
| `ict-tests.yml` | 2 |
| `label-paths-guard.yml` | 3 |
| `lean-ci-matrix.yml` | 183 |
| `lean-derived-pages-gate.yml` | 17 |
| `lean-i18n-drift.yml` | 3 |
| `lean-visibility-advisory.yml` | 2 |
| `learning-image-ghcr.yml` | 7 |
| `manifest-description-visuelle-gate.yml` | 3 |
| `ml-tests.yml` | 4 |
| `naming-canon-advisory.yml` | 3 |
| `notebook-exec-sequence-ratchet.yml` | 7 |
| `notebook-execution-required.yml` | 6 |
| `notebook-factor-graph-labels-ratchet.yml` | 4 |
| `notebook-ids-gate.yml` | 4 |
| `notebook-kernel-drift-guard.yml` | 7 |
| `notebook-link-render-check.yml` | 3 |
| `notebook-math-render.yml` | 3 |
| `notebook-validation.yml` | 1 |
| `owui-playwright-check.yml` | 2 |
| `paragraph-length-advisory.yml` | 2 |
| `pedagogy-density-advisory.yml` | 3 |
| `pyodide-census-freshness.yml` | 13 |
| `quantconnect-notebook-freshness.yml` | 4 |
| `quarto-pages-deploy.yml` | 18 |
| `quarto-render-list-freshness.yml` | 8 |
| `repertoires-plats-census.yml` | 8 |
| `scripts-tests.yml` | 73 |
| `search-automata-tests.yml` | 2 |
| `search-mgs-tsp-tests.yml` | 2 |
| `secret-scan-controls.yml` | 6 |
| `slides-build-advisory.yml` | 2 |
| `slides-composition-pr-relay.yml` | 1 |
| `slides-image-provenance.yml` | 2 |
| `submodule-drift.yml` | 6 |
| `sudoku-tests.yml` | 21 |
| `translation-guard.yml` | 11 |
| `twin-alignment-advisory.yml` | 5 |
| `twin-attestation-name-guard.yml` | 1 |
| `twin-attestation-orphan-gate.yml` | 3 |
| `twin-index-collision-gate.yml` | 4 |
| `twin-parity.yml` | 3 |
| `unique-check-run-names-guard.yml` | 3 |
| `validation-matrix.yml` | 2 |

## Hygiene de checkout (fetch-depth: 0 sans filter: blob:none)

| Metrique | Valeur |
|---|---|
| Workflows PR clonant sans clone partiel | **0** |
| - conformes (blob:none present) | 31 |
| - exclus (clone complet necessaire) | 0 |
| Machines a clone (PR trigger + fetch-depth: 0) | 31 |

### Non conformes (a corriger en clone partiel)

_(aucun)_

### Controle positif hygiene-checkout

- Ran : `True`
- Attendu : `bad-clone.yml, bad-target.yml`
- Detecte : `bad-clone.yml, bad-target.yml`
- **OK**
