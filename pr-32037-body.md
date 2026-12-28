Grain: DEEP/guard — lane myia-po-2026:CoursIA-2 — prev: LIGHT/docs #32863

## Summary

Delivers the remaining introduction criterion of #32037. The new checker examines markdown cells before the first code cell and reports a missing opening purpose statement only when the finding is new relative to the PR base. Existing gaps on the base are not attributed to the PR. New notebooks are checked as newly introduced content.

A pull-request workflow runs the checker on changed notebooks and publishes its findings in the Actions step summary. Findings remain advisory: they do not fail the check. A measurement error does fail the job rather than masquerading as a clean result.

## Plan de fournées

- Lane responsable : `myia-po-2026:CoursIA-2`.
- Nombre de PRs prévues pour ce garde : 1.
- Issue porteuse : #32037.
- Cette PR livre en une fournée le détecteur, le workflow advisory et ses tests ; elle ne lance pas une campagne de correction du fonds documentaire.

## Acceptance de #32037

- Le garde d’introduction demandé est livré avec son plan de fournée ci-dessus.
- Les constats hérités de la base ne sont pas rapportés à nouveau ; les tests couvrent les défauts hérités et ceux nouvellement introduits.
- Les deux autres organes (densité et doublons) et leur cliquet base-vs-PR restent livrés par #32109.

## Validation

- `pytest scripts/notebook_tools/tests/test_check_notebook_introduction.py` : 10 passed.
- Ruff lint : passed ; Ruff format : passed.
- Workflow YAML : parsé localement.
- Vérification sur le diff réel `origin/main...fix/32037-introduction-guard-20261219` : 0 carnet modifié (ce PR ne touche pas aux carnets) ; le rejeu ciblé couvre les cas nouveaux et hérités.

See #32037

🤖 Generated with [Claude Code](https://claude.com/claude-code)
