---
paths: "{.claude/rules/**,docs/reference/harness-rules-detail.md,docs/reference/claude-code-config.md}"
---

# Harness hygiene — info à 3 tiers, harnais succinct

S'applique à **tous les agents** du cluster CoursIA (workers `po-*` + coordinateur ai-01). Source : mandat user 2026-06-01 — citation verbatim et renvois dans [le détail](../../docs/reference/harness-rules-detail.md#harness-hygiene).

**Corps de la règle (descendu le 29/12) :** [harness-rules-detail.md §Harness hygiene](../../docs/reference/harness-rules-detail.md#harness-hygiene) — les trois tiers d'information, les anti-patterns interdits, la discipline de consolidation.

**Précis :** l'information vit à **trois tiers** — harnais (règles durables + renvois), `docs/` (détail pérenne), dashboard RooSync (éphémère) ; un rapport de cycle ne vit **jamais** dans le harnais ni dans un fichier du dépôt, et **préserver avant de réduire** : on cite la cible avant de tronquer la source.

Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (sign-off du mainteneur du 29/12). Le corps descendu est identique, mot pour mot, à celui que la règle portait avant ; seule l'injection automatique cesse.
