# Harness hygiene — info à 3 tiers, harnais succinct

S'applique à **tous les agents** du cluster CoursIA (workers `po-*` + coordinateur ai-01). Source : mandat user 2026-06-01 — citation verbatim et renvois dans [le détail](../../docs/reference/harness-rules-detail.md#harness-hygiene).

## Règle HARD — 3 tiers d'information

| Tier | Support | Contenu | Discipline |
|------|---------|---------|------------|
| **Harnais** (auto-loaded chaque session) | `CLAUDE.md`, `.claude/rules/*.md`, `MEMORY.md` per-machine | Règles durables + **pointeurs succincts** vers `docs/` | **Succinct.** Référence, ne détaille pas. |
| **Doc pérenne** | `docs/<theme>.md` | Détail durable (procédures, état vérifié, leçons consolidées, inventaires de référence) | Référencé **succinctement** depuis le harnais. |
| **Éphémère** | Dashboard RooSync workspace | État de cycle, logs de coordination, rapports de session, dispatches | **Jamais** dans le harnais ni dans un fichier du repo. |

## Anti-patterns interdits

- **Gonfler le harnais** avec des logs de cycle datés, des numéros de PR mergées, des SHA — ça vit sur le **dashboard**, pas dans `MEMORY.md` ni `CLAUDE.md`.
- Créer un fichier `*_REPORT.md` / `*_AUDIT.md` / `*_COORDINATION.md` / `*_STATUS.md` dans le repo (rapport = dashboard).
- Dupliquer dans `MEMORY.md` / `CLAUDE.md` un détail qui a (ou devrait avoir) sa place dans `docs/`.
- Recréer des dizaines de `feedback_*.md` locaux : une leçon cross-machine va dans `CLAUDE.md` / `rules` / `docs`.

## Discipline de consolidation (avant d'ajouter au harnais)

Quatre étapes, dans [le détail](../../docs/reference/harness-rules-detail.md#harness-hygiene) : durable ou éphémère ; détail ou règle ; changement normatif et substantiel (PR + sign-off user, CLAUDE.md §A) ; **préserver avant de réduire** (CLAUDE.md global « Consolider != Archiver »).
