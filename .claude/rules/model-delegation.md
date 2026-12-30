---
paths: "{.claude/agents/**,.claude/skills/**,docs/reference/subagent-launch-detail.md,docs/reference/cluster-agents.md}"
---

# Délégation à des sous-agents — modèle explicite obligatoire

S'applique à **tout agent qui délègue** (`Agent()`), coordinateur ou worker. Corps complet (mesure des 713 appels, refus d'`isolation`, angles morts par classe de tâche, table vision par modèle) : [docs/reference/subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md) — **à Read avant toute vague de sous-agents**.

**Corps de la règle (descendu le 29/12) :** [subagent-launch-detail.md §Précis toujours chargé](../../docs/reference/subagent-launch-detail.md#précis-toujours-chargé-hard) — les neuf points HARD (modèle explicite obligatoire, budget de modèles, `subagent_type` déclaré, lecture heavy déléguée / décision gardée, livrable structuré et preuve citée, local-git-only, jamais de paramètre `isolation`, plafond d'arrière-plan, routage vision).

**Précis :** tout appel `Agent()` porte un `model` **explicite** ; la **décision reste chez l'appelant** (labels, verdicts, merges, closes, cross-check G.1) ; **jamais** de paramètre `isolation` ; le QA d'un rendu visuel va à un agent qui **voit**.

Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (sign-off du mainteneur du 29/12). Le corps descendu est identique, mot pour mot, à celui que la règle portait avant ; seule l'injection automatique cesse.
