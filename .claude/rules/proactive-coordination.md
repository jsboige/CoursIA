---
paths: "{.claude/commands/continue.md,.claude/skills/proactive-coordination/**,scripts/coordination/**}"
---

# Coordination proactive — pointeur (corps chargé à la demande)

S'applique à **tous les workers du cluster CoursIA** (po-2023/2024/2025/2026) et au coordinateur `ai-01`.

**Le corps de cette règle vit dans le skill `/proactive-coordination`** : [`.claude/skills/proactive-coordination/SKILL.md`](../skills/proactive-coordination/SKILL.md) — les règles HARD 0 à 9 (ordre de session, plancher multi-grain, deux tracks en flight, side-tracks en sous-agents, backlog pickup, pool global et tapis, variété, never-idle, veine plafonnée), les 4 leçons ancrées (L721, L740, L898, L1356) et la règle de sélection.

**Charger `/proactive-coordination` au début de chaque cycle worker** (avant le tirage) **et relire ses leçons ancrées avant chaque `[DONE]`** : ces prescriptions ne sont plus injectées automatiquement, elles sont sur demande.

**Leçons ancrées, titres seulement** (le texte complet est dans le skill et dans le détail) : L721 stale-tracker guard · L740 `CronList` avant `[DONE]` · L898 collision guard avant d'écrire · L1356 preflight de claim `--state all`.

Détail, incidents et historique : [docs/reference/proactive-coordination-detail.md](../../docs/reference/proactive-coordination-detail.md).

Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (mandat user du 03/12 10:07Z). Le corps déplacé est identique, hormis le préfixe relatif de ses liens ; seule l'injection automatique cesse.
