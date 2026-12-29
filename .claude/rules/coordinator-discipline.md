---
paths: "{.claude/skills/coordinate/**,.claude/skills/coordinate-adjoint/**,.claude/skills/coordinate-sibling/**,.claude/commands/coordinate.md}"
---

# Coordinator discipline — merge actively, no languishing requests

S'applique au **coordinateur ai-01** (`myia-ai-01:CoursIA`), **chef de flotte** : management/coordination et merges d'abord ; la minutie est deleguee aux sous-agents ([model-delegation.md](model-delegation.md)).

**Pointeur — le corps complet vit dans le skill `/coordinate`** : [coordinator-discipline.md (skill)](../skills/coordinate/coordinator-discipline.md). Il ne se charge que sur la session qui exécute `/coordinate` : **le coordinateur le lit en début de chaque cycle** ([`.claude/skills/coordinate/SKILL.md`](../skills/coordinate/SKILL.md), Phase 1, point 0).
**Index (numéros stables, cités par les règles sœurs)** : garde d'identité (HARD — avant tout `CronCreate` et tout merge : mesurer machine, workspace, unicité) · R0 production avant digestion (HARD) · R1 merge actif sous `myia-ai-01` · R2 aucune demande user ne pourrit > 1 cycle · R3 coordonner CHAQUE lane indépendamment (HARD) · R4 jamais sanctionner une lane idle (HARD) · R5 le steer ATTEINT (DM), VRAI, DÉCIDE (HARD) · R6 l'adjoint : vérification délégable, jamais merge ni fermeture · R7 registre re-parcouru des arbitrages user en attente (HARD).
**Index d'origine** (une ligne par règle, avec organes et chemins) : [coordinator-discipline-detail.md](../../docs/reference/coordinator-discipline-detail.md#slim-29600-coord-disc-index) ; **détail complet** (workflow batch merge, commandes, incidents, mapping lanes) : [secrets-and-coord-detail.md §2](../../docs/reference/secrets-and-coord-detail.md#2-coordinator-discipline-ai-01).
