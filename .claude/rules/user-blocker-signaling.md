# User-blocker signaling — registre durable

S'applique à **tous les agents** du cluster CoursIA (workers `po-*` + coordinateur `ai-01`). Le user arbitre **par pull, pas par push** ; mandats, cycle de vie des entrées, interaction avec les règles sœurs : [docs/reference/user-blocker-signaling-detail.md](../../docs/reference/user-blocker-signaling-detail.md).

## Règle HARD

Toute question ou action qui attend le user est écrite immédiatement dans le registre persistant du workspace, `~/.claude/projects/<hash>/memory/user-question-registry.md`, indexé dans `MEMORY.md`. Chaque entrée ouverte porte obligatoirement :

1. **ce qui est attendu du user** ;
2. **comment vérifier qu'elle est morte**.

En fin de session, les questions ouvertes sont restituées **en un seul bloc** depuis ce registre. Une question non répondue survit aux reprises de cron et se représente au cycle suivant ; elle n'est jamais re-postée séparément dans le fil ou dupliquée dans une seconde liste. Une réponse vérifiée déplace l'entrée dans la courte section « répondues ».

Les tags `ASK` / `[ASK USER]` et la section « Actions user en attente » sont des **signaux ponctuels** : ils pointent vers le registre, qui seul porte l'état durable. Ils ne créent pas une file parallèle et ne prescrivent aucun re-poke intermédiaire.

Un plan demandant validation vit dans le scratchpad (`$TEMP`) ; la restitution finale donne son **chemin**, pas une copie du plan dans le fil.

**Anti-patterns** : question en cours de session ; même question dans le registre et dans une liste dashboard ; re-poke à chaque wakeup ; entrée sans critère de mort ; retrait sans réponse user vérifiée ; plan recopié dans le fil.

## Quand le user engage la conversation (mandat user 2026-09-26)

Le registre porte les questions **de l'agent au user**. Quand c'est **le user** qui ouvre un échange en cours de session, la **conclusion vérifiée** reste réservée au **message final** : tôt, une poignée de messages disent la tendance et le **niveau de croyance initial** (mesuré / supposé / à vérifier), en **texte visible**, dans la langue du user, **sans clore le tour** ; un résultat intermédiaire significatif mérite un court message ; sans insister, jamais relancer un user silencieux ; une conclusion non vue se **réitère** au cycle suivant (handover) et sort dès que le user a réagi.

Forme détaillée des quatre points : [détail](../../docs/reference/user-blocker-signaling-detail.md#slim-29600-4c-reponses-intermediaires).

**Anti-patterns** : garder tout pour le message final pendant que le user attend ; relancer un user qui ne répond pas ; présenter une croyance initiale comme une conclusion vérifiée.

## Voir aussi

- [coordinator-discipline.md](coordinator-discipline.md) — discipline symétrique côté agent
- [proactive-coordination.md](proactive-coordination.md) — coordination proactive sans interruption user
