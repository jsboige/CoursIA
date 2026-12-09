# Délégation à des sous-agents — modèle explicite obligatoire

S'applique à **tout agent qui délègue** (`Agent()`), coordinateur ou worker. Corps complet (mesure des 713 appels, refus d'`isolation`, angles morts par classe de tâche, table vision par modèle) : [docs/reference/subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md) — **à Read avant toute vague de sous-agents**.

## Précis toujours chargé (HARD)

1. **Modèle explicite obligatoire** : `model` dans l'appel, ou `model:` dans le fichier d'agent appelé. Sans l'un ni l'autre, le sous-agent hérite du parent et l'économie de la délégation disparaît.
2. **`sonnet` par défaut, `haiku` pour le volume** (comptage, extraction format-imposé, scan, vérification mécanique). `swift-reader` est **suspendu**. `opus`/`fable` **interdits sur po-***, même justifiés : une tâche qui semblerait l'exiger remonte à ai-01, sauf sur ai-01 et les lanes autorisées nommément par le user (à ce jour `myia-po-2024:CoursIA-3`), sur justification écrite d'une ligne dans le prompt.
3. **`subagent_type` = nom d'agent déclaré** ; une valeur mal formée échoue avant tout travail.
4. **Déléguer le read-heavy borné, garder la décision** : labels, verdicts, merges, closes, cross-check G.1 restent chez l'appelant.
5. **Livrable structuré + preuve citée** (`file:line`, sha, sortie de commande), jamais de prose libre, jamais de champ « verdict » : l'agent rend des faits.
6. **Local-git-only** quand l'appelant tient une fenêtre `gh auth` (pas de `gh` côté sous-agent).
7. **Jamais de paramètre `isolation`** (ni `worktree`, ni `remote`) : refusé sur ce dépôt ; un sous-agent qui écrit reçoit un worktree créé à la main.
8. **En arrière-plan, au plus 20 sous-agents simultanés** (au-delà, le client refuse l'appel) ; journal de qualité de délégation après chaque vague (`.claude/agent-memory-local/delegation-quality.md`, gitignore).
9. **Vision** : le QA d'un rendu visuel se confie à un agent qui voit — jamais un `test -f` ni un `Read` textuel présenté comme un rendu vérifié. La capacité appartient au **modèle**, pas à la machine : un agent qui ne voit pas le dit et passe la main. `sk-agent` est au mieux un complément, jamais la preuve qui remplace un regard. Le défaut à attraper : figure réduite à des blocs plats / image blanche / placeholder / rendu cassé **alors que le vrai outil était invocable** → régénérer, jamais consacrer. Table de capacité par modèle, mécanisme concret et incident fondateur : [subagent-launch-detail.md §vision](../../docs/reference/subagent-launch-detail.md#slim-29600-vision-tranche4b) et [cluster-agents.md](../../docs/reference/cluster-agents.md).
