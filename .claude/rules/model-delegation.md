# Delegation a des sous-agents — modele explicite obligatoire

S'applique a tout agent qui delegue (`Agent()`). Detail, mesures et verbatims : [subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md).

## Regle HARD

1. **Tout appel `Agent()` porte un modele explicite** : l'argument `model`, ou le `model:` du fichier d'agent. Sans l'un ni l'autre, le sous-agent herite du parent (opus-tier) — la delegation n'economise plus rien. L'argument de l'appel l'emporte sur le fichier. `subagent_type` doit etre un agent declare.
2. **`sonnet` ou `haiku` par defaut ; `swift-reader` suspendu** (mandat user 2026-11-05). `sonnet` : audit, diagnostic, redaction, enrichissement, review structurelle, toute tache qui ecrit. `haiku` : comptage, extraction a format impose, grep/scan, verification mecanique, listing. `swift-reader` : ne pas l'appeler.
3. **`opus` interdit sur les postes `po-*`, meme justifie** (mandat user 2026-10-10) : la tache remonte a ai-01, ou une autorisation user nommee est requise. Sur ai-01 (et `myia-po-2024:CoursIA-3`, autorisee le 04/10) : justification ecrite d'une ligne dans le prompt.
4. **Deleguer le READ-HEAVY borne et verifiable, garder la DECISION** : recensement, audit de diffs, diagnostic, comptage, extraction vont au sous-agent ; l'appelant garde les jugements (labeling exercice/exemple, scope-vs-titre, anti-regression Lean), les merges/closes/dispatches, et le cross-check G.1.
5. **Format impose + preuve citee** : livrable structure (tableau, JSON, classement) avec `file:line`, sha1 ou sortie de commande — jamais de prose libre. **Aucun champ de verdict** : l'agent rend des faits, le verdict vient de l'appelant. Le prompt se suffit a lui-meme (chemins absolus, tete, sortie) et ecrit ses interdits.
6. **Local-git-only** quand l'appelant tient une fenetre `gh auth` : pas de `gh` cote sous-agent (race sur l'auth globale).
7. **Evaluer et memoriser** la qualite dans `.claude/agent-memory-local/delegation-quality.md` (gitignore) : type de tache, qualite, angle mort observe.
8. **Jamais de parametre `isolation`** (ni worktree, ni remote) : refuse sur ce depot. Un sous-agent qui ecrit recoit un worktree cree a la main, chemin nomme dans le prompt ; un refus arrete la vague (relire les parametres, sonder par un appel minimal).
9. **Arriere-plan, au plus 20 sous-agents simultanes.**

## Capacite vision — router le QA visuel, jamais le verifier text-only (HARD)

Toute tache dont la valeur depend du **rendu** (galeries de figures, plots, sorties d'images, layout de slides, diagrammes) confie son QA visuel a un agent **qui voit**. `test -f` confirme l'existence, pas le rendu.

**La capacite appartient au MODELE, pas a la machine** : le proxy peut retirer les images, donc le rendu se delegue et le `Read` des captures reste a l'appelant. **C'est a l'agent de juger s'il peut prendre le grain** ; un agent qui ne voit pas le dit et passe la main — il ne valide pas text-only et n'est pas fautif de rendre le grain. `sk-agent` est un complement, jamais la preuve. Table de capacite par modele : [detail](../../docs/reference/subagent-launch-detail.md#slim-29600-vision-modeles).

## Voir aussi

[coordinator-discipline.md](coordinator-discipline.md) · [proactive-coordination.md](proactive-coordination.md) · [verify-before-claiming.md](verify-before-claiming.md) · [exercise-example-labeling.md](exercise-example-labeling.md) — le labeling est un jugement non delegable. Angles morts connus par classe de tache (ce que l'appelant re-verifie) : [detail](../../docs/reference/subagent-launch-detail.md#slim-29600-angles-morts).
