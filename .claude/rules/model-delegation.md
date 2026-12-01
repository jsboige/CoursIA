# Delegation a des sous-agents — modele explicite obligatoire (sonnet ou haiku par defaut, Swift suspendu)

S'applique a **tout agent qui delegue du travail a un sous-agent** (`Agent()` tool), coordinateur ou worker. Mandats sources (2026-06-07, 2026-06-09, resserrement po-* du 2026-10-10) et verbatims : [detail](../../docs/reference/subagent-launch-detail.md#slim-29600-delegation-sources).

## Regle HARD — modele explicite obligatoire

1. **Tout appel `Agent()` DOIT porter un modele explicite** : l'argument `model`, ou le `model:` du fichier d'agent appele. Un sous-agent sans l'un ni l'autre herite du modele parent (typiquement opus-tier), ce qui annule l'economie de la delegation et contredit la regle. L'argument de l'appel l'emporte sur le fichier d'agent : un agent dont le fichier fixe le modele (`swift-reader`) s'appelle **sans** argument `model`. Le `subagent_type` doit etre un **nom d'agent declare** : une valeur mal formee rend « Agent type ... not found » avant tout travail.

2. **`sonnet` ou `haiku` par defaut, Swift suspendu** (mandat user 2026-10-27 : « utiliser des sous-agents swift et pas juste haiku », suspendu par le mandat user du 2026-11-05 : plus de Swift en sous-agent). Sauf justification ecrite (voir point 3), le modele d'un sous-agent est :
   - **`subagent_type: "swift-reader"`** : suspendu (mandat user 2026-11-05). Description et mesures : [subagent-launch-detail.md §5](../../docs/reference/subagent-launch-detail.md).
   - **`"sonnet"`** : taches intermediaires (audit, diagnostic, redaction, enrichissement notebook, review structurelle), et toute tache qui ecrit.
   - **`"haiku"`** : taches simples (comptage, extraction format-impose, grep/scan, verification mecanique, listing). Ce n'est pas le Haiku d'Anthropic : derriere `haiku`, claudish sert MiniMax ou Swift, selon la fenetre de compaction de la machine (MiniMax quand elle depasse la fenetre de 262k de Swift, comme sur ai-01).

3. **`"opus"` : jamais sur les postes po-*, meme justifie (mandat user 2026-10-10).** Une tache qui paraissait justifier l'Opus **remonte a ai-01** — le coordinateur l'execute lui-meme ou obtient une autorisation user nommee pour la lane. Sur ai-01 et les lanes autorisees nommement par le user (a ce jour : `myia-po-2024:CoursIA-3`, autorisee le 04/10, rappel du 10/10), l'Opus sous-agent reste possible sur justification ecrite d'une ligne dans le prompt (ex: `// opus justified: needs cross-file architectural judgment beyond sonnet capability`).

   Origine (mesure du 10/10) et cas typiques : [subagent-launch-detail.md §5](../../docs/reference/subagent-launch-detail.md).

4. **Deleguer le READ-HEAVY borne et verifiable, garder la DECISION.** Les taches a fort volume de lecture mais a critere de sortie objectif — recensement, audit d'issues, verification de diffs, diagnostic, comptage, extraction format-impose — vont a un sous-agent `sonnet` ou `haiku` (`swift-reader` suspendu, point 2). L'agent appelant garde : les **jugements** (labeling exercice/exemple, scope-vs-titre, WIP-acceptable, anti-regression Lean/preuve), les **merges/closes/dispatches**, et le **cross-check G.1** systematique.

5. **Format impose + evidence-cited dans le prompt.** Le prompt du sous-agent doit exiger un livrable structure (tableau, schema JSON, classement par item) **avec preuve citee** (`file:line`, sha1, sortie de commande), pas une prose libre. Un livrable sans evidence se re-verifie ; un livrable evidence-cited se spot-checke. Le prompt se suffit a lui-meme (sources par chemin absolu, ancre de tete, chemin de sortie) et ecrit ses interdits, meme en lecture seule. **Aucun champ de verdict** : l'agent rend des faits, le verdict vient d'un organe chez l'appelant.

6. **Local-git-only quand l'appelant tient une fenetre `gh auth`.** Un sous-agent qui appellerait `gh` pendant que l'appelant a bascule `gh auth switch -u jsboige` corromprait l'etat d'auth global (race). Donner au sous-agent des ops **`git` locales uniquement** (`git diff origin/main...origin/<branch>`, `git show`, `sha1sum`, `grep`, `Read`), pas de `gh`. L'appelant fait les ops `gh` lui-meme, hors fenetre sous-agent.

7. **Evaluer la qualite et la memoriser.** Apres chaque delegation, noter dans le journal de delegation local per-machine (`<projet>/.claude/agent-memory-local/delegation-quality.md`, gitignore) : type de tache, qualite (HAUTE/MOYENNE/FAIBLE), ce qui a ete exact, et l'**angle mort** observe. Les angles morts connus par classe de tache orientent quoi re-verifier soi-meme.

8. **Lancement — jamais de parametre `isolation`** (ni `"worktree"`, ni `"remote"`) : refuse sur ce depot avant tout travail. Un sous-agent qui ecrit recoit un worktree cree **a la main**, chemin nomme dans le prompt. Un refus **arrete la vague** : relire les parametres de l'appel, sonder par un appel minimal. Retrait des residus : [subagent-launch-detail.md §3](../../docs/reference/subagent-launch-detail.md), regles 2-3.

9. **Arriere-plan, et au plus 20 sous-agents simultanes** (au-dela, le client refuse l'appel).

## Angles morts connus

Par classe de tache deleguee (triage de PR, recensement, audit d'issues, labeling), ce que l'appelant **re-verifie lui-meme** : [table](../../docs/reference/subagent-launch-detail.md#slim-29600-angles-morts). Un sous-agent qui **defere** un jugement hors de sa portee est un bon signe, pas un defaut.

## Capacite vision — router le QA visuel, jamais le verifier text-only (HARD)

Toute tache dont la valeur depend du **rendu visuel** (galeries de figures README, plots de notebook, sorties d'images GenAI, layout de slides, diagrammes) voit son **QA visuel** confie a un agent **qui voit**. **Jamais** valide text-only : un `test -f` confirme l'**existence**, PAS le **rendu**.

**La capacite appartient au MODELE, pas a la machine (correction user 2026-09-18).** Une lane est animee par un modele, qui change. Sous-agent lance depuis ai-01 : le proxy peut retirer les images, donc le **rendu se delegue** et le `Read` des captures reste a l'appelant. Table de capacite mesuree par modele : [detail](../../docs/reference/subagent-launch-detail.md#slim-29600-vision-modeles).

Consequence operationnelle : **c'est a l'agent de juger s'il peut prendre le grain**, sur ce dont il dispose a cet instant. Ni une table de routage par machine, ni un coordinateur distant ne le savent mieux que lui — et une table par machine se perime silencieusement au premier changement de modele. Un agent qui ne voit pas **le dit et passe la main** ; il ne valide pas text-only, et il n'est pas fautif de rendre le grain.

**`sk-agent` en vision indirecte** : au mieux un complement, jamais la preuve qui remplace un regard ; verifier d'abord ce qu'il rend sur l'artefact vise ([detail](../../docs/reference/subagent-launch-detail.md#slim-29600-sk-agent)).

Le defaut a attraper (cf [sota-not-workaround.md](sota-not-workaround.md) Prong A) : figure reduite a des blocs plats / image blanche / placeholder / render casse **alors que le vrai outil etait invocable** → RECOVERABLE-MACHINE ou -LOCAL, **regenerer**, jamais consacrer.

Mapping `model` → moteur par machine, mecanisme concret (`Read` d'image / screenshot Playwright), couplage sweep-MiniMax ↔ jugement-ai-01, incident fondateur : [cluster-agents.md](../../docs/reference/cluster-agents.md).

## Voir aussi

- [coordinator-discipline.md](coordinator-discipline.md) — ai-01 merge actif, no-languishing
- [proactive-coordination.md](proactive-coordination.md) — side-tracks via sous-agents specialistes async
- [verify-before-claiming.md](verify-before-claiming.md) — cross-check G.1, ne pas propager un claim non verifie
- [exercise-example-labeling.md](exercise-example-labeling.md) — labeling par contenu (jugement non delegable)
- [subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md) — lancement : mesure, prescription, residus, passages deplaces (§5)
