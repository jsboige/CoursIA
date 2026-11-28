# Delegation a des sous-agents — modele explicite obligatoire (sonnet ou haiku par defaut, Swift suspendu)

S'applique a **tout agent qui delegue du travail a un sous-agent** (`Agent()` tool), quel que soit le role (coordinateur ai-01 ou worker po-*). Source : mandat user 2026-06-09 (« tout sous-agent doit avoir un modele explicite, sonnet ou haiku typiquement, et uniquement Opus dans des cas exceptionnels qui le justifient »), consolide avec le mandat 2026-06-07 sur la delegation read-heavy, **resserre le 2026-10-10 (« Pas du tout ») : sur les postes po-*, plus aucun cas exceptionnel** (cf point 3). Les angles morts observes par classe de tache sont synthetises ci-dessous (section « Angles morts connus »).

## Regle HARD — modele explicite obligatoire

1. **Tout appel `Agent()` DOIT porter un modele explicite** : l'argument `model`, ou le `model:` du fichier d'agent appele. Un sous-agent sans l'un ni l'autre herite du modele parent (typiquement opus-tier), ce qui annule l'economie de la delegation et contredit la regle. L'argument de l'appel l'emporte sur le fichier d'agent : un agent dont le fichier fixe le modele (`swift-reader`) s'appelle **sans** argument `model`. Le `subagent_type` doit etre un **nom d'agent declare** : une valeur mal formee rend « Agent type ... not found » avant tout travail.

2. **`sonnet` ou `haiku` par defaut, Swift suspendu** (mandat user 2026-10-27 : « utiliser des sous-agents swift et pas juste haiku », suspendu par le mandat user du 2026-11-05 : plus de Swift en sous-agent). Sauf justification ecrite (voir point 3), le modele d'un sous-agent est :
   - **`subagent_type: "swift-reader"` — suspendu (mandat user 2026-11-05 : plus de Swift en sous-agent), conserve pour l'historique** : lecture en volume a critere objectif (fils de PR, dossiers, logs, recensements, verification de references). L'agent est en lecture seule, et son fichier fixe le modele local Swift (`qwen3.6-35b-a3b`, alias que claudish route vers le vLLM). C'etait le seul gratuit. Il portait tout le harnais dans son prompt (~100k tokens, ~50 s par tour) et Swift ne servait que **2 requetes paralleles** : au plus deux agents Swift a la fois.
   - **`"sonnet"`** : taches intermediaires (audit, diagnostic, redaction, enrichissement notebook, review structurelle), et toute tache qui ecrit.
   - **`"haiku"`** : taches simples (comptage, extraction format-impose, grep/scan, verification mecanique, listing). Ce n'est pas le Haiku d'Anthropic : derriere `haiku`, claudish sert MiniMax ou Swift, selon la fenetre de compaction de la machine (MiniMax quand elle depasse la fenetre de 262k de Swift, comme sur ai-01).
   - Si l'alias de Swift n'est pas route sur la machine, l'appel `swift-reader` echoue : retomber sur `sonnet`, et le signaler sur le dashboard de la lane.

3. **`"opus"` : jamais sur les postes po-*, meme justifie (mandat user 2026-10-10).** Une tache qui paraissait justifier l'Opus **remonte a ai-01** — le coordinateur l'execute lui-meme ou obtient une autorisation user nommee pour la lane. Sur ai-01 et les lanes autorisees nommement par le user (a ce jour : `myia-po-2024:CoursIA-3`, autorisee le 04/10, rappel du 10/10), l'Opus sous-agent reste possible sur justification ecrite d'une ligne dans le prompt (ex: `// opus justified: needs cross-file architectural judgment beyond sonnet capability`).

   **Origine (mesure, 10/10)** : 6 requetes sous-agent Opus parties de po-2027 entre 10:54 et 11:08Z, toutes avec le parametre `model` explicite — l'ordre de resolution (`model` de l'appel > `model:` du fichier agent > env > modele de session) fait que la justification ecrite n'etait pas un detournement de la regle, c'etait la regle ; le user l'a retiree (« Pas du tout »). Sur ai-01, la justification ecrite reste requise ; les cas typiques (decision architecturale cross-fichier, synthese multi-sources, investigation de regression profonde) ne changent pas de threshold, seulement de siege.

4. **Deleguer le READ-HEAVY borne et verifiable, garder la DECISION.** Les taches a fort volume de lecture mais a critere de sortie objectif — recensement, audit d'issues, verification de diffs, diagnostic, comptage, extraction format-impose — vont a un sous-agent `sonnet` ou `haiku` (`swift-reader` suspendu, point 2). L'agent appelant garde : les **jugements** (labeling exercice/exemple, scope-vs-titre, WIP-acceptable, anti-regression Lean/preuve), les **merges/closes/dispatches**, et le **cross-check G.1** systematique.

5. **Format impose + evidence-cited dans le prompt.** Le prompt du sous-agent doit exiger un livrable structure (tableau, schema JSON, classement par item) **avec preuve citee** (`file:line`, sha1, sortie de commande), pas une prose libre. Un livrable sans evidence se re-verifie ; un livrable evidence-cited se spot-checke. Le prompt se suffit a lui-meme : il nomme ses **sources par chemin absolu**, l'**ancre de tete** (tete, SHA, `rev-parse`) et le **chemin du fichier de sortie**. Pour une vague, les regles communes vivent dans un **brief unique** que chaque appel cite, et l'appel ne porte que son lot. Un agent d'audit **herite de tous les outils de la session**, y compris ceux qui ecrivent : son prompt porte la ligne « lecture seule » et l'**interdit d'execution de carnet**. **Aucun champ de verdict** dans un livrable de sous-agent : l'agent rend des faits (comptes, SHA, sorties) ; le verdict se deduit du code retour d'un organe, chez l'appelant.

6. **Local-git-only quand l'appelant tient une fenetre `gh auth`.** Un sous-agent qui appellerait `gh` pendant que l'appelant a bascule `gh auth switch -u jsboige` corromprait l'etat d'auth global (race). Donner au sous-agent des ops **`git` locales uniquement** (`git diff origin/main...origin/<branch>`, `git show`, `sha1sum`, `grep`, `Read`), pas de `gh`. L'appelant fait les ops `gh` lui-meme, hors fenetre sous-agent.

7. **Evaluer la qualite et la memoriser.** Apres chaque delegation, noter dans le journal de delegation local per-machine (`<projet>/.claude/agent-memory-local/delegation-quality.md`, gitignore) : type de tache, qualite (HAUTE/MOYENNE/FAIBLE), ce qui a ete exact, et l'**angle mort** observe. Les angles morts connus par classe de tache orientent quoi re-verifier soi-meme.

8. **Lancement — jamais de parametre `isolation`.** Un appel `Agent()` ne porte **jamais** le parametre `isolation` (ni `"worktree"`, ni `"remote"`, qui cree le meme worktree local et echoue pareil) : sur ce depot il est refuse avant tout travail. Un sous-agent qui ecrit recoit un worktree cree **a la main**, hors du clone principal, dont le chemin est nomme dans le prompt. Un refus au lancement **arrete la vague** : on relit les parametres de l'appel, pas le prompt, et on sonde par un appel minimal avant de relancer. Chaque refus laisse un worktree verrouille et une branche `worktree-agent-<id>` : on les retire apres preuve d'arbre propre (`git worktree unlock`, `git worktree remove` sans `--force`, `git branch -d`).

9. **Arriere-plan et plafond.** Toute lecture de plus d'un lot part en arriere-plan (`run_in_background: true`). Le client limite a **20 sous-agents simultanes** : au-dela il refuse l'appel sans le mettre en file ; la vague se bride.

## Angles morts connus (re-verifier soi-meme)

| Classe de tache deleguee | Angle mort | Ce que l'appelant re-verifie |
|--------------------------|-----------|------------------------------|
| Triage / framing de PR | Lentilles-incident projet (poison-catalogue, scope-vs-titre, WIP-acceptable) | Appliquer les lentilles soi-meme sur le verdict |
| Recensement / comptage | Nombres approximes a l'oeil (lignes, fichiers) | Re-`wc -l` / re-grep les chiffres pivots |
| Audit d'issues / deconfliction | Regressions de sequence fines, faux-positifs residuels | Self-verify la sequence + les FP |
| Labeling exercice/exemple | Ne tranche pas le contenu (et NE DOIT PAS) | Lire la cellule, juger par CONTENU (cf [exercise-example-labeling.md](exercise-example-labeling.md)) |
| Lecture par Swift (`swift-reader`) | Juge le texte, pas le code : a pris un renvoi « a l'autre PR » pour une reponse (#21892) ; a invente l'amendement d'un critere d'acceptance (pilote de l'adjoint, 2026-10-27) | Recouper chaque verdict a la tete (`git grep`, `git show`) avant une levee ou une fermeture |

**Comportement attendu du sous-agent (bon signe)** : deferer explicitement les jugements hors de sa portee (« the coordinator should assess ») plutot qu'halluciner un verdict. Un sous-agent qui defere sur un blind-spot connu est plus fiable, pas moins.

## Capacite vision — router le QA visuel, jamais le verifier text-only (HARD)

Toute tache dont la valeur depend du **rendu visuel** (galeries de figures README, plots de notebook, sorties d'images GenAI, layout de slides, diagrammes) voit son **QA visuel** confie a un agent **qui voit**. **Jamais** valide text-only : un `test -f` confirme l'**existence**, PAS le **rendu**.

**La capacite appartient au MODELE, pas a la machine (correction user 2026-09-18).** La formulation precedente routait « vers les lanes CoursIA-2 ou ai-01 » : c'est faux, et c'est faux d'une maniere qui coute. Une lane n'est pas un materiel, c'est un modele qui l'anime — et ce modele change. En l'etat mesure :

| Modele animant la lane | Vision |
|---|---|
| GLM (sous Sonnet/CoursIA) | **non** |
| MiniMax (notamment CoursIA-2) | oui |
| Sonnet, y compris les **failovers** | oui |
| les autres du parc | oui |

**Sous-agent lance depuis ai-01 : le proxy peut retirer les images.** Un sous-agent `sonnet` de la session d'ai-01 ne recoit pas les captures (06/10). Le **rendu se delegue** ; le `Read` des captures reste a l'appelant.

Consequence operationnelle : **c'est a l'agent de juger s'il peut prendre le grain**, sur ce dont il dispose a cet instant. Ni une table de routage par machine, ni un coordinateur distant ne le savent mieux que lui — et une table par machine se perime silencieusement au premier changement de modele. Un agent qui ne voit pas **le dit et passe la main** ; il ne valide pas text-only, et il n'est pas fautif de rendre le grain.

Routage **capability-driven**, pas token-driven : c'est « meilleur outil pour la tache », pas un fallback degrade.

**`sk-agent` comme vision indirecte : possible, mais on s'y est deja brule.** Ce n'est pas une voie de contournement pour une lane sans vision — au mieux un complement, jamais la preuve qui remplace un regard. Avant de s'en servir, verifier ce qu'il rend reellement sur l'artefact vise ; un verdict de vision indirecte non corrobore ne vaut pas validation.

Le defaut a attraper (cf [sota-not-workaround.md](sota-not-workaround.md) Prong A) : figure reduite a des blocs plats / image blanche / placeholder / render casse **alors que le vrai outil etait invocable** → RECOVERABLE-MACHINE ou -LOCAL, **regenerer**, jamais consacrer.

Mapping `model` → moteur par machine, mecanisme concret (`Read` d'image / screenshot Playwright), couplage sweep-MiniMax ↔ jugement-ai-01, incident fondateur : [cluster-agents.md](../../docs/reference/cluster-agents.md).

## Voir aussi

- [coordinator-discipline.md](coordinator-discipline.md) — ai-01 merge actif, no-languishing
- [proactive-coordination.md](proactive-coordination.md) — side-tracks via sous-agents specialistes async
- [verify-before-claiming.md](verify-before-claiming.md) — cross-check G.1, ne pas propager un claim non verifie
- [exercise-example-labeling.md](exercise-example-labeling.md) — labeling par contenu (jugement non delegable)
- [subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md) — lancement des sous-agents : mesure (713 appels), refus d'isolation et residus, plafond de 20, ce qui releve de la machine
