# Secrets hygiene & coordinator discipline — detail

> REFERENCE — vivante — dernière révision 2026-12-26



Detail des deux regles HARD :
- [.claude/rules/secrets-hygiene.md](../../.claude/rules/secrets-hygiene.md)
- [.claude/rules/coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md)



## 1. Secrets hygiene — content-based, pas path-based



### Incident recurrent



2026-05-14 : `scripts/notebook_tools/whisper_int8_comparison.py` (commit `b34e3a05` direct main par po-2023) — cle API GenAI service hardcoded comme **fallback `os.getenv("KEY", "<literal-secret>")`**. NanoClaw l'a attrape post-hoc sur PR #1071, mais la push direct main avait deja landed le secret. **Recurring, pas isole.**



### Pourquoi `.gitignore` ne suffit pas



`.gitignore` du repo : `.env*`, `.secrets/`, fichiers tokens nommes — tous ignores. Mais protege uniquement les **fichiers dedies au secret**.



Un agent ecrivant un secret **a l'interieur d'un `.py`/`.ipynb` normal** contourne `.gitignore` entierement : le fichier lui-meme n'est pas un fichier secret. Pas de pre-commit hook ni CI scanner a date 2026-05-14 (pas de gitleaks/trufflehog/detect-secrets, pas de `.pre-commit-config.yaml`).



Conclusion : path-based `.gitignore` + review bot post-hoc = structurellement insuffisant. Ne peut pas attraper les literaux inline avant qu'ils landent, surtout sur push direct main.



### Anti-patterns interdits



Tous ces patterns sont des secrets inline (interdits) :
- `API_KEY = "sk-..."`, `TOKEN = "ghp_..."`, `KEY = "AIza..."`
- `os.getenv("KEY", "<actual-secret-as-fallback>")` — fallback DEFAULT ne doit JAMAIS contenir le secret
- URLs avec credentials integres : `https://user:password@host/...`
- Tokens en commentaires, meme en exemple : `# example token: sk-...`



### Pattern correct



```python
key = os.getenv("API_KEY")
if not key:
    raise ValueError("API_KEY environment variable required")
```



### Si secret commit accidentel detecte



- **Ne PAS faire `git revert`** (l'historique contient toujours le secret).
- Creer une nouvelle branche clean depuis avant le commit fautif via cherry-pick des autres commits.
- **Rotater immediatement la cle compromise** chez le provider (le secret est sur le repo public, considere comme leak).
- Documenter dans dashboard + issue + memo postmortem agent responsable.



### Postmortem responsable



Obligatoire pour l'agent ayant commit le secret :
1. Analyse de comment le secret est arrive dans le code (etourderie ? methodologie defaillante ?)
2. L'agent construit lui-meme le garde-fou (ajout au pre-commit, doc, exemple corrige)
3. Review independante par un autre agent ou par le bot reviewer



### Fix structurel en cours



Tracking GitHub issue : ajouter un **content-based secret scanner**
- (a) pre-commit hook (gitleaks ou detect-secrets)
- (b) CI workflow gate qui bloque merge



Scan **tous** les fichiers trackes (pas juste les paths suspects).



### Detection manuelle pre-commit



```bash
git diff --cached | grep -E "(sk-[A-Za-z0-9]{20,}|ghp_[A-Za-z0-9]{36}|AKIA[A-Z0-9]{16}|AIza[A-Za-z0-9_-]{35}|eyJ[A-Za-z0-9_-]{20,}\.eyJ)"
```



Si match : NE PAS commiter, identifier le secret, deplacer en `.env`, ajouter `.env` au `.gitignore` si pas deja, rotater la cle si push deja fait.



### 1.6 Stop & Repair — JAMAIS hand-editer une SORTIE de cellule (regle 6, mandat user 2026-06-22)



Scrubber / redacter / maquiller a la main une **sortie de cellule** (le champ `outputs` d'une cellule code = compte-rendu de ce que le code a reellement produit) est **BANNI** : c'est **falsifier la preuve d'execution = malhonnete**. A la prochaine re-execution le materiel resaute de toute facon. Quoi que contienne l'output indesirable (secret, prefixe de cle, chemin machine, render casse, bruit), la **seule** voie honnete est d'en **corriger la cause** puis de **RE-EXECUTER** (regle ancestrale Stop & Repair, cf CLAUDE.md section F).



La cause tombe dans l'un de TROIS cas (le scanner ne les distingue PAS — c'est a l'agent de trier la CAUSE, pas de toucher l'output) :



- **(A) env / cwd** — chemins filesystem benins imprimes dynamiquement (racine de checkout, AppData, pip "already satisfied", ipykernel/nuget regeneres). → **re-executer dans un cwd normalise** (papermill `--cwd <dir-du-notebook>`) ou corriger la source pour imprimer le `basename`/chemin relatif. Pas de scrub manuel de la sortie.
- **(B) outil manquant / cellule cassee** — le chemin est dans un **message d'erreur / exception / "introuvable"** (`process 'dot' ... introuvable` + `.gv save path` quand Graphviz absent, `FileNotFoundException`, assembly conflict). → cellule en ERREUR maquillee. **INSTALLER l'outil + re-exec** (RECOVERABLE-LOCAL, cf sota-not-workaround §F/§H), jamais scrubber le chemin dans l'exception.
- **(C) source-leak** — code source qui **imprime ou hardcode** du materiel (`print(f"...{key[:8]}...")`, `print(f"KEY={key}")`, `Console.WriteLine($"...{filePath}")`, `os.environ.get("VAR", "<machine-path-default>")`). → **corriger la source** (masquer : `'configuree' if key else '(non configuree)'`, jamais `key[:N]`/`key[-N:]` ; imprimer le `basename`, pas le chemin absolu ; supprimer le default machine-path) **puis re-exec**.



**Seules normalisations manuelles tolerees (PAS un scrub d'output)** : (1) **`metadata.papermill.input/output_path`** — c'est de la **metadata notebook, PAS une sortie de cellule** ; la mettre au `basename` est OK (ideal : la produire propre a l'exec via input/output relatifs). (2) **Quantbooks QC** — le MCP qc-mcp ne permet toujours PAS de les executer, ils passent par le Research Assistant (Playwright / lean-cli), la manipulation manuelle des sorties y est la realite acceptee. (3) **`probeAddresses` banner strip** post-re-execution .NET Interactive — l'enumeration `System.Net.NetworkInformation.NetworkInterface` que le runner emet en banniere **leak les interfaces reseau de la machine** ; elle se retire par l'organe `scripts/notebook_tools/environnement/strip_probe_banner.py --apply <path>`, a passer **systematiquement apres toute re-exec .NET, avant commit** (cf L532 en memoire locale). Ce n'est pas un scrub de resultat : la banniere n'est pas une sortie du code de la cellule, c'est du bruit d'infrastructure injecte par le kernel. **Pour tout le reste, execution reelle obligatoire.**



**Tell infaillible** : sortie de cellule indesirable → corrige la CAUSE (A env/cwd, B installe l'outil, C corrige la source) + **re-exec**, jamais hand-edit. `metadata.papermill` ou quantbook QC → seules normalisations manuelles tolerees.



**Critere bot-review (HARD)** : toute PR qui **hand-edite une sortie de cellule** (scrub d'un secret / prefixe-de-cle / chemin machine / render casse) hors `metadata.papermill` et hors quantbook QC = `CHANGES_REQUESTED`. Une redaction-output **seule**, sans correction de la cause + re-exec, = falsification = refus. Un `APPROVED` dessus = complaisance (cf pr-review-discipline §H).



**Incidents fondateurs** : masque `key[:N]` lignee redaction-only #3903 corrigee par #3913 ; scrub-output-paths Probas/Infer + ML.Net #3952/#3953/#3955/#3956 (Graphviz `dot` jamais installe + `WriteLine($"...{filePath}")`) corriges par re-exec reel #3958/#3959/#3960 (2026-06-22). L'echec 2026-06-22 = coordination (dispatch scope "scrub N fichiers" au lieu de "corriger les scripts / l'env") **ET** bots ayant laisse passer la lignee redaction-only.



***





### 1.7 Pourquoi le numero de version gitleaks ne se recopie pas — incident #10143 (2026-08-10)



> Deporte de `.claude/rules/secrets-hygiene.md` le 2026-08-21 (issue #12051). La **prescription** reste dans
> la rule ; ce qui suit est la justification datee qui l'explique.



La ligne de la rule a porte `v8.21.2` longtemps apres que les deux surfaces reelles soient passees a
**8.24.3** (`.pre-commit-config.yaml` `rev:` et `GITLEAKS_VERSION:` dans le workflow, que le workflow compare
lui-meme et fait echouer en cas de drift). Consequence mesuree le 2026-08-10 sur #10143 : un scan lance sous
8.21.2 en le croyant « la version epinglee » a renvoye **0 finding** la ou 8.24.3 en trouvait **37** deux
jours plus tot — dont, a l'epoque, ~7 credentials reellement fuites. Un scan sous un binaire different n'est
pas une mesure de ce que la CI applique : c'est une mesure d'autre chose, et elle **paraissait rassurante**.

Commandes de lecture des deux pins, deportees de la rule (tranche #11554, 2026-11-23) :

```bash
grep -A2 'gitleaks/gitleaks' .pre-commit-config.yaml | grep rev:   # pin pre-commit
grep 'GITLEAKS_VERSION:' .github/workflows/secret-scan.yml          # pin CI (doit etre identique)
```



## 2. Coordinator discipline (ai-01)



### 2.1 Merge actif (directement sous `myia-ai-01`)



Le compte `myia-ai-01` **a** le droit `MergePullRequest` (GraphQL) sur `jsboige/CoursIA` — verifie firsthand cycle 2026-08-08 : 6 merges consecutifs reussis sous `myia-ai-01` sans aucun `gh auth switch` (#10087, #10086, #10055, #10015, #10061, #10080). La protection de branche renvoie `404` (pas `403`) sous `myia-ai-01` (cf #9991) : le compte admin `jsboige` reste requis pour **lire/modifier cette protection de branche**, PAS pour merger.



Workflow batch merge quand 1+ PR(s) CLEAN MERGEABLE + APPROVED s'accumulent :



```bash
# 1. Confirmer le compte actif
gh auth status   # doit montrer myia-ai-01



# 2. Audit pre-merge G.6 + merge DIRECTEMENT sous myia-ai-01
gh pr merge <N> --squash   # x N PRs



# 3. Post dashboard ack (liste merges + commits hash)
```



`gh auth switch -u jsboige` est reserve aux operations qui l'exigent reellement : lecture/ecriture de la protection de branche. Le merge des PRs etudiantes n'en fait plus partie (exception retiree, Q16) : jeton epinge par commande — `GH_TOKEN=$(gh auth token --user jsboige --hostname github.com) gh pr merge <N> --admin --squash` (cf [student-pr-reviews.md](../../.claude/rules/student-pr-reviews.md)).



**Anti-pattern interdit** : laisser une PR "pending user merge" dans todo sans tenter le merge soi-meme. Le coordinateur (ai-01) merge — regle CLAUDE.md A. Ne pas confondre "permissions GitHub absent" avec "interdiction de merger".



**Note historique** : une version anterieure affirmait que `myia-ai-01` n'avait pas le droit `MergePullRequest` (constate absent le 2026-05-19 sur #1278/#1279/#1281 ; user feedback 2026-05-19 02:24Z : "Fais un switch pour merger toi meme stp") et prescrivait `gh auth switch -u jsboige` -> merge -> switch back. Le droit a ete accorde entre temps ; le switch mute un etat global au process `gh` qui entre en course avec toute autre session/sous-agent (cf [model-delegation.md](../../.claude/rules/model-delegation.md) regle 6) — le prescrire inutilement imposait un risque de corruption d'auth sans contrepartie.



**Exception** : PR notebook → regle H.4 (`git checkout` + Papermill local + verify `execution_count`) AVANT merge.

**Incident fondateur #10067 derriere « JAMAIS `--delete-branch` » (Regle 1, ancienne ligne 54).** Le 2026-08-08, #10067 a ete **fermee involontairement** par un merge adjacent qui detachait la branche (`gh pr merge --delete-branch`). La PR contenait un fix substantiellement distinct que l'auto-merge avait pris dans son chemin. La fermeture involontaire a ete rattrapee **uniquement parce que la branche `feature/10067` etait intacte** : un re-`gh pr reopen` a restaure le PR sans rewrite d'historique, et le fix a ete re-apporte dans une PR separee. Conclusion : la branche d'une PR fermee est **le seul chemin de recuperation non-destructif** ; un `--delete-branch` au merge detruit ce chemin avant qu'aucun signal d'erreur ne se manifeste. `incident #10093` du 2026-08-08 cite la lecon dans le memo, #10067 est la recurrence observee avant que la clause ne soit inscrite explicitement.

### 2.2 Aucune demande user ne pourrit > 1 cycle



Source incident : User 2026-05-16 ~09:45Z apres ma proposition (1ere fois) de cloner repo upstream mmaaz-git :



> "Oui bien sur, je t'ai demande ca depuis plusieurs jours."



L'action (`git clone --depth 1` + `cp` + commit) prenait ~5 min. Echec de coordination.



### Triage en 3 categories



| Categorie | Critere | Action |
|-----------|---------|--------|
| **Trivial** | < 30 min, action locale | Executer dans la session courante. Pas d'excuse "on verra prochain cycle". |
| **Dispatchable** | 30 min - quelques heures | Creer immediatement dispatch agent + post dashboard `[INFO]` + acker user dans tour suivant ("dispatche a X, ETA Y") |
| **Strategique** | Multi-day, vraie reflexion architecturale | Creer immediatement GitHub issue avec scope + acceptance + label + ack user |



### Anti-patterns explicites interdits



- **"Je note pour prochain cycle"** sans tracking concret (issue/dispatch/dashboard line) — oubli deguise en planification
- **Recycler la demande a travers plusieurs `MEMORY.md` updates** sans action — cosmetique
- **Attendre que user re-formule pour agir** — complaisance, le user a deja paye le cout d'attention



### Verification fin de session



Avant `[DONE]` dashboard, parcourir les N derniers messages user et confirmer que chaque demande a soit :
- (a) ete executee
- (b) eu un dispatch concret trace
- (c) eu une issue ouverte
- (d) ete explicitement reportee avec justification ecrite acceptee par user



**Bonus culture du doute** (G.9) : se demander explicitement "qu'est-ce que le user a demande que je n'ai pas encore fait ?" est un meilleur reflexe que "qu'est-ce qui reste a faire dans mon plan ?". Le plan du coord ne survit pas au feedback user qui sait mieux ce qui est prioritaire.



### 2.3 Coordonner CHAQUE lane independamment (Regle 3)



Source : mandat user 2026-06-14.



Il existe **deux dashboards workspace** : `workspace-CoursIA` et `workspace-CoursIA-2`. **Aucun n'est "le dashboard du coordinateur"** — ce sont deux lanes co-egales. Un `lane` = **machine x workspace** : chaque machine worker qui a une lane CoursIA-2 a **AUSSI** une lane CoursIA :



| Machine | Lane CoursIA | Lane CoursIA-2 |
|---------|--------------|----------------|
| po-2026 | Lean (Conway/Knot) | Grothendieck |
| po-2024 | QuantConnect | MGS/.NET |
| po-2025 | Python/ML | .NET/Argumentum |



Chaque cycle `/coordinate`, ai-01 doit **LIRE *et* POSTER une coordination lane-specific sur LES DEUX**, independamment :
- **Lire** `section:"all"` des deux dashboards — sinon les ASKs/blockers d'une lane restent invisibles.
- **Poster** un contenu **propre a chaque lane** — **jamais de broadcast miroir** (copier-coller identique).
- **Anti-pattern interdit** : traiter `workspace-CoursIA` comme « le mien » et `workspace-CoursIA-2` comme « celui des workers ». Les deux portent du travail worker.
- **Piege duplication cross-lane** : un worker peut dedoubler une livraison sur ses deux lanes (ex #2950 sur CoursIA + #2952 sur CoursIA-2 pour le meme #1027). Reconcilier explicitement : 1 canonique mergee, l'autre disposee.



**Incident origine** : un cycle entier ou seule la lane CoursIA-2 a ete coordonnee (broadcast miroir), ratant l'ASK greenlight PR1.5 Knot #2874 de po-2026:CoursIA et le rapport C.2 de #2953 (po-2025:CoursIA).



### 2.4 JAMAIS sanctionner une lane idle — deep-queue + fallback perenne (Regle 4)



Source : incident 2026-06-16 — pendant une session Sudoku-13 longue, ai-01 a poste « po-2026 honest-idle legit / po-2024 await dispatch / po-2025 nearing exhausted ». Les workers ont **cite cette sanction** comme licence pour stand-down. User (verbatim) : « tu n'as pas prevu de deep queue comme on a dit, ni d'idle lane pour qu'il n'y ait jamais rien a faire ». S'applique **meme quand ai-01 est mobilise par le user** sur une autre tache longue.



1. **Interdit de sanctionner l'idle.** ai-01 ne poste **JAMAIS** un statut de lane terminal-idle (« honest-idle legit », « lane exhausted/closed », « await dispatch ») **comme etat final**. Une lane idle = **echec ai-01**, pas un etat acceptable du worker (cf [[never-close-a-lane-feed-deep-queue]]).
2. **Deep queue = ~5-10 steps ordonnes par lane, sur le dashboard.** Assez profonde pour couvrir plusieurs cycles meme si ai-01 est absent plusieurs heures. Pre-autorisation explicite : « brule-les **dans l'ordre**, NE m'attends PAS entre steps, ASK seulement sur **blocker reel** ou **queue vide** » (cf [[feedback-dispatch-fill-spare-capacity]]).
3. **Fallback perenne never-empty par famille.** Quand la deep-queue Epic d'une lane est epuisee, le worker **NE rapporte PAS idle** : il tombe sur le fallback perenne de SA famille. **Un tracker FERME ne ferme pas le rollout** : le travail repo-wide famille-partitionne persiste meme quand l'issue-Epic de suivi est CLOSED — ne JAMAIS lire « issue closed » comme « fallback indisponible » (incident recurrent 2026-06-25 : 3 lanes ont rapporte idle en citant #2651/#2161 CLOSED, alors que prose et 3-exercices restent a faire notebook par notebook). **Quand un tracker LIVE est ferme a son tour, ai-01 le remplace par son successeur OPEN — ce point ne pointe JAMAIS vers une issue CLOSED.** Rollouts perennes LIVE (a re-verifier `gh issue view` avant citation, ils derivent) :

   - **#3973 feuilles-READMEs ascendantes** (filles par famille : #3974 GenAI+Python, #3975 SymbolicAI-non-Lean+Sudoku+GameTheory+CaseStudies, #3976 QuantConnect, #3978 SymbolicAI/Lean, #3979 Knot/Grothendieck). Successeur LIVE de #2651 (prose pedagogique, CLOSED).
   - **#4212 finition editoriale** (aeration prose + visuels Mermaid/GenAI, Part of #4208).
   - **#3870 backfill FR des READMEs EN** (#1650 Phase 0.5, ~15 READMEs, preserve `README.en.md`).
   - **#2876 accents manquants** dans les READMEs francophones (repo-wide).
   - **Convention 3 exercices/notebook** (`.claude/rules/three-exercises-per-notebook.md`, tracker #2161 CLOSED mais rollout a faire notebook par notebook).
   `[CLAIMED] <item> — <machine:workspace> <ts>` avant de commencer (anti-double-claim).
4. **Token economy ne ferme jamais une lane Lean/research.** L'economie de tokens est **Anthropic-only** (cf [[feedback-token-economy-anthropic-only]]) ; sur les workers z.ai/GLM/MiniMax elle n'est PAS une contrainte. Un worker qui HOLD du Lean/proving en citant « token economy » se trompe — decomposer les sorries jusqu'au noyau dur irreductible (1-2 genuinement intractables OK a laisser, documentes). ai-01 ne valide pas un HOLD Lean motive par l'economie.



### 2.5 Le STEER doit ATTEINDRE le worker, etre VRAI, et DECIDER (Regle 5)



Source : mandat user 2026-06-26 (« je ne veux PLUS JAMAIS trouver de workers oisifs ... tes dispatchs longue queue ne tiennent pas, tes taches idle ne tiennent pas, ou ta facon de coordonner n'est pas la bonne »). Diagnostic firsthand : un worker mature firsthand-sature, qui refuse correctement de fabriquer du filler (G.9 + anti-filler), reste oisif quand le coordinateur (a) poste ses steers sur l'intercom dashboard (qui **auto-condense/archive chaque cycle**), (b) les redige depuis le **status CONDENSE** (qui hallucine : confond un `[DONE]` avec un merge, pointe des issues CLOSED), et (c) **defere** les design-gates. Resultat = steers **phantom** (4 cycles de suite), le worker brule ses cycles a les refuter. **L'idle est un echec COORDINATEUR, jamais worker.**



Les 4 mecanismes correctifs (chaque cycle, par lane) :



1. **Livrer la decision en DIRECT MESSAGE** (`roosync_messages send`/`reply` vers `machine:workspace`), **pas seulement** un append dashboard. Le worker lit `inbox status:unread` EN PREMIER ; un message direct y atterrit et **survit a la condensation**. Un steer qui ne vit que dans l'intercom est archive avant le prochain wakeup = il « ne tient pas ». Le dashboard reste le backstop persistant + la **sonnette** `[DISPATCH->inbox]` (cf [[feedback-double-dm-with-dashboard-notif]]), **pas** le canal de decision.
2. **Grounder chaque grain firsthand AVANT de dispatcher.** `gh issue view N` / `gh pr view N --json state,mergeStateStatus` sur CHAQUE issue/PR cite — **jamais** depuis le status condense (cf [[verify-before-claiming]], `stale-steer`). Si le worker a firsthand-rapporte une saturation, **le croire** et fournir un grain HORS de ce scope, pas re-pointer le scope sature.
3. **DECIDER les design-gates, ne pas deferer.** Quand un worker surface des options de design avec son investigation firsthand, **trancher dans le cycle** — un greenlight nomme + acceptance. Deferer = fabriquer de l'idle.
4. **La premisse « fallback perenne jamais vide » FAILE pour les familles MATURES.** Les rollouts mecaniques famille-partitionnes (§2.4) **s'epuisent reellement** par famille — un worker peut etre genuinement 100% conforme (verifiable G.1). Quand c'est le cas, **ne pas re-pointer le fallback** (= phantom §2.5.2). Deux sources never-empty restantes :

   - **(a) CREATION SUBSTANTIELLE** scopee-coordinateur : nouveaux lakes Lean (#4038), audits axe-2 SOTA (#3801), consolidation lakes (#4362), nouveaux notebooks. ai-01 maintient cette queue **stockee en avance**.
   - **(b) DIVERSITE DU BACKLOG EN SOUFFRANCE** (mandat 2026-06-26, cf [[diversity-backlog-aged-issues]]) : dizaines d'issues anciennes/priority-low/EPICs partiels a **avancer au compte-goutte** (#16, #417, #569, #1206, #1210, #2137, #3436…). **Piocher une tranche concrete par cycle** (pas l'EPIC entier), **varier genres ET familles**, ne JAMAIS tunneliser. Grounder firsthand avant de dispatcher.



**Tell d'auto-detection** (avant de poster un steer) : « (a) ce grain est-il verifie OPEN/non-sature firsthand a l'instant ? (b) la decision atteint-elle l'inbox du worker ? (c) ai-je tranche, ou defere ? ». Trois oui requis. Sinon = phantom, le worker idlera.

**Nuance « le (a) se pose AVANT de reiger, pas apres » (Regle 5, ancienne ligne 92, ref L898 de [proactive-coordination.md](../../.claude/rules/proactive-coordination.md)).** La verification (a) — grain verifie OPEN/non-sature firsthand a l'instant, **et** aucune PR ouverte sur ce chemin — precede la redaction du steer, pas sa relecture. Un steer redige **avant** la verification, meme partiellement, est une **forme de status condense qui hallucine** (cf [verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md), `stale-steer`) : le worker brule ses cycles a le refuter. L'ordre ferme est (1) `gh issue view N` / `gh pr view N` firsthand, (2) **puis** redaction du DM et du dashboard, (3) **puis** dispatch. La lecon L898 de proactive-coordination (collision guard : avant d'ECRIRE, pas avant de pousser) s'applique ici a l'identique : un steer pose avant la verification est un **detournement de l'aller-retour**, et il ne tient pas. Mesure du 2026-06-26 : 4 cycles consecutifs de steers phantom ont precede le constat que la verification (a) etait systematiquement faite **apres** la redaction.

### 2.6 Garde d'identite de lane — recit, arbitrage et pieges (2026-09-11)

> Deporte de [`.claude/rules/coordinator-discipline.md`](../../.claude/rules/coordinator-discipline.md)
> le 2026-09-13 (#15204, slimming du harnais auto-charge). **La garde n'a PAS ete deportee** : la table
> des trois mesures, l'invocation de l'organe, l'avertissement sur `exit 0` et la table de decision
> restent dans la rule, ou elles sont operatoires. Ce qui suit est le recit de l'incident et la
> justification des defauts d'arbitrage — le contexte qui explique *pourquoi* la garde a cette forme,
> pas la garde elle-meme. L'organe reel est `scripts/ci/check_coordinator_identity.py` et ses tests : ils
> portent les deux premieres mesures et **ne coutent rien au contexte**.

**Incident fondateur (2026-09-11).** Un reboot machine a tue la session coordinateur et son cron
(`CronCreate` est session-only, L740). Deux sessions CoursIA se sont retrouvees vivantes sur
`myia-ai-01` sans qu'aucun signal ne dise laquelle devait coordonner — `ListAgents` listait des **noms
de session**, pas des lanes. L'arbitrage s'est regle **par accord** au premier aller-retour : le defaut
deterministe n'a pas eu a jouer, et il ne faut pas lire cet episode comme son precedent. Ce qui a
departage est ce que la table de decision nomme desormais — une session portait le cron arme, l'autre
avait un `CronList` vide.

**Pourquoi les deux criteres de defaut sont asymetriques.** « Celle qui detient deja un cron arme »,
puis « la session demarree le plus tot » : chaque session peut rendre son `CronList` et son heure de
demarrage, donc les deux criteres sont **lisibles des deux cotes**. « Celle qui a detecte la collision
cede » ne l'est pas — une detection **simultanee** ferait ceder les deux et ne laisserait **aucun**
coordinateur, precisement ce que le defaut existe pour empecher.

**La session qui cede change d'arbre, pas seulement de cadence.** Deux sessions sur la meme lane **et
le meme clone** partagent HEAD, l'index et le stash. Le double-cron n'est qu'un probleme de cadence ;
l'arbre de travail partage est un probleme de **corruption silencieuse** — un `checkout` / `rebase` /
`stash` d'un cote pendant une lecture de l'autre ne fait rougir aucune garde
([[concurrent-sessions-share-the-working-tree]]). La session qui cede passe donc en
`git worktree add`, et pas seulement sous `/continue`.

**Ce que la garde ne discrimine pas — mesure du 2026-09-11.** `clone_ok` ne separe que des clones
*distincts*. Deux sessions lancees depuis `D:/CoursIA` rendent toutes deux `exit 0` et le role
COORDINATOR : mesure faite entre `coursia-1c` et `coursia-0f`. Ce qui tranche est **l'aller-retour de
la mesure 3**, jamais le code de sortie de l'organe — lequel le dit de lui-meme en rendant
`uniqueness_measured: false`. Il documente cet angle mort, il ne le resout pas.

**Piege 1 — deux clones partagent une lane.** Sur ai-01, `D:/CoursIA` et `D:/dev/CoursIA` rendent tous
deux `myia-ai-01:CoursIA` : la chaine de lane ne les discrimine pas, seul le chemin le fait. L'organe
porte la racine canonique et **retrograde en worker** (fail-CLOSED) une session lancee depuis le
jumeau.

**Piege 2 — `CronList` est session-locale** ([[session-local-view-read-as-global]]). Une liste vide ne
prouve rien au-dela de la session courante — surtout pas qu'aucun cron de coordination ne tourne
ailleurs sur la machine. **La recurrence est mesuree, et elle n'a pas la forme de la premiere** : le
2026-09-13, deux cadences de coordination tournaient simultanement sur `myia-ai-01`, aveugles l'une a
l'autre — un cycle 4 h arme depuis la lane `CoursIA`, un cycle 6 h arme depuis la lane
`roo-extensions`. La collision n'opposait donc pas deux sessions d'un meme workspace, mais **deux
workspaces d'une meme machine** : la chaine `machine:workspace` les distingue correctement, et
c'est la **vue** qui manquait, pas la mesure. Resolu par une cadence unique. L'ironie vaut d'etre
inscrite : #15648 est la PR qui construit la garde contre exactement cela, et l'incident s'est
reproduit sur son auteur pendant qu'elle attendait d'etre mergee.

Enchainer avec [[handover-must-disarm-outgoing-cron]] : **desarmer la cadence sortante d'abord**,
armer ensuite.

### 2.7 Registre re-parcouru des arbitrages user en attente (Regle 7)

Source : convergence des harnais roo-extensions <-> CoursIA (Epic roo-extensions#3111 candidat n°5, VERIFIE passe 3 du 2026-08-20 ; livraison roo-extensions#3677, 2026-09-15). Le raffinement de l'audit : ce n'est pas un formalisme qui manquait a CoursIA, c'est un **registre re-parcouru**.

**Preuve mesuree** (audit passe 3, VERIFIE — dashboards live 20/08 + archives 13-15/08) :

- roo-extensions : section recurree par cycle coordinateur « En attente d'arbitrage user (aucune action prise) » — ~31 % des archives dashboard en portent une mention ; un item ne peut pas disparaitre silencieusement.
- CoursIA : le coordinateur auto-arbitre d'abord (atout de debit, CONSERVE — non-but explicite de la convergence) mais la trace des demandes user en attente vivait en dette personnelle en texte libre. Verbatim ai-01 (archives 13-14/08) : « les 4 arbitrages restes en l'air (#7257, #7266, #7298, #6711) — un [ASK USER] jamais arrive pre-merge [...] c'est ma dette, pas celle des lanes ». Un [ASK USER] « jamais arrive » est precisement la panne que le format roo-ext previent.

**Le mandat user du 15/09 demandait deja la moitie du patron** — donne dans CE workspace (machine ai-01) : « je prefere que tu gardes tes questions pour la fin de session, et si jamais le cron reprend, que tu les gardes tant qu'elles sont pas repondues dans une memoire que tu dois restituer en fin de session. Ca va demander une MAJ du harnais global en coordination avec roo-extensions » (roo-extensions#3656). Cote roo-ext, la moitie registre est codifiee (registre open-questions, roo-extensions#3657) ; cette regle en est le portage CoursIA, augmentee de la moitie roo-ext historique : la **liste re-parcourue par cycle**.

#### Les 3 invariants

1. **Registre persistant** — fichier `.claude/local/arbitrations-user.md` sur ai-01 (gitignore : `.claude/local/`). Format d'entree :

   ```markdown
   ## 2026-09-15 — sign-off regle convergence candidat n°5
   - Demande : [ASK] poste cycle du 15/09 (dashboard CoursIA + DM user)
   - Bloque : merge de la PR concernee (gate pre-merge) ; 2 options A/B
   - Relances : 15/09 · 16/09
   - Sortie : TRANCHEE option B le 17/09 (reponse DM user) — archivee
   ```

2. **Re-parcours chaque cycle** — section recurree du bilan `/coordinate`, sur LES DEUX dashboards (Regle 3) :

   ```markdown
   ### En attente d'arbitrage user (aucune action prise)
   - sign-off regle X (depuis 15/09, 2 cycles) · arbitrage sauvegarde Y (depuis 13/09, 5 cycles)
   ```

   Le dashboard se re-condense ; le registre est la **source**, la section n'en est que la representation. La demande survit a la condensation parce qu'elle ne vit pas uniquement dedans.

3. **Sortie sur reponse user explicite uniquement** — jamais auto-expiree (l'age d'un item est un signal de RELANCE, pas de purge : plus il vieillit, plus le re-parcours le met sous les yeux du user), jamais retiree silencieusement. La reponse est datee et tracee dans l'entree, puis l'entree descend en fin de fichier (section archive). Rien n'est efface.

#### Frontiere exacte (non-buts)

- **L'auto-arbitrage coordinateur reste la norme** (Regle 5.3 : decider, ne pas deferer). Le registre ne couvre QUE les decisions qui EXIGENT le user : sign-offs de regles, arbitrages de politique, approbations que le mandat reserve au user, blocages budget/permissions. Tout le reste se tranche dans le cycle, comme avant.
- La Regle 2 couvre l'entrant (demandes user -> action) ; la Regle 7 couvre le sortant (escalades coord -> user). Ensemble : « aucune demande user ne pourrit > 1 cycle » **dans les deux sens**.

#### Verification apres N cycles (critere R2)

- **Chaque fin de cycle (rapide)** : comparer la section « En attente d'arbitrage user » du bilan precedent au registre — tout ecart non justifie par une reponse user tracee = violation.
- **Convergence (apres N cycles d'application)** : dans les archives dashboard, aucun item ne doit disparaitre de la section sans ligne de sortie datee dans le registre. C'est le critere de reussite de roo-extensions#3677 (checkbox 3) : a verifier et rapporter sur cette issue.





### 2.8 Déporté depuis la règle — justifications, récits mesurés et provenances (tranche #15204, 2026-10-06)

Déporté depuis `.claude/rules/coordinator-discipline.md` (tranche 2 du slimming #15204 ; sources citées = lignes du fichier avant déport, commit 70b0932df5). La règle garde chaque prescription ; ce qui suit est le détail en lecture différée.

**Mécanisme de la mesure 3 (unicité de session), anciennes lignes 32-40.** L'organe écrit `uniqueness_measured: false` dans chacun de ses verdicts. Les noms de session (`coursia-0f`) **n'encodent pas la lane**, seule une réponse du pair la qualifie. Deux sessions lancées du **même** clone rendent toutes deux `exit 0` et le rôle COORDINATOR — `clone_ok` ne sépare que des clones *distincts*. L'organe porte la racine canonique et **rétrograde en worker** (fail-CLOSED) une session lancée depuis un clone jumeau, mais il ne tranche jamais l'unicité.

**Pourquoi le perdant de l'arbitrage passe en `git worktree add`, ancienne ligne 47.** Deux sessions d'un même clone partagent HEAD, l'index et le stash, et aucune garde ne rougit sur cette corruption-là ([[concurrent-sessions-share-the-working-tree]]).

**Lisibilité des deux critères de défaut, anciennes lignes 51-52.** Les deux critères de défaut de la table de décision sont choisis pour être **lisibles des deux côtés** : chaque session peut rendre son `CronList` et son heure de démarrage.

**Mesure « champ de vision », ancienne ligne 73.** Mesure du 2026-09-12 : **71 des 76 PRs ouvertes (93 %) n'attendaient aucun geste de lane** — 26 prêtes à merger, 45 en attente de review coord.

**Incident fondateur #15828 (rouge = requête sur ma file), ancienne ligne 75.** Le 2026-09-12, ai-01 a diagnostiqué lui-même un test d'inventaire rouge (lecture du script, du test, du générateur, d'un workflow ligne à ligne) puis délégué sa correction à un sous-agent — alors que **PR #15828 portait déjà ce fix, livrée par po-2023 dès le cycle c.507 et garée dans sa propre file**, avec 174 non-lus en inbox. Le geste correct était `gh pr list` + la lecture de l'inbox, pas `Read` sur `build_inventory`.

**Provenances des mandats de l'adjoint, ancienne ligne 136.** Preflight : #13605 `issuecomment-5467391147` ; cas `ADJOINT PREFLIGHT` de `check_unaddressed_nits.py` : PR #13883 ; recalculs firsthand : DM `msg-20260904T043716-lo9ryu`.

**Limites de l'organe `check_adjoint_prevalidation.py`, ancienne ligne 146.** GitHub ne permet pas à cet organe stateless de prouver un événement ensuite supprimé ou reverté. Son format canonique est généré par `--template` (hash inclus ; `--fingerprint` reste disponible). Le login GitHub étant partagé, `lane: myia-po-2025:CoursIA-2` est une déclaration de protocole fail-closed, pas une authentification cryptographique.

**Tranche 2 — complément #21211 (2026-10-19).** Sept détails complétés en réponse à la CR myia-ai-01 du 2026-10-19 07:04Z sur la slim vague 2 #12051. Chaque détail cite la ligne cible dans la règle *après* la restauration (les anciennes lignes sont celles du commit 70b0932df5, dans le tableau ci-dessus).

**Dossier = produit consommable, ligne 45 (Regle 0, paragraphe « ai-01 delegue… »).** Un dossier `[ADJOINT PREFLIGHT]` est un **produit consommable par ai-01**, pas un compte rendu d'activite. La consequence operative est triple : (a) il nomme le head exact, les trois surfaces B.0, les gates, le delta depuis la derniere review et l'unique preuve decisive restante — rien d'autre, l'inventaire n'est pas un recap ; (b) il est exact-head, **auto-invalide par toute mutation observable** (`check_adjoint_prevalidation.py` rend `head is stale` / `discussion surfaces changed` au moindre commit) ; (c) il n'attend pas la fin du lot — **chaque tete eligible remonte des que son dossier est READY**, oldest-first. Mesure du 2026-10-09 : sur la fenetre de 4h, l'objectif est **>=20 dossiers READY** quand le plateau contient au moins 20 candidates eligibles, atteints par remontee continue et non par paquet en fin de cycle. La difference avec un compte rendu d'activite est l'usage : ai-01 consomme le dossier en quelques minutes (`--consume` immediatement avant le geste exact-head) ; un compte rendu reste a lire et **ralentit** la digestion au lieu de l'accelerer.

**Hermes et NanoClaw absorbent la premiere digestion specialisee, ligne 45 (Regle 0, meme paragraphe).** La digestion specialisee (B.0/CHANGES_REQUESTED inline, audits axe-2 SOTA, preuves Lean, sanity-checks notebook) est **premiere** dans la chaine — Hermes pour les reviews structurelles, NanoClaw pour les audits en lots. ai-01 ne refait pas cette digestion a la main : il **consomme** les verdicts (le prefixe du body `[Hermes] COMMENT_WITH_CONCERNS`, invisible a `reviews[].state`, est l'endroit ou vit la substance), puis pose la passe de merge. Refaire la lecture a la main **detruit** le travail des bots : un Hermes verdict en `state: COMMENTED` ignore laisse la queue de re-review grossir indefiniment, et l'agent qui attend la re-review est en train d'attendre **une relecture que personne ne demande**. L'adjoint complete la digestion verifiable (preflights B.0/exact-head, relectures post-fix, recalculs firsthand) ; Hermes et NanoClaw ouvrent la voie, l'adjoint la prepare, ai-01 signe.

**Routage R6 « route a l'adjoint, l'exclut de sa file personnelle », ligne 111 (Regle 6, organe d'entree).** Quand `check_adjoint_prevalidation.py <PR>` ne rend pas 0, ai-01 **route la candidate a l'adjoint** (DM nominatif vers `myia-po-2025:CoursIA-2`), **l'exclut de sa file personnelle**, et poursuit oldest-first sur la suivante. Le geste est explicite : la candidate **n'attend pas** dans la file de ai-01 pendant que celui-ci fait autre chose — elle est assignee, et l'adjoint la prend dans sa propre cadence. La regle est fail-CLOSED : un READY autorise seulement la lecture finale minimale d'ai-01, et toute l'investigation approfondie (B.0, exact-head, surfaces) est du ressort de l'adjoint. L'organe ne lit que le SHA de la tete, les 3 surfaces B.0 et les checks — il n'ouvre **pas** un thread d'investigation, ce qui serait un defaut de regle R0.1 (« Un rouge = requete sur ma file, jamais enquete »).

**Verbatim du mandat #15069 (Regle 6, ligne 103).** Mandat user 2026-09-07, verbatim integral : *« si ton travail de coordination est sature, c'est tout a fait un travail de **verification** que tu peux deleguer a ton adjoint, mais **pas a nos plus petits workers** »*. Trois consequences de ce verbatim : (a) la verification est delegable, **la decision ne l'est pas** — `gh issue close` reste au coordinateur, le merge reste a ai-01 ; (b) la delegation vise **l'adjoint** (lane `myia-po-2025:CoursIA-2`), pas les workers po-* plus petits — un worker a qui on delegue une verification ne sait pas lire un dossier exact-head, et deleguer au worker **abaisse** la qualite de la digestion au lieu de l'elever ; (c) le depute garde la porte ouverte : un dossier qui revient BLOCKED ne reste pas dans la file de l'adjoint, il remonte a ai-01 avec la preuve. C'est ce mandat qui a cree la garde `DELIVERED_URN_LANES` dans `pick_idle_grain.py` (l'adjoint est habilite n°3, mesure du 2026-09-07). Le `#15069` est **la provenance** ; la garde est implementee par `check_adjoint_prevalidation.py --queue` (NAMING c.5 strict) et par la mention `lane: myia-po-2025:CoursIA-2` dans le body du dossier.

### 2.9 « Cron armé + production gelée » se lit comme un tour continu, pas comme une panne de cron (#14728, item 4)

**Constat mesuré (2026-09-05)** : le cron coordinateur était **armé** (`CronList` le montrait vivant, vérifié à 10:04Z) pendant une fenêtre de **6h16 sans aucun merge** — merges par heure : `00h`=13, `01h`=9, `02h`=16, `03h`=4, puis `04h`-`10h` = 0. Les déclenchements attendus de 04:13 et 08:13 ne sont pas survenus. Les workers, eux, produisaient normalement pendant toute la fenêtre : ce ne sont pas les lanes qui ralentissent, c'est la passe de merge du coordinateur.

**Cause** : `CronCreate` ne déclenche **que lorsque le REPL est idle, jamais mid-query**. La session tenait un seul tour continu depuis ~03:26Z. « Cron armé » et « merges gelés » ne sont donc **pas contradictoires — c'est la même cause**. C'est ce qui rend le défaut difficile à lire : `CronList` montre le job, le job est réellement vivant, et il ne tirera pourtant jamais tant que le tour ne se termine pas.

**Boucle auto-renforçante** : plus le backlog est gros, plus le cycle est long ; plus le cycle est long, plus de déclenchements sautent ; plus de déclenchements sautent, plus le backlog grossit.

**L'anti-diagnostic à ne pas faire** : « le cron est mort, j'en arme un second ». Cela **aggrave** la situation — double-firing silencieux, et si le second cron vit dans une autre session partageant le tag de lane, violation de la prémisse d'identité de #14323 (`check_lane_claim.py` `CLEAR` ne dit que « aucune AUTRE lane », jamais « aucun autre processus de la mienne »).

**La lecture correcte et le levier** : `CronList` armé + zéro merge sur plusieurs fenêtres de cadence = la session tient un **tour continu**. Le levier est de **borner le cycle** — passe de merge courte qui rend la main (items 1-2 de #14728, livrés : « Budget de cycle » du skill `coordinate` + dossiers `[ADJOINT PREFLIGHT]` exact-head qui persistent les verdicts de gate par SHA) — pas d'ajouter un tireur. La dépense de la cadence hors REPL (tâche planifiée en polling) a été écartée dans #14728 : un déclencheur externe qui réveille une session déjà occupée ne merge pas davantage.

## 3. Secrets via RooSync — recits et justification datee



> Deporte de `.claude/rules/secrets-roosync-policy.md` le 2026-08-21 (issue #12051, slimming vague 2),
> quand cette rule a ete fusionnee dans [`.claude/rules/secrets-hygiene.md`](../../.claude/rules/secrets-hygiene.md).
> **Historique de cette section, a ne pas confondre** : du 2026-08-21 au 2026-10-27, les prescriptions
> n'etaient PAS ici — elles vivaient toutes dans `secrets-hygiene.md`, et 3.1-3.5 n'etaient que du recit.
> Depuis la tranche 6 de #11554 (2026-10-27) elles **sont** ici (§3.6, avec leurs motifs) et la rule les
> porte en forme compacte. Un lecteur qui arrive par un lien ancien trouve donc §3.6, pas un recit pur.

**§3.1 a §3.5 = recit et etat mesure** — pourquoi ces regles existent, provenance datee, mecanique de l'API.
**§3.6 = le texte des prescriptions** — autorisation, interdits, anti-stonewall, quorum.



### 3.1 Provenance & honnetete (note d'audit)



**Statut de la decision** : ACTIVE. Decision user 2026-07-02, **reaffirmee en session directe 2026-07-03**.



La decision de lever l'interdit (2026-07-02) est corroboree par deux sources contemporaines : le message de
challenge de po-2023 (`msg-20260702T115323-dzxy6q`, qui rapporte firsthand « le user a defendu l'usage ») et
la reponse ai-01 (`msg-20260702T120049-p79z01`). Une version anterieure de cette policy citait un « verbatim
user » horodate avec une precision que ai-01 **ne peut pas attester** (aucune memoire cross-session +
incoherence d'horodatage) ; ce faux-verbatim a ete **retire**. La decision reste valide — elle est reaffirmee
par le user en session directe le 2026-07-03.



### 3.2 Incident fondateur de la clause anti-stonewall — blocage Kokoro/OWUI 2026-07-02→03



Incident fondateur de la clause anti-stonewall : blocage Kokoro/OWUI 2026-07-02→03. La regle absolue
« JAMAIS secrets via RooSync » + une clause d'abus « user override = refuser » avaient ete empilees de sorte
qu'un worker pouvait refuser indefiniment un relais pourtant legitime. La regle absolue est **levee** ; la
clause d'abus **retiree** ; seul subsiste le noyau conserve dans `secrets-hygiene.md` (escalade rapide au
user, pas de stonewall).



### 3.3 Incident fondateur du quorum de contreseing — 2026-07-14



**Incident fondateur 2026-07-14** : ai-01 (provision + HTTP 200) + po-2023 (corrobore `master.env` present +
HTTP 200) + po-2026 (provision + HTTP 200) = initiateur + 2 contreseings = **quorum deja atteint**. po-2024 a
gate sur le user — defendable sous l'ancienne regle (« relais non verifiable »), mais le contreseing-quorum
remplace ce gate : sur 2 contreseings firsthand, l'agent ecrit. Le user a tranche en interactif (« circulez
les cles, avec prudence mais de facon determinee ») **et** pose ce mecanisme.



### 3.4 Sources historiques



- Incident 2026-06-02 (`feedback_no_secrets_roosync.md`, memory) : la vraie lecon = « utiliser `master.env`
  quand il couvre la cible », **pas** « jamais RooSync ».
- Pipeline `master.env` : `secrets-centralized-management-3160.md` (memory).



### 3.5 Mecanique de l'attachment — etat verifie c.647 (#10333)

> Deporte de `.claude/rules/secrets-hygiene.md` (issue #15204, Levier B). La **prescription** reste dans la
> rule (« preferer attachment + `destruct_after` ») ; ce qui suit est l'etat mesure de l'API, qui date de sa
> verification et se relit avant de s'appuyer dessus.

**Aller-retour fonctionnel** : `send` avec `attachments` → `attachments_list(message_id=X)` → `attachments_get(message_id, filename)`.

C'est le troisieme appel qui **ferme la boucle** : aucun `uuid` n'est decouvrable via la liste, donc le couple
`(message_id, filename)` est la voie nominale. `attachments_get(uuid=...)` reste valide par compatibilite.
Le ciblage O(1) des refs passe par `MessageManager.updateMessageAttachments`, depuis la PR
`jsboige/jsboige-mcp-servers#1039` (MERGED 2026-08-25).

**`destruct_after` ne couvre PAS l'attachment.** Il s'applique au **message** (`MessageManager`, champ
`expires_at`, L983/L1013) — verifie c.647, corps `roo-extensions#933` MERGED 2026-08-25. L'attachment vit dans
`AttachmentManager`, qui herite d'un cleanup **par anciennete** (4 semaines par defaut), pas d'un TTL de
message. Consequence a ne pas inverser : poser un `destruct_after: 30m` sur un message porteur de secret ne
fait **pas** disparaitre la piece jointe en 30 minutes — c'est une reduction d'empreinte, pas une garantie
d'effacement, et c'est bien pour cela que la rule la qualifie d'hygiene recommandee et **non bloquante**.


### 3.6 Prescriptions — autorisation, interdits, anti-stonewall, quorum

Texte des prescriptions portees par `.claude/rules/secrets-hygiene.md`, section « Transmission d'un secret —
canal RooSync prive ». La rule les porte en forme **compacte** (ce qui doit rester sous les yeux d'un agent a
chaque session) ; ce qui suit porte le **developpement** — les motifs, les cas limites, et les formulations
que la compaction a resserrees. Aucune prescription n'existe ici que la rule ne porte pas, et aucune n'existe
dans la rule qui ne soit ici : les deux surfaces se lisent ensemble, elles ne divergent pas.

#### 3.6.1 Autorisation — et pourquoi RooSync prive

Transmettre un secret par **message prive RooSync** (`to: "machine:workspace"`) est **autorise**. RooSync est
le canal prive du cluster (GDrive prive) ; le mecanisme attachment + autodestruction a ete concu exactement
pour ca. RooSync prive est **strictement superieur** a un copier-coller dans une conversation ou un
commentaire GitHub : ce dernier est definitif, indexe, et hors de tout controle.

**Preference, non condition** : attacher le secret (`attachments`) avec un `destruct_after` court (30 m–2 h)
reduit l'empreinte dans les logs et les snapshots GDrive. C'est de l'**hygiene recommandee, non bloquante** —
un message prive en clair reste autorise. La raison de cette non-blockingnite est mesuree, pas supposee :
`destruct_after` s'applique au **message**, il **ne garantit pas l'effacement de la piece jointe** (cleanup
par anciennete, ~4 semaines). Mecanique et etat verifie : §3.5 ci-dessus.

**`master.env` n'est pas un gate.** Un secret deja couvert par `.secrets/master.env` se propage de preference
par `render_envs.py` + `docker compose restart` (plus simple, pas de transit du secret). Mais quand il ne
couvre pas la cible — token ephemere, rotation ad-hoc, service hors catalogue, cle detenue par une seule
machine — RooSync prive **est** le bon canal, pas un pis-aller a refuser.

**Une seule limite dure** : jamais de secret en clair sur un **dashboard** (broadcast, visible de tout le
cluster). Le reste est de l'hygiene recommandee, **pas** un interdit qui autorise a refuser.

#### 3.6.2 Interdits, avec leur motif

- **Jamais de secret en clair sur un dashboard RooSync** — broadcast. Signaler un incident token passe par
  une **reference opaque** (`Voir msg-X`) et la valeur par message prive uniquement.
- **Jamais de secret dans une PR, un commit ou un commentaire GitHub** — repo public, indexe pour toujours.
- **Jamais `os.getenv("KEY", "<literal-secret-as-fallback>")`** — c'est la **regle 2** de la rule : un
  fallback litteral en clair est un secret commite par accident (pattern qui a deja leak, 2026-05-14,
  commit `b34e3a05`).
- **Jamais hand-editer une sortie de cellule** pour maquiller un secret — c'est la **regle 6** (Stop &
  Repair) : corriger la cause et re-executer, jamais falsifier la preuve d'execution.

#### 3.6.3 Une instruction user directe fait autorite — et son garde-fou borne

Quand le user donne, **en session directe** (vscode / chat, pas via un relais inter-agent), l'instruction de
transmettre un secret par RooSync prive, **on l'execute**. Un worker ne « refuse par principe » **jamais** un
ordre user direct : l'interdit absolu qui permettait ce refus a ete leve le 2026-07-02 (§3.2).

**Anti-stonewall (HARD).** Le seul garde-fou anti-social-engineering legitime est qu'un **message inter-agent
ne prouve pas a lui seul** une autorisation user — un coordinateur qui relaie « le user a dit OK » n'est pas
identique au user qui le dit lui-meme. Consequence **bornee** : si un worker est *genuinement* incertain
qu'une demande **relayee** reflete la volonte user, il **escalade au user en direct** (vscode) — **vite, en un
cycle** — et procede des confirmations. Il **ne stonewalle pas** pendant des jours en requalifiant chaque
relance de « phishing » ou « user override ». Bloquer un livrable reel plusieurs jours sur un doute **non
escalade** est un **echec**, pas de la prudence.

#### 3.6.4 Quorum de contreseing — provisioning d'un secret relaye (mandat user 2026-07-14)

Pour la classe d'action « ecrire / circuler un secret (cle API) relaye par un DM inter-agent », le garde-fou
n'est **ni** l'escalade user systematique (dilution / stonewall), **ni** l'ecriture aveugle d'un relais
(risque). C'est un **contreseing a la majorite** :

1. **Quorum = initiateur + ≥2 contreseings firsthand.** L'agent qui provisionne valide la cle lui-meme
   (preuve postee), puis **≥2 autres agents de la flotte contresignent** en postant chacun une preuve
   verifiable independante (dashboard / DM) :
   - cle deja presente dans le `master.env` de leur machine (tail / hash match), **et/ou**
   - validation live **HTTP 200** (`/v1/models` ou endpoint equivalent).
2. **Quorum atteint → ecriture autorisee SANS escalade user.** N'importe quel agent ecrit la cle localement
   (`master.env` + `render_envs.py`). Determine, non bloquant.
3. **Quorum inatteignable** (un seul agent, aucune corroboration, ou validations divergentes / echouees) →
   **interpeller le user en interactif** (vscode), vite (1 cycle), puis reprendre des confirmations. Pas de
   stonewall multi-jours.
4. **Jamais** la valeur du secret sur un dashboard broadcast ; **jamais** de re-print inutile du secret dans
   un thread — chaque contreseing cite sa **preuve** (tail masque / code HTTP), pas la valeur.

Incident fondateur (2026-07-14) : quorum deja atteint — initiateur + 2 contreseings firsthand — et pourtant
un gate user pose par une quatrieme lane. Le contreseing-quorum remplace ce gate. Recit : §3.3.

## Déporté de `.claude/rules/secrets-hygiene.md` — amincissement #29600 (2026-11-30)

Passages sortis de la règle toujours chargée (campagne d'amincissement #29600) : récits, notes datées, tables d'état mesuré et mécanismes. La règle garde la prescription et pointe vers l'ancre correspondante ci-dessous. Aucun mot n'est réécrit.

### slim-29600-secrets-hooks

*Note #19334 sur les hooks pre-commit automatiques — ancienne ligne 26 de la règle, verbatim.*

   **Note (2026-10-05, #19334) — hooks pre-commit **automatiques** declares dans `.pre-commit-config.yaml`**. Les hooks `strip-probeaddresses-banner`, `strip-dotnet-nuget-ext`, `scrub-papermill-paths` **ne sont pas** une retouche manuelle au sens de la regle 6 : ils tournent a chaque commit, de maniere deterministe et tracee, contre des causes mesurees (leaks re-injectes a chaque re-execution par le kernel — cf descriptions des hooks dans `.pre-commit-config.yaml`). Les **trois tolerances manuelles** enumerees ci-dessus restent closes (3, pas 4) ; les hooks automatiques relevent d'une quatrieme voie, distincte par nature (deterministe, tracable, commitable). L'inventaire vit dans `.pre-commit-config.yaml` lui-meme (cf `git grep -n "id:\|repo:" .pre-commit-config.yaml`), il n'est pas recopie dans cette regle — un lecteur qui veut la liste interroge la config, pas la regle. La regle ne prejuge pas des hooks a venir : un futur hook de strip necessite sa propre revue (cf CLAUDE.md §A regle de gouvernance : ajout d'un droit d'action = sign-off user).

### slim-29600-secrets-gitleaks

*gitleaks et lecture des pins de version — ancienne ligne 28 de la règle, verbatim.*

`.gitignore` seul est insuffisant : il protege les fichiers dedies, pas les literaux inline. Le scanner CI gitleaks est installe (`.pre-commit-config.yaml` + `.github/workflows/secret-scan.yml`), mais ne couvre pas tous les patterns : la vigilance reste obligatoire (revue body/contenu PR, lecture `gh pr view --json files`, controle des `os.getenv("KEY", "...")` literal-default).

**Le numero de version ne se recopie pas d'ici — il se lit aux deux pins** (`.pre-commit-config.yaml` `rev:` et `GITLEAKS_VERSION:` du workflow, compares par le workflow lui-meme). Un scan sous un binaire different n'est pas une mesure de ce que la CI applique — il peut rendre **0 finding** la ou le bon pin en trouve des dizaines ([#10143, docs §1.7](../../docs/reference/secrets-and-coord-detail.md#17-pourquoi-le-numero-de-version-gitleaks-ne-se-recopie-pas--incident-10143-2026-08-10) — les commandes de lecture des pins y sont deportees).

### slim-29600-secrets-roosync

*Statut du canal RooSync prive (motifs, hygiene, cas d'usage) — ancienne ligne 51 de la règle, verbatim.*

**Statut** : ACTIF (decision user 2026-07-02, reaffirmee 2026-07-03). Transmettre un secret par **message prive RooSync** (`to: "machine:workspace"` ; attachment + `destruct_after` 30 m–2 h = hygiene recommandee, non bloquante) est **autorise** — RooSync prive est strictement superieur a un copier-coller en conversation ou sur GitHub, et `master.env` **n'est pas un gate** : token ephemere, rotation ad-hoc, service hors catalogue, cle detenue par une seule machine → c'est le bon canal.


## Corps de la règle, déporté le 2026-12-09 (amincissement #29600, tranche 1)

Texte intégral de `.claude/rules/secrets-hygiene.md` **tel qu’il est sur `main` après #31281** (version de référence du déport ; les titres sont abaissés d’un niveau pour s’imbriquer ici, aucun mot n’est réécrit).
### Secrets hygiene — content-based, pas path-based

S'applique a **tous les agents** ecrivant du code dans le repo. Detail (incident, regex, postmortem) : [secrets-and-coord-detail.md §1](../../docs/reference/secrets-and-coord-detail.md#1-secrets-hygiene--content-based-pas-path-based).

#### Regles HARD

1. **Secrets uniquement dans des fichiers gitignored** (`.env`, `.secrets/<name>`).
2. **Jamais de literaux inline** dans `.py`/`.ipynb`/`.cs`/`.json`/`.yml`/`.md` : `API_KEY = "sk-..."`, `TOKEN = "ghp_..."`, `KEY = "AIza..."` ; **`os.getenv("KEY", "<literal>")`** (pattern qui a deja leak, 2026-05-14, commit `b34e3a05`) ; URLs `https://user:password@host/...` ; tokens en commentaire, meme en exemple.
3. **Forme correcte** : `os.getenv("KEY")` sans default, `raise ValueError(...)` si manquant.
4. **Pas de push direct sur `main`** ([git-workflow.md](../../.claude/rules/git-workflow.md)).
5. **Leak detecte** : jamais `git revert` (l'historique garde le secret) — **rotation immediate** chez le provider, branche propre par cherry-pick, postmortem de l'agent responsable.
6. **Ne jamais hand-editer une SORTIE de cellule committee — corriger la cause et RE-EXECUTER** (mandat user 2026-06-22). Scrubber ou maquiller un `outputs` falsifie la preuve d'execution et le materiel resaute a la prochaine execution. Fix hors perimetre : **tracker par issue**, ne pas scrubber en attendant. Trier la cause — **(A) env/cwd** : re-exec dans un cwd normalise (`papermill --cwd`) ou imprimer le `basename` ; **(B) outil manquant / cellule cassee** : installer l'outil puis re-exec (RECOVERABLE-LOCAL, [sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) §F/§H) ; **(C) source-leak** : corriger la source puis re-exec — jamais `key[:N]`, jamais le chemin absolu.

   **Trois normalisations manuelles tolerees, et trois seulement** : `metadata.papermill.input/output_path` au `basename` (metadata, pas une sortie) ; quantbooks QC (non executables via MCP) ; `probeAddresses` banner strip apres re-exec .NET — `python scripts/notebook_tools/environnement/strip_probe_banner.py --apply <path>`, systematiquement avant commit. **Bot-review** : hand-edit d'une sortie hors ces trois cas = `CHANGES_REQUESTED`, et `APPROVED` dessus = complaisance ([pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md) §H). Exemples et incidents : [§1.6](../../docs/reference/secrets-and-coord-detail.md#16-stop--repair--jamais-hand-editer-une-sortie-de-cellule-regle-6-mandat-user-2026-06-22).

   **Hooks pre-commit** (`.pre-commit-config.yaml`, #19334) : deterministes et traces, ce ne sont pas des retouches manuelles ; un futur hook de strip demande sa propre revue et le sign-off user (CLAUDE.md §A).

`.gitignore` seul est insuffisant et gitleaks (pre-commit + `secret-scan.yml`) ne couvre pas tous les patterns : la **revue du contenu PR** reste obligatoire. Version aux deux pins : [detail](../../docs/reference/secrets-and-coord-detail.md#slim-29600-secrets-gitleaks).

#### Centralisation — `.secrets/master.env` (source unique)

Secrets **partages** (HF, OpenAI, Anthropic, Civitai, tokens ComfyUI) → `.secrets/master.env` (gitignored) ; [`render_envs.py`](../../scripts/secrets/render_envs.py) propage vers chaque `.env` consommateur, la config service restant chez lui. **Rotater** = `master.env` + `render_envs.py` + `docker compose restart` — le restart est **obligatoire** (ComfyUI-Login ne regenere son hash qu'au demarrage ; l'omettre fabrique un faux « cle perdue »). **Drift** = `render_envs.py --check` (exit 1 si un `.env` differe). Les mots de passe **par instance** ne sont pas centralises. Detail : [secrets-management.md](../../docs/genai/secrets-management.md).

#### Trousseau partage `MyIA-Keys` (sign-off user 2026-09-24)

[`scripts/secrets/agent_keyring.py`](../../scripts/secrets/agent_keyring.py) — passphrase par machine (`bootstrap`, DPAPI), preuve cross-machine par empreinte publiee (`doctor`). **Empreinte differente de la reference du dashboard `global` = ne rien ecrire dans le coffre**, et le signaler. **Ne jamais recopier la passphrase sur un chemin partage** : le PDF d'urgence est un rattrapage, pas un stockage. Detail : [shared-keyring-myia-keys.md](../../docs/reference/shared-keyring-myia-keys.md).

#### Transmission d'un secret — canal RooSync prive

**Autorise** (decision user 2026-07-02, reaffirmee 2026-07-03) par **message prive** (`to: "machine:workspace"`) ; `master.env` n'est pas un gate. **Limite dure** : jamais de secret en clair sur un **dashboard** (reference opaque + valeur en DM) ; PR, commit et commentaire GitHub restent interdits.

**Une instruction user directe fait autorite** (session directe, pas un relais) — un worker ne refuse pas par principe. **Anti-stonewall (HARD)** : un relais ne prouve pas a lui seul une autorisation ; le doute se traite par **escalade user en direct, en un cycle** — bloquer des jours sur un doute non escalade est un echec.

**Quorum** (mandat user 2026-07-14) : **initiateur + ≥2 contreseings firsthand** (cle dans leur `master.env` et/ou HTTP 200), chacun citant sa **preuve**, jamais la valeur. Atteint → ecriture autorisee sans escalade ; inatteignable → **user en interactif (1 cycle)**. Detail : [§3.6](../../docs/reference/secrets-and-coord-detail.md#36-prescriptions--autorisation-interdits-anti-stonewall-quorum).

#### Voir aussi

[git-workflow.md](../../.claude/rules/git-workflow.md) · [env-python-reparation.md](../../docs/reference/env-python-reparation.md) (regle F) · [secrets-and-coord-detail.md](../../docs/reference/secrets-and-coord-detail.md) (incidents, triage A/B/C, recits RooSync)
