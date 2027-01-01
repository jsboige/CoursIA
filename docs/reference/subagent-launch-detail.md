# Lancement des sous-agents — détail : mesure, refus d'isolation et plafond

> REFERENCE — vivante — dernière révision 2026-12-29

Détail durable de [`.claude/rules/model-delegation.md`](../../.claude/rules/model-delegation.md), point 8 (« Lancement ») et point 9 (« Arrière-plan et plafond »). La règle porte les prescriptions ; ce fichier porte la **mesure** (713 appels `Agent` du coordinateur ai-01, du 19 au 28/11/2026), les **constats** et le tableau **ce qui relève de la machine**.

Mandat user du 28/11/2026, verbatim : « Comme tes sous-agents fonctionnent bien et qu'on a des soucis de sous-agents sur d'autres machines, tu peux mandater un sous-agent d'évaluer comment tu t'y prends mieux que les autres, et d'en faire une prescription ? »

Analyse produite par un sous-agent d'analyse (lecture seule) de la lane `myia-ai-01:CoursIA`. Niveaux de preuve : **VÉRIFIÉE** = lu dans la source (transcript, message d'erreur, dashboard, fichier) ; **RAPPORTÉE** = écrit par une autre lane, non re-mesuré ici ; **SUPPOSÉE** = cause probable non établie.

## 1. Méthode et sources

| Source | Lecture |
|---|---|
| Transcript ai-01 (`C:\Users\<compte>\.claude\projects\d--CoursIA\2ac5b6c0-228b-4af4-bb07-c93d2876838c.jsonl`, 1 Go) | Jamais lu en entier. Extraction en flux, ligne par ligne : 713 blocs `tool_use` de nom `Agent` (après retrait de 367 doublons `api-request-blob`), joints à leur `tool_result`. |
| Mémoires ai-01 (`...\memory\`) et journal `.claude/agent-memory-local/delegation-quality.md` | Les fichiers cités au mandat, lus en entier. |
| Règles et docs | `.claude/rules/model-delegation.md`, `docs/reference/subagents-reference.md`, `docs/reference/cluster-agents.md`, frontmatter des agents de `.claude/agents/` et de `~/.claude/agents/`, `~/.claude/settings.json`. |
| RooSync | `roosync_search` (1 recherche texte, 0 résultat ; 3 sémantiques), dashboards `global`, `workspace-CoursIA`, `workspace-CoursIA-2`, `machine-myia-po-2026`, `machine-myia-po-2027`, inbox, et `scripts/diagnostic/check-degraded-escalations.py` (lecture seule). |
| Non utilisé | `gh` (le coordinateur tenait le jeton). |

Limite : `roosync_search(action:"text")` ne contient aucun contenu de message (0 résultat sur 1 595 tâches, avertissement de l'outil) ; le relevé des autres machines repose sur la recherche sémantique, les dashboards et l'organe des escalades. Ce n'est pas un recensement exhaustif.

## 2. Constat

### 2.1 Le fait central, mesuré sur ai-01

Sur 713 appels `Agent`, **aucun appel portant un paramètre `isolation` n'a abouti, et presque tous ceux qui ne le portent pas ont abouti** :

| Paramètre `isolation` | Appels | Réussites | Échecs | Signature des échecs |
|---|---|---|---|---|
| absent | 468 | 456 | 12 | 12 × « Concurrent subagent limit reached. You can run 20 subagents at once. Do not retry. » |
| `"remote"` | 154 | 0 | 154 | 133 × refus de la garde d'isolation, 13 × « Too many open files », 8 × type d'agent introuvable |
| `"worktree"` | 91 | 0 | 91 | 50 × refus de la garde, 39 × « Too many open files », 2 × « No space left on device » |

Le message de refus, verbatim (183 appels `Agent`, du 20/11 00:23:50Z au 28/11 16:36Z) :

> Refusing to use d:\CoursIA\.claude\worktrees\agent-a9a85e2224996a8a5 as an isolation worktree: git resolves its working tree to D:/CoursIA/.claude/worktrees/agent-a9a85e2224996a8a5 (a core.worktree redirect, or a checkout discovered above it), so commands run there would write outside the worktree.

Deux conséquences qui ne sont pas écrites dans les règles :

1. **`isolation: "remote"` n'est pas une parade.** Le message de refus désigne, pour 133 appels `remote`, un chemin de worktree **local** `.claude\worktrees\agent-<id>` : le client crée d'abord ce worktree, et la garde le refuse comme pour `"worktree"`. Le 25/11, 126 appels `remote` ont échoué en un seul jour : 118 refus de la garde et 8 types d'agent mal formés.
2. **Chaque refus laisse un résidu** : le worktree est créé quand même, verrouillé, avec sa branche `worktree-agent-<id>` (mémoire `agent-isolation-param-is-the-refusal.md` : 22 résidus, un checkout complet chacun).

### 2.2 Soucis documentés sur les autres machines

| machine:lane | date | Symptôme (résumé) | Cause probable | Niveau |
|---|---|---|---|---|
| myia-po-2025:CoursIA | 26/11 23:54Z à 28/11 04:50Z | « lancement de sous-agent isolé refusé » (« Could not read the repository git config to neutral… » ; « git resolves its working tree to D:/dev/CoursIA/.cla… ») ; signature D1 `D:/` versus `d:\` | Garde d'isolation du client (casse du chemin, puis config git illisible) | VÉRIFIÉE (symptôme) / SUPPOSÉE (cause) |
| myia-po-2025:CoursIA | 26/11 23:54Z | « Le lancement d'un sous-agent de validation indépendante échoue avant démarrage : Could not read the repository git con… » | Idem | VÉRIFIÉE |
| myia-po-2025:CoursIA | 28/11 15:51Z et 16:25Z | « Isolation précédemment refusée : aucune tentative de contournement ni édition » ; la lane **s'arrête** et attend le rétablissement de l'isolation | Attente d'une réparation | VÉRIFIÉE |
| myia-po-2025:claudish | 26/11 15:30Z | Création de worktree isolé pour analyse des fenêtres refusée : « impossible de lire la configuration git pour neutral… » | Idem | VÉRIFIÉE |
| myia-po-2025:roo-extensions | 27/11 22:02Z | Isolation de sous-agent : revue locale d'un correctif refusée avant lancement (« Could not read the … ») | Idem | VÉRIFIÉE |
| myia-po-2025:Maintenance (po-2025\|vllm) | 17/11 15:09Z | Lancement d'un sous-agent en isolation worktree refusé par Git avant démarrage (vérification de `.git/logs/HEAD`…) | Idem ; rangé « défaut connu de l'hôte #3345 » | RAPPORTÉE |
| myia-po-2025 (d:/dev/CoursIA, cron 30 min) | 26/08 | Trois appels `Agent` en `model: "sonnet"` et read-only ; tous échouent avant travail : refus d'isolation worktree | Modèle explicite et lecture seule ne suffisent pas : l'échec vient de l'isolation | RAPPORTÉE |
| myia-po-2025 (d:/dev/CoursIA-2) | 31/08 15:04Z | Le sous-agent read-only n'a pas démarré, worktree d'isolation interprété comme redirigé ; relance en `remote` | La relance en `remote` est la fausse parade mesurée en 2.1 | RAPPORTÉE |
| myia-po-2025 (D:\dev\CoursIA-2) | 08/09 22:52Z | `Agent(subagent_type=pr-helper, model=sonnet, run_in_background=true, isolation=worktree)` refuse immédiatement le worktree généré | Idem | RAPPORTÉE |
| myia-po-2026 (sonde, `c:/Users/<compte>/AppData/Local/Temp/…/3345-probe/repo`) | 07/09 01:33Z | « the worktree isolation was refused. Proceeding to Step 2 with remote isolation » ; refus : « Refusing to use c:\Users\<compte>\AppData\Local\Temp\…\repo\.claude\worktrees\agent-… as an isolation worktree » | Le refus frappe aussi un chemin en minuscules sur `c:` — pas propre à `D:` | RAPPORTÉE |
| myia-po-2026:CoursIA | 25/11 14:18Z | Recherche sémantique : erreur de connexion embeddings ; le refus d'isolation worktree est cité comme défaut connu distinct | Cause réseau, distincte | RAPPORTÉE |
| myia-po-2028 (c:/dev/claudish) | 21/10 17:05Z | Parole user : « Les agents sous sonnet/haiku de cette machine sont tous en timeou, je tente le tien sous Opus » | Routage du siège : alias `sonnet`/`haiku` muets | VÉRIFIÉE (citation) / SUPPOSÉE (cause) |
| myia-po-2024:roo-extensions (siège po-204) | 28/11 16:32Z | « en autonome un id natif est refusé localement (403, zéro requête sortante) ; l'ensemble armé sur ce siège ne contient que `haiku` » | Routage autonome du siège | VÉRIFIÉE |
| myia-po-2028 (d:/dev/claudish) | 15/11 04:21Z | Sonde : HTTP 403 — alias de modèle inconnu (absent du catalogue et de la table de routage, replié sur la voie native, refusée) | Alias absent du routage du hub | RAPPORTÉE |
| flotte (global) | 28/11 15:21Z | « Opus durable hors ai-01 » : défaut machine Opus sur po-2025 et po-2028 ; choix après reset non établi | Un sous-agent `opus` n'est disponible que sur ai-01 | VÉRIFIÉE |

**Ce que ce tableau ne dit pas.** Les symptômes collectés sont presque tous d'une seule classe : l'échec **au lancement**, avant tout travail. Aucun signalement documenté, sur les autres machines, de livrable de sous-agent de mauvaise qualité pour les sept derniers jours. Cela ne prouve pas l'absence : la recherche textuelle est aveugle (voir §1), et une lane qui n'a pas pu lancer d'agent n'a pas de livrable à critiquer.

### 2.3 Chronologie ai-01

| Jour | Appels | Réussites | Échecs | Cause dominante |
|---|---|---|---|---|
| 19/11 | 36 | 0 | 36 | « Too many open files » au `git worktree add` (36). Pilotage `gpt-6.2-astra` / `gpt-6.2-sol`. |
| 20/11 | 157 | 118 | 39 | 23 refus de la garde + 16 « Too many open files » ; à 01:31Z une sonde sans `isolation` passe. Pilotage `claude-opus-5-5` majoritaire. |
| 21/11 | 51 | 51 | 0 | — |
| 22/11 | 95 | 84 | 11 | 11 × « Concurrent subagent limit reached » (appels sans `isolation`). |
| 23/11 | 51 | 50 | 1 | 1 × limite concurrente. |
| 24/11 | 47 | 44 | 3 | 3 refus de la garde. |
| 25/11 | 132 | 0 | 132 | 124 refus (118 en `isolation: "remote"`, 6 en `"worktree"`), 8 types d'agent mal formés (`'swift-reader agent'`, `"swift-reader'}},{"`). Pilotage `gpt-6.2-sol` seul. |
| 26/11 | 30 | 0 | 30 | 28 refus, 2 × « No space left on device ». Pilotage `gpt-6.2-sol`. |
| 27/11 | 75 | 74 | 1 | 1 refus. Pilotage `claude-opus-5-5` majoritaire. |
| 28/11 | 37 | 33 | 4 | 4 refus sur des appels `readme-hierarchy-auditor` / `opus` en `isolation: "worktree"` à 16:34-16:35Z, réémis sans `isolation` à 16:40-16:44Z. |
| sans horodatage | 2 | 2 | 0 | — |

Deux jours blancs (25 et 26/11) coïncident avec un pilotage de secours (`gpt-6.2-sol` seul), et le retour de `claude-opus-5-5` comme pilotage majoritaire (27/11) coïncide avec le retour des réussites (74 sur 75) ; **le lien de cause n'est pas établi** : la cause directe de chaque échec reste le paramètre `isolation`. Le détail qui compte : les 8 types d'agent mal formés du 25/11 n'ont jamais démarré non plus (« Agent type 'swift-reader agent' not found »). Une prescription qui ne parle que d'`isolation` raterait cette seconde cause.

### 2.4 Ce que fait ai-01

Les pourcentages portent sur les 456 appels réussis.

- **Aucun paramètre `isolation` ; l'isolation se fait à la main** (468 appels sans `isolation`, 456 réussites). Le 28/11 à 16:34-16:35Z, 4 appels Opus refusés avec `isolation: worktree` ; à 16:40-16:44Z les 4 mêmes partent sans `isolation`, le prompt nommant le worktree (`D:/CoursIA-wt-…`) et interdisant d'écrire dans le clone principal. Évite les 245 échecs au lancement, les résidus et l'arrêt de la lane.
- **Modèle explicite à chaque appel** : 713 appels sur 713 portent `model` ; la justification Opus est écrite en tête de prompt. Évite l'héritage silencieux du modèle parent.
- **Un refus arrête tout, on ne rejoue pas l'appel à l'identique** : on relit les paramètres de l'appel, pas le prompt. Évite les boucles de 22 puis 125 refus identiques.
- **Prompt autoportant, sources nommées** : 424 prompts sur 456 (93 %) citent un chemin absolu de source.
- **Ancre de tête** : 360 prompts (79 %) citent une tête, un SHA ou `rev-parse` ; un verdict sans ancre n'est pas réfutable.
- **Format de livrable et chemin de sortie** : 356 prompts (78 %) imposent un format ; 305 (67 %) nomment le fichier de sortie.
- **Preuves exigées** : 320 prompts (70 %) exigent une preuve (`fichier:ligne`, SHA, sortie de commande).
- **Interdits explicites** : 302 prompts (66 %) portent l'interdit `gh` ; 300 (66 %) la mention « lecture seule ».
- **Un brief par vague** : 60 appels sur 456 (13 %) renvoient à un `brief.md` unique.
- **Un instrument, pas une tâche** : un script écrit et débogué une fois, exécuté par dix agents sur leur lot.
- **Aucun verdict délégué** : l'agent rend des faits ; le verdict se déduit du code retour d'un organe.
- **Tâches en arrière-plan** : `run_in_background: true` sur 469 appels sur 713 ; 100 % des appels réussis des 27 et 28/11.
- **Routage par capacité** : le rendu se délègue, le `Read` des captures reste à l'appelant.

## 3. Prescription — douze règles

« Prouvé » = appuyé sur la mesure d'ai-01 ou un incident daté ; « Pratique » = appliqué par ai-01, sans signal contraire trouvé ailleurs.

| # | Règle | Niveau |
|---|---|---|
| 1 | Ne jamais passer `isolation` à `Agent()`, ni dans l'appel, ni dans le frontmatter d'un agent : l'isolation d'un agent qui écrit s'obtient par un worktree créé à la main, hors du clone principal, chemin donné dans le prompt. | Prouvé |
| 2 | Un refus arrête la vague : relire les paramètres de l'appel, pas le prompt ; changer un paramètre ; sonder par un appel minimal ; ne relancer qu'après une réussite. | Prouvé |
| 3 | Chaque refus d'isolation laisse un worktree verrouillé : le retirer après preuve (arbre propre, tête ancêtre de `origin/main`) par `git worktree unlock`, `git worktree remove` (sans `--force`), `git branch -d`. | Prouvé |
| 4 | Tout appel porte un `model` explicite et un type d'agent qui existe ; sur ai-01, une ligne de justification en tête de prompt quand le modèle est `opus`. | Prouvé |
| 5 | Toute lecture de plus d'un lot part en arrière-plan, et la vague reste sous 20 agents à la fois. | Prouvé |
| 6 | Le prompt se suffit à lui-même : sources par chemin absolu, ancre, format du livrable, chemin du fichier de sortie, preuve attendue par affirmation. | Pratique |
| 7 | Les interdits s'écrivent dans le prompt, même pour un agent en lecture seule (« lecture seule », « aucun geste `gh` », « aucune écriture hors de `<worktree>` », « aucune exécution de carnet »). | Prouvé |
| 8 | Une vague, un brief : les règles communes vivent une fois dans `.tmp/<cycle>/brief.md`, chaque appel le cite et ne porte que son lot. | Pratique |
| 9 | On donne l'organe, pas la mesure : ce qui est mécanique est un script écrit et testé une fois ; le prompt ne décrit que le jugement que l'organe ne sait pas porter. | Prouvé |
| 10 | Aucun champ de verdict dans un livrable de sous-agent : l'agent rend des faits ; le verdict se déduit du code retour d'un organe, chez l'appelant. | Prouvé |
| 11 | L'appelant contrôle le point décisif de chaque livrable avant de s'en servir, et note qualité et angle mort dans `delegation-quality.md`. | Pratique |
| 12 | On ne délègue ni un jugement visuel, ni un merge, ni une levée de réserve, ni une fermeture d'issue : le rendu peut se déléguer, le regard reste à l'appelant. | Prouvé |

## 4. Ce qui relève de la machine, et non de la pratique

Ces écarts ne se corrigent par aucune prescription. Chacun porte son remède et qui doit l'appliquer.

| Écart | Preuve | Remède | Qui |
|---|---|---|---|
| Garde d'isolation du client : « Refusing to use … as an isolation worktree » (casse `d:\` contre `D:/`, ou « a checkout discovered above it »), et « Could not read the repository git config to neutralize ». Frappe aussi un chemin en minuscules sur `c:`. | 2.1, 2.2 | Signalé « défaut connu de l'hôte #3345 ». Tant qu'il n'est pas corrigé, la règle 1 est le seul chemin. La correction du client ou de la config git du dépôt (`core.worktree`) relève du propriétaire du harnais. | Propriétaire du harnais, sur demande de la lane. |
| « Too many open files » au `git worktree add` (52 échecs sur ai-01). | Chronologie 19-20/11 | `checkout.workers=1` ; lever la limite de descripteurs du poste. | La lane, sur son siège. |
| « No space left on device » à la création d'un worktree (2 échecs le 26/11). | Chronologie 26/11 | Pas de worktree tant que `D:` est sous le seuil ; hygiène debout. | La lane. |
| Plafond de 20 sous-agents simultanés. | Chronologie 22/11 | `CLAUDE_CODE_MAX_CONCURRENT_SUBAGENTS` (réglage du poste) ou brider la vague (règle 5). | Le user décide du réglage ; la lane bride. |
| Routage par siège : alias `sonnet`/`haiku` muets sur un siège ; un siège n'arme qu'`haiku` ; alias de modèle inconnu ; `opus` durable réservé à ai-01. | 2.2 | Décision de routage par siège. Une lane dont le siège n'arme qu'un rôle n'a pas le choix du modèle. | Lane de routage du siège et propriétaire du hub ; jamais la lane qui délègue. |
| Alias de modèles : `haiku` est annoncé comme routé vers un modèle de substitution propre au siège ; `swift-reader` est défini avec son propre `model:`, mais 106 appels lui ont passé `model: haiku` ou `sonnet`, qui écrase celui du fichier. | Mémoires du 27/10 et 29/10 ; transcript | Appeler un agent fixé par son fichier **sans** `model`, ou ne plus appeler `swift-reader` (mandat user du 2026-11-05). | La lane. |
| Version du client : le champ `version` du transcript d'ai-01 vaut 2.1.328 (433 appels) puis 2.1.330 (280) ; le binaire `claude` du PATH rapporte 2.1.283 ; po-2027 est signalée en 2.1.280/2.1.283 (Q-13). | Transcript ; `claude --version` | Aucun lien de cause établi avec un échec. À mesurer avant d'harmoniser. | Maintenance, par siège. |
| MCP absents : `jupyter-papermill` non installé sur po-2024 et po-2026 alors que `NotebookEdit` est interdit ; un seul serveur papermill par session, partagé par tous les sous-agents. | `global` 28/11 ; mémoire dédiée | Provisionner le repli (décision par workspace) ; en attendant, exécution asynchrone et `log_output: false`, jamais un `mode: "sync"` long quand plusieurs agents touchent des carnets. | Le user pour le provisionnement ; la lane pour la règle d'usage. |
| Recherche sémantique en panne sur plusieurs sièges (`embedding_unreachable`) : outils de découverte indisponibles. | `global` 28/11 ; `machine-myia-po-2026` | `roosync_search` en mode `text` en repli borné ; corriger la variable de poste. | Propriétaire de la configuration ; jamais la lane. |

## 4 bis — Production en série : le sous-agent écrit, la lane construit, exécute et livre (mesure du 2026-12-17)

**Mesure.** Lane `myia-po-2026:CoursIA`, station 3c de #32246 (jumeaux Rust de carnets Python), session du 2026-12-17 : **quatorze PR ouvertes entre 17:32Z et 22:22Z** — douze jumeaux Rust (une PR par carnet), un correctif de prose (#32711), une vague de documentation (#32724) — après une session précédente qui, de 07:03Z à 15:45Z, avait produit de la matière sur le même chantier sans en tirer une seule PR. À l'heure de cette écriture : **zéro fusionnée, zéro revue**. La mesure porte sur des livraisons ; ce que diront les reviews n'est pas établi.

Mandat user du 2026-12-17, verbatim : « Ca a bien fonctionné en tout cas, on doit pouvoir généraliser le modèle, en utilisant éventuellement des sous-agents Haiku ou sk-agent moins chers, mais la production de masse de la sorte a clairement été bien menée vu le nombre de livraisons (on verra encore les reviews, mais c'est un très bon point de départ), il faudra donc diffuser et généraliser ta méthode ».

Ce qui a changé, dans l'ordre où cela a compté :

1. **Livrer le stock au lieu d'écrire de la spec.** Les neuf premières PR sont sorties d'un stock déjà prêt : amorces evcxr exécutées et specs écrites pendant la session creuse. Une amorce exécutée sans erreur est déjà un carnet ; elle part en PR dans le même cycle, et la spec, les registres et l'attestation se construisent autour. Une PR par carnet, chaînée par `prev`, sans attendre la revue de la précédente.
2. **Le sous-agent écrit, la lane exécute.** Le sous-agent produit `cells/*.rs`, `spec.py`, `notes.md`, et termine son tour par un état (`PASSE DEMANDEE <N>`, `DRYRUN DEMANDE`, `PRET`). La lane construit le carnet, l'exécute sous evcxr (`scripts/notebook_tools/wsl_papermill.py execute --kernel rust`), lance le dry-run, contrôle la spec par organe, lit `notes.md`, puis livre. Cause mesurée : un sous-agent `terra` n'a pas le MCP `jupyter-papermill` et s'arrête — à raison — devant tout instrument qui écrit ou exécute un carnet. C'est la ligne « MCP absents » du §4, lue du côté du sous-agent.
3. **Une seule barrière de publication.** Un script tient toute la chaîne : construction du carnet, exécution, contrat Rust, conformité des mesures, liens de navigation, registres `twin_pairs` et de conformité, parité et attestation, push, PR. Il est reprenable sans option (machine à états, `--chain <cles>`), donc un échec au milieu ne redonne pas tout à refaire. Deux commits par PR (carnet et registres, puis attestation), puis `[DELIVERED] lane … -- PR #N -- paths:` relu après post.
4. **Écriture en parallèle, exécution en série.** Un verrou global Rust sérialise les exécutions (de 13 s à environ 125 s par page ; une page, 461 s, à cause de son témoin Lean) ; trois sous-agents en arrière-plan, une page chacun, alimentent la file. Une livraison prend 2 à 6 minutes de chaîne.
5. **Ce que la lane ne délègue pas** : le claim, l'exécution réelle, les verdicts d'organe, le marqueur `[DELIVERED]`, la réponse au coordinateur (règles 10 et 12).

**Modèles.** `terra`, puis `general-purpose` avec `model: "sonnet"` quand le relais claudish de `terra` a perdu son credential (HTTP 400, 19:4xZ). `haiku` et les presets `mini-*` de sk-agent **n'ont pas été essayés** sur cette chaîne : rien n'est mesuré à leur sujet. Le cadre des mini (extraction verbatim, étiquetage d'un champ structurel ; jamais de verdict) est fixé par le harnais global et n'a pas été levé ici.

**Ce que la mesure ne prouve pas.** Une seule lane, une seule famille de carnets, un seul jour, aucune review. Les instruments sont du scratch de la lane (`.tmp/c53/c0391/` sur un seul poste, ignoré par git : `rust_twin_page.py`, `deliver_page.py`, `build_amorce.py`, `run_amorce.py`, `check_spec.py`, `post_delivered.py`) : tant qu'ils ne sont pas rangés dans `scripts/notebook_tools/`, la méthode n'est pas reproductible d'un poste à l'autre. Les étapes qui restent, nommées : rangement des instruments, puis un essai borné à une page avec `haiku` pour mesurer qualité et coût contre `sonnet`.

## 5. Passages déplacés de `model-delegation.md`

Déplacés mot pour mot de la règle le 2026-11-28, pour qu'elle ne grossisse pas (cliquet de poids du harnais). La règle garde la prescription ; ce qui suit en est l'historique et le détail.

**`swift-reader` (point 2, suspendu par le mandat user du 2026-11-05)** : lecture en volume a critere objectif (fils de PR, dossiers, logs, recensements, verification de references). L'agent est en lecture seule, et son fichier fixe le modele local Swift (`qwen3.6-35b-a3b`, alias que claudish route vers le vLLM).

*Note du 2026-12-01 (hors citation)* : `qwen3.6-35b-a3b` n'est que le nom servi, hérité d'un ancien MoE. Le modèle derrière est Swift 1.5 (`ukisai/Swift-1.5-Qwen3.8-27b-W4A16-AWQ`), un finetune dense de Qwen3.8-27B : voir [cluster-agents.md](cluster-agents.md), § « GPU d'ai-01 ». C'etait le seul gratuit. Il portait tout le harnais dans son prompt (~100k tokens, ~50 s par tour) et Swift ne servait que **2 requetes paralleles** : au plus deux agents Swift a la fois. Si l'alias de Swift n'est pas route sur la machine, l'appel `swift-reader` echoue : retomber sur `sonnet`, et le signaler sur le dashboard de la lane.

Angle mort connu de la lecture par Swift : juge le texte, pas le code ; a pris un renvoi « a l'autre PR » pour une reponse (#21892) ; a invente l'amendement d'un critere d'acceptance (pilote de l'adjoint, 2026-10-27). Ce que l'appelant re-verifie : recouper chaque verdict a la tete (`git grep`, `git show`) avant une levee ou une fermeture.

**Origine du point 3 (mesure, 10/10)** : 6 requetes sous-agent Opus parties de po-2027 entre 10:54 et 11:08Z, toutes avec le parametre `model` explicite — l'ordre de resolution (`model` de l'appel > `model:` du fichier agent > env > modele de session) fait que la justification ecrite n'etait pas un detournement de la regle, c'etait la regle ; le user l'a retiree (« Pas du tout »). Sur ai-01, la justification ecrite reste requise ; les cas typiques (decision architecturale cross-fichier, synthese multi-sources, investigation de regression profonde) ne changent pas de threshold, seulement de siege.

**Point 5, forme longue** : le prompt se suffit a lui-meme : il nomme ses **sources par chemin absolu**, l'**ancre de tete** (tete, SHA, `rev-parse`) et le **chemin du fichier de sortie**. Pour une vague, les regles communes vivent dans un **brief unique** que chaque appel cite, et l'appel ne porte que son lot. Un agent d'audit **herite de tous les outils de la session**, y compris ceux qui ecrivent : son prompt porte la ligne « lecture seule » et l'**interdit d'execution de carnet**. Aucun champ de verdict dans un livrable de sous-agent : l'agent rend des faits (comptes, SHA, sorties) ; le verdict se deduit du code retour d'un organe, chez l'appelant.

**Point 8, forme longue** : un appel `Agent()` ne porte **jamais** le parametre `isolation` (ni `"worktree"`, ni `"remote"`, qui cree le meme worktree local et echoue pareil) : sur ce depot il est refuse avant tout travail. Un sous-agent qui ecrit recoit un worktree cree **a la main**, hors du clone principal, dont le chemin est nomme dans le prompt. Un refus au lancement **arrete la vague** : on relit les parametres de l'appel, pas le prompt, et on sonde par un appel minimal avant de relancer. Chaque refus laisse un worktree verrouille et une branche `worktree-agent-<id>` : on les retire apres preuve d'arbre propre (`git worktree unlock`, `git worktree remove` sans `--force`, `git branch -d`).

**Point 9, forme longue** : toute lecture de plus d'un lot part en arriere-plan (`run_in_background: true`). Le client limite a **20 sous-agents simultanes** : au-dela il refuse l'appel sans le mettre en file ; la vague se bride.

**Capacité vision, phrase retirée** : la formulation precedente routait « vers les lanes CoursIA-2 ou ai-01 » : c'est faux, et c'est faux d'une maniere qui coute.

## Précis toujours chargé (HARD)

*Descendu de `.claude/rules/model-delegation.md` le 29/12 (campagne d'amincissement #29600) — la règle passe en chargement à la demande et garde son nom, son précis et ce pointeur ; les neuf points ci-dessous sont **verbatim**, mot pour mot.*

1. **Modèle explicite obligatoire** : `model` dans l'appel, ou `model:` dans le fichier d'agent appelé. Sans l'un ni l'autre, le sous-agent hérite du parent et l'économie de la délégation disparaît.
2. **`sonnet` par défaut, `haiku` pour le volume** (comptage, extraction format-imposé, scan, vérification mécanique). `swift-reader` est **suspendu**. `opus`/`fable` **interdits sur po-***, même justifiés : une tâche qui semblerait l'exiger remonte à ai-01, sauf sur ai-01 et les lanes autorisées nommément par le user (à ce jour `myia-po-2024:CoursIA-3`), sur justification écrite d'une ligne dans le prompt.
3. **`subagent_type` = nom d'agent déclaré** ; une valeur mal formée échoue avant tout travail.
4. **Déléguer le read-heavy borné, garder la décision** : labels, verdicts, merges, closes, cross-check G.1 restent chez l'appelant.
5. **Livrable structuré + preuve citée** (`file:line`, sha, sortie de commande), jamais de prose libre, jamais de champ « verdict » : l'agent rend des faits.
6. **Local-git-only** quand l'appelant tient une fenêtre `gh auth` (pas de `gh` côté sous-agent).
7. **Jamais de paramètre `isolation`** (ni `worktree`, ni `remote`) : refusé sur ce dépôt ; un sous-agent qui écrit reçoit un worktree créé à la main.
8. **En arrière-plan, au plus 20 sous-agents simultanés** (au-delà, le client refuse l'appel) ; journal de qualité de délégation après chaque vague (`.claude/agent-memory-local/delegation-quality.md`, gitignore).
9. **Vision** : le QA d'un rendu visuel se confie à un agent qui voit — jamais un `test -f` ni un `Read` textuel présenté comme un rendu vérifié. La capacité appartient au **modèle**, pas à la machine : un agent qui ne voit pas le dit et passe la main. `sk-agent` est au mieux un complément, jamais la preuve qui remplace un regard. Le défaut à attraper : figure réduite à des blocs plats / image blanche / placeholder / rendu cassé **alors que le vrai outil était invocable** → régénérer, jamais consacrer. Table de capacité par modèle, mécanisme concret et incident fondateur : [subagent-launch-detail.md §vision](../../docs/reference/subagent-launch-detail.md#slim-29600-vision-tranche4b) et [cluster-agents.md](../../docs/reference/cluster-agents.md).

## Voir aussi

- [`.claude/rules/model-delegation.md`](../../.claude/rules/model-delegation.md) — la règle : modèle explicite, prompt autoportant, lancement (point 8), arrière-plan et plafond (point 9)
- [subagents-reference.md](subagents-reference.md) — roster des agents et pattern d'usage async
- [cluster-agents.md](cluster-agents.md) — mapping `model` → moteur par machine, capacité vision

## Déporté de `.claude/rules/model-delegation.md` — amincissement #29600 (2026-11-30)

Passages sortis de la règle toujours chargée (campagne d'amincissement #29600) : récits, notes datées, tables d'état mesuré et mécanismes. La règle garde la prescription et pointe vers l'ancre correspondante ci-dessous. Aucun mot n'est réécrit.

### slim-29600-delegation-sources

*En-tête : mandats sources et verbatims — ancienne ligne 3 de la règle, verbatim.*

S'applique a **tout agent qui delegue du travail a un sous-agent** (`Agent()` tool), quel que soit le role (coordinateur ai-01 ou worker po-*). Source : mandat user 2026-06-09 (« tout sous-agent doit avoir un modele explicite, sonnet ou haiku typiquement, et uniquement Opus dans des cas exceptionnels qui le justifient »), consolide avec le mandat 2026-06-07 sur la delegation read-heavy, **resserre le 2026-10-10 (« Pas du tout ») : sur les postes po-*, plus aucun cas exceptionnel** (cf point 3). Les angles morts observes par classe de tache sont synthetises ci-dessous (section « Angles morts connus »).

### slim-29600-angles-morts

*Table des angles morts par classe de tâche déléguée — ancienne ligne 30 de la règle, verbatim.*

## Angles morts connus (re-verifier soi-meme)

| Classe de tache deleguee | Angle mort | Ce que l'appelant re-verifie |
|--------------------------|-----------|------------------------------|
| Triage / framing de PR | Lentilles-incident projet (poison-catalogue, scope-vs-titre, WIP-acceptable) | Appliquer les lentilles soi-meme sur le verdict |
| Recensement / comptage | Nombres approximes a l'oeil (lignes, fichiers) | Re-`wc -l` / re-grep les chiffres pivots |
| Audit d'issues / deconfliction | Regressions de sequence fines, faux-positifs residuels | Self-verify la sequence + les FP |
| Labeling exercice/exemple | Ne tranche pas le contenu (et NE DOIT PAS) | Lire la cellule, juger par CONTENU (cf [exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md)) |

**Comportement attendu du sous-agent (bon signe)** : deferer explicitement les jugements hors de sa portee (« the coordinator should assess ») plutot qu'halluciner un verdict. Un sous-agent qui defere sur un blind-spot connu est plus fiable, pas moins.

### slim-29600-vision-modeles

*Capacité vision par modèle (état mesuré) et proxy d'ai-01 — ancienne ligne 45 de la règle, verbatim.*

**La capacite appartient au MODELE, pas a la machine (correction user 2026-09-18).** Une lane n'est pas un materiel, c'est un modele qui l'anime — et ce modele change. En l'etat mesure :

| Modele animant la lane | Vision |
|---|---|
| GLM (sous Sonnet/CoursIA) | **non** |
| MiniMax (notamment CoursIA-2) | oui |
| Sonnet, y compris les **failovers** | oui |
| les autres du parc | oui |

**Sous-agent lance depuis ai-01 : le proxy peut retirer les images.** Un sous-agent `sonnet` de la session d'ai-01 ne recoit pas les captures (06/10). Le **rendu se delegue** ; le `Read` des captures reste a l'appelant.

### slim-29600-sk-agent

*Routage par capacité et sk-agent en vision indirecte — ancienne ligne 58 de la règle, verbatim.*

Routage **capability-driven**, pas token-driven : c'est « meilleur outil pour la tache », pas un fallback degrade.

**`sk-agent` comme vision indirecte : possible, mais on s'y est deja brule.** Ce n'est pas une voie de contournement pour une lane sans vision — au mieux un complement, jamais la preuve qui remplace un regard. Avant de s'en servir, verifier ce qu'il rend reellement sur l'artefact vise ; un verdict de vision indirecte non corrobore ne vaut pas validation.

### slim-29600-vision-tranche4b

Déporté de `.claude/rules/model-delegation.md` — amincissement #29600, tranche 4b (2026-12-09). Aucune prescription déplacée : les règles restent dans le fichier de règle, seuls les motifs et les renvois descendent ici.

**La capacité appartient au MODELE, pas à la machine (correction user 2026-09-18).** Une lane est animée par un modèle, qui change. Sous-agent lancé depuis ai-01 : le proxy peut retirer les images, donc le **rendu se délègue** et le `Read` des captures reste à l'appelant. Table de capacité mesurée par modèle : §slim-29600-vision-modeles.

Conséquence opérationnelle : **c'est à l'agent de juger s'il peut prendre le grain**, sur ce dont il dispose à cet instant. Ni une table de routage par machine, ni un coordinateur distant ne le savent mieux que lui — et une table par machine se périme silencieusement au premier changement de modèle. Un agent qui ne voit pas **le dit et passe la main** ; il ne valide pas text-only, et il n'est pas fautif de rendre le grain.

**`sk-agent` en vision indirecte** : au mieux un complément, jamais la preuve qui remplace un regard ; vérifier d'abord ce qu'il rend sur l'artefact visé (§slim-29600-sk-agent).

Mapping `model` → moteur par machine, mécanisme concret (`Read` d'image / screenshot Playwright), couplage sweep-MiniMax ↔ jugement-ai-01, incident fondateur : [cluster-agents.md](cluster-agents.md).

Compléments verbatim, déportés par la tranche 1 : ces trois paragraphes vivaient dans la règle et n'avaient pas été repris par le déport de la tranche 4b.

Toute tache dont la valeur depend du **rendu visuel** (galeries de figures README, plots de notebook, sorties d'images GenAI, layout de slides, diagrammes) voit son **QA visuel** confie a un agent **qui voit**. **Jamais** valide text-only : un `test -f` confirme l'**existence**, PAS le **rendu**.

**`sk-agent` en vision indirecte** : au mieux un complement, jamais la preuve qui remplace un regard ; verifier d'abord ce qu'il rend sur l'artefact vise ([detail](../../docs/reference/subagent-launch-detail.md#slim-29600-sk-agent)).

Le defaut a attraper (cf [sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) Prong A) : figure reduite a des blocs plats / image blanche / placeholder / render casse **alors que le vrai outil etait invocable** → RECOVERABLE-MACHINE ou -LOCAL, **regenerer**, jamais consacrer.

## Corps de la règle, déporté le 2026-12-09 (amincissement #29600, tranche 1)

Texte intégral de `.claude/rules/model-delegation.md` tel qu'il était injecté à chaque session avant ce déport. La règle ne garde que ses prescriptions HARD et un pointeur vers cette section. Exception déclarée : la section *Capacité vision*, déportée le même jour par la tranche 4b, n'est pas répétée ici et reste à son emplacement (`slim-29600-vision-tranche4b`).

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

Corps verbatim déporté le même jour par la **tranche 4b** : voir [slim-29600-vision-tranche4b](#slim-29600-vision-tranche4b) ci-dessus. La règle en garde la prescription, en une puce.

## Voir aussi

- [coordinator-discipline.md](../../.claude/rules/coordinator-discipline.md) — ai-01 merge actif, no-languishing
- [proactive-coordination.md](../../.claude/rules/proactive-coordination.md) — side-tracks via sous-agents specialistes async
- [verify-before-claiming.md](../../.claude/rules/verify-before-claiming.md) — cross-check G.1, ne pas propager un claim non verifie
- [exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md) — labeling par contenu (jugement non delegable)
- [subagent-launch-detail.md](../../docs/reference/subagent-launch-detail.md) — lancement : mesure, prescription, residus, passages deplaces (§5)
