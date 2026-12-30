# Claude Code Extension Points

> REFERENCE — vivante — dernière révision 2026-12-29

## Agents (`.claude/agents/`)

Agents are auto-discovered by Claude Code. Each has YAML frontmatter with model, tools, memory, and skills configuration. **The roster below lists 9 representative agents** — the **full roster (21 agents)** with descriptions, mapping Epic → specialist, et mapping side-track est dans [subagents-reference.md](subagents-reference.md) (la source de vérité).

| Agent | Model | Purpose |
|-------|-------|---------|
| notebook-iterative-builder | inherit | Orchestrate build/improve/fix cycles |
| notebook-executor | sonnet | Execute notebooks via MCP |
| notebook-validator | sonnet | Validate all quality aspects |
| notebook-enricher | sonnet | Add pedagogical content |
| notebook-cleaner | sonnet | Fix markdown structure |
| notebook-designer | inherit | Create new notebooks |
| notebook-cell-iterator | sonnet | Fix specific cells iteratively |
| readme-updater | haiku | Update README files |
| readme-hierarchy-auditor | haiku | Audit README hierarchy |

## Skills (`.claude/skills/`)

| Skill | Type | Description |
|-------|------|-------------|
| notebook-helpers | Reference (auto) | Script reference for notebook manipulation |
| mcp-jupyter | Reference (auto) | MCP Jupyter tools and patterns |
| notebook-patterns | Reference (auto) | Enrichment patterns (GameTheory model) |
| verify-notebooks | User (`/command`) | Verify and test notebooks |
| enrich-notebooks | User (`/command`) | Enrich with pedagogical content |
| cleanup-notebooks | User (`/command`) | Clean markdown structure |
| build-notebook | User (`/command`) | Create/improve/fix notebooks |
| execute-notebook | User (`/command`) | Execute via MCP |
| validate-genai | User (`/command`) | Validate GenAI stack |

### Slash commands utiles

```
/verify-notebooks [target] [--quick] [--fix]      # Verify and test notebooks
/enrich-notebooks [target] [--execute] [--strict]  # Add pedagogical content
/cleanup-notebooks [target] [--dry-run]             # Clean markdown structure
/build-notebook <action> <path> [--quality=90]      # Create/improve/fix notebooks
/execute-notebook <path> [--batch] [--save]         # Execute via MCP
/validate-genai [target] [--local]                  # Validate GenAI stack
```

## Rules (`.claude/rules/`)

**Auto-chargées à chaque session, sauf celles portant un frontmatter `paths:`** (voir [CLAUDE.md §Règles modulaires](../../CLAUDE.md)) — leur contenu est déjà en contexte pour un agent en cours de travail. Cet inventaire sert à qui lit le dépôt sans session active, ou cherche quelle règle porte quel sujet.

**Troisième mode, depuis #29600 : le pointeur.** Une règle dont le corps ne sert qu'à un rôle garde un fichier court dans `.claude/rules/` — le pointeur, auto-chargé, qui dit quand charger le corps — et son corps vit dans un skill `.claude/skills/<nom>/SKILL.md`, chargé par ce rôle. Le pointeur garde le nom de fichier dans l'inventaire ci-dessous, donc les liens vers l'ancienne règle continuent de résoudre. Depuis la tranche 5b (2026-12-15), deux règles de review suivent ce mode en fichiers frères : `student-pr-reviews` et `feedback_comment_action_link` gardent un pointeur auto-chargé, leur corps vit dans [`.claude/skills/pr-review/`](../../.claude/skills/pr-review/SKILL.md), chargé par le reviewer avec le skill `/pr-review` ; dans le même geste, `organ-first-implementation` devient path-gatée (`MyIA.AI.Notebooks/**`) et entre dans la famille Notebooks du tableau ci-dessous.

**Quatrième mode, depuis le 29/12 : le chargement à la demande.** Les huit règles de rôle (`proactive-coordination`, `variation-protocol`, `pr-review-discipline`, `coordinator-discipline`, `feedback_comment_action_link`, `student-pr-reviews`, `harness-hygiene`, `model-delegation`) portent un frontmatter `paths:` et sortent donc de la couche toujours chargée, sur le sign-off du mainteneur du 29/12 (campagne #29600). Aucune prescription n'est supprimée ni adoucie : six corps vivent déjà dans un skill, deux descendent dans `docs/reference/` ; le nom, le précis et le déclencheur restent au `CLAUDE.md`.

Cet inventaire est **gardé** par `scripts/ci/check_rule_inventory.py` : toute règle présente sur disque doit figurer dans la table ci-dessous, toute règle path-gatée doit être annoncée dans le bloc « Règles modulaires » du `CLAUDE.md`, et aucune entrée ne doit pointer vers une règle absente du disque.

| Règle | Ce qu'elle porte |
|---|---|
| `git-workflow` | branches, messages de commit, périmètre force-push, scan de branche orpheline |
| `pr-review-discipline` | **pointeur** : corps dans le skill `/pr-review` — critères CHANGES_REQUESTED §A-I (composites, Lean, ML multi-seed, notebooks, docs, audit, QC, SOTA, organe neuf), verdict et marqueurs, lecture des checks à la source ; fichiers frères du skill depuis la tranche 5b : `student-pr-reviews`, `feedback_comment_action_link` — **chargée à la demande depuis le 29/12** (campagne #29600) |
| `anti-regression` | patterns red-flag, protocole avant suppression de preuve/implémentation |
| `notebook-conventions` | structure, exécution kernel, C.1-C.5 |
| `exercise-example-labeling` | classification par contenu, fin du flip-flop exercice/exemple |
| `code-style` | PEP 8, .NET 9, pas d'emojis |
| `lean-i18n` | docstrings FR + siblings EN `*_en.lean`, checker `check_i18n_siblings.py` (gatée `**/*.lean`) |
| `genai-config` | services, env, scripts, architecture GenAI |
| `wsl-kernels` | kernels WSL (`GameTheory/**`, `Lean/**`) |
| `student-pr-reviews` | **pointeur** (tranche 5b) : corps dans le fichier frère [`student-pr-reviews.md`](../../.claude/skills/pr-review/student-pr-reviews.md) du skill `/pr-review` — anti-fuite soutenance (gardée dans le pointeur), review bienveillante — **chargée à la demande depuis le 29/12** (campagne #29600) |
| `public-contribution-triage` | accueil, triage et escalade des issues/PRs publiques |
| `lean-merge-discipline` | gates de merge propres au Lean |
| `lean-lakes-doctrine` | lakes Lean : le site suit le consommateur, partage par jonction Mathlib et CI (gatée `**/*.lean`) |
| `secrets-hygiene` | content-based, Stop & Repair, canal RooSync privé + quorum (fusion de `secrets-roosync-policy`, #12051) |
| `audit-reassessment` · `audit-cross-source-distillation` | protocole 4 étapes, sortie = dashboard/issue jamais un fichier |
| `verify-before-claiming` | G.1, firsthand avant tout claim |
| `coordinator-discipline` | R1-R7 ai-01 (merge actif, no languishing, lanes indépendantes, jamais sanctionner l'idle, steer qui atteint, adjoint, registre re-parcouru des arbitrages user) — **chargée à la demande depuis le 29/12** (campagne #29600), corps dans le skill `/coordinate` |
| `proactive-coordination` | **pointeur** : corps dans le skill `/proactive-coordination` — plancher multi-grain, pool global et tapis, variété, never-idle, leçons L721/L740/L898/L1356 — **chargée à la demande depuis le 29/12** (campagne #29600) |
| `user-blocker-signaling` | anti-dilution des bloqueurs user |
| `harness-hygiene` | 3 tiers harnais / docs / dashboard — **chargée à la demande depuis le 29/12** (campagne #29600), corps descendu dans [harness-rules-detail.md](harness-rules-detail.md#harness-hygiene) |
| `bibliography-hygiene` | publications utilisées archivées sur le GDrive canonique, jamais dans Git |
| `catalog-pr-hygiene` | le catalogue appartient à l'automatisation |
| `model-delegation` | modèle explicite obligatoire, routage vision — **chargée à la demande depuis le 29/12** (campagne #29600), corps descendu dans [subagent-launch-detail.md](subagent-launch-detail.md#précis-toujours-chargé-hard) |
| `three-exercises-per-notebook` | richesse pédagogique |
| `sota-not-workaround` | 5 verdicts, checklist 6 axes INTRINSIC, Prong B |
| `readme-french-first` | français d'abord, anglais préservé en `.en.md` |
| `variation-protocol` | **pointeur** : corps dans le skill `/variation-protocol` — tag `Grain:` (format gardé dans le pointeur), litmus TIER, énumération GENRE, gates G-VAR-1/2/3, merge-gate coordinateur — **chargée à la demande depuis le 29/12** (campagne #29600) |
| `lane-claim-protocol` | claim = commentaire d'issue, `paths:`, anti-collision cross-lane |
| `cell-interpretation-ordering` | ancrage sémantique des cellules d'interprétation |
| `consecutive-code-cells` | cellules de code consécutives : markdown intermédiaire ou fusion (advisory) |
| `notebook-accretion-numbering` | renumérotation / reclassement (`renum()` / `reclass()`) : le canonique est ce qui n'a pas de lettre |
| `codeql-suppressions-inertes` | un commentaire `# codeql[rule-id]` est inerte sur ce dépôt (default setup) |
| `results-artifact-policy` | artefacts de `scripts/results/` : barre de 512 000 octets par artefact nouveau, série complète hors dépôt |
| `gh-posting-hygiene` | jamais `-f body=@fichier` (chaîne littérale) : `--input` / `--body-file`, garde post-POST (longueur + piège payload JSON) |
| `feedback_comment_action_link` | **pointeur** (tranche 5b) : corps dans le fichier frère [`feedback_comment_action_link.md`](../../.claude/skills/pr-review/feedback_comment_action_link.md) du skill `/pr-review` — tout commentaire de diagnostic infra sur une PR porte une action concrète dans le même cycle, sinon reste sur le dashboard — **chargée à la demande depuis le 29/12** (campagne #29600) |
| `organ-first-implementation` | nommer l'organe natif d'une autre série avant de réimplémenter (5 questions dans le body) (gatée `MyIA.AI.Notebooks/**` depuis la tranche 5b) |
| `submodule-maintenance` | les cinq sous-modules : mesure de dérive du gitlink, états de gate, droits `gh`, ordre du bump |

### Ce que porte chaque famille de règles path-gatées

Table déportée de `CLAUDE.md` §Règles modulaires (tranche #11554, verdict de phase 2 du 2026-10-27) : le harnais garde la prescription condensée, la ventilation par domaine et la liste des règles de chaque famille vivent ici. Colonne de droite : ce qu'un lecteur doit savoir **sans** avoir chargé la règle.

| Domaine | Règles path-gatées | Ce qu'un lecteur doit savoir sans les avoir chargées |
|---|---|---|
| Notebooks | `notebook-conventions` · `cell-interpretation-ordering` · `exercise-example-labeling` · `three-exercises-per-notebook` · `consecutive-code-cells` · `audit-cross-source-distillation` · `notebook-accretion-numbering` · `organ-first-implementation` | C.1/C.2/C.3 sont précisés au `CLAUDE.md` §C. Un notebook **ne se renomme pas sans un argument pédagogique écrit** (`notebook-accretion-numbering`) ; un finding d'audit automatisé **se re-vérifie avant tout fix** (`audit-reassessment`, ~60 % de faux positifs) ; la **sortie** d'un audit va au dashboard, jamais dans l'arbre (`audit-cross-source-distillation`, déjà porté par §A) ; avant d'implémenter une opération qu'une autre série pourrait posséder, **nommer l'organe natif** — les 5 questions de [`organ-first-implementation.md`](../../.claude/rules/organ-first-implementation.md) dans le body de la PR, sinon `CHANGES_REQUESTED` (organe : `scripts/audit/detect_organ_duplication.py`). |
| Catalogue & README | `catalog-pr-hygiene` · `readme-french-first` | **Le catalogue appartient à l'automatisation** : `COURSE_CATALOG.generated.*` et les blocs `CATALOG-STATUS` ne se régénèrent JAMAIS à la main sur une branche feature — laisser byte-identique à `main`. Toute prose de doc **ajoutée ou réécrite** est en français, même dans un fichier anglais. |
| Artefacts de résultats | `results-artifact-policy` | **Nouveau fichier de `scripts/results/` > 512 Ko = bloqué par CI** (#15890) : committer l'agrégé falsifiable (biais signés, p-values DM, preuves de folds), les séries complètes vont hors dépôt (GDrive) avec le chemin cité dans le body. Artefacts déjà sur main : grandfathered, aucune réécriture d'historique. |
| GenAI | `genai-config` | — |
| Lean / GameTheory | `wsl-kernels` · `lean-merge-discipline` · `lean-i18n` · `lean-lakes-doctrine` | Docstrings FR par défaut, traduction en jumeau `_en` (paire `Foo`/`Foo_en`, byte-identité hors commentaires) — détail : [`lean-i18n.md`](../../.claude/rules/lean-i18n.md). Pour les lakes, le site suit le consommateur ; partage par jonction Mathlib et CI — [`lean-lakes-doctrine.md`](../../.claude/rules/lean-lakes-doctrine.md). |
| Python | `codeql-suppressions-inertes` | Un commentaire `# codeql[rule-id]` est **inerte** sur ce dépôt (CodeQL en *default setup*) : ne pas en ajouter, ne pas en déplacer. |
| Sous-modules | `submodule-maintenance` | Périmètre = les **cinq** dépôts lus dans `.gitmodules`, jamais un souvenir. Commiter DEDANS, pusher, PUIS bumper le pointeur parent. Une dérive de gitlink mesurée = PR de bump due ; les sous-modules suivis (Z3.Linq, Argumentum) reçoivent leurs bumps Dependabot tagués `Grain:` par ai-01. |
| SOTA | `sota-not-workaround` | Aucune sortie de contournement dégradée committée sans verdict écrit parmi SOTA-OK / RECOVERABLE-LOCAL / RECOVERABLE-MACHINE / RECOVERABLE-USER-HAND / INTRINSIC (ce dernier sur grille 6 axes nominative) ; moteur démontré sur un problème **non dégénéré** ; jamais maquiller une sortie — réparer la cause et ré-exécuter (registre `docs/ledgers/3801-sota-axe2.md`). |
| Anti-régression | `anti-regression` | Jamais remplacer une preuve ou une implémentation existante par `sorry`/stub sans erreur citée + trois tactiques tentées + PR dédiée ; `sorry` se comptent par `scripts/lean/count_code_sorry.py --json` (champ `distinct_code_sorry`), jamais `grep -c sorry`. Le précis de la règle reste au `CLAUDE.md` §D. |
| Code style | `code-style` | Pas d'emoji (code, fichiers générés, **messages de commit**) ; PEP 8 + type hints (Python 3.10+) ; .NET 9 ; notebooks committés avec leurs sorties. Le précis reste au `CLAUDE.md` §E. |
| Rôles et harnais (chargées à la demande depuis le 29/12) | `proactive-coordination` · `variation-protocol` · `pr-review-discipline` · `coordinator-discipline` · `feedback_comment_action_link` · `student-pr-reviews` · `harness-hygiene` · `model-delegation` | Le **corps** de ces huit règles n'est plus dans la couche toujours chargée : six vivent dans un skill, deux dans `docs/reference/` (`harness-rules-detail.md`, `subagent-launch-detail.md`). Le **nom, le précis et le déclencheur** restent au `CLAUDE.md` §Règles modulaires — c'est ce qui les garde découvrables (invariant de `scripts/ci/check_rule_inventory.py`). Déclencheurs : le skill ou le document que la règle nomme, ou un `Read` explicite de la règle. |

**Deux classes, et la distinction change ce qu'un agent a en contexte.** Les règles **path-gated** (celles qui portent un frontmatter `paths:`) ne se chargent que si la session touche les fichiers visés ; toutes les autres sont **auto-chargées** à chaque session. **La liste des path-gated ne se recopie pas ici** : elle se recalcule, et une copie en dur diverge au premier ajout/rétraction d'un frontmatter — `grep -l '^paths:' .claude/rules/*.md` est la source, pas cette phrase.

### Déporté de `.claude/rules/pr-review-discipline.md` — amincissement #29600, tranche 5b (2026-12-15)

Passages retirés du fichier auto-chargé (base `220608ed958`), recopiés verbatim avec leur numéro de ligne d'origine. Le pointeur garde la règle HARD, le renvoi au skill et l'exception ; partent la provenance de la décision de chargement et la note de fidélité du déplacement. Le texte intégral du skill avant la tranche 5b vit dans [pr-review-context.md §Levier 1](pr-review-context.md#slim-29600-review-tranche5b).

#### slim-29600-pr-review-chargement-a-la-demande

Ligne(s) 13 d'origine, verbatim :

```text
Chargement à la demande : décision de harnais de la campagne d'amincissement #29600 (mandat user du 03/12 10:07Z). Le corps déplacé est identique, hormis le préfixe relatif de ses liens (le skill est un niveau plus profond) ; seule l'injection automatique cesse.
```

## Model Selection Strategy

**Modèle explicite obligatoire** sur tout `Agent()` — un sous-agent sans `model` hérite du tier parent (opus) et annule l'économie de la délégation. Règle complète : [`.claude/rules/model-delegation.md`](../../.claude/rules/model-delegation.md).

- **`haiku`** : tâches simples (comptage, extraction format-imposé, grep/scan, vérification mécanique)
- **`sonnet`** : tâches intermédiaires (audit, recensement, diagnostic, rédaction, enrichissement, review structurelle)
- **`opus`** : **uniquement** sur justification écrite d'une ligne dans le prompt (décision architecturale cross-fichier, synthèse multi-sources contradictoires, régression profonde)

## Proactive Behaviors

- After completing notebook work, **update agent memory** with lessons learned
- After enrichment, **verify cell placement** with git diff
- Before executing GenAI notebooks, **validate the stack** with `/validate-genai`
- When encountering repeated errors, **record the pattern** in memory for future reference
- When working with notebooks, **use the helper scripts** (not ad-hoc Python)

## Déporté de CLAUDE.md — amincissement #29600 (2026-11-30)

Passages retirés du fichier auto-chargé `CLAUDE.md` (base `212c4a0ceef7`), recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde la prescription ; ce qui part ici, ce sont les récits, motifs, historiques datés et listes de détail.

### slim-29600-claude-md-session-cloud

Ligne(s) 11 d'origine, verbatim :

```text
**Cas nommé — la session cloud d'agnosticisme du mainteneur.** Ouverte par le mainteneur dans son environnement cloud, elle contribue directement à ce dépôt : elle rejoue sur un clone vierge le parcours d'un visiteur et corrige ce qui empêche le dépôt d'être agnostique de son type de visiteur. Elle reste hors flotte, avec les mêmes dispenses ; ses PRs portent une branche `claude/*` et la mention `Hors flotte` (exemption #17713), et la flotte les porte jusqu'au merge. Rôle et circulation : [agent-cloud-agnosticisme.md](docs/reference/agent-cloud-agnosticisme.md).
```

### slim-29600-claude-md-index-docs

Ligne(s) 38 d'origine, verbatim :

```text
**L'index fait foi dans [docs/README.md](docs/README.md)** — racine, `reference/`, `genai/`, `qc/`, `lean/`, `ledger`, transients : il recense et décrit chaque document, tenu à jour à chaque ajout. **La liste n'est pas recopiée ici** : une copie dérive au premier document ajouté, et c'est l'index qui la reçoit.
```

### slim-29600-claude-md-regles-modulaires

Ligne(s) 44 d'origine, verbatim :

```text
**Les règles sans frontmatter `paths:` sont auto-chargées** : leur contenu est déjà en contexte, les ré-énumérer ici le dupliquerait. **Celles qui portent un frontmatter `paths:`** ne se chargent que si la session touche les fichiers visés. Deux protocoles restent **toujours chargés** (exemptions délibérées, quel que soit le type de fichier) : `audit-reassessment`, car il s’applique à tout fix fondé sur un audit automatisé, et `bibliography-hygiene`, car les publications se récupèrent, s’utilisent et se citent depuis les carnets et les docstrings Lean — hors de tout glob.
```

### slim-29600-claude-md-secretaire

Ligne(s) 70 d'origine, verbatim :

```text
**Trois têtes de coordination** : le coordinateur `myia-ai-01:CoursIA`, le titulaire `myia-po-2025:CoursIA-2` et le secrétaire `myia-po-2028:CoursIA-3` (siège de `myia-po-2026:CoursIA-3` jusqu'au 2026-10-20), dont l'artefact est le dashboard `workspace-CoursIA-3` (« le secrétariat », « le troisième dashboard »). Rôles et circulation : [tricephale-circulation.md](docs/reference/tricephale-circulation.md).
```

### slim-29600-claude-md-tour-coordination

Ligne(s) 72 d'origine, verbatim :

```text
**Tour de coordination type** : (1) **drainer l'inbox RooSync** (`status:"unread", deep:true` — sans `deep`, le compte de non-lus peut être un faux zéro) — elle porte souvent le **DM nominatif qui change la priorité du cycle** ; (2) **énumérer** les dashboards (`roosync_dashboard(action:"list")`) puis lire en `section:"all"` **chaque clé pertinente**, en entier (`Read` sur le fichier persisté si tronqué) — jamais une liste apprise par cœur, qui serait **structurellement aveugle** à une clé forkée (mesure fondatrice #17197 : `workspace-CoursIA (2)`, 23 messages vivants jamais lus) ; (3) heartbeat cluster ; (4) sans mission assignée : envoyer un message à ai-01, ne pas attendre passivement.
```

### slim-29600-claude-md-merge-ready

Ligne(s) 76 d'origine, verbatim :

```text
**Git** : pas de push direct sur `main`. **Force push** : interdit sur `main` (porté par `allow_force_pushes: false`), autorisé sur une branche de PR qu'une **seule** lane manipule (`--force-with-lease`, l'alternative merge d'abord) — décision user 2026-08-08. Pas de `reset --hard` sur `main` ni sur une branche partagée. Branches `feature/<sujet>` ou `fix/<sujet>`, un sujet par PR. Le coordinateur (ai-01) review et merge ; les agents ne mergent pas eux-mêmes. **Exception outillée** (mandat user 2026-09-22, resserré le 2026-09-28) : l'organe `scripts/coordination/merge_ready.py`, exécuté sous l'identité ai-01, merge sans attendre le cycle coordinateur une PR **hors harnais** (ni `.claude/`, ni `CLAUDE.md`, ni `.github/`) — `DEEP` et PRs hors flotte `claude/*` comprises depuis le 2026-10-19 (Q131) — **que le coordinateur a approuvée au préalable**, et rien d'autre — review `APPROVED` de `myia-ai-01` qui couvre le contenu de la tête (posée sur elle, ou séparée d'elle par des seuls rafraîchissements de base sans conflit) — et qui passe, à la tête exacte, B.0 rc=0, la porte de pile, les collisions d'index, les tests d'intégrité sur l'arbre fusionné avec `main` et `mergeable_state: clean`. Depuis le 2026-11-05 (mandat user), aucun dossier n'est exigé : l'organe revérifie lui-même, au moment du merge, ce qu'un dossier attestait. Il ne remplace pas la lecture du coordinateur, que porte l'approbation. Tout le reste reste au coordinateur. Cf [git-workflow.md](.claude/rules/git-workflow.md).
```

### slim-29600-claude-md-c3

Ligne(s) 108 d'origine, verbatim :

```text
**C.3 — Scope strict des re-exécutions Papermill.** Un agent ne commit QUE les notebooks dont il a modifié une cellule source (`git diff "$nb" | grep -cE '^\+\s*"source"' > 0`). Audit/inventaire : Papermill hors repo, rapport sur dashboard. Deux collisions de PR par re-exécutions parallèles en 2026-04-25 fondent cette règle.
```

### slim-29600-claude-md-modele-explicite

Ligne(s) 186 d'origine, verbatim :

```text
**Modèle explicite obligatoire** : tout `Agent()` DOIT porter un modèle explicite — `subagent_type: "swift-reader"` (lecture en volume, gratuit) sans argument `model`, sinon `model: "sonnet"` ou `"haiku"`. `"opus"` jamais sur po-* (mandat user 2026-10-10), sauf lane autorisée nommément (cf [model-delegation.md](.claude/rules/model-delegation.md) point 3).
```

