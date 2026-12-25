# Discipline de coordinateur — détail de la règle

> REFERENCE — vivante — dernière révision 2026-12-15

Détail de [`.claude/rules/coordinator-discipline.md`](../../.claude/rules/coordinator-discipline.md). La règle est chargée à chaque requête de tous les postes CoursIA alors qu'elle ne s'applique qu'au coordinateur : depuis la tranche 5a de la campagne d'amincissement #29600 elle est réduite à son titre, à qui elle s'applique et à un pointeur. Son pointeur d'origine et son index condensé sont recopiés ci-dessous **verbatim**, avec leurs numéros de ligne d'origine dans la règle (révision `220608ed958`).

Sommaire :

- [Pointeur d'origine — ce que la règle disait avant la tranche 5a](#slim-29600-coord-disc-pointeur)
- [Index des règles — numéros stables, cités par les règles sœurs](#slim-29600-coord-disc-index)
- [Voir aussi — renvois de la règle d'origine](#slim-29600-coord-disc-voir-aussi)

Le corps des règles — garde d'identité, R0 à R7 — vit dans le skill `/coordinate` : [coordinator-discipline.md (skill)](../../.claude/skills/coordinate/coordinator-discipline.md). Le coordinateur le lit en début de chaque cycle ([`.claude/skills/coordinate/SKILL.md`](../../.claude/skills/coordinate/SKILL.md), Phase 1, point 0) ; le « Voir aussi » de la règle d'origine est recopié en fin de page, liens relatifs à `.claude/rules/`. Détail complet (workflow batch merge, commandes, incidents, mapping lanes) : [secrets-and-coord-detail.md §2](secrets-and-coord-detail.md#2-coordinator-discipline-ai-01).

<a id="slim-29600-coord-disc-pointeur"></a>

### Pointeur d'origine — ce que la règle disait avant la tranche 5a

Ligne 5 d'origine, verbatim :


```text
**Corps complet déporté dans le skill `/coordinate`** : [coordinator-discipline.md (skill)](../skills/coordinate/coordinator-discipline.md) — déplacement fidèle de la tranche 1 de #11554, il ne se charge que sur la session qui exécute `/coordinate`. Detail complet (workflow batch merge, commandes, incidents, mapping lanes) : [docs/secrets-and-coord-detail.md §2](../../docs/reference/secrets-and-coord-detail.md#2-coordinator-discipline-ai-01).
```


<a id="slim-29600-coord-disc-index"></a>

### Index des règles — numéros stables, cités par les règles sœurs

Une ligne condensée par règle, avec les organes et les chemins qu'elle citait ; le corps du skill fait foi.

Lignes 7 à 17 d'origine, verbatim :


```text
## Index des règles (numéros stables, cités par les règles sœurs)
- **Garde d'identité (HARD)** — avant tout `CronCreate` et tout merge : mesurer machine/workspace/unicité (`python scripts/ci/check_coordinator_identity.py --expect coordinator` ; la 3ᵉ mesure n'est pas automatisable). Table de décision des cadences dans le corps.
- **R0 : production avant digestion (HARD)** — deux pipelines parallèles ; un rouge bloque la candidate, jamais la lane ; deux nombres (inbox `deep:true`, PRs à merger) relevés avant toute lecture de fichier ; aucun message coordinateur n'est un préalable.
- **R1 : merge actif sous `myia-ai-01`** — jamais `--delete-branch` ; H.4 pour les PRs notebook.
- **R2 : aucune demande user ne pourrit > 1 cycle** — exécuter, dispatcher, issuer ou reporter avec justification écrite.
- **R3 : coordonner CHAQUE lane indépendamment (HARD)** — lire et poster sur LES DEUX dashboards workspace, jamais de broadcast miroir.
- **R4 : jamais sanctionner une lane idle (HARD)** — deep queue + pool global ; une lane idle est un échec ai-01.
- **R5 : le steer doit ATTEINDRE (DM), être VRAI (grounder firsthand : artefact + plateau), DÉCIDER (HARD)**.
- **R6 : l'adjoint** — vérification délégable, jamais merge ni fermeture (`check_adjoint_prevalidation.py`).
- **R7 : registre re-parcouru des arbitrages user en attente (HARD)** — `.claude/local/arbitrations-user.md` ; sortie uniquement sur réponse user explicite.
```

<a id="slim-29600-coord-disc-voir-aussi"></a>

### Voir aussi — renvois de la règle d'origine

Les liens sont écrits relativement à `.claude/rules/`, répertoire de la règle d'origine (texte verbatim, non cliquable).

Lignes 19 à 25 d'origine, verbatim :


```text
## Voir aussi
- [proactive-coordination.md](proactive-coordination.md) — plancher multi-grain, backlog pickup 8 sources, queue profonde
- [git-workflow.md](git-workflow.md) — branches feature/, no force push
- [pr-review-discipline.md](pr-review-discipline.md) — Critere CHANGES_REQUESTED
- CLAUDE.md section A — ai-01 review et merge, agents ne mergent pas
- CLAUDE.md section H.4 — Merges coord JAMAIS complaisants
```
