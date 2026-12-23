# Reviews PR etudiantes — detail

> REFERENCE — vivante — dernière révision 2026-12-23

Detail de [.claude/rules/student-pr-reviews.md](../../.claude/rules/student-pr-reviews.md). Voir aussi [exercise-example-labeling.md](../../.claude/rules/exercise-example-labeling.md), [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md).

## Incident fondateur (2026-05-17)

Veille soutenance EPITA-PrCon (18 mai matin). 6 reviews detaillees postees sur PRs #26, #27, #29, #30, #31, #32 avec section "### Questions pour la soutenance" — fuite directe des questions d'oral aux etudiants. Suppression immediate apres alerte user.

## Scope — identifier une PR de TP etudiante

- Depots : `jsboigeECE/*`, `jsboigeEpita/*`, `jsboigeEPF/*`, **`jsboige/CoursIA`** quand auteur etudiant (cas EPITA-IS qui forke).
- Auteur != agent cluster (`myia-*`) ET != staff (jsboige). Branche hors convention `feature/`/`fix/`. Touche TP/exercices.

## Format public autorise

```
Points forts :
- <3 a 5 bullets concrets sur ce qui marche>

Bonne chance pour la soutenance.
```

Signaler factuellement un manque (sans question) : "Le notebook 03 n'est pas finalise." OK. "Comment justifierez-vous le choix X ?" INTERDIT.

## Briefings internes — ou poser

| Format | Usage |
|--------|-------|
| Markdown local non-committe | Brainstorm questions |
| Dashboard RooSync workspace CoursIA | Coordination ai-01 <-> agents notation |
| G drive `Mon Drive\MyIA\Formation\<ecole>\<promo>\Notation\` | Brief jury, grille, questions pre-validees |
| Issue GitHub privee | Suivi process notation |

**Jamais** : commentaire PR sur depot etudiant, issue publique, dashboard partage etudiants, fichier dans depot CoursIA public.

## Cooperation reviewers (HARD)

- Une **seule** review publique breve par PR. Pas de double review (incident 2026-05-17).
- `@clusterManager-Myia` : reviewer principal, review bienveillante uniquement, ne PAS appliquer criteres A-G de [pr-review-discipline.md](../../.claude/rules/pr-review-discipline.md).
- `@jsboige self-bot` : COMMENTED, ne duplique pas.
- Coordination dashboard workspace CoursIA **avant** de commenter en cas de doute.

## Bypass template/CI sur PR etudiante (mandat 2026-05-20)

- Template PR peut rester vide / non coche.
- Checks CI rouges OK (`notebook-execution-required`, `catalog-drift` visent les contributeurs internes).
- Merge ai-01 : jeton epinge par commande — `GH_TOKEN=$(gh auth token --user jsboige --hostname github.com) gh pr merge <N> --admin --squash` (admin override bypasse required checks rouges ; jamais `gh auth switch`).
- Corriger soi-meme les petits defauts (typo, output manquant) plutot que renvoyer l'etudiant.
- CHANGES_REQUESTED reserve : code qui ne tourne pas du tout, TP hors-sujet, fichier essentiel manquant.

## Reparation d'une fuite deja postee

`gh api -X DELETE repos/<owner>/<repo>/issues/comments/<id>` immediatement. **Le contenu a pu etre lu/notifie par email** — fuite reparee != effacee.

## Anti-patterns observes

- Review detaillee la veille de soutenance "pour aider l'etudiant" → fuite des questions
- "j'ai vu que vous n'avez pas X, le jury pourrait demander..." → briefing jury reformule
- "ce point vaut 3 points" → fuite grille
- Repondre publiquement a question etudiant en livrant la grille

## Precedents (memory feedbacks)

- **2026-04-20** `feedback_commits_solutions_discrets` : titres commits/PRs ne mentionnent PAS "solutions"/"answer"/"leak".
- **2026-04-28** `feedback_public_repo_naming` : noms etudiants + sponsors externes OK, staff ecoles partenaires JAMAIS.
- **2026-04-30** notation par groupe : meme note pour tous, aucun comment public individualise (sauf rattrapage explicite).

## Déporté de .claude/rules/student-pr-reviews.md — amincissement #29600 (2026-11-30)

Passages retirés du fichier auto-chargé `.claude/rules/student-pr-reviews.md` (base `83ea37b2d36c`), recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde la prescription ; ce qui part ici, ce sont les récits, motifs, historiques datés et renvois de provenance.

### slim-29600-student-un-reviewer

Ligne(s) 25 d'origine, verbatim :

```text
`@clusterManager-Myia` (reviewer principal) et `@jsboige self-bot` coordonnent via dashboard workspace CoursIA. Une seule review publique breve par PR. Pas de double review redondante ni contradictoire (incident 2026-05-17).
```

### slim-29600-student-incident-reference

Ligne(s) 27, 28, 29 d'origine, verbatim :

```text
## Incident reference

2026-05-17 22:30Z, veille soutenance EPITA-PrCon. 6 reviews avec "### Questions pour la soutenance" postees sur PRs etudiantes — fuite directe des questions d'oral.
```

## Déporté de .claude/rules/student-pr-reviews.md — amincissement #29600, tranche 4c (2026-12-09)

Passages retirés du fichier auto-chargé, recopiés verbatim avec leur numéro de ligne d'origine. Le fichier garde l'interdiction et le test ; ce qui part ici, c'est l'énumération des formes interdites et le détail de forme.

### slim-29600-4c-fuite-jury

Lignes 9-13 d'origine, verbatim :

```text
- Sections "### Questions pour la soutenance" / "Pour le jury" / "A clarifier au jury"
- Grilles d'evaluation detaillees / criteres de notation chiffres
- "Points methodologiques a verifier" / "Manques a justifier"
- Briefing jury sous forme de checklist
- Toute formulation qui donne a l'etudiant un **avantage indu** en lisant le comment avant l'oral
```

Ligne 19 d'origine, **reformulée** (le jeton épinglé par commande remplace l'ancien `gh auth switch` ; renvoi de forme, pas une citation) :

```text
Template vide + CI rouges = OK. Merge admin : `GH_TOKEN=$(gh auth token --user jsboige --hostname github.com) gh pr merge <N> --admin --squash`. Format public + bypass + workflow : cf [detail](../../docs/reference/student-pr-reviews-detail.md).
```
