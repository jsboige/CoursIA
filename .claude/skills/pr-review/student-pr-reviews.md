> Corps déporté depuis `.claude/rules/student-pr-reviews.md` (amincissement #29600, tranche 5b). Texte fidèle : seuls les chemins relatifs sont ajustés au nouvel emplacement (ce fichier est un niveau plus profond que la règle). La règle garde à son chemin d'origine un pointeur qui porte sa prescription en une phrase, pour que les renvois des règles et documents sœurs continuent de résoudre.

# Reviews PR etudiantes — anti-fuite questions soutenance

S'applique a **toute review humaine ou bot sur depots etudiants** : `jsboigeECE/*`, `jsboigeEpita/*`, `jsboigeEPF/*`, et `jsboige/CoursIA` quand la PR vient d'un etudiant (cas EPITA-IS qui forke). Scope, format public, briefings internes, bypass CI, precedents : [docs/student-pr-reviews-detail.md](../../../docs/reference/student-pr-reviews-detail.md).

## Regle HARD — pas de fuite jury

**JAMAIS**, comme commentaire de PR ou de commit sur depot etudiant avant l'epreuve : questions de soutenance, grilles d'evaluation ou criteres de notation chiffres, points methodologiques « a verifier » ou « manques a justifier », briefing jury en checklist, ni aucune formulation qui donne a l'etudiant un **avantage indu** en lisant le comment avant l'oral. Formes exactes interdites, verbatim : [detail](../../../docs/reference/student-pr-reviews-detail.md#slim-29600-4c-fuite-jury).

**Test avant `gh pr comment`** : « un etudiant qui lit ce commentaire avant l'epreuve, y gagne-t-il un avantage indu sur ses camarades ? » Si oui, ne pas poster.

## Regle HARD — review bienveillante (mandat 2026-05-20)

Review **breve et bienveillante**, points forts uniquement. NE PAS appliquer les criteres CHANGES_REQUESTED A-G de [pr-review-discipline.md](../../rules/pr-review-discipline.md) (ils visent les contributeurs internes) ; CHANGES_REQUESTED reserve aux VRAIS problemes (code qui ne tourne pas du tout, TP hors-sujet, fichier essentiel manquant). Template vide + CI rouges = OK. Merge admin : jeton **épinglé par commande** (jamais `gh auth switch`, qui mute un etat global au process `gh`) — `GH_TOKEN=$(gh auth token --user jsboige --hostname github.com) gh pr merge <N> --repo <owner>/<repo> --admin --squash` ; l'identite est prise par commande (prefixe d'id dans la commande), jamais epinglee par machine (cf [submodule-maintenance.md](../../rules/submodule-maintenance.md), Règle HARD 5).

Après l'évaluation, lorsqu'une correction étudiante est distillée dans CoursIA, appliquer [exercise-example-labeling.md](../../rules/exercise-example-labeling.md) : solution convertie en **Exemple guidé crédité** et nouvel exercice non résolu ajouté à la place. Ne jamais effectuer ou annoncer cette distillation avant l'épreuve si elle révèle une solution ou donne un avantage indu.

## Regle HARD — un seul reviewer public

`@clusterManager-Myia` (reviewer principal) et `@jsboige self-bot` coordonnent via dashboard workspace CoursIA. Une seule review publique breve par PR. Pas de double review redondante ni contradictoire.

## Voir aussi

- [exercise-example-labeling.md](../../rules/exercise-example-labeling.md) — workflow exercices → exemples
- [pr-review-discipline.md](../../rules/pr-review-discipline.md) — NE PAS appliquer criteres A-G a PR etudiante
- [configs/README.md](../../../dotnet/GradeBookApp/configs/README.md) — moteur de notation (pipelines par cohorte prives sur GDrive)
