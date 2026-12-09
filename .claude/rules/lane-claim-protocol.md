# Lane claim protocol — le claim vit sur l'issue GitHub, pas sur le dashboard

S'applique aux workers `po-*` et au coordinateur `ai-01`. **Détail complet** : [lane-claim-detail.md](../../docs/reference/lane-claim-detail.md).

## Règle HARD — côté worker

0. **Lire l'issue EN ENTIER avant tout geste** (body, tous les commentaires dans l'ordre : `gh issue view N --comments`). Un `Concern` du user sans réponse passe **avant** le claim ; la première réponse de la lane le cite et dit comment le grain en tient compte ([motif, #19898](../../docs/reference/lane-claim-detail.md#slim-29600-lecture-entiere)).
1. **Avant d'ÉDITER** un fichier d'un grain rattaché à #N : `python scripts/check_lane_claim.py N --lane <lane>` (sans `--lane` : exit 2, rien vérifié ; péremption 48 h, #12751). Un `[CLAIMED]` d'une autre lane non levé → piocher ailleurs. Le check précède l'**édition**, pas le push (L898).
2. **Poser le claim sur l'issue** : `gh issue comment N --body "[CLAIMED] lane <machine:workspace> — <intention>"`. Pas de timestamp dans le corps : le `createdAt` serveur fait foi.
   - **Amender** : `[CLAIMED-AMEND] lane <machine:workspace> -- paths: <scope COMPLET>` (même ligne, événement open remplaçant #13022). Un amend **sans** `paths:` repasse la claim en epic-wide (fail-CLOSED).
3. **Timestamps rédigés en UTC explicite** ; le suffixe `Z` sur une heure locale est proscrit. En conflit, l'ordering par `createdAt` serveur l'emporte.
4. Le dashboard garde le **récit** de cycle ; il n'est pas le registre de verrous.

## Prémisse d'identité — une lane = un agent actif (HARD, #14323)

**Un seul agent actif par couple `machine:workspace`** : un second processus est indiscernable du premier, et `check_lane_claim.py` lit leur claim commun comme une reprise légitime. `CLEAR` ne dit donc que « aucune autre lane ne bloque ce grain ou ces chemins ». Avant une seconde session sous la même lane : arrêter ou laisser finir la première ; chevauchement découvert → ne pas éditer, coordonner. Alternatives écartées : [détail](../../docs/reference/lane-claim-detail.md#identité-de-lane-et-collisions-intra-lane-14323).

## Règle HARD — côté coordinateur (ai-01)

5. **Poser le `[CLAIMED]` au dispatch** (au nom de la lane servie), sans attendre le worker.
6. **Partitionner par fichier** dès que plusieurs lanes convergent : `paths: glob1, glob2` ; sans clause, epic-wide ([partitionnement](../../docs/reference/lane-claim-detail.md#partitionnement-par-fichier-10419-11755)).
7. **Lire les deux dashboards avant de provisionner** (R3 [coordinator-discipline.md](coordinator-discipline.md)) — nécessaire, insuffisant seul : la fenêtre inter-cycle est couverte par 5-6.

## Forme canonique de la clause `paths:`

Toute déviation = scope mort = epic-wide (fail-CLOSED) :

| Forme | Canonique | Cassé |
| --- | --- | --- |
| Annotation tiret | `paths: a/**, b/** -- 2026-08-11T18:10Z` | pas de ` -- ` |
| Annotation parenthèse | `paths: a/** (Phase 2, tranche A)` | parenthèse collée = filename légitime préservé |
| Accolades | `paths: search-{6,8,9}-*.yaml` (fnmatch n'a pas `{a,b}`) | accolade non fermée |
| `--paths` CLI | `gh issue comment N --body-file body.md --paths g1 --paths g2` | `--paths` seul, valeur vide |

**Marqueurs portant la clause** : `[CLAIMED]`, `[CLAIMED-AMEND]`, `[RELEASED]`, `[DELIVERED]`, `[OVERRIDE]`. Sur `[DELIVERED]`, tant que la PR est ouverte ou mergée, le marqueur borne l'occupation à ce périmètre ; sans clause il relocke l'issue en epic-wide — livrer une tranche avec `paths:` ne referme pas l'umbrella (#22445). Table étendue et déviations (#12740) : [détail](../../docs/reference/lane-claim-detail.md#forme-canonique-de-la-clause-paths-10597-10958-11064-12052).

## Voir aussi

[proactive-coordination.md](proactive-coordination.md) (L898, pool global) · [coordinator-discipline.md](coordinator-discipline.md) (R3/R5) · [variation-protocol.md](variation-protocol.md) (tag `Grain:`)
