# Lane claim protocol — le claim vit sur l'issue GitHub, pas sur le dashboard

S'applique à tous les agents du cluster CoursIA (workers `po-*` + coordinateur `ai-01`), sur les deux workspaces. **Détail** : [docs/reference/lane-claim-detail.md](../../docs/reference/lane-claim-detail.md).

## Règle HARD — côté worker

0. **Lire l'issue EN ENTIER avant tout geste** : le body, puis **tous** les commentaires dans l'ordre (`gh issue view N --comments`). Un `Concern` du user resté sans réponse passe **avant** le claim : la première réponse de la lane le cite et dit comment le grain en tient compte. Motif (#19898) : [détail](../../docs/reference/lane-claim-detail.md#slim-29600-lecture-entiere).
1. **Avant d'ÉDITER un fichier** pour un grain rattaché à une issue #N : vérifier les claims — `python scripts/check_lane_claim.py N --lane <lane>` (sans `--lane` : exit 2, rien vérifié ; péremption 48 h, #12751). Un `[CLAIMED]` d'une **autre lane** non levé → ne pas commencer, piocher ailleurs. Le check précède l'**édition**, pas le push (L898).
2. **Poser son claim sur l'issue** : `gh issue comment N --body "[CLAIMED] lane <machine:workspace> — <intention en une ligne>"`. Pas de timestamp dans le corps : le `createdAt` serveur fait foi.
   - **Amender le scope** : `[CLAIMED-AMEND] lane <machine:workspace> -- paths: <scope corrigé COMPLET>` (même ligne, événement **open remplaçant** #13022). Un amend **sans** clause `paths:` repasse la claim en **epic-wide** (fail-CLOSED).
3. **Tout timestamp rédigé est en UTC explicite.** Le suffixe `Z` sur une heure locale est proscrit ; en cas de conflit, l'ordering par `createdAt` serveur **l'emporte toujours** sur un stamp de corps.
4. Le dashboard **garde le récit de cycle** (`[CLAIMED]` informatif y reste bienvenu) ; il **cesse d'être le registre de verrous** — seul le commentaire d'issue fait foi cross-lane.

## Prémisse d'identité — une lane = un agent actif (HARD, #14323)

Le protocole suppose **un seul agent actif par couple `machine:workspace`** : un second processus sous la même lane est indiscernable du premier. `CLEAR` ne prouve que **« aucune autre lane ne bloque ce grain ou ces chemins »**. Chevauchement découvert → **le verrou de l'autre session est une INFORMATION, pas une interdiction d'éditer** : la session le **sauvegarde** (`.bak-<stamp>`), le **remplace** et **continue** (constat `AMBER`, jamais `RED` — #33188) ; **un doute de rôle ne fait jamais supprimer un cron**. Le détail : [détail](../../docs/reference/lane-claim-detail.md#identité-de-lane-et-collisions-intra-lane-14323).

## Règle HARD — côté coordinateur (ai-01)

5. **Poser le `[CLAIMED]` au dispatch** (commentaire d'issue au nom de la lane servie), sans attendre que le worker le pose : la fenêtre décision → claim est celle du coordinateur à couvrir.
6. **Partitionner explicitement par fichier** dès que plusieurs lanes convergent sur une même cible. Syntaxe : `paths: glob1, glob2` — sans clause, le claim reste **epic-wide**. Détail : [partitionnement](../../docs/reference/lane-claim-detail.md#partitionnement-par-fichier-10419-11755).
7. **Lire les DEUX dashboards avant de provisionner** (R3 [coordinator-discipline.md](coordinator-discipline.md)) — nécessaire mais insuffisant seul : il ne couvre pas la fenêtre inter-cycle, couverte par les points 5-6.
8. **Claims au tirage limités aux 2 premiers grains (G5, #29540)** : au tirage, une lane ne réclame que ses **2 premiers grains** ; les suivants de sa file sont des **réservations** inscrites dans le fichier de tirage, visibles de toutes les lanes et jamais réclamées. Une réservation **expire après 2 cycles sans PR** : le grain revient au tapis. L'organe qui pose les 2 claims, inscrit les réservations et les fait expirer est `scripts/coordination/belt_queues.py record` (champs `reservations` / `reservations_expirees` du tirage) ; une règle sans son organe ne mord pas.

## Forme canonique de la clause `paths:`

Toute déviation = **scope mort = epic-wide (fail-CLOSED)** :

| Forme | Canonique | Cassé |
| --- | --- | --- |
| Annotation tiret | `paths: a/**, b/** -- 2026-08-11T18:10Z` | pas de ` -- ` |
| Annotation parenthèse | `paths: a/** (Phase 2, tranche A)` | parenthèse collée = filename légitime préservé |
| Accolades | `paths: search-{6,8,9}-*.yaml` (fnmatch n'a pas `{a,b}`) | accolade non fermée |
| `--paths` CLI | `gh issue comment N --body-file b.md --paths g1 --paths g2` | `--paths` à valeur vide |

**Marqueurs qui portent la clause** : `[CLAIMED]`, `[CLAIMED-AMEND]`, `[RELEASED]`, `[DELIVERED]`, `[OVERRIDE]`. Sans clause `paths:`, le marqueur relocke l'issue entière en epic-wide ; sur `[DELIVERED]`, une clause borne l'occupation à la durée de vie de la PR ouverte ou mergée (sémantique v2) — livrer une tranche avec `paths:` ne referme donc pas l'umbrella (#22445). Table étendue, déviations (#12740) : [détail](../../docs/reference/lane-claim-detail.md#forme-canonique-de-la-clause-paths-10597-10958-11064-12052).

## Voir aussi

[proactive-coordination.md](proactive-coordination.md) (L898, pool global) · [coordinator-discipline.md](coordinator-discipline.md) (R3/R5) · [variation-protocol.md](variation-protocol.md) (le tag `Grain:` que `check_lane_claim.py` sait extraire)
