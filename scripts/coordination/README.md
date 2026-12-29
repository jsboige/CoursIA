# Ledgers partages : `issue-debt` et `gpu-reservation`

Un registre append-only qui porte d'un cycle a l'autre ce que la flotte
rederivait en relisant dashboards, inbox et GitHub : la **dette d'issue** (ce
qu'une issue doit encore), et depuis #16737 l'**occupation GPU** (qui tient quel
device, jusqu'a quand). Ce dossier contient l'**utilitaire** : schema,
reducteur, CLI, tests. Il ne connait ni GitHub ni RooSync et **n'ecrit jamais sur
le systeme de fichiers partage**.

Les deux kinds partagent le reducteur ; un kind **declare** son entite, ses
champs et sa valeur terminale, et tout le reste est du dispatch sur ces
declarations (`ENTITY_FIELDS`, `ENTITY_VALIDATORS`, `LEDGER_FIELD_SPECS`,
`_SUMMARIZERS`).

## Transport — a lire avant de cabler quoi que ce soit

**Le transport partage n'est PAS un fichier partage.** `$ROOSYNC_SHARED_PATH` est
un montage Drive : pas de verrou, pas de compare-and-swap. Deux lanes qui
ecrivent le meme fichier font du *last-write-wins* — un ledger multi-ecrivain y
**perdrait silencieusement des observations**, exactement la perte que le ledger
existe pour empecher.

Le transport est **un dashboard workspace dedie** :

| Ledger | Dashboard | Qui ecrit quoi |
|---|---|---|
| `issue-debt` | `CoursIA-issue-debt-ledger` | adjoint + bots : `append` d'observations |

- **Une observation = un message append-only.** `content` est une ligne JSON
  prefixee `[OBS] `. Le message n'est jamais edite : le journal est
  append-only par construction, et un `observation_id` stable (derive du
  contenu) rend un rejeu *detectable* au lieu de nuisible.
- **Le snapshot est ecrit par ai-01 SEUL**, dans la section `status` du dashboard
  du ledger, via `update`/`replace` — jamais en `append` (un snapshot est une
  valeur derivee, pas un evenement), jamais par un second ecrivain.

Appels MCP (forme prescrite, avec `workspace:` explicite — ces dashboards ne sont
pas celui de la lane courante) :

```
roosync_dashboard(action:"append", type:"workspace", workspace:"CoursIA-issue-debt-ledger",
                  content:"[OBS] {\"schema\":\"debt-ledger-observation/v1\", ...}")
roosync_dashboard(action:"read",   type:"workspace", workspace:"CoursIA-issue-debt-ledger",
                  section:"all")
roosync_dashboard(action:"update", type:"workspace", workspace:"CoursIA-issue-debt-ledger",
                  section:"status", content:"<snapshots/status.md>")   # ai-01 UNIQUEMENT
```

`init` imprime ces appels pour le ledger (le `schema.json` genere
les porte aussi sous `dashboard_calls`).

## Artefacts locaux (jamais dans le depot, jamais sous `$ROOSYNC_SHARED_PATH`)

Le reducteur et la CLI n'ecrivent que des artefacts **locaux**, sous un
repertoire d'etat local (`%LOCALAPPDATA%/CoursIA/debt-ledgers`, ou
`$COURSIA_LEDGER_STATE_DIR`, ou `--state-dir`) :

```
<etat>/config.json                          reglages + table ledger -> dashboard
<etat>/<ledger>/baseline.json               observations de depart, ecrites a la main
<etat>/<ledger>/schema.json                 contrat genere DEPUIS le code
<etat>/<ledger>/spool/<obs_id>.json         boite d'envoi locale (facultative)
<etat>/<ledger>/snapshots/snapshot.json     l'etat complet (provenance + historique)
<etat>/<ledger>/snapshots/summary.json      les metriques agregees
<etat>/<ledger>/snapshots/status.md         le texte compact que ai-01 poste
```

`assert_local_output` **refuse** (erreur fatale, sans override) **chaque chemin
ecrit** — le repertoire d'etat **et** `--out` / `--out-dir` / `--summary-out` /
`--status-out` — dans deux cas : sous `$ROOSYNC_SHARED_PATH`
(`SHARED_PATH_REFUSED`) et dans une arborescence git (`REPO_PATH_REFUSED`, la
sortie d'un ledger n'est pas du contenu de depot). Garder le seul repertoire
d'etat aurait laisse les quatre flags de sortie comme porte de service sur le
meme montage.

## Schema d'une observation

```json
{
  "schema": "debt-ledger-observation/v1",
  "observation_id": "obs-<sha256 tronque du contenu>",
  "ledger": "issue-debt",
  "actor": "myia-po-2025:CoursIA-2",
  "observed_at": "2026-09-17T19:48:00Z",
  "confidence": "high",
  "evidence": "gh issue view 15545",
  "entity": {"repo": "jsboige/CoursIA", "issue": 15545},
  "fields": {"state_class": "open-blocked", "eat_hours": 4.0}
}
```

Regles dures :

- `observed_at` est **UTC explicite**. Un horodatage naif est refuse
  (`naive_timestamp`), un decalage non-UTC aussi (`non_utc_timestamp`) : une
  heure locale lisant comme de l'UTC reordonne le merge en silence.
- `actor`, `evidence` et `confidence` sont **obligatoires** : une observation sans
  provenance n'est pas une observation.
- les cles inconnues (au niveau racine comme dans `fields`) sont **refusees**
  (`unknown_key`, `unknown_field`) : une typo qui cree un champ fantome vaut
  pire qu'un refus bruyant, parce que le champ fantome ne fusionne jamais avec le
  vrai et deux lanes lisent alors deux verites differentes.

### Champs — `issue-debt`

| Champ | Type | Sens |
|---|---|---|
| `state_class` | enum | `open-actionable` · `open-blocked` · `open-stale` · `deferred` · `closed` · `unknown` |
| `closeability` | enum | `closeable-now` · `closeable-after-followup` · `not-closeable` · `unknown` |
| `remaining_atomic_prs` | entier >= 0 | PRs atomiques restantes avant que l'issue soit vraiment finie |
| `eat_hours` | nombre >= 0 | heures de tache atomique (EAT) encore dues |
| `dependencies` | liste | entiers (`repo#N` implicite) ou `{kind: issue\|pr\|external, repo?, number?, note?}` |
| `followup` | objet ou `null` | `{kind: issue, repo, number}` ou `{kind: waiver, reason}` ou `{kind: none}` |

Une observation **partielle** est legitime : rien n'est obligatoire dans
`fields`, et l'incompletude se mesure (`summary.rows.incomplete`), elle ne
provoque pas d'erreur. Une mise a jour ne touche donc qu'un champ a la fois.

## Reduction

`reduce` plie trois sources ; il n'y a **aucune precedence de source** : chacune
contribue des observations, et la regle de fusion est **par champ** — la plus
recente observation admissible gagne, provenance et historique sont conserves.

1. la **baseline** (observations de depart, supersedables comme les autres) ;
2. le **snapshot precedent**, plie champ par champ avec la provenance d'origine —
   c'est ce qui rend le reducteur *archive-aware* : quand le dashboard condense
   et archive d'anciens messages, l'etat qu'ils portaient est deja plie ;
3. le **journal exporte** (`roosync_dashboard read`) avec sa declaration de
   `window`.

### Lit l'export du producteur, pas une forme inventee

Un `roosync_dashboard read` rend une **enveloppe** (`data.intercom.messages`) et
des messages de la forme reelle
`{id, timestamp, author: {machineId, workspace}, content}`. L'adaptateur descend
l'enveloppe (profondeur 3) et normalise l'auteur en lane `machineId:workspace`
(la cle machine est **`machineId`**, pas `machine` ; `machine_id`, `machine` et
`host` sont acceptes en repli) : un lecteur qui ne regarde qu'au premier niveau
voit « pas de messages » sur un export sain et refuse tout le journal, et un
lecteur qui ne cherche que `machine` refuse **chaque** observation reelle avec
`missing_actor`.

Deux categories de messages, a ne pas confondre :

- une observation (`[OBS]`) qui ne parse pas est un **rejet** avec sa raison —
  un producteur qui ment sur son propre format est un defaut ;
- le reste du contenu du dashboard (le snapshot `status` d'ai-01, une note
  humaine) est **ignore** et compte dans `window.ignored` — refuser la prose
  peindrait en rouge un ledger sain a chaque cycle.

L'encodage est declare (`format: "json"` dans le descripteur d'`append`) et
verifie (`UNSUPPORTED_EXPORT_FORMAT`) : une enveloppe d'un autre format ne peut
pas etre lue de travers en silence.

### Contrat de checkpoint (archive-aware)

Un export **declare** ce qu'il couvre :

```json
{"window": {"kind": "full" | "incremental", "archives": ["..."]}}
```

- `full` : l'export pretend contenir tout le journal — snapshot precedent
  facultatif.
- `incremental` : export de queue (cas nominal une fois le dashboard condense) —
  **le snapshot precedent est obligatoire**.
- **absent** : traite comme `incremental`. Fail-closed : un export qui ne dit pas
  ce qu'il couvre ne sert pas a reconstruire un etat a partir de rien.

Plier un export incremental sans checkpoint leve `MISSING_CHECKPOINT` au lieu de
produire en silence un snapshot bati sur la seule queue. Un export plus **vieux**
que le checkpoint n'est pas fatal (ses observations perdent sur `observed_at`)
mais il est signale (`export_older_than_checkpoint`) : un export perime ne doit
jamais faire regresser l'etat.

## CLI

```bash
# 1. creer l'arbre local (dry-run par defaut ; --apply pour ecrire)
python scripts/coordination/ledger/debt_ledger.py init --state-dir <etat> --apply

# 2. fabriquer une observation, imprimer l'appel MCP a poster (n'ecrit rien de partage)
python scripts/coordination/ledger/debt_ledger.py append --ledger issue-debt \
    --entity jsboige/CoursIA#15545 --actor myia-po-2025:CoursIA-2 \
    --evidence "gh issue view 15545" --confidence high \
    --fields-json '{"state_class":"open-blocked","eat_hours":4.0}'
#    -> ajouter --out-dir <etat>/issue-debt/spool pour garder une boite d'envoi locale

# 3. plier (le snapshot precedent est repris automatiquement comme checkpoint)
python scripts/coordination/ledger/debt_ledger.py reduce --ledger issue-debt \
    --events <export.json> --state-dir <etat>
```

Defauts de dry-run : `init` n'ecrit rien sans `--apply` (il cree de l'etat, donc
c'est opt-in) ; `append` imprime et n'ecrit rien sans `--out`/`--out-dir` (il ne
*peut* pas ecrire d'etat partage — poster est un appel MCP) ; `reduce` ecrit ses
trois artefacts sauf `--dry-run`/`--stdout`.

`--window-full` declare complet un export qui ne dit rien de sa couverture —
y compris une **liste nue** de messages (la forme la plus naturelle a la main).
Un export qui declare explicitement `incremental` n'est **jamais** converti :
le flag sert aux exports muets, pas a contredire un fait.

## `gpu-reservation` — qui tient quel device

Une ligne par couple `(machine, gpu_index)` — cle de ligne `<machine>#gpu<n>`,
**0-based** (l'index d'un device n'est pas un compteur qui part de un). Le
dashboard dedie est `CoursIA-gpu-reservation-ledger`.

```bash
python scripts/coordination/ledger/debt_ledger.py append --ledger gpu-reservation \
    --entity myia-ai-01#gpu2 --actor myia-ai-01:CoursIA \
    --evidence "nvidia-smi" --confidence high \
    --fields-json '{"state":"held","holder":"myia-ai-01:CoursIA","workload":"PPO walk-forward",
                    "started_at":"2026-09-23T09:00:00Z","expected_end":"2026-09-23T13:00:00Z",
                    "issue":"jsboige/CoursIA#16737"}'
```

| Champ | Kind | Sens |
|---|---|---|
| `state` | enum `held`/`released`/`stale` | `released` est **terminal** (la ligne sort du vivant) |
| `holder` | lane (`machine:workspace`) | qui tient le device |
| `workload` | texte | ce qui tourne |
| `started_at`, `expected_end` | UTC ISO-8601 | meme horloge que `observed_at` (naif refuse, offset normalise en `Z`) |
| `issue` | `owner/repo#N` | l'issue d'execution servie |

**Ce n'est pas un verrou dur** : c'est un registre qui rend visible qui occupe
quoi, comme le claim de lane. Le resume porte `state`, `held_by_machine`,
`holders` et `stale_holds` — de quoi savoir, sans se connecter a la machine, ce
qui est libre.

## Metriques et tests

Codes de sortie : `0` ok · `1` fatal (ou rejets avec `--fail-on-rejections`) ·
`2` usage.

## Metriques du resume

- `issue-debt` : EAT total et par `state_class`, `remaining_atomic_prs`,
  `closeable_now` (les issues fermables en l'etat), dependances (dont externes),
  suivi des follow-ups (`issue` / `waiver` / `none` / `missing`).

## Tests

```bash
python -m pytest scripts/tests/test_debt_ledger.py
```

Ils couvrent les proprietes dont chacune est un mode d'echec reel de la flotte :
observations concurrentes distinctes, idempotence (re-append et re-pliage), schema
invalide refuse avec sa raison, metriques EAT, suivi des follow-ups, contrats
d'archive et de verrouillage/atomicite des ecritures locales, et l'adaptateur
d'enveloppe du producteur (`data.intercom.messages`, auteur normalise).
## Organe `merge_ready` (Q40, 2026-09-22)

Fusion hors cycle coordinateur : un organe deterministe (identite myia-ai-01,
cadence ~20 min) qui merge UNIQUEMENT ce que le coordinateur a lu et approuve,
en perimetre (b) uniquement -- hors harnais (`.claude/`, `CLAUDE.md` a tout
niveau, `.github/`) et hors grains `DEEP`. Motivation mesuree : 97 merges en
24 h sur 4 creneaux, 12 heures vides, lead time median 28,5 h ; un dossier
d'adjoint perit en attendant le cycle. L'organe evite cette peremption, il ne
remplace pas la lecture (arbitrage user 2026-09-28, Q67 : jusque-la 6 des 211
merges du journal portaient une approbation `myia-ai-01`).

Par PR (la plus ancienne d'abord), TOUT doit tenir sinon skip avec raison
nommee au journal : pas un brouillon + un commentaire `[ADJOINT PREFLIGHT]`
(prefiltre), perimetre fail-closed (liste de fichiers complete -- `changedFiles`
superieur aux fichiers listes = skip -- et tier du tag `Grain:` lu par le parseur
partage `scripts/grain_tag.py`), pre-controle bon marche du dernier dossier
(tete perimee ou `b0:` non clear = skip sans payer le gate ; illisible = decision
laissee au gate), approbation du coordinateur (derniere voix `myia-ai-01` =
`APPROVED` reel, posee sur la tete ou sur une tete dont celle-ci ne differe que
par des rafraichissements de base prouves content-free -- meme remontee que le
plancher DWELL, `merge_dwell.last_authoritative_sha` ; absente, perimee ou
illisible = skip avant le gate), gate `check_adjoint_prevalidation.py` a
`ready: true`, champ `b0:` du dossier accepte relu via la grammaire du gate
(`parse_dossier` importe), organe B.0 `check_unaddressed_nits.py` a exit 0,
`mergeable_state` REST a `clean` (retry sur `unknown` -- apres un merge les
soeurs passent `unknown`) et tete identique a celle evaluee, puis
`gh pr merge --squash --match-head-commit <sha>` (jamais `--delete-branch`,
jamais `--admin`).

DRY-RUN par defaut (`--apply` pour merger), `--max N` disjoncteur (defaut 15),
arret sur la premiere erreur inattendue (rc d'un outil hors codes documents),
`GH_TOKEN` epingle depuis `gh auth token --user myia-ai-01` resolu une fois
(jamais `gh auth switch`). Journal : une ligne JSON par PR evaluee dans
`%LOCALAPPDATA%\CoursIA\merge_ready\journal.jsonl`. Codes de sortie : 0
termine, 1 arret sur erreur inattendue, 2 impossible de demarrer.

Cablage local : `install_merge_ready_task.py --dry-run` imprime la commande
schtasks exacte (discipline UAC : la sortie precede toute inscription), puis
`--install` -- tache toutes les 20 minutes qui lance l'organe en `--apply`
depuis un worktree DEDIE sur `main` (defaut `D:/CoursIA/.tmp/wt-merge-ready`),
ramene sur `origin/main` avant chaque tour ; un tour est refuse si ce depot
n'est pas sur `main` ou porte des modifications suivies
(journaux sous `%LOCALAPPDATA%\CoursIA\merge_ready\logs\`). Tests hermetiques :
`python -m pytest scripts/tests/test_merge_ready.py
scripts/tests/test_install_merge_ready_task.py`.

## Organe `post_dossier` (#18412)

Poster un dossier `[ADJOINT PREFLIGHT]` (PR) ou `[CLOSURE PREFLIGHT]`
(issue) sans accident de transport. Refuse (rc 4, RIEN n'est poste) si la
ligne 1 n'est pas exactement le marqueur d'ouverture ou si le marqueur de
fermeture manque, si un `REPLACE_WITH` reste dans le bloc, si le
`parse_dossier` de l'organe de la famille (importe, pas reecrit) rend des
erreurs de forme, si le champ `head` differe de la tete courante (famille
PR), ou si le gate rend deja 0 ou 3 avec un dossier d'une AUTRE lane
(anti-double-stamp ; rc 2 UNKNOWN = fail-closed ; re-stamp de sa propre
lane licite). POST par `gh api --input payload.json` (jamais `-f body=@`),
relecture du corps publie (ligne 1, longueur >= 100, predicat
PAYLOAD-TRAP, identite byte-a-byte avec la source), puis re-jeu du gate :
son verdict est imprime et son rc devient celui du poster.

Usage : `python scripts/coordination/post_dossier.py (--pr N | --issue N)
--file dossier.md --lane <machine:workspace>`. Tests hermetiques :
`python -m pytest scripts/tests/test_post_dossier.py`.

## Organe `maintainer_doc` — le Google Doc du mainteneur (export, récolte, publication gardée)

Organe demandé par le mainteneur le 15/12 : lire et écrire le Google Doc qui
porte les questions du registre, sans bricolage jetable. La feuille de
réponses vit en Markdown local (la source) et est publiée comme Google Doc
(la vue) ; le mainteneur tape ses réponses dans le Doc, sous la ligne
« Ta réponse » de chaque fiche. Régénérer le Doc écrase les réponses non
récoltées : l'organe porte l'ordre du cycle et `publish` le fait respecter.

```bash
# 1. exporter le Doc (lecture seule) ; l'archive est vérifiée (zip + document XML)
python scripts/coordination/maintainer_doc.py export --out <export.docx>
# 2. récolter les réponses ; --previous rend le diff (nouvelles, modifiées, disparues)
python scripts/coordination/maintainer_doc.py harvest <export.docx> --out <recolte.jsonl> \
    --previous <recolte-precedente.jsonl> [--diff-out <diff.json>]
# 3. publier la feuille : --dry-run écrit le HTML et n'appelle rien
python scripts/coordination/maintainer_doc.py publish --sheet <feuille.md> --dry-run
python scripts/coordination/maintainer_doc.py publish --sheet <feuille.md> [--stamp "<mention>"]
# 3 bis. insérer une section dans un Doc tiers, sans écraser le reste
python scripts/coordination/maintainer_doc.py insert-section --section <section.md> \
    --dry-run --from-docx <export.docx>
python scripts/coordination/maintainer_doc.py insert-section --section <section.md> \
    [--doc-id <id>] [--title "<titre>"] [--html-out <apercu.html>] [--allow-duplicate]
# dernier export, dernière récolte, dernière publication, verdict de la garde
python scripts/coordination/maintainer_doc.py status
```

**La garde « récolter avant publier ».** `publish` sans `--dry-run` sort en
`2` et n'appelle rien tant qu'une récolte n'est pas enregistrée **après** le
dernier export (un export plus récent n'a pas été récolté) **et** après la
dernière publication (le Doc a pu changer depuis). Un état local illisible
refuse. `--force` passe outre, explicitement, et l'événement porte
`forced: true`. Toute tentative de publication est inscrite dans l'état,
même quand l'outil Drive échoue ou que l'appel lève : l'événement porte alors
`ok: false` et le nom de l'exception, jamais son texte ; après un appel, le
Doc est présumé régénéré et la garde exigera une nouvelle récolte. L'instant
inscrit est celui de l'inscription, après le retour (ou l'échec) de l'appel,
et non celui du lancement de la commande. Un export qui échoue n'inscrit
rien : la récolte qui reste valide est celle du dernier export réussi.

**Feuille vide refusée.** La feuille se lit en UTF-8, BOM compris. Une
feuille analysée sans section ou sans question est refusée avant tout appel
(sortie `1`), `--dry-run` et `--force` compris : publier remplacerait le Doc
par un registre vide. L'en-tête publié n'invite qu'à répondre sur la ligne
« Ta réponse » de la fiche : un commentaire Google Docs n'est jamais récolté.

**Deux outils Drive, aucun autre.** `get_drive_file_download_url` (export)
et `update_drive_file` (publication) ; la liste est fermée et vérifiée avant
tout appel. Le jeton du compte n'a que le scope Drive : un outil d'une autre
famille (Docs en tête) demanderait un consentement OAuth, que l'organe ne
relance jamais. Il appelle une fois, sans réessai ; si le serveur répond que
l'authentification fait défaut, il sort en `1` et le jeton est à reprendre en
session interactive. Le texte brut de l'outil n'est jamais recopié dans un
message (il peut porter un jeton). Les deux chemins ont été exercés en réel
le 15/12 : l'export a rendu un DOCX valide, et la publication, lancée par le
coordinateur sous garde autorisée, se relit dans l'export suivant, qui porte
la mention de mise à jour.

**Insertion d'une section (`insert-section`), sans écraser.** La sous-commande
ajoute un bloc Markdown (un `## Titre` et son corps) à un Doc désigné par
`--doc-id` ou par la configuration. Le jeton n'ayant que le scope Drive,
l'organe n'écrit pas dans le document en place : il **exporte** le Doc,
fusionne la section dans le corps exporté, **republie** le tout en mode
remplacement, puis **ré-exporte** pour vérifier. Le contenu d'origine est
préservé octet pour octet autour du point d'insertion (le bloc inséré est
délimité par deux marqueurs de section) ; six gardes s'y opposent :

- la garde « récolter avant écrire », comme pour `publish` ;
- la garde d'**idempotence** : si la section est déjà dans le document
  exporté, l'insertion est refusée (exit `2`) et rien n'est écrit -- un
  second lancement n'ajoute rien. `--allow-duplicate` passe outre,
  explicitement ;
- la garde de **révision** : le Doc est relu juste avant l'écriture et
  comparé à celui qui a servi de base ; s'il a bougé, l'insertion est refusée
  (révision périmée) et rien n'est écrit ;
- le squelette des titres après écriture doit être celui d'avant plus le
  titre inséré, chaque bloc de la section doit se retrouver dans l'export de
  vérification, et le nouvel export doit porter le même squelette ;
- le compte d'occurrences : après écriture, la section doit apparaître
  **une seule fois** (le compte a augmenté d'exactement une unité).

Une garde violée sort en `1` sans déclarer l'insertion faite ; un refus sort
en `2`.

**Le dry-run n'appelle rien.** Il rend la fusion depuis un DOCX local --
celui de `--from-docx`, à défaut le dernier export enregistré dans l'état.
Sans base locale, il refuse (exit `2`) au lieu de joindre le réseau.
`--from-docx` est refusé hors dry-run : une écriture relit le Doc courant.

**Deux limites, énoncées.** L'export DOCX aplatit les onglets d'un Doc :
l'organe ne peut ni viser ni vérifier un onglet précis, il fusionne en fin de
document. Et la protection **atomique** par révision
(`writeControl.requiredRevisionId`) appartient à l'API Docs, hors du scope
Drive de l'organe : la garde de révision relit et compare, elle ne verrouille
pas le Doc. Aucun id de Doc ni compte ne vit dans le dépôt : le Doc cible
vient de la configuration locale ou de `--doc-id`.

**La même garde s'y applique.** La republication réécrit le Doc comme la
publication de la feuille : l'insertion exige donc elle aussi une récolte
postérieure au dernier écritage, et sort en `2` sans rien appeler sinon.
« Dernier écritage » couvre les deux voies (publication et insertion) ;
`--force` passe outre, explicitement, et l'événement porte
`forced: true`.

**Configuration locale, hors dépôt.** Le compte Google, l'id du Doc et l'id
du dossier Drive ne vivent ni dans le code ni dans le dépôt :
`COURSIA_MAINTAINER_DOC_ACCOUNT`, `COURSIA_MAINTAINER_DOC_ID`,
`COURSIA_MAINTAINER_DOC_FOLDER`, ou un fichier JSON (`account`, `doc_id`,
`folder_id`, `state_dir`, `mcp_json`, `mcp_server` ; clé inconnue refusée)
sous `%LOCALAPPDATA%/CoursIA/maintainer_doc/config.json` par défaut
(`COURSIA_MAINTAINER_DOC_CONFIG` ou `--config` pour le déplacer).
L'environnement prime sur le fichier. Le client OAuth propre au compte est
lu sous le home (`.google_workspace_mcp/clients/<compte>.json`) : il prime
sur le client partagé de l'entrée `.mcp.json`. Aucune valeur n'est imprimée ;
`status` dit seulement qu'elle est posée.

**État local.** `%LOCALAPPDATA%/CoursIA/maintainer_doc/state.json` (ou
`state_dir` / `COURSIA_MAINTAINER_DOC_STATE_DIR`) : instants UTC des derniers
export, récolte et publication, plus les 50 derniers événements.

**Écritures atomiques, sorties.** `export` rend un résumé JSON ; `harvest`
rend le diff en JSON sur stdout (ou dans `--diff-out`) quand `--previous` est
donné ; `publish` rend un résumé JSON avec le verdict de la garde. Le journal
du serveur workspace-mcp va sur stderr : il nomme le compte et le fichier,
il ne se recopie nulle part.

Codes de sortie : `0` ok ; `1` erreur (appel Drive refusé, fichier invalide,
feuille sans section ni question, configuration absente) ; `2` publication
refusée par la garde, ou usage.
Le rendu feuille -> HTML (vérifié à l'import) vit dans
`maintainer_doc_core.py`, avec la récolte et le diff : fonctions pures, sans
horloge ni environnement. Tests hermétiques (transport stdio simulé) :
`python -m pytest scripts/tests/test_maintainer_doc.py`.
