# Le trou « `main` jamais mesuré sous fusions rapprochées »

**Slice de #22937** (volet 1, « CI au long cours »). Document de mesure et de
proposition de garde. **Il ne s'agit pas d'un bug de code mais d'un trou de
couverture de la mesure** : quand les fusions de `main` se suivent, le run
`Scripts Tests (CPU)` de `main` est annulé avant d'avoir jamais produit un
verdict — l'état de `main` reste donc celui d'un run vieux, sans que personne
ne le voie.

Toutes les mesures ci-dessous sont **rejouables** par les commandes citées.

---

## 1. Le trou, mesuré

Instrument : `scripts/ci/main_red_sentinel.py` (l'organe de la sentinelle de
`main` rouge), rejoué le **18/12/2026 vers 13:52Z** sur
`jsboige/CoursIA`, workflow `scripts-tests.yml`, branche `main` :

```bash
python scripts/ci/main_red_sentinel.py --json
```

| Mesure | Valeur | Lecture |
|---|---|---|
| Commits de `main` inspectés | 60 | |
| Commits **avec** un run | 60 (100 %) | le filtre `paths:` ne joue plus : chaque push a un run |
| Commits **avec un verdict connu** | **5 (8,3 %)** | **55 commits de `main` n'ont aucun verdict** |
| Runs conclus (98) | 83 `cancelled`, 13 `success`, 2 `failure` | **84,7 % d'annulés** |
| Latence des 15 runs qui ont rendu un verdict | médiane **60,5 min**, p90 **95,1 min**, max **97,4 min** | |
| Tête de `main` (`a96225f0f8ac85`, 13:21:21Z) | `run_id: null`, `conclusion: null` | **la tête n'a pas de verdict** |
| Dernier commit **vert** connu | `3028f2a80aa4cc70` — 2026-12-18T12:16:39Z | |

Autrement dit : depuis **12:16Z**, les vingt runs de `main` créés ensuite
(37769 → 37821, de 12:22:33Z à 13:13:53Z) sont **tous annulés**, et la tête de
`main` — une trentaine de fusions plus loin — **n'a jamais été mesurée**.

La mesure est dans le journal de l'organe lui-même :

```bash
gh api "repos/jsboige/CoursIA/actions/workflows/scripts-tests.yml/runs?branch=main&per_page=100" \
  --jq '[.workflow_runs[] | .conclusion] | group_by(.) | map({c: .[0], n: length})'
# => [{"c":null,"n":2},{"c":"cancelled","n":83},{"c":"failure","n":2},{"c":"success","n":13}]
```

## 2. Le mécanisme — deux preuves dures, pas une intuition

### 2.1 Les runs annulés n'ont **aucun job**

```bash
gh api repos/jsboige/CoursIA/actions/runs/50302695001/jobs --jq '.total_count'   # => 0
gh api repos/jsboige/CoursIA/actions/runs/50293431133/jobs --jq '.total_count'   # => 5 (run vert)
```

Un run annulé **après** avoir démarré garderait ses jobs (conclusion
`cancelled` sur chaque job). Ici : **aucun job n'a jamais été créé**. Le run a
donc été annulé alors qu'il attendait encore un runner — il n'a rien mesuré du
tout. Ce n'est pas « un test rouge » : c'est « pas de test ».

### 2.2 Le groupe de concurrence annule les runs *en attente*

`.github/workflows/scripts-tests.yml` (lignes 183-185) :

```yaml
concurrency:
  group: scripts-tests-${{ github.ref }}-${{ ... }}
  cancel-in-progress: ${{ github.event_name == 'pull_request' }}
```

Pour un `push` sur `main`, `cancel-in-progress` est **faux** : le run *en
cours* est préservé. Mais la sémantique documentée de GitHub est plus large —
dans un groupe de concurrence, **les runs qui attendent (`pending`) sont
annulés dès qu'un run plus récent arrive dans le groupe**. Il ne reste qu'un
run en cours par groupe.

Or la file est saturée : **396 runs en file, 25 en cours, 33 runners en ligne
(+ 2 hors ligne)** mesurés le 18/12 vers 13:47Z :

```bash
gh api "repos/jsboige/CoursIA/actions/runs?status=queued&per_page=1" --jq '.total_count'   # => 396
gh api "repos/jsboige/CoursIA/actions/runners?per_page=100" --jq '[.runners[].status] | group_by(.) | map({s:.[0], n:length})'
# => [{"s":"offline","n":2},{"s":"online","n":33}]
```

Un run de `main` attend donc **des heures** dans l'état `pending` — et chaque
fusion suivante annule le précédent. **La concurrence ne « coupe » pas le run en
cours : c'est la pénurie de runners qui le laisse en attente, et l'arrivée du
suivant qui annule l'attente.**

> Conséquence d'arbitrage : `cancel-in-progress: false` ne protège que le run
> en cours. Il ne protège **rien** du cas « la file est saturée », qui est
> précisément le cas du dépôt.

## 3. La portée du trou

- **Ce qui est couvert** : le contrôle au moment du merge — l'arbre combiné
  de `merge_ready` (`scripts/coordination/premerge_combined_check.py`) joue
  les tests d'intégrité sur `main` + tête de PR **avant** chaque fusion.
- **Ce qui n'est pas couvert** : l'état de `main` **lui-même**, entre deux
  fusions. Le run de `main` est la seule mesure complète de la CI sur l'arbre
  exact de `main` ; le garde de `merge_ready` ne mesure que la combinaison
  qu'il est en train de fusionner.
- **Qui voit le trou** : personne, aujourd'hui. `main_red_sentinel.py` rend
  `verdict: "unknown"` et `verdict_complet: "unknown"` — c'est le seul
  endroit où l'absence se lit, et elle n'est ni budgetée ni alertée.

## 4. La garde proposée

Deux options, à choisir par le coordinateur (volet CI de #22937) ; la
recommandation est **A**.

### Option A — un run périodique non annulable (recommandée)

Ajouter au workflow un déclencheur `schedule:` **et** un groupe de
concurrence **distinct** pour lui, que les `push` ne peuvent pas annuler :

```yaml
on:
  push:
    branches: [main]
  schedule:
    - cron: '17 3 * * *'      # une fois par jour, hors des crons de la flotte
  pull_request:
    # ... inchangé
  workflow_dispatch:

concurrency:
  group: scripts-tests-${{ github.ref }}-${{ github.event_name == 'schedule' && github.run_id || '' }}
  cancel-in-progress: ${{ github.event_name == 'pull_request' }}
```

Effet mesuré par la mécanique ci-dessus : le run planifié entre dans **son
propre** groupe, donc l'arrivée d'un `push` sur `main` ne l'annule plus. Il
reste sujet à la file des runners — il attend, mais **sans être annulé**, et il
rend un verdict au lieu de disparaître.

### Option B — concurrence par groupe

`group: scripts-tests-${{ github.sha }}` : plus rien ne s'annule, mais chaque
fusion coûte un run complet. À 396 runs en file pour 33 runners, la file
explose : **non retenue en l'état**. Une variante bornée (un groupe par jour,
`group: scripts-tests-main-${{ ... }}`) préserve un verdict par jour au prix
d'un run en plus par jour.

### Option C — ne rien changer et assumer l'absence

Le garde de `merge_ready` couvre le moment du merge ; l'absence de verdict sur
`main` serait alors **assumée et dites** (dans le rapport de cycle, dans le
dashboard). C'est la position actuelle, sans que l'absence soit budgetée
nulle part. Retenue comme **repli** si A et B sont refusées.

### Ce que la garde ne règle pas

La cause profonde est la **saturation de la file** (396 runs en file, 33
runners). Les options A et B referment le trou *de mesure* ; elles ne
créent pas de capacité. Le volet 1 de #22937 (répartition hébergé / local,
#22921 et la phase B) reste le remède de fond.

## 5. Ce que ce document ne fait pas

- **Le diff ci-dessus n'est PAS appliqué.** `.github/workflows/scripts-tests.yml`
  est tenu par le claim de la lane `mcode-cloud-144:CoursIA` (#32637, ouverte
  le 17/12, périmètre : ce seul fichier). Fail-closed : une lane n'édite pas
  un chemin tenu par un claim vivant. Le diff est **proposé**, à appliquer par
  le détenteur du claim ou après son merge.
- **Aucun nouvel organe n'est créé** : la mesure existe déjà
  (`main_red_sentinel.py`), et le duplication serait une faute.

## 6. Reprise

| Élément | Condition |
|---|---|
| Application du diff proposé | claim #32637 levé (ou merge), **ou** arbitrage du coordinateur nommant qui l'applique |
| Mesure qui prouve la garde | après application : un run `schedule` rendu `success` alors que des `push` tombent dans l'intervalle |
| Alerte sur l'absence | à définir avec le coordinateur : sur quelle âge du dernier verdict de `main` déclenche-t-on un signal ? (proposition : 4 h) |

## Voir aussi

- [scripts-reference.md](scripts-reference.md) — `scripts/ci/main_red_sentinel.py`, `scripts/coordination/premerge_combined_check.py`
- #22937 — point de rendez-vous « CI au long cours » (volet 1 : répartition hébergé / local)
- #24828 — fenêtre résiduelle de la sentinelle de `main` rouge (le sujet de ce trou)
