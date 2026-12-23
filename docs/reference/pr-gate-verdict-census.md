> REFERENCE — vivante — dernière révision 2026-12-20

# Le verdict du `PR gate` : où le lire, quand le journal a disparu

**Slice de #17397** (« un gate ne doit pas dependre du parc qu'il mesure »).
Document de mesure et d'usage de l'organe
`scripts/ci/pr_gate_census.py` (livré par PR #33161).

## La question à laquelle on répond

Quand une PR est rouge et que le `PR gate` en est la cause, « qu'est-ce qui
a échoué ? » n'a pas de reponse automatique : deux lectures habituelles sont
muettes.

## Les deux obstacles de lecture (mesurés le 2026-12-20)

1. **Le journal du job est inaccessible sur les runners self-hosted.**
   `GET /repos/<repo>/actions/jobs/<id>/logs` rend `BlobNotFound` (HTTP 404)
   : le blob disparait quand le runner est recycle. Le verdict n'est donc
   pas dans le log, ou plus exactement : il n'y est plus.
2. **La liste des check-runs de la tête ne porte pas le verdict.** Pour un
   evenement `pull_request`, le check-run du gate est attaché au **SHA de
   fusion**, pas à celui de la tête. Mesure : sur 8 runs de la fenêtre du
   2026-12-20, `GET /repos/<repo>/commits/<sha>/check-runs` ne portait
   **aucun** check-run `PR gate`, alors que le verdict était là, complet,
   sur le check-run de la job. Une lecture qui conclut « pas de verdict »
   à partir de la tête produit un **faux verdict muet**.

La surface qui survit : `/repos/<repo>/actions/runs/<run_id>/jobs` →
`check_run_url` → `output.summary`. C'est là que le script publie (voir
`write_step_summary` et le check-run de la job dans `scripts/pr_gate.py`).

## L'organe

```bash
python scripts/ci/pr_gate_census.py --limit 20
python scripts/ci/pr_gate_census.py --limit 40 --json > census.json
```

Lecture seule (aucune écriture GitHub), jeton par `GH_TOKEN`/`GITHUB_TOKEN`
sinon par la résolution d'identité du dépôt (`scripts/ci/gh_identity.py`).
Codes de sortie : `0` = mesure faite, `2` = lecture impossible.

| classe | ce qu'elle dit | remède |
|---|---|---|
| `vert` | le run a réussi | — |
| `starve` | tous les constituants sont en file, aucun runner ne les prend | famine du parc : libérer des slots, ou router le gate hors du parc qu'il mesure |
| `runner_perdu` | un constituant est mort en cours de route (`runner lost mid-step`) : le code n'a jamais été mesuré | rejouer le run de l'**enfant**, pas celui du gate |
| `dwell` | plancher DWELL : verdict différé | attendre l'échéance |
| `defaut_du_gate` | le gate n'a pas trouvé sa propre ligne de verdict dans son log (#15825) | défaut de l'organe, pas du contenu |
| `rouge_nomme` | le verdict nomme les constituants rouges | le contenu est en cause → `scripts/ci/classify_pr_gate_red.py` |
| `verdict_absent` | la job a conclu sans jamais publier de résumé | la job est morte avant l'agrégateur (checkout, setup-python, install) |
| `job_absent` | le run n'a aucune job `PR gate` | elle n'a jamais démarré |

## La mesure du 2026-12-20

17 runs terminés du `PR gate` dans la fenêtre, **0 succès** (10 `failure` +
7 `cancelled`), 14 branches, 8+ lanes :

```
effectifs : defaut_du_gate=2, dwell=1, rouge_nomme=4, runner_perdu=2, starve=7, verdict_absent=1
verdicts muets : 1/17
```

Lecture : **7 des 17 runs sont `STARVED`** — la famine du parc est la cause
dominante, c'est-à-dire la dépendance que #17397 nomme. 4 runs nomment un
rouge de contenu réel. **Un seul run est muet** : celui de #33158, dont la
job est morte dans l'étape `actions/checkout@v4` (pathologie #26468, dont le
correctif n'était pas encore déployé sur l'hôte).

## Portée

Cet organe ne remplace pas `scripts/ci/classify_pr_gate_red.py` : il dit
**pourquoi la jambe du gate a conclu**, pas **quel test a échoué**. Le second
compare le contenu de la PR à celui de la base ; le premier classe la
conclusion du gate.

Le temoin est `scripts/tests/test_pr_gate_census.py` (14 cas) : le classement
et, surtout, la surface lue — dont le piège mesuré ci-dessus (un run dont le
verdict n'apparaît pas sur la liste de la tête doit quand même être classé
depuis la job).

## Voir aussi

- [reference/ci-aggregator-rollout.md](ci-aggregator-rollout.md) — le `PR gate`
  lui-même (flip des checks requis, rollback)
- [reference/ci-main-jamais-mesure-sous-fusions-rapprochees.md](ci-main-jamais-mesure-sous-fusions-rapprochees.md) — la file saturée, côté `main`
- [reference/scripts-reference.md](scripts-reference.md) — catalogue des scripts
